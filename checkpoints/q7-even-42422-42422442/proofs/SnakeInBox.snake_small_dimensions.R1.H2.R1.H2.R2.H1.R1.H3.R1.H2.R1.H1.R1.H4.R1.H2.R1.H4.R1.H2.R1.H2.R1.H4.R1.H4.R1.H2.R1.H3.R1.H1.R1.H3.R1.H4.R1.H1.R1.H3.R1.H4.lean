import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s34095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 104457765847088) (lf 57349)) (node (lf 127005875314855) (lf 8855301925681393827856) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629901) (lf 954875282731991116) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194319) (lf 127558315409512) (lf 16175194319) (lf 16175194319))) (node (node (lf 110512261111943) (lf 900827138461597726) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583339) (lf 819754091852234780) (lf 16040583339) (lf 16040583339)) (node (lf 1630359) (lf 8855301946572114755638) (lf 1630359) (lf 1630359)) (node (lf 2023655) (lf 130856849883184) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854093) (lf 1080963973643681827) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730988573316399126) (lf 864785697058848798) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892581) (lf 9371900862525073948744) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 747672308692598792) (lf 17249050865) (lf 17249050865))) (node (node (lf 10671579283) (lf 756683904920027152) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 8264952085320225423400) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 1004392886252634124) (lf 15638241481) (lf 15638241481)) (node (lf 3506487) (lf 1044926383753330726) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 819734301515366416) (lf 140749434191922) (lf 1597575)) (node (lf 57727112241161) (lf 8265069165716397735952) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231057) (lf 1144052855360962684) (lf 5302231057) (lf 5302231057)) (node (lf 62129722695729) (lf 1062965521542905892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403029131) (lf 878301994170105896) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667154984) (lf 1080963973643681820) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1810587) (lf 8265096208204882935862) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 129756532932664) (lf 2056315) (lf 2056315))) (node (node (lf 87970662170764) (lf 1008913531800387648) (lf 87970662170764) (lf 87970662170764)) (node (lf 1405158271937314856) (lf 9297969747952281223198) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1876069) (lf 8265096221399022469198) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 87970325921804) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031887) (lf 6715326490739862650896) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 9298059825442386935848) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 140752454778892) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 17181179952) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 11544059932) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 810734797835190300) (lf 128104447385737) (lf 128104447385737)) (node (lf 7584096273) (lf 9298023803242437673012) (lf 7584096273) (lf 7584096273)) (node (lf 16846332147) (lf 1071972720931880998) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 113262785298510) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945163411) (lf 1135017065582231580) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369941) (lf 9371846814931498893376) (lf 8389369941) (lf 8389369941)) (node (lf 8389566557) (lf 1062977069569114216) (lf 8389566557) (lf 8389566557))) (node (node (lf 12147925139) (lf 954875284275494988) (lf 12147925139) (lf 12147925139)) (node (lf 1423205656265392156) (lf 9371810767442782191646) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 16443547845) (lf 9372026976508780085344) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 738678309751390228) (lf 3408159) (lf 3408159))) (node (node (lf 1008911880453079184) (lf 9371702673355143708688) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047028805) (lf 819754099771097140) (lf 7047028805) (lf 7047028805)) (node (lf 139104127639725) (lf 1098994317085540366) (lf 139104127639725) (lf 139104127639725)) (node (lf 3514795) (lf 140753058922600) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 116561319460892) (lf 11208302727) (lf 11208302727)) (node (lf 1400971) (lf 954855485616750620) (lf 1400971) (lf 1400971)) (node (lf 990909030104334484) (lf 9298086853637220974644) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549861) (lf 1098994318964588586) (lf 16980549861) (lf 16980549861))) (node (node (lf 113809185431691) (lf 1080962877555081268) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 1144030862041055260) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827023) (lf 8855446067257749012544) (lf 1827023) (lf 1827023)) (node (lf 115457101795695841518534718) (lf 639585917098639368) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 1564831) (lf 9371954882630858309662) (lf 1564831) (lf 1564831)) (node (lf 16577781927) (lf 116007603994632) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 882786895388934164) (lf 3244331) (lf 3244331))) (node (node (lf 125905692598437) (lf 8855247882485865283600) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 1135007173199233078) (lf 15772278987) (lf 15772278987)) (node (lf 9298226494919463764140) (lf 1044957719029415956) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342701) (lf 1044925280483213348) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155655) (lf 3506559) (lf 882809985133166640) (lf 155655)) (node (lf 127005875298439) (lf 7600959357463881646096) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062970472097464460) (lf 1008919577772163150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452495) (lf 950350791846445092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11342520453) (lf 1008893184392323102) (lf 11342520453) (lf 11342520453)) (node (lf 16040386703) (lf 927840484519739420) (lf 16040386703) (lf 16040386703)) (node (lf 5973385289) (lf 8265042165009354391606) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 17181696048) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473615) (lf 1135007172595253302) (lf 3288473615) (lf 3288473615)) (node (lf 135801968418983) (lf 954857689606422558) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 8265069198701746569292) (lf 1876131) (lf 1876131)) (node (lf 141304224686273) (lf 882780298319101960) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269899) (lf 864770297587531792) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 8264961092519480180776) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 116007872364556) (lf 16175145129) (lf 16175145129)) (node (lf 3277113) (lf 93469226172458) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 954852740864573456) (lf 140750239547448) (lf 1335443)) (node (lf 31338833158153) (lf 8265096187314162008080) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096335) (lf 7600878312461798129716) (lf 7584096335) (lf 7584096335)) (node (lf 141303419363565) (lf 140752454975524) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 918839882200645660) (lf 1466419) (lf 1466419)) (node (lf 1728715) (lf 8855446061760190873654) (lf 1728715) (lf 1728715)) (node (lf 17114833147) (lf 134155384815672) (lf 17114833147) (lf 17114833147))) (node (node (lf 3422740499) (lf 1135014321366990912) (lf 3422740499) (lf 3422740499)) (node (lf 137451705614506) (lf 7527091324072197799966) (lf 137451705614506) (lf 137451705614506)) (node (lf 7315693637) (lf 8855446074954330406990) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 140748226920460) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627843072142) (lf 8264852992934283558928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 9298077839840896450600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 950352989393338382) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 127554087092280) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 107214463729692) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 927828389891653660) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 116009885630506) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 123158389948512) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639475) (lf 1008918473160097820) (lf 3825639475) (lf 3825639475)) (node (lf 8389369885) (lf 8855355995265201438784) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 1099005866588143720) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 7822338308443889827870) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 950337595827666952) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 1044923084413141012) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 900814493138354192) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 927840490828185652) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 950349691261059092) (lf 132507057823917) (lf 132507057823917)) (node (lf 3228003) (lf 747687701318516772) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 131954482479132) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 1144006672784883740) (lf 130303739125901) (lf 130303739125901)) (node (lf 974937) (lf 9371900851529957670964) (lf 974937) (lf 974937)) (node (lf 16443547829) (lf 122607492284464) (lf 16443547829) (lf 16443547829))) (node (node (lf 113810124972175) (lf 1135006070465912884) (lf 113810124972175) (lf 113810124972175)) (node (lf 134152566751396) (lf 1135039055815114780) (lf 134152566751396) (lf 134152566751396)) (node (lf 1585320401457348696) (lf 9372026958916594040896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099734106334) (lf 87970057420808) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282159239) (lf 1080987068958376032) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 810742502201393192) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 950367282642059272) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178801) (lf 1153029266679037972) (lf 3178801) (lf 3178801))) (node (node (lf 125906229502117) (lf 7527091316375616405520) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710789) (lf 927847087897952320) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574823) (lf 1098994317488193556) (lf 69826572574823) (lf 69826572574823)) (node (lf 3178869) (lf 1153025969217847332) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1106053) (lf 711647908310794256) (lf 1062977062656868400) (lf 1106053)) (node (lf 31338833174565) (lf 9298059812248247402512) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 1080980470345105492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9372026984762366017742) (lf 122606552743972) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 110512261177481) (lf 1080953531370700830) (lf 110512261177481) (lf 110512261177481)) (node (lf 130853293572238) (lf 1135006070465789980) (lf 130853293572238) (lf 130853293572238)) (node (lf 1007699) (lf 7822338321638029361206) (lf 1007699) (lf 1007699)) (node (lf 16577896681) (lf 1062965522482430002) (lf 16577896681) (lf 16577896681))) (node (node (lf 3288473609) (lf 900827140743299136) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 1144008873956327454) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 8265096220299510841420) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 140746615619592) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164980977407000588) (lf 954842291477118992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 7600923341861002149928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 950367282910494732) (lf 1925227) (lf 1925227)) (node (lf 3309885) (lf 97867272699952) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 1080971122617221136) (lf 1153052362060709992) (lf 2483101701)) (node (lf 57728186064937) (lf 8855446040869469945872) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583932489) (lf 9297978767246163886132) (lf 7583932489) (lf 7583932489)) (node (lf 1153054011731837160) (lf 950357389050527782) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944059559941) (lf 98967590559796) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282405043) (lf 1080969471201902620) (lf 12282405043) (lf 12282405043)) (node (lf 1663131) (lf 9372026953419035902006) (lf 1663131) (lf 1663131)) (node (lf 17114816755) (lf 1062965523287736382) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372394033306) (lf 9297978755151535980574) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6778560549) (lf 9372081009808703979598) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 140746883989516) (lf 3293455) (lf 3293455))) (node (node (lf 15100813471) (lf 774711504548462608) (lf 15100813471) (lf 15100813471)) (node (lf 6912811079) (lf 8265096200508301541416) (lf 6912811079) (lf 6912811079)) (node (lf 13429788193594314408036) (lf 116008006647822) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359067) (lf 17181179960) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 107215269134364) (lf 13221798021) (lf 13221798021)) (node (lf 163834346430498) (lf 1134993975837704220) (lf 163834346430498) (lf 163834346430498)) (node (lf 64327403610181) (lf 7822338320538517733428) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798452) (lf 122606955462698) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918828891648401546) (lf 878301994975412276) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852171315) (lf 954876376337989660) (lf 7852171315) (lf 7852171315)) (node (lf 14832804045) (lf 8265069192104676802624) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606910172) (lf 1099008065611399276) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 1080977173353726030) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 9371864810638310735902) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 950349690455752712) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 7010501419716539875348) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 1080958478233501712) (lf 1466531) (lf 1466531)) (node (lf 110514207752328) (lf 1135006073687605300) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127590605) (lf 116008409235476) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211625) (lf 90163711967268) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 139651063988252) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 109962706092060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038938879508502) (lf 9298239976024551850036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 122608297689136) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13892706443) (lf 864791194952532022) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930803) (lf 6641584558137745408030) (lf 34638441930803) (lf 34638441930803)) (node (lf 1153045214564941984) (lf 8265060189303468556360) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9408965512754617893054) (lf 1098966279136378888) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805747849) (lf 1144037463741677664) (lf 10805747849) (lf 10805747849)) (node (lf 4362543153) (lf 918828893258481704) (lf 4362543153) (lf 4362543153)) (node (lf 16175145191) (lf 1062972116733624328) (lf 16175145191) (lf 16175145191)) (node (lf 3326257) (lf 90170691289124) (lf 3326257) (lf 3326257))) (node (node (lf 1368103) (lf 8855256889685120040976) (lf 1368103) (lf 1368103)) (node (lf 7315496973) (lf 1135012670757371968) (lf 7315496973) (lf 7315496973)) (node (lf 140203907735787) (lf 116009886548010) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342709) (lf 140748628820006) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1597573) (lf 107213927612432) (lf 140753326932016) (lf 1597573)) (node (lf 26940786663433) (lf 8855355968876922372112) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 1135030262943416416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 1004407181514620964) (lf 7584211049) (lf 7584211049))) (node (node (lf 1006739467) (lf 1135014319085289502) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 918834384642424860) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827037) (lf 9371864823832450269238) (lf 1827037) (lf 1827037)) (node (lf 17181884660) (lf 122608297689144) (lf 17181884660) (lf 17181884660))) (node (node (lf 88520417992841) (lf 927848738507571264) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339772813353) (lf 7527082316872943042590) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990851) (lf 8855446073854818779212) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 639588116121894924) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399822) (lf 1143993478645252112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 9298023796645367906344) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960523) (lf 1071972719187050508) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 127554087092272) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 107212987154460) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 9372026932528314974224) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7583932433) (lf 7600923348458071916596) (lf 7583932433) (lf 7583932433)) (node (lf 140753663525096) (lf 1044951123167608870) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9887797105876965343236) (lf 105564659515427) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308936883) (lf 927851479636181020) (lf 16308936883) (lf 16308936883)) (node (lf 6510321741) (lf 7822320312737077985344) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1062965523690389572) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 1135017070347386952) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389042205) (lf 7822284265248361283614) (lf 8389042205) (lf 8389042205)) (node (lf 15638241445) (lf 9298239993616737894484) (lf 15638241445) (lf 15638241445)) (node (lf 3326229) (lf 87970460139534) (lf 3326229) (lf 3326229))) (node (node (lf 12953329809) (lf 7822176171160722800656) (lf 12953329809) (lf 12953329809)) (node (lf 15503843527) (lf 9298167911833444024360) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 1044957718626762766) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375457) (lf 140750643003460) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617319431) (lf 112163272884252) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 864783491727163420) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632852) (lf 9371864822732938641460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 1044951123436044330) (lf 16443662549) (lf 16443662549))) (node (node (lf 43432789811215) (lf 927848737702264884) (lf 43432789811215) (lf 43432789811215)) (node (lf 3557072917) (lf 1144027563506122780) (lf 3557072917) (lf 3557072917)) (node (lf 794719) (lf 8265096213702441074752) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 5239505895649074839560) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237139) (lf 1008922877850550356) (lf 1237139) (lf 1237139)) (node (lf 17114341567) (lf 8855392005370522796062) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 950352988990685192) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 1153014973027663892) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 7084360451406527102992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 927841590339813430) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 950363984912433172) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195245) (lf 7010564478907416199204) (lf 3195245) (lf 3195245)))) (node (node (node (lf 92918464454791) (lf 810737553727979550) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819194023) (lf 123156845821980) (lf 12819194023) (lf 12819194023)) (node (lf 1827015) (lf 7527136373262611120182) (lf 1827015) (lf 1827015)) (node (lf 8523800691) (lf 127558314950704) (lf 8523800691) (lf 8523800691))) (node (node (lf 13892837519) (lf 927848737836482614) (lf 13892837519) (lf 13892837519)) (node (lf 93694038668630720082395158) (lf 8855193846986918133790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942181) (lf 8855365006862502707272) (lf 942181) (lf 942181)) (node (lf 17249067249) (lf 738665109437841416) (lf 17249067249) (lf 17249067249))) (node (node (lf 10738647176) (lf 1144046259834699888) (lf 10738647176) (lf 10738647176)) (node (lf 17181450430) (lf 1080958479844114472) (lf 17181450430) (lf 17181450430)) (node (lf 15638257833) (lf 1099000913752653832) (lf 15638257833) (lf 15638257833)) (node (lf 3277107) (lf 1098968479770247204) (lf 3277107) (lf 3277107))) (node (node (lf 12282306727) (lf 7527136352371890192400) (lf 12282306727) (lf 12282306727)) (node (lf 130305886871693) (lf 954873083708735560) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058063) (lf 14161281080) (lf 132507192058063) (lf 132507192058063)) (node (lf 3219847) (lf 1044928579018031146) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 127550328602672) (lf 90117)) (node (lf 12282290311) (lf 9298023783451228373008) (lf 12282290311) (lf 12282290311)) (node (lf 1062970472097464516) (lf 1008918478260535372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485263) (lf 129757338665068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731907717) (lf 918841536971112478) (lf 9731907717) (lf 9731907717)) (node (lf 16040419471) (lf 864790088797028380) (lf 16040419471) (lf 16040419471)) (node (lf 2023575) (lf 9298023804341949300790) (lf 2023575) (lf 2023575)) (node (lf 2023607) (lf 134154579509296) (lf 2023607) (lf 2023607))) (node (node (lf 1140973581) (lf 1080963977066709046) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841255) (lf 900814494077878302) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925349) (lf 8855446071655795523656) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 8560036922513145774088) (lf 17249050849) (lf 17249050849))) (node (node (lf 10671579275) (lf 94567663894544) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 9297969753449839362088) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 950350790235832332) (lf 15638241449) (lf 15638241449)) (node (lf 3178809) (lf 1062940782262845478) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 878301992559493136) (lf 9002866889763781591090) (lf 1204363)) (node (lf 31339370061861) (lf 8855364976076177129488) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510207049) (lf 7084369478396991160372) (lf 6510207049) (lf 6510207049)) (node (lf 7584194609) (lf 1071972720797663268) (lf 7584194609) (lf 7584194609))) (node (node (lf 11476770955) (lf 864783498371137576) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862660448272) (lf 1135007169977434140) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1827019) (lf 8855392018564662329398) (lf 1827019) (lf 1827019)) (node (lf 8523849851) (lf 130856044576824) (lf 8523849851) (lf 8523849851))) (node (node (lf 87970662170760) (lf 1080969474624847936) (lf 87970662170760) (lf 87970662170760)) (node (lf 12819259563) (lf 9371756724247253647390) (lf 12819259563) (lf 12819259563)) (node (lf 7315726437) (lf 8855392031758801862734) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 882793497290637324) (lf 3178765) (lf 3178765))) (node (node (lf 8191075032088930599054) (lf 7084261372214724771856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 7600977385056530694184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 950340894765252622) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 97867272749106) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 11543273500) (lf 11074084997) (lf 11074084997)) (node (lf 92919873962120) (lf 819741997224149020) (lf 92919873962120) (lf 92919873962120)) (node (lf 1728595) (lf 9371810779537410097204) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1071979318001647654) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552835723) (lf 116559776604244) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 1144024264971190300) (lf 16308920467) (lf 16308920467)) (node (lf 6241820701) (lf 7600977398250670227520) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347548) (lf 1062977070374420584) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14295408787) (lf 1008918479804039244) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 7600959365160463040542) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 87970862727188) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 810742500590780432) (lf 303139) (lf 303139)) (node (lf 4899512329) (lf 864790096044884020) (lf 4899512329) (lf 4899512329)) (node (lf 130307900154029) (lf 140751649488910) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539297) (lf 1071986464424575084) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 123156241842204) (lf 13355786375) (lf 13355786375)) (node (lf 1925291) (lf 1008898681950502940) (lf 1925291) (lf 1925291)) (node (lf 1098999269653364884) (lf 8265096207105371308084) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 1099000916034355242) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956871) (lf 1080971125033140276) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 1080987063388209180) (lf 134702322573461) (lf 134702322573461)) (node (lf 2089183) (lf 9298167925027583557696) (lf 2089183) (lf 2089183)) (node (lf 141304358985919) (lf 1153002877594271752) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12282159251) (lf 1144030864524427348) (lf 12282159251) (lf 12282159251)) (node (lf 2089151) (lf 9298239963929923944478) (lf 2089151) (lf 2089151)) (node (lf 15503777959) (lf 122604673761288) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 1098959680723943444) (lf 3260715) (lf 3260715))) (node (node (lf 99517145063557) (lf 9297969740255699828752) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893197963) (lf 1144014372453990454) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007367613317292) (lf 1062965520469164052) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3285391) (lf 1098968476816965668) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 140750239547440) (lf 155659)) (node (lf 8486322021408760414342) (lf 7822320286348798918672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854107422429315212) (lf 1135020367338766414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1004393987374891044) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490004101) (lf 1008895937332641822) (lf 13490004101) (lf 13490004101)) (node (lf 16040583311) (lf 954862082686615580) (lf 16040583311) (lf 16040583311)) (node (lf 6510288969) (lf 8855337975369133785142) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 116010422566962) (lf 17114783927) (lf 17114783927))) (node (node (lf 26939175837705) (lf 1135014320695902262) (lf 26939175837705) (lf 26939175837705)) (node (lf 855784546461073558) (lf 1008900885134966814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925351) (lf 8855365009061525962828) (lf 1925351) (lf 1925351)) (node (lf 141304224555201) (lf 1044909887320358920) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1946378261) (lf 900799095143366672) (lf 1946378261) (lf 1946378261)) (node (lf 46734412161093) (lf 9297978760649094119464) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789159081) (lf 122604942131212) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178813) (lf 93469226237994) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597587) (lf 954870333050617872) (lf 140750642249784) (lf 1597587)) (node (lf 57728185999397) (lf 8855391997673941401616) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510206993) (lf 7822239241346715402292) (lf 6510206993) (lf 6510206993)) (node (lf 141303419363561) (lf 950352991003951142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7453250302387237781643) (lf 1134999476013858856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289650596080848748562) (lf 927847081589604380) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 17181597752) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 1144019869408149568) (lf 10134659219) (lf 10134659219)) (node (lf 137451705614490) (lf 7822239229252087496734) (lf 137451705614490) (lf 137451705614490)) (node (lf 7315693605) (lf 9298167932724164952142) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 882782497342357516) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140077751713934) (lf 8855148803294062952464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 8265069178910537269288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 1004396184921784334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 129753110380600) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 100066497314844) (lf 13221601413) (lf 13221601413)) (node (lf 127554691563656) (lf 954849988058529820) (lf 127554691563656) (lf 127554691563656)) (node (lf 1990867) (lf 9298059832039456702516) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 122606955397162) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112711552835717) (lf 138550009159804) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 1080976068271767580) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101305045) (lf 9298077853035035983936) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 1099005867393450088) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14295670933) (lf 954876381639639118) (lf 14295670933) (lf 14295670933)) (node (lf 69823216672799) (lf 8265060166213724373022) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047274535) (lf 1004380791356112904) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 1098966279941685268) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 927836090902626320) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 954862088592457780) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 950350790772703252) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309923) (lf 747687701855387684) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 138549404860444) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 98967589650460) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 8855446060660679245876) (lf 729111) (lf 729111)) (node (lf 16443416757) (lf 14160429104) (lf 16443416757) (lf 16443416757))) (node (node (lf 13892722831) (lf 1135014320561684532) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751380) (lf 1144046255204073500) (lf 134152566751380) (lf 134152566751380)) (node (lf 141302345474209) (lf 9372081002112122585152) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099733975230) (lf 87970057486344) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805764245) (lf 1135030262339436640) (lf 10805764245) (lf 10805764245)) (node (lf 1581121) (lf 819749701456150568) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 1044951121154342920) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211569) (lf 1153052356423565332) (lf 3211569) (lf 3211569))) (node (node (lf 8412490009117514285188) (lf 7600878292670588829712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 42336231399437) (lf 954868685662224448) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 140751649538068) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195253) (lf 1153055656032239652) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1138821) (lf 734173610343907344) (lf 1071984262045827120) (lf 1138821)) (node (lf 22542605918217) (lf 7600977371862391160848) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 1135023665873649748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 116009483042852) (lf 1974385) (lf 1974385))) (node (node (lf 13490266249) (lf 1080971123556745246) (lf 13490266249) (lf 13490266249)) (node (lf 130854635782286) (lf 1144013269854748700) (lf 130854635782286) (lf 130854635782286)) (node (lf 679963) (lf 8265060179407863906358) (lf 679963) (lf 679963)) (node (lf 17249001705) (lf 1071972721737187378) (lf 17249001705) (lf 17249001705))) (node (node (lf 10035244958226898321416) (lf 918839888039215168) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1107989974220062870) (lf 6715425577628246376478) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 8855392030659290234956) (lf 1990891) (lf 1990891)) (node (lf 9482770506746634698944) (lf 1153051256106614792) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1302559) (lf 1008885487810871312) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 7822284270745919422504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 1044951121422778380) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 10737877040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1153052362329145452) (lf 1409392645)) (node (lf 57727649128457) (lf 9298167898639304491024) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167980561) (lf 9371765743541136310324) (lf 5167980561) (lf 5167980561)) (node (lf 132507124990184) (lf 116009617260582) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 42333143965709) (lf 107214464712756) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617462112403) (lf 1135012667535654940) (lf 100617462112403) (lf 100617462112403)) (node (lf 2056347) (lf 9372080996614564446262) (lf 2056347) (lf 2056347)) (node (lf 17114816747) (lf 1071972722542493758) (lf 17114816747) (lf 17114816747))) (node (node (lf 7748434236364146507923) (lf 954873085252239432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362510365) (lf 7379562407478526738462) (lf 4362510365) (lf 4362510365)) (node (lf 15906709733) (lf 8855446078252865290324) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 140746884055052) (lf 3375377) (lf 3375377))) (node (node (lf 106113677910161) (lf 7084306408210998558736) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893181639) (lf 8855392010868080934952) (lf 13893181639) (lf 13893181639)) (node (lf 13429734148749317144652) (lf 122605076414478) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391835) (lf 1044939577892864062) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7231862348606289805445) (lf 109962102112284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130965958639626) (lf 94569274605596) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 1004407181917274154) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 918828891447050372) (lf 864790095440904244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825639461) (lf 1008919572671741980) (lf 3825639461) (lf 3825639461)) (node (lf 16980353237) (lf 8855365002464456196160) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 1099008066416705644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080563219) (lf 1135020368882270286) (lf 2080563219) (lf 2080563219)) (node (lf 17114341567) (lf 8265069173412979130398) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 1004392885984198664) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 7231862348601457147924) (lf 3326245) (lf 3326245))) (node (node (lf 10773132748219717271556) (lf 1135001673762045968) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044945627757707400) (lf 1144013272942362676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 122605479002132) (lf 139104127590573) (lf 139104127590573)) (node (lf 3228009) (lf 1044925280483147812) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740061023700435124228) (lf 878294296917508126) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303820) (lf 112161729380380) (lf 129753983303820) (lf 129753983303820)) (node (lf 1728711) (lf 9372026952319524274228) (lf 1728711) (lf 1728711)) (node (lf 134705544077493) (lf 116011630624816) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 878307492667850806) (lf 10671480967) (lf 10671480967)) (node (lf 31339772796967) (lf 7084306415907579953182) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668512) (lf 8855355999663247949896) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249067261) (lf 140748226887688) (lf 17249067261) (lf 17249067261))) (node (node (lf 87970997764232) (lf 1135039058432458864) (lf 87970997764232) (lf 87970997764232)) (node (lf 1441187619047669808) (lf 927836092513239080) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 132506789404873) (lf 1071972718918615048) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 801730904363253796) (lf 3162419) (lf 3162419))) (node (node (lf 10846928731713944436742) (lf 9297978747454954586128) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59928551661581) (lf 1144019870012129344) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 122606956314666) (lf 132507192090831) (lf 132507192090831)) (node (lf 3252619) (lf 1044926379994841126) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 810737552788455440) (lf 140753461166128) (lf 1138823)) (node (lf 57727649128487) (lf 9298077826646756917264) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231113) (lf 1144037462198173792) (lf 5302231113) (lf 5302231113)) (node (lf 62129856913457) (lf 950367284521107492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885787659) (lf 1144021518340046878) (lf 2885787659) (lf 2885787659)) (node (lf 62125695639569) (lf 927841584031383580) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810643) (lf 8265069186607118663734) (lf 1810643) (lf 1810643)) (node (lf 16510779624) (lf 116011630624824) (lf 16510779624) (lf 16510779624))) (node (node (lf 88520417976457) (lf 954868685058244672) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558569) (lf 7822230222052832739358) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 9371954907919625748556) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 666609713886167052) (lf 3285391) (lf 3285391))) (node (node (lf 10551960982613777367054) (lf 6198817656675055681552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960491) (lf 1071979316256817164) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 129753110380592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 92369915805724) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 9372080975723843518480) (lf 92919941079177) (lf 92919941079177)) (node (lf 7584096329) (lf 7822284277342989189172) (lf 7584096329) (lf 7584096329)) (node (lf 1990771) (lf 1044957720237375526) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474035109892) (lf 105564660326464) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133602810945683) (lf 954873077803057180) (lf 133602810945683) (lf 133602810945683)) (node (lf 8389402717) (lf 8265042170506912530496) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1062972120760156228) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931262867980292) (lf 1144024269602144328) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 173727132581916) (lf 8265006123018195828766) (lf 173727132581916) (lf 173727132581916)) (node (lf 16443613413) (lf 9372026969911710318676) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 140748226936846) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 8264898028930557345808) (lf 15100813457) (lf 15100813457)) (node (lf 13893165191) (lf 9371954888128416448552) (lf 13893165191) (lf 13893165191)) (node (lf 132507057873101) (lf 1062965520066510862) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408225) (lf 1062977066146562152) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617368583) (lf 113260637044764) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 900812289282998300) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726246480931749908) (lf 7822347327737772490804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662517) (lf 1044957720505810986) (lf 16443662517) (lf 16443662517))) (node (node (lf 9961593089371192508422) (lf 954870335466537012) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852171301) (lf 1008922871206674460) (lf 7852171301) (lf 7852171301)) (node (lf 1040479) (lf 8855392024062220468288) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 720652915320127496) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302679) (lf 1080980469741125716) (lf 1302679) (lf 1302679)) (node (lf 1564855) (lf 9298113863140357341214) (lf 1564855) (lf 1564855)) (node (lf 16577847527) (lf 1004396184519131144) (lf 16577847527) (lf 16577847527)) (node (lf 3424553) (lf 801722101290909716) (lf 3424553) (lf 3424553))) (node (node (lf 10773348927598900822020) (lf 7600869285471334072336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893214411) (lf 954863188104085558) (lf 13893214411) (lf 13893214411)) (node (lf 9298240007368016167084) (lf 950367283447365652) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3244397) (lf 9002812838871671652388) (lf 3244397) (lf 3244397)))) (node (node (node (lf 110510650499207) (lf 878300893987373086) (lf 110510650499207) (lf 110510650499207)) (node (lf 11476983951) (lf 131952938975260) (lf 11476983951) (lf 11476983951)) (node (lf 2023647) (lf 7600923349557583544374) (lf 2023647) (lf 2023647)) (node (lf 8523800631) (lf 129756532932656) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600770206283894702214) (lf 954870335600754742) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855654) (lf 9297915704756752678942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 9371873840927309676616) (lf 876647) (lf 876647)) (node (lf 17249067233) (lf 8560027915313891016712) (lf 17249067233) (lf 17249067233))) (node (node (lf 10738630792) (lf 1144052854756982908) (lf 10738630792) (lf 10738630792)) (node (lf 140750441922720) (lf 1135001675372658728) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145189) (lf 1004380791624548364) (lf 16175145189) (lf 16175145189)) (node (lf 3326259) (lf 140748495519780) (lf 3326259) (lf 3326259))) (node (node (lf 11342766215) (lf 7600923328666862616592) (lf 11342766215) (lf 11342766215)) (node (lf 130306960629957) (lf 1008916279237279816) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 14966587448) (lf 16175194343) (lf 16175194343)) (node (lf 3375485) (lf 140748897255466) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 130849266139184) (lf 155653)) (node (lf 15503646887) (lf 9371810759746200797200) (lf 15503646887) (lf 15503646887)) (node (lf 990904631520952460) (lf 1080976072298594380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 130856850292846) (lf 17114718443) (lf 17114718443))) (node (node (lf 92918464454789) (lf 927848736225869854) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819161231) (lf 900818886352863260) (lf 12819161231) (lf 12819161231)) (node (lf 1108007568218308758) (lf 9371810780636921724982) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114783987) (lf 134155384815664) (lf 17114783987) (lf 17114783987))) (node (node (lf 26939175854089) (lf 1080963973643788342) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841239) (lf 918828892587393054) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990885) (lf 9372081006510169096264) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 1153012773199069192) (lf 17249050817) (lf 17249050817))) (node (node (lf 1302683) (lf 810727101253779472) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 9371756729744811786280) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 1004393985764278284) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211577) (lf 1071947981517602854) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335435) (lf 864780748316999696) (lf 1153055656971763762) (lf 1335435)) (node (lf 26940786647049) (lf 9298086833846011674640) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583948873) (lf 7379517383576880857140) (lf 7583948873) (lf 7583948873)) (node (lf 7584161841) (lf 1071979317867429924) (lf 7584161841) (lf 7584161841))) (node (node (lf 13624254603) (lf 878307491728326696) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154960) (lf 1144014369366392860) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 2056415) (lf 9298113876334496874550) (lf 2056415) (lf 2056415)) (node (lf 8523833459) (lf 130856849883192) (lf 8523833459) (lf 8523833459))) (node (node (lf 87970662154376) (lf 1080971125838446656) (lf 87970662154376) (lf 87970662154376)) (node (lf 12819259547) (lf 7084369466302363254814) (lf 12819259547) (lf 12819259547)) (node (lf 7047258149) (lf 9298113889528636407886) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 1044923083876270092) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 7600770206279531741200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 7822338313941447966760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 950349690858405902) (lf 16846282987) (lf 16846282987)) (node (lf 3375445) (lf 1098976176351641650) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 13087637532) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580068) (lf 900806791724777500) (lf 127554691580068) (lf 127554691580068)) (node (lf 696403) (lf 7822320306140008218676) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1098994318696153126) (lf 16846315699) (lf 16846315699))) (node (node (lf 95117487743109) (lf 116561320181844) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 927853678659469340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369933) (lf 7822338327135587500096) (lf 8389369933) (lf 8389369933)) (node (lf 141304224768245) (lf 1071984268823871592) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 117110136283283) (lf 1080976073842098252) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356211743) (lf 8855337962174994251806) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 9372081028500401651824) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 801728704534691860) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 819749699845537808) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 900818893063913524) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091621) (lf 116009215361044) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162467) (lf 140753327358060) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134610055) (lf 123158389325852) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 1080956277062172700) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 8855392017465150701620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549813) (lf 140751649718314) (lf 16980549813) (lf 16980549813))) (node (node (lf 113809185431687) (lf 1135006070465789987) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 1135030259721961500) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826975) (lf 9371954901322555981888) (lf 1826975) (lf 1826975)) (node (lf 141304358953199) (lf 738678308946083848) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546503) (lf 1144030866671910996) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 950363984107126792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 140747420925972) (lf 3309867) (lf 3309867))) (node (node (lf 125906229469349) (lf 9371756716550672252944) (lf 125906229469349) (lf 125906229469349)) (node (lf 15772246155) (lf 900825490133680192) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1062972117538930708) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 140748494667812) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 89619861569552) (lf 1044942872669356080) (lf 548883)) (node (lf 1384489) (lf 8265042144118633463824) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 1144027566593523790) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911055) (lf 950352990869733412) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342585993) (lf 1008913529518686238) (lf 11342585993) (lf 11342585993)) (node (lf 104465014505614) (lf 1008905279020367900) (lf 104465014505614) (lf 104465014505614)) (node (lf 1007709) (lf 9298059833138968330294) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 1004410480989077554) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1144021519950659638) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 1080958479173025822) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990887) (lf 9298086866831360507980) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 140746615554056) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946378253) (lf 918813493921284112) (lf 1946378253) (lf 1946378253)) (node (lf 55531042054213) (lf 7379562412976084877352) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638012073) (lf 116007872430092) (lf 15638012073) (lf 15638012073)) (node (lf 3244349) (lf 1044928582776586282) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 1008895936393117712) (lf 140753326932024) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 9298113855443775946768) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583948817) (lf 8264961099116549947444) (lf 7583948817) (lf 7583948817)) (node (lf 141303419347177) (lf 1004396186532397094) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 11289920813158069854242) (lf 954868679756480540) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1728667) (lf 9371954895824997842998) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 17181696056) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 1144021520621748288) (lf 10403094675) (lf 10403094675)) (node (lf 137451705548954) (lf 8264961087021922041886) (lf 137451705548954) (lf 137451705548954)) (node (lf 7852564549) (lf 9371954909019137376334) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 1062926485121531916) (lf 3162383) (lf 3162383))) (node (node (lf 10805829777) (lf 9297870661063897497616) (lf 10805829777) (lf 10805829777)) (node (lf 1630279) (lf 8855364989270316662824) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 122605076348942) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 130852622024760) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 107214597963804) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1008893184392282140) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 9371846808334429126708) (lf 1728659) (lf 1728659)) (node (lf 68727329300565) (lf 950357389318963242) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 774698310208405636) (lf 138551552737404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187621) (lf 1135019264605519900) (lf 3557187621) (lf 3557187621)) (node (lf 15101305037) (lf 9371864829330008408128) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606975724) (lf 140753059340392) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 117110136283269) (lf 954876383787122766) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575607) (lf 8855355976573503766558) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 950340894362599432) (lf 7986864231) (lf 7986864231)) (node (lf 3227941) (lf 6567779561946705330196) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 954857688666898448) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 1008905284121002036) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091565) (lf 950352989795991572) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342691) (lf 8560036937906308562980) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13356032135) (lf 138551552344092) (lf 13356032135) (lf 13356032135)) (node (lf 95119165653132) (lf 100067101294620) (lf 95119165653132) (lf 95119165653132)) (node (lf 778263) (lf 9298167918430513791028) (lf 778263) (lf 778263)) (node (lf 139104664461525) (lf 14965735472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671480971) (lf 1144013272338382900) (lf 10671480971) (lf 10671480971)) (node (lf 134152566636692) (lf 1144052852273938460) (lf 134152566636692) (lf 134152566636692)) (node (lf 140752589668572) (lf 7600977402648716738632) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099197104318) (lf 1044923083607834632) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10134659209) (lf 1135030264486920288) (lf 10134659209) (lf 10134659209)) (node (lf 4362592313) (lf 864785697729937448) (lf 4362592313) (lf 4362592313)) (node (lf 13282160193960349040680) (lf 1044957718224109576) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244337) (lf 747687708834709540) (lf 3244337) (lf 3244337))) (node (node (lf 8412526037914533249156) (lf 7822239221555506102288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315497029) (lf 1008911881190768704) (lf 7315497029) (lf 7315497029)) (node (lf 69826438291535) (lf 140752454844436) (lf 69826438291535) (lf 69826438291535)) (node (lf 3228021) (lf 91263223595046) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1204357) (lf 711647910458277904) (lf 140753058463792) (lf 1204357)) (node (lf 57727112241189) (lf 7822338300747308433424) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 1144030865128407124) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211053) (lf 122606552809508) (lf 7584211053) (lf 7584211053))) (node (node (lf 7379454313395251101828) (lf 1134993975837745182) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635749518) (lf 864791188308672540) (lf 130854635749518) (lf 130854635749518)) (node (lf 1007643) (lf 8855355989767643299894) (lf 1007643) (lf 1007643)) (node (lf 17248985321) (lf 140751649783858) (lf 17248985321) (lf 17248985321))) (node (node (lf 79724190736521) (lf 918841539252813888) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 7084360459103108497438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 9298113888429124780108) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1153055654153191432) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 1080943082922541072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 8265006128515753967656) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315742795) (lf 1044957718492545036) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 104464342564912) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 1144021517400522768) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 9371954874934276915216) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096333) (lf 7379562419573154644020) (lf 7584096333) (lf 7584096333)) (node (lf 140753663541484) (lf 122606687027238) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887580933094851559428) (lf 100067102187574) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 1144019866924613660) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956932425629850) (lf 7527172407557188288576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1071979319612260414) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 1008916280780783688) (lf 1220629) (lf 1220629)) (node (lf 8389140533) (lf 7527136360068471586846) (lf 8389140533) (lf 8389140533)) (node (lf 16443580645) (lf 9298167936022699835476) (lf 16443580645) (lf 16443580645)) (node (lf 3227925) (lf 1153029266142167052) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954577) (lf 7527028265980833103888) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794375) (lf 9298113868637915480104) (lf 15503794375) (lf 15503794375)) (node (lf 13429788191944845590604) (lf 950363984509779982) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440987) (lf 140750240350270) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 109964249595932) (lf 1105927) (lf 1105927)) (node (lf 1342130965958639626) (lf 810740295393411100) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 102762974726248130400632900) (lf 8855355988668131672116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101521842143284) (lf 950367284923760682) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 918828891648401540) (lf 878307492533633076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639445) (lf 1080977167783411740) (lf 3825639445) (lf 3825639445)) (node (lf 16980353229) (lf 9298086860234290741312) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609204256988) (lf 140753461993582) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2080563207) (lf 1144027568137027662) (lf 2080563207) (lf 2080563207)) (node (lf 12953575607) (lf 9298086841542593069086) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 950350789967396872) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9002749779680795328532) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927599102173218) (lf 1144008873016803344) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127556839325832) (lf 864791195556511798) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307497500845) (lf 950357387842568212) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342697) (lf 140748494602276) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740205138888510980100) (lf 94568940027934) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 113261241024540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023635) (lf 9372080995515052818484) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 122608700391472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113810124955783) (lf 900827140072210486) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930791) (lf 7527028273677414498334) (lf 34638441930791) (lf 34638441930791)) (node (lf 843877) (lf 9298077857433082495048) (lf 843877) (lf 843877)) (node (lf 141304359002353) (lf 6125057697579801018376) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10738647188) (lf 1135039060579942512) (lf 10738647188) (lf 10738647188)) (node (lf 141300197744801) (lf 954857690277511208) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404841) (lf 1071979315988381704) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195187) (lf 90170691354660) (lf 3195187) (lf 3195187))) (node (node (lf 10847144912192706764834) (lf 9371765723749927010320) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130305886871749) (lf 918844286689706056) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 14161281072) (lf 16175194347) (lf 16175194347)) (node (lf 3449251) (lf 140748628885542) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 878300893047848976) (lf 140753863868464) (lf 1204359)) (node (lf 31338833174537) (lf 9371864802941729341456) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510207053) (lf 1135039059036438640) (lf 6510207053) (lf 6510207053)) (node (lf 7584210993) (lf 1044951123033391140) (lf 7584210993) (lf 7584210993))) (node (node (lf 2885804043) (lf 94569275613224) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446929) (lf 954863182198259740) (lf 62126769446929) (lf 62126769446929)) (node (lf 1810635) (lf 8855364996966898057270) (lf 1810635) (lf 1810635)) (node (lf 17181884648) (lf 127557509644344) (lf 17181884648) (lf 17181884648))) (node (node (lf 720655664502898824) (lf 954870336271843392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953542185) (lf 8264952079822667284510) (lf 35737953542185) (lf 35737953542185)) (node (lf 1597603) (lf 9372026965513663807564) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 747685508469276684) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572064459407374) (lf 774706006990241808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111478853765) (lf 7527172394363048755240) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 1098994316951322636) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 130852622024752) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 107213658325020) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 756691601501437980) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510157841) (lf 8265006135112823734324) (lf 6510157841) (lf 6510157841)) (node (lf 7852679219) (lf 1062965521677123622) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474236461060) (lf 105564659540032) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12282388627) (lf 1008916274136809500) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 8855337980866691924032) (lf 6510321693) (lf 6510321693)) (node (lf 8389615733) (lf 1098994320709419076) (lf 8389615733) (lf 8389615733))) (node (node (lf 10182981059645083369476) (lf 927853686511222860) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 173731159212084) (lf 8855301933377975222302) (lf 173731159212084) (lf 173731159212084)) (node (lf 15906676933) (lf 9372081013107238862932) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 1153029266276384782) (lf 3391773) (lf 3391773))) (node (node (lf 15101075617) (lf 8855193839290336739344) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 9298239969427482083368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057873069) (lf 1062972117136277518) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440993) (lf 1071984265401319528) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 113262784528412) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 918826688060915740) (lf 11611234443) (lf 11611234443)) (node (lf 134704470204565) (lf 8265069185507607035956) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 1062965521945559082) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 1008905283517022260) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852171285) (lf 1080980466318344220) (lf 7852171285) (lf 7852171285)) (node (lf 778271) (lf 9298113881832055013440) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 630578717843881992) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237127) (lf 1080980471888609364) (lf 1237127) (lf 1237127)) (node (lf 12819292319) (lf 8855446048566051340318) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 122604673695752) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 7010564470111323176980) (lf 3162411) (lf 3162411))) (node (node (lf 99517413531813) (lf 7822230214356251344912) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772262603) (lf 1008906383632629814) (lf 15772262603) (lf 15772262603)) (node (lf 8855504637150434525356) (lf 1004410478975811604) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260781) (lf 1153019372147982372) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11342520455) (lf 864780749256523806) (lf 11342520455) (lf 11342520455)) (node (lf 16040419495) (lf 138550008840220) (lf 16040419495) (lf 16040419495)) (node (lf 1826967) (lf 7822284278442500816950) (lf 1826967) (lf 1826967)) (node (lf 2023667) (lf 129757338239024) (lf 2023667) (lf 2023667))) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 810742501530304542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 8855392028460266979400) (lf 942187) (lf 942187)) (node (lf 17249067201) (lf 1153011673687425032) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 1144008874627416104) (lf 140750441922720) (lf 140750441922720)) (node (lf 132506789388489) (lf 950340894631034892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 91270202916902) (lf 3359031) (lf 3359031))) (node (node (lf 15503532199) (lf 7822284257551779889168) (lf 15503532199) (lf 15503532199)) (node (lf 121509793800333) (lf 1080973873275338824) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735759) (lf 116011228725310) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391869) (lf 140748897321002) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 17180327984) (lf 90119)) (node (lf 15503515783) (lf 7527172381168909221904) (lf 15503515783) (lf 15503515783)) (node (lf 1062962225558880396) (lf 1135019267827138636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 17181696160) (lf 16040943823) (lf 16040943823))) (node (node (lf 110510650499205) (lf 954870333990141982) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583335) (lf 918833285130780700) (lf 16040583335) (lf 16040583335)) (node (lf 6510288981) (lf 7822320307239519846454) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 17181597744) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973577) (lf 1080971125167358006) (lf 1140973577) (lf 1140973577)) (node (lf 100617327796375) (lf 927836091842150430) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 7822347340931912024140) (lf 1876163) (lf 1876163)) (node (lf 141304224686305) (lf 74770549178376) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1269907) (lf 819734300642738192) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 7084369471799921393704) (lf 1663171) (lf 1663171)) (node (lf 16175145161) (lf 950352989259120652) (lf 16175145161) (lf 16175145161)) (node (lf 3227961) (lf 140748629737510) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597579) (lf 878307490117713936) (lf 1098982770468175928) (lf 1597579)) (node (lf 57727649128485) (lf 9371873810140984098832) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198289) (lf 7527091336166825705524) (lf 5302198289) (lf 5302198289)) (node (lf 132507192107241) (lf 1098994318561935396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403045515) (lf 900827139132686376) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333628944) (lf 900825483422728220) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1826971) (lf 9371900852629469298742) (lf 1826971) (lf 1826971)) (node (lf 8523833451) (lf 134154579509304) (lf 8523833451) (lf 8523833451))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 104465551409306) (lf 7379517371482252951582) (lf 104465551409306) (lf 104465551409306)) (node (lf 7852630117) (lf 9371900865823608832078) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 1098966279404814348) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104910) (lf 7822131135164449013776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 8265060171711282511912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 950350790370050062) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 104464342564920) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 98966985670684) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 918821190502694940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745107) (lf 8265042163909842763828) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 140751649685542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 123156846370912) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 954875276826345500) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 8265060184905422045248) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 1071984269629177960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147925125) (lf 1135019269370642508) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956087) (lf 9298059819944828796958) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 116007604314120) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 87970862792724) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 864785696119324688) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 918833291573428276) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 122606285127700) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195235) (lf 140753461575790) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 131952334995484) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 1134999473395925020) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 9298113875234985246772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 116010422517808) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671497359) (lf 1135006073083625524) (lf 10671497359) (lf 10671497359)) (node (lf 99517749035156) (lf 1144037459110920220) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 9298239982621621616704) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 747685508200841224) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12282224791) (lf 1080987066810892384) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 9372080983420424912926) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 1004407179635572744) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 1153025968144105492) (lf 3326251) (lf 3326251))) (node (node (lf 99517413499013) (lf 7084369458605781860368) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 918839888643194944) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 1071972719723921428) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359091) (lf 9002866882067200196644) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047613968) (lf 140750642249776) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 8855337954478412857360) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731087) (lf 1008922876307046484) (lf 7449731087) (lf 7449731087)) (node (lf 17114718415) (lf 1004396186398179364) (lf 17114718415) (lf 17114718415))) (node (node (lf 13490069641) (lf 1080950779503992862) (lf 13490069641) (lf 13490069641)) (node (lf 130854635782310) (lf 1080962874132037660) (lf 130854635782310) (lf 130854635782310)) (node (lf 761883) (lf 7600977392753112088630) (lf 761883) (lf 761883)) (node (lf 17249001717) (lf 1044951123972915250) (lf 17249001717) (lf 17249001717))) (node (node (lf 3288473613) (lf 900825489529700416) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 1135001674701570078) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892547) (lf 9371873843126332932172) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 1044909887320424456) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946329101) (lf 927820693310242832) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 7527136365566029725736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8855486620552901755048) (lf 122604942196748) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277117) (lf 140748898172970) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1089541) (lf 1008913528579162128) (lf 8781713156148537688168) (lf 1089541)) (node (lf 31339370061833) (lf 9371900831738748370960) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510190665) (lf 8855256909476329340980) (lf 6510190665) (lf 6510190665)) (node (lf 1153054011731837160) (lf 122606686961702) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944059559947) (lf 1144021519011135528) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920812058490978322) (lf 1008911876090232860) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2056395) (lf 9298239977124063477814) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 1044951124778221630) (lf 2072827) (lf 2072827))) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 137450900242586) (lf 8855256897381701435422) (lf 137450900242586) (lf 137450900242586)) (node (lf 7852564517) (lf 9372026966613175435342) (lf 7852564517) (lf 7852564517)) (node (lf 3211535) (lf 1098955282677366796) (lf 3211535) (lf 3211535))) (node (node (lf 12953329823) (lf 9371657637358869921808) (lf 12953329823) (lf 12953329823)) (node (lf 5302198343) (lf 9298086847040151207976) (lf 5302198343) (lf 5302198343)) (node (lf 68727060930637) (lf 950357387439915022) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490135) (lf 134151156957240) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 105564055535644) (lf 13221666949) (lf 13221666949)) (node (lf 163830118498314) (lf 1080950779503951900) (lf 163830118498314) (lf 163830118498314)) (node (lf 1744981) (lf 7600977391653600460852) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 116009885696042) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918813498284261508) (lf 139651064365182) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187605) (lf 1144026463994478620) (lf 3557187605) (lf 3557187605)) (node (lf 16980386013) (lf 7822347334334842257472) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 1071986467847127148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 954862087049461892) (lf 1008919579315667022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581247) (lf 9298077834343338311710) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 1004384089891045384) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 738671706507608084) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 1008900884195442704) (lf 1400995) (lf 1400995)) (node (lf 127556839325892) (lf 1080962878159061044) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057627309) (lf 1004396185324437524) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178857) (lf 1153012775078117412) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7305658333200028598407) (lf 139648916504604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129753983303844) (lf 105564659515420) (lf 129753983303844) (lf 129753983303844)) (node (lf 974871) (lf 9371954894725486215220) (lf 974871) (lf 974871)) (node (lf 139104664461493) (lf 116011227922480) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113810124955787) (lf 1144021519816441908) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 774711505487986718) (lf 1499191) (lf 1499191)) (node (lf 123709958095008) (lf 7822338331533634011208) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445881518900173848766) (lf 1062937482117349384) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10805764233) (lf 1144037461594194016) (lf 10805764233) (lf 10805764233)) (node (lf 4362592305) (lf 900814494748966952) (lf 4362592305) (lf 4362592305)) (node (lf 108807456308923179341512744) (lf 1062965519663857672) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309873) (lf 765702107344224292) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113556504708) (lf 8264961079325340647440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167947789) (lf 1080969475228827712) (lf 5167947789) (lf 5167947789)) (node (lf 13503521126143666995278) (lf 122606553661476) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3277173) (lf 1044926379994775590) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 878288798419763216) (lf 1071986461069115440) (lf 1335429)) (node (lf 31339370061863) (lf 8265060158517142978576) (lf 31339370061863) (lf 31339370061863)) (node (lf 1071978770998018190) (lf 1080987067414872160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946225) (lf 950363985986175012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1138699) (lf 1134996726899245086) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 900819985864507420) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608356753915930) (lf 9298077847537477845046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753999134952) (lf 116011227922488) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 88520417992845) (lf 927847087293972544) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737953558581) (lf 7379508364282998194206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 9371900864724097204300) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 720654015100207116) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399830) (lf 1134986279256293392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 8855301938875533361192) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742763) (lf 1062965519932293132) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 107762877497392) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 89620801110044) (lf 4630618117) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 9298239956233342550032) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6510190609) (lf 7527136372163099492404) (lf 6510190609) (lf 6510190609)) (node (lf 140753663541480) (lf 950367284655325222) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 81000833945388945089052676) (lf 107214598930486) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 918844280247222300) (lf 12148170899) (lf 12148170899)) (node (lf 6510321749) (lf 7600959383852160712768) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 140751649882174) (lf 2056435) (lf 2056435))) (node (node (lf 46731190509573) (lf 1080973874818842696) (lf 46731190509573) (lf 46731190509573)) (node (lf 8389140509) (lf 7600923336363444011038) (lf 8389140509) (lf 8389140509)) (node (lf 15638241477) (lf 9371954912317672259668) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 87970460073998) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454623) (lf 7600815242275805528080) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 8855446054063609479208) (lf 13490512007) (lf 13490512007)) (node (lf 13429788193594314358860) (lf 950367283044712462) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3318163) (lf 1062957274937262148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 112161125400604) (lf 1006706695) (lf 1006706695)) (node (lf 1417387) (lf 819747494782369820) (lf 1417387) (lf 1417387)) (node (lf 102762089264516544363790356) (lf 9298077846437966217268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 1004410480452206634) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 918833290969448500) (lf 1171471) (lf 1171471)) (node (lf 7852204085) (lf 1135020364117164060) (lf 7852204085) (lf 7852204085)) (node (lf 1135030266232471756) (lf 9371873836529263165504) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089087) (lf 140753462091886) (lf 2089087) (lf 2089087))) (node (node (lf 3691241495) (lf 1008922875703066708) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 1004393985495842824) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 1153011674492731412) (lf 3211559) (lf 3211559))) (node (node (lf 10773348921001831055364) (lf 6715425569931664982032) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127556839309448) (lf 900819992575541302) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127393965) (lf 116008409301012) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178861) (lf 801730897383931940) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9731907719) (lf 107213927727134) (lf 9731907719) (lf 9731907719)) (node (lf 129753983254668) (lf 116559775957020) (lf 129753983254668) (lf 129753983254668)) (node (lf 1728663) (lf 7379562420672666271798) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 127557509644336) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 918841538581725238) (lf 13892706439) (lf 13892706439)) (node (lf 34638441930775) (lf 8264898036627138740254) (lf 34638441930775) (lf 34638441930775)) (node (lf 876645) (lf 7822347338732888768584) (lf 876645) (lf 876645)) (node (lf 141304359002337) (lf 738665108900970504) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10067542152) (lf 1144046257687216240) (lf 10067542152) (lf 10067542152)) (node (lf 12953567392) (lf 1008900885806055464) (lf 12953567392) (lf 12953567392)) (node (lf 15638257865) (lf 1098994316682887176) (lf 15638257865) (lf 15638257865)) (node (lf 3227955) (lf 1044925284241702948) (lf 3227955) (lf 3227955))) (node (node (lf 10847144904496058220550) (lf 7379562399781945344016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 927851485944463432) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 14966587440) (lf 140203907735783) (lf 140203907735783)) (node (lf 3187075) (lf 93462246850602) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 819734300642795536) (lf 1098976173398360114) (lf 1335431)) (node (lf 57728185999399) (lf 7822347307946563190800) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583948877) (lf 1144046258291196016) (lf 7583948877) (lf 7583948877)) (node (lf 7584194665) (lf 1044957720103157796) (lf 7584194665) (lf 7584194665))) (node (node (lf 9597722763) (lf 107213927809064) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381381648) (lf 1008906378532012060) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2056413) (lf 9298086854736732602422) (lf 2056413) (lf 2056413)) (node (lf 17181868264) (lf 127558314950712) (lf 17181868264) (lf 17181868264))) (node (node (lf 79724123619464) (lf 1008911880586788928) (lf 79724123619464) (lf 79724123619464)) (node (lf 1405158271937331252) (lf 8855247890182446678046) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8929278100447367282850) (lf 9372081008709192351820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 87970325856268) (lf 3350935) (lf 3350935))) (node (node (lf 105014166282383) (lf 6641539514444890226704) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377247941) (lf 8265042157312772997160) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846266603) (lf 1099000914021089292) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 134151156957232) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 11543011356) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 94568603435036) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583899665) (lf 8855301945472603127860) (lf 7583899665) (lf 7583899665)) (node (lf 111830139851395719213236274) (lf 1062972118746890278) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 95117487743115) (lf 107215270019136) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 1080973869248479260) (lf 16308953267) (lf 16308953267)) (node (lf 6241820749) (lf 9298059838636526469184) (lf 6241820749) (lf 6241820749)) (node (lf 8389566573) (lf 1099000917779185732) (lf 8389566573) (lf 8389566573))) (node (node (lf 10182981059645553156100) (lf 954875282128011340) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 173731159113756) (lf 9298023791147809767454) (lf 173731159113756) (lf 173731159113756)) (node (lf 15906676901) (lf 9298240000213807661152) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 1153052356020912142) (lf 3359007) (lf 3359007))) (node (node (lf 123708011454609) (lf 9297915697060171284496) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 9372080988917983051816) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 1071979316391034894) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490145) (lf 1099005863165591656) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 116559171977244) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 927833887449874460) (lf 15772000427) (lf 15772000427)) (node (lf 1098999269653364932) (lf 8855364995867386429492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 1071979318270083114) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 1008913530995081268) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 1135023662652096540) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 9371900858127027437632) (lf 1843423) (lf 1843423)) (node (lf 14093884494345342271550) (lf 720654014831771656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1499287) (lf 1135023665269669972) (lf 1499287) (lf 1499287)) (node (lf 17114325175) (lf 9298167906335885885470) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 950357387037261832) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 1153019371074240532) (lf 3195179) (lf 3195179))) (node (node (lf 95119098552453) (lf 8264952072126085890064) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 1080963977670688822) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368015970476) (lf 1044951121959649300) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309933) (lf 855774093315080228) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13490004103) (lf 878307491057238046) (lf 13490004103) (lf 13490004103)) (node (lf 12819193999) (lf 139649520484380) (lf 12819193999) (lf 12819193999)) (node (lf 2023623) (lf 8265006136212335362102) (lf 2023623) (lf 2023623)) (node (lf 2089207) (lf 130856044576816) (lf 2089207) (lf 2089207))) (node (node (lf 9346855575561) (lf 1008913531129298998) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 819749700785061918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 9298113886230101524552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358772929) (lf 747672308155727880) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 2080612379) (lf 711647907975233552) (lf 2080612379) (lf 2080612379)) (node (lf 17181450400) (lf 7084360464600666636328) (lf 17181450400) (lf 17181450400)) (node (lf 132506789388457) (lf 122606285062156) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 91270202982438) (lf 3424567) (lf 3424567))) (node (node (lf 100616656707719) (lf 8265006115321614434320) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886822541) (lf 1135017068803883080) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 122608298491966) (lf 17114734831) (lf 17114734831)) (node (lf 3416479) (lf 1153029268155433002) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p34095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c232518389c61ad41b286f0a2ff111c8bf518181ce06aa8bfc4d108c545f62238462a2f70e5422f51799f4e0dc47ca5177888e117a8bac7c10f7d07d683c867f0d2e294c271833716f61ad436786cd0dd213542ce862703e9441e3799106a2e7133c367511d8af644728a7c46b09d141e65299079229e2db28b8c6050c16147a8b7c65b0cd2147a8b6c5ff0dd1459e37c867f09c6195c33086a922cd41e683c912516f945ae1588326a2d30ac419551678dd245962f885f70a3d458626d9160a2c7200c3dc512b89b644aa8b0c4e90f72200c895c73f100244aa899c4df2265457e0c180dd034541e683c8b6d22be2da43329106a2bf41e45b6833314a541e683c8a52a2bb04d417351518b0e1a728a0c34f06f544c6351915ca0f341e45bb910589be44c283cd151220a2bbc8a08b7520f204d409c8b690cca05d45bd815f0d462dac8aed043228a456e3dc91599006200283cd14120f22dd28a8d10515de45045ba864922b245445bd5159837a2ddc24384c3088a1a8c82187b90f76200c3ff88010f4e451422c8b6b02720d343418b6922af057c8a45151a2822dd48a881bd16ed45463328b69027241e626184450c9241e2882d10522a206bc5b651558d5e454e26a85cb0da14546529914f866e2dec332914d86662da28a5c68302ce4526158830ea277136c33d83470db54416272914116ea192489d910516f619948898b6916ee44b409c8a52a20b44142729108a28f1ee4821510586a244145b6514589b619ec1a586daa287098c28f51418cc62dec3358b690672294a89fc35d02ce411a89ecb6f072a2dc2899c4cb226544ee26084b716f62ddc89cc4df222544de1d983d4a26b1ffc3fe51338e2213c2898c711037a13ca3d4c7f50f5144be261912d888a41e6243845920f2410a895c19708de1b6a894c3630dd5449e39f88030f7213a2892c6b50cfe138c37e83530dd5448e3d387ff0e8144860d7911f82b605d288ec67f09c615c428f86b30be21ba288dc15f02e9446632b86610a3d445e3e08744a22b0d0c0cb473d8ffe1cf2889c4cf0e0613c2888c73f221f200c3ca510d82be1a2c187510b8e7e200c39d510982b6411a1f2c18907ca12d22f1c4df0bc5441e5bd9105866e294a0ebc03d03ad440e268839508c144061f1905e8ac7158c2b08484a1ff1ad434586eaa0f707342b1907aa1fb096c28f41f58a66177206ac2f50aa207d2068c0d1002603523afcbc317820c6c5b447558cfe1a6a129c59b04a513d602d81c30eaa07dc27a84fb03aa43cc129475583861d543ab87f70ff21d243af81d509ee094a87dc06509091e3e3f1878ea1f31aa43674253813a094a87bc4cb08c543d62c6869a83eb070c10881f4a1e71d743a450f187f2100425a50ef87fa12d2876c5970b6943ae2aa851ea1d30edc01643918702114c1c8424f813a093a873c59b207543960e1852f05b60752871c099020202d2127c1c3049d438630985d8a1bf14d42c7507b80da082a3f8c04f20f51c7e38f87f08fa71fcc3e950dd8312061c01650db869e0c9a86cc1c706de428286bc4d50d9d43560e3824ea1a71c141bc50d182020a7a867c187065543360e282f30559432e3aa87f70ed20a7a864c53f0bb5431e30d856ca18b1fcc3ed50c387060ffc1d550c1870214b42298392a17f0fec1fa84b48ee71fdc3b946d5895e1022366c6cd093e1b5285ec069090942ee1c183aaa17301b424247ef8f421f8c3f7471b8f421c6c3f786528e4b1c943fc876a8fc31c7c3f050b78fee1d523acc1cb00a215140f647198e321d623e6c4ff0e3e1f32128c59704a142d62ec90b38b3e168425a50b18eaa1fdc3b450af8a3e00b4104851f005a1a34856c169062542ae0e585430c8607bc00a82c4a153026c12750a78eae42963fc875e8e2b1c543b950a3824e0aaa38ac7150f160cea3bcc71b0ef142860c7809b0676093c3ae878aa13f1d74391509d870601442a283a6a1370e0c0288545075142660e281f48ebb1fdc3ae47758b461772206c7f90ee9101e206849d080d425e1ef84088e571edc39550958e4e424e3f9879ea123072c028854503d5423e3ed908d8fe61d323e4c7190f9213fa2f1c4cb09dd177e2ef85030bc5422e401873e99f311c43a187f50f592826504908d211610c420d8a22941333e48458a0f083e282267cd08f19e6108467c508f887210b4676508d887e10cc2138d0aa117284c50c8425140d422602c854b03ed421e26f84eea10b137c841c447090941ae26f906aa0c3138483050819cea39cc24245a78b4e184283fc32f20fb1ae435b851ea09f413c0d58183005941ee1c1845d0a820eaa2d3c5a70b4a12d283cc7bb20ef1ffc3d3507599a20ccc62e50738e7a1ffc3dd507187c61062837c14b02ed11b6237846d0db541b627083b320d70f6c209506984ae0a4a833c6af20cb095c196506389be41861d98416a0bf0ecc26f8412a0bb1ad4376505b89be133427650598d5e1b4a82bc3db08054156141832ca0a73bfc783821f1e15414636d83298e8a1f044044327865212cc19345b18b2e16c22f7c5490b3617ba827c161030206aa826c5bf0ba2147a825c4dd02fe4112824c5c10ba6147a823c185034941161a29040a087136424384b709d141060ab8196a07f028481ec0a5096940ee0e38250a07304bc16250378386075a81ac047019d) (ReplayFast.packedGroup 6 0xea422a838b178e135420384050d8e413425484a30d3a155c2425127897a05fc26e912723bd48263578bcf17a6138c33f86e923fe1a5a8efc17f097a0ccc90491df17c6483e379920d8cfe1a628efc4bd09ba22d445b91d917be13a43dc880310021cfc0bf8349032e066423780d70dbe17942f58bd90876477a8ecc70123b1482626e86651782449e8939044a3a71abc3df817f17da137490488030e7e41048e98bd4a41312f43dc84e92086122c5f58be50cc6134c8bd907917ce1c0421a8beea08313748fe904117e60d0c60650ff89c61bcc87f51d38d06474c5f78429088248245f480eb138d482e0ca80d7241310d421d842917ce2f94903d06d17d147d621d8be4a3a71c0434e858723a62f928f7c2e923ea0baa8e9c42f23a51c7600787b70e3947561af91d4a3830ac41ad91ef030e06248e046718ce2118a902c5330a3d480e1078f92a4030ccc5e74b71888e2dc288ac4dd0cee11bc88a830ea3ff189c36651fd89ba0d2c82051fb89c643fa8fcc51f0572191a8fbc445026a11628fac04d03d5475e0af8bd4a227023c0928123013e034c025804707a212040b947bf8f7e133c8898b010e0647c48eb51f381d6417a8f8c6af0cca1b3a8f7c6af22d1274614c829713a1444e26f81b1222547b6383915aa317137c0d8918aa3c7111c8f1517b888e45ea881c447220547ae2418698a3d313542e586caa3cb1a042b886968f7f473c3df51d5856244328e7c6af06c6303222fc39b08bd303627186f30cfe1baa3dfc7bf18362c440ad818509ca0d8488481ab035a275407c842b18191efe8ea91cf03ea2c2c3df8aff10ea475c8d5c6830562199417582e923561a6a3dfc31b068e4794586829906e61e5c3e087bf208610ec21a8b0916062c148f3c4470cc6134c8bd51e590ee21d4380833315fa19948ecc6cd23b21a628f1c66316e1475e1998afca39f0d848e786af030a475c19651e18e0218d28e7c361239e2f741a381f50636139488481ad139e0a5c80051cf830a13940fa91e10636056c88481ab035a271407c91cea3c3061427281f502b644240d581ad01f247841a3900105320a5c4e88701205147864e291cf88562f62231c44709a6118a06ec15b09ca06b40d1817902ea03748e751dfa0c22f5a8ead1d5160147760a3817723b7010c17650539fde08d482951d98b8a16e48cf51d586c247528ebc6832392059c13d8312a3ab2fb40c284e502b644240d581ad138e03e42158be8a3a72f9c8e8c70122a5473e0a091b8a39b0ccc5e951cb888e118a828c4db20a105160a68145005947262728167030a06aa8e3c48108fe0c3a8e2c0b30321470e1ed84b488cb0bb48488464a383057c18591b9040605dc5bec14700590c3626c84bb0d462df2185c30b09060c32828d051032d43fe1af90fea37f065c888d11106e546f61af9148a377023c0bc51b9810601dc01651b5888a0e2c22a477d90061df28d9c60523371a14344851ea30712548a2515b89be13b23cdc2cd1ee91e663cd8798a29b172c204507989a61b3a82ac64905d5411e0598f2896db13741a58b6c96fb1b6c8ad84e896f741548c14b7785f60bfc09482ae8e171c2c5bb4b7989ca0d948234b77899e13c2231c14b08c52dce83e8b6896df03a48364b6b889612d25b4c35b06560cb415f914295df40fc0164a538d061a624d8c6a322891d162bd87450a3d227e255832c913b0d0c1bc47458b721ab436541f58e8a2274388870f16ee2de40fa81b9088226c20fac1f516fa1d1444e870516f61a8c52984db16de2bbc0bf8b6916d60d2c44f4b6982be465c158833916d12dbe3a2815b06a313941a84b6d8d46227e8cd9040913b41e434f8745113a06f40dc8b77136210f45b78587236522761bf874486a30d44823474594a62db444e889f236a1d125b8c4d308c51d160fa8b7d16da45345b583470cf6227c44e8a5309b62bbc82587450f8220248a286df0d462dec381870116ee07045bc85eb087610d45b98b6f16e246de075906ca36b06c40d68b7713620cdc5bd8701236711045bc51b181f206aa8d7c5e50525453e3ca879710061f0439f87bf229e065a8d6c46f0dbd46ae29c814703d52dd625084b30da5227e8a68b6b113a2db452981f516fa41e48c68aef20961cfc3a288030f821ee440491450d462dec381870116ee2de48218b75087610d4223889ea1ef111c87b514da29a294a3a3c79b0e8d45365b6815f229a466615891978d0646261ad830ea27f139489f5181899a13ba44ecb6d14a641e444e919716ed44f62728167030a0d748c0489d94a62db48cc90790d321a0c5b5847514a612f45b6869f03ea2df426d889d15de412c39f88030f72410c2748b750916462444fc4d3227a117a44ed0790d321a0c5b5867d0d3e15548d581ad235a26c45b68a53113a227c366904d16e2034405983711e6146b60fa8b7d16da0d1c1b09028a3572db48d4cfb1234f0dc47d051a589661b3a8d1c2db1fb9468617e877f8fea1dfa8cfc6810cfa147a8cec8032255466e1949144a3330cdc5bd5197866e2dec8cac4cf23271abc36751918f2a1e5c40187c10e7e1efc0cb848f09d1443e88788008fdb1fcc3f6518f89ca0d84823518d89ca462e1b09108a31310d42178b790b0e2dba8b1d1630e7d461e35986b10a3d441e22586b10c8d07d60fa912516d907d688381f4a30b)) (q (ReplayFast.packedGroup 6 0x161c34b445f888e19b422f47ab89c20ecc24244658316111c3d58bc30cd6052c23247ab88c60ce45f847a789c619fc894473f82ea05e40a191b88c7f13948af459586ba059c18744e98d0619fc22bcbd507d32db45f943ab88a63a0a17bc7e717e1062e2318bf10fce0bdc0c584630756115c0dd83e920b62fc40d88b010df62fcc0bf8b6d24462f5222bc2f703160eac5f7838d17ce0fa4843849d24350eae45f870d0b0e416c34f869d08fe0f3c1ea8541008a0eaa1f4cbef08c648740fa438d89be46020c5c46317e22fac17b8bed090e136426488bb117e13a43dc88030e7e0e341f4813502722f0c0c584e30cfe165431f86490d3615dc2c0918708ae2c040e0817f011e05dc0a88477032e0d0c378860523f1115e22b8bee8c7f0bdc5f684d908c62fc45f58487099213a43dc88030e7e0e341f481350b2a2fbc3dd87ff0f4e111422a838908ae0704047817709020f422cacbef08c607d40ba817b02a2056c0478b01138e05fc0ca829b01b2035c9038f2c83170fa409c8bc3026a2fbc5f6848717e2132426c84e90f72200c5f985950316442422b8b008b2b05d488d815b17aa44c458043e997de2fb42438bf10992136427487bb0ffe1e9c3dc880310021cfc22284590c9e2f0c31f91d517aa0fa45808b7908af06b422089c687d313640bf815724150e365f6846317e22fac17b84870992136427487bb0ffe1ff43d387b910061ec41df88bb117a22fc3098587071a115c09a813917861eac37c8bf30d460fa4324869b090611d423d867702ee0c34047808b00fe0d0c0e0904f030a03b401682b702650fa609b848709b2111426484550d86062c294849707d216541c785b30f3f43143cf47ab8b0e121c26484d909d21eec3ff87a7088a1a7434f847f0c9211541c483ce88af161c24384c909b213a43dd87ff0f4e111422c84570c920e2434d847f079d0e3617b858708c62fc45f5838d026a05d488d848302b62f5434e8b0122621eaa1c6c2f70b0e118c5f88beb090e132426c84e90f761ffc3d387b91006200422284590c92193c5e1838d0d3e1eae37c8bf289df0d748a442f797d60bdc5f287ab17de13bc0dd843f138d44263518b6d245e44aa277cbeb17ca0bdc3d584ef17dd22e60bf8b6c89df137c21884ef099a2f9a3f3c33917851eae38687850376271c82d843317cd1e1638684f389be13ca17bcbe517da0bdc3a6c43b17dd18fe5f88bed17de13645f987130d46487c241847b0cee1a0c36d86d917aa0d0c1a585eb16022fa40c291b085ef0bdc5f983b18cfe1be491042f797da118c5f2848917e2132426c84e90f761ffc3fe87a70f72200c40087e70f621eac30988b9117a1a8c3a682f70c9e2f0c1c6922b24610e3635184d924462f54898867b16021b6c272910885ef1a8c24484450992116422a86c30672062c1c6838b092e16542d987d70fb21fdc3fc87c50f0a0c7c33d86db05e20bdc31f8471076213fa3a6c46317e21a8c5f68be50912132426c84e90f72200c400874d0c9e2f0c913922d24632c040bf9161226248be1a18bd522af1a0c8ab522d97ca48ae0d69228a44f1a8c26c8dfb24462f54898867b16021b6c884c3432211488e0af91988e9b118c5f886a317da122426484d909d21eec3ff87fd0f4e1ee440187b10c26111445c88bb08b2115436183390316063c09a813707120e341c585ad1786125c5f385950b661f6c3f9874d03b6488c9139229887a271a913c1ad1602101c898811b17aa48960af8176a4473ebc790817b1eea19a401f81eaa23b1a6434e865b2239488627191298d6a44a290fc6490d3148764e3829b1e59486e8f9841f17d13cb64e38bef17e22f9c2ef80d10b5e02cc7964b7982b62de290cc4d909d1485e0478173242b12041ea521387b648462668402a27f06c489f50798cc641e2904d10f06e547fe09a8174a3db1ab4355851ea38b1c048ff869e8b8b17148e251d98cca47628e9c4cf23d9469625091a4a38b16e428f47778fe61dda8b6c7010d52138c33f916ca37f1a0c8d6c6650d3145868b0846b08d241428d5c6830d394446332869e9823111422b4bc789ba46fa5b4c5e520c122c62ce919a88c7118c276c4df099e1c0c27647bf898e47123afc1bb210d118e3df91d302fe13740fa8463118e23241998bcd0cca46ac8ec8bdd182e0c6c822834505324442231d1d31162121c2458333224e118c5b4868317962f1434c84d322f61c045e38435179d118e45884870f7e474c1999127097a05fc60891ad0ebe118c9078c148ebf13745e08345229e1d7a8d6d1270c261c04904869908c619fc60a4c119162121c0fa87bf23a60ccc89384bd02fe13741a4914f235a1d7c2318bdb1822477e18d91de8ebf07d43af8bcf23bf0a641b951ada24e1abc3809079118a230c8ec51278cca198c5e548b1897a1efc8e9817f09ba07d4893868302be43fc19991df0d361a6438084e90f72200c39f880116d22f4c1a48197116246b25b4c2b1235622ce0e582e891631abc5e782990bd62f241ad8313061e081415f88b10da6134c5b48bca916322cc458904d201310d45e34b69840a13841ad88b311621abc24d84a109aa12145b48bc7076614dc5e2838b2011477e0af8683097a13740c986490cca198c32b8661116222cc5e5912f088a13a409a87bb223605dc3ff81c10236023c04187a7178a) (q (ReplayFast.packedGroup 6 0x2fb422f91f488cb1a6433e8681209a47b4365445f8e9a119493b8a6f08c60524338845f0b1a024c8d852778e9a478c23251fb82961f9c537446597da2fbc53791f508ca1d348fd9276a56f01f40ae8176a56b19f432352b1890605d291ec4b10811453e2c491108fd7162434e474d8e9a453c5f687eb247a4ac45f852b381ca00b2958cbe525621984211842f17d22f9c2e584d520ae013c1d452b18e0229bc0c592578b121a7a91ec13517d612dc2439257247a116292bcbeb0c9229bc0c5858920861a6c3dd848320ee495a3a2c7010e89495e5f584b7026a121c22c8649117622fc3278a6f1786062c0a081470b121a6c92b867706862c040c292af8356410607680f300591fae8a78be50fd62f9c2178bec8fd71fac820874d229e2f945f685cb09aa10f421189c717d20f6c82b840900960ea429b854514de062c04682470c660a2409147eb97e241043a6914f17ca2fb45f5843d0846271c5f48a6f03161fac0468b0101d2048a956c3db248948a64d88b00a0831d348a78be517da48a45f590430f72422c0d68a6f1602062c3f5904117e14aae30084168fd7023419c8bc3090e22ec45f81770cee1fac0af8bf322622f52954c24105d94a9e0fd806ea54b119453752a3811a05ea950c6f30d524a7e33f86e8a083062c0bf808d20814a760468178a5370afc323474d97da453c3a68be4a53303e40d551d7890205da820c1772082475a94bc67b24714a562c1851ea527162c1eb824b009e4a462a290ba8cef1a0c33f867717aa0d2c5f9528f890605e2946c15b02f1453e5f68beb14de062c04984b7090e163490c87bb20ee494409a8459182219241c4914ea5170f441c48c10a4a349440bb52898c16181488c52878e7a0642942c7010b12198c34f52838b9618e2940c4af0da549fe02583a6a4fb191481c527b8c02104293cd04f049549de2c6869f0d3619fc38952518902120c1e992510d3549d63319176a4e719ac17b439b8cce0e6c8bb52718b1a160c1d342f785ee29ba937c6b50dd547de32491f6a4db1a8c36c526b82c21212934c40300960ea28edc04123b516162c290baa4cf0d9c9165265892a1b6a931c2610659498684591592307460c8fe525f8b26148c2b785b30f6f1edc3e8525d830a06aa277c68302ce13ba92dc3ad20d549661a5924b228949561d98412a3cb47948f686ce8cef19dc33f9254a4af1a7c34d86f90cee49561868bf2a4a3192492847b187be10122b6c56d0f621f42929c045074949461c48454a49f0f7425a524d8122162c092812307ae012c04f80d282c705a40b1524b9012445c0cd52498e1a456a923c0eb082949163008414a48712f490c817f0f72422c0ca510ba2160652920c0910b1a44da91fcc11247b41dc3dd9218a477058401652398d461b6a91bc4b1083148d62a083a6a4670f6c208523182c204ca917d09d05d9482e1a1920aa45b07e418950ad83fe42b2913c0a301a5487e028854503dd487635486eaa43717f435486e8a41707e4903c2b10615410682091fd0d522fca8fdc66b0cc60bda8fcd1772393013c1d351b183de092a8c8c1f90615453e2c6912d87a6447623f869aa1531bec8fd50a38b1a0f5a850c3431819003e0078726a1131a0c34d504f808201142304f7780c61212401c39f22ed1ffe3ff88031eee088c7d44803844e08c47ba47ff9f323dc41158f928ff319ac3f347f78996456a3fac6490b5a1b0a3f9c5e50c65058e0b1802c8fd71be488e47e589b246423f1c4d9229d1f660e390a08fab139482747cb896e44b20ebc53103ad1f1e0e490a28f83088484444dd838e42a2128c1c704a1066626e819883e707140f942ad83920ab2157c1c9055d0aae0e482aa83ef07140fb4255838e09521c7c381071d0e4e1c0839283ab070c0ea41db8386076a22cc44508b11156222845488b7111422d46db89b61b6a0cec4dd0339065626e8194833713740cd46dd89b61b7236cc4db0db11b8626d86e083b3070c0ec41d38386074a38bc7c10e2d003e3f9800e8e6b1fcc39a47218fe61c823c3c7f30f0d1ec63fc87b08f8b1fe43f5474b8ff21d2a3dbc7f90fb111c63fa84708eb71fd43ad47ad8ffe1eb23d7c8030f5d1e4e3c987e48f6b1e4c3ea47a38f261e8a398c7b70e611e263f187888e6f1f8c39b44ff8fee13fa396c7f70e5913fe3e284fe8f671f2c27f47b18f8e13fa24bc7b5092d1ebe3d884968f5b1ecc24b44718f5a11c238bc7af08e1003e38b800ea303055c0cbc4dd032d45ee268917aa2bf056c0d246df89b61b7a822c4dd2089117e269845e8e17137c38550c180764302129c1c704a542ae17090aaa0bb138c82e507189c241c20f7c1cb03dd07b60e581ec87470e0c1d143a987060ea2323c44b0c8d04ce226813283d7072c0f5420b839a082a278c4df09e1119e223846688c3111c23043a587060e921d3c383074d104e2708412877b0e141de441589c21052208c4e10821105e27084168833138420c46f189c61bc2374c4e30dd11bb627186ec858b0744162503983a240e2895c15f02f106a627281a8834713940d141a589ca06920d3c4e5034d1bae27186ea8ddf138c377512986ba4722606c6a91819441e3429106a21305640b950c581e200b23a2c6990d3e479433e87449f8b161c34d4f2d82ce0d9c0d5c4e5035522f62ef85af1f8920061ed84088ffb) (ReplayFast.packedGroup 6 0x8ac70842fb844608c470f42f985f611bc17c5357844e08b4783535585d2117417340b7806e0e3c84a80b6a11f14ac9aa908f0b654d5601a9036a6a7166c1519351a14a09529a6c05b26994d3e151872501714d362a582a3216207da9a5c09b04a93d6e9a58f5b05b23f5a9a5c2cf059a3d3a9a4c70523594d1e0dd838ca68b06f40ba534381f244a29a0c1b906ed4cfe32182c4a62b00fc08a9314860b04c418282c499db10d4676533d883e10946784ced885210ec676533b8b3a176293ac4d324e917e62fc83b908210e7e26883db0b8e0e7c2015339879a14dc02283a8a667052c8bf93332309029e09680a700594cde2c1869aa66b18f486653338d06057c34d81772663011429b83cd074d034e132804901a54cbe08d8404a65b4cb47f08fcd043a3bea996d32d042208a4781532d9e1e084c7f9532b89a6135485d5321802e00940664eff8a7a15043664ef59dfe089c10d82331de93bfe990822d042a3bfa990d3211ded4ca600a80cea64f13542e886d0a64b14fc0f55323839a082c0109048926b25a449a8425129d1c2e0de870aa64308847e4531f8046053a98ed177029d4c6e023814ea633013c01640f581ea03bc016531780964c5604f80cea62709ec1234467809a119a988c04d00a21182905d20b24314c3e3ae903aa50f15d42fd8636898f1d0405984c7250d4c3682486d0a617127c250832ca613095c1374f2386963c8c17b530783fa1592982c3e300594b9620b8415090212c40d552d5808e012c230527d865a49f419351b383f60a323dac0df01c600b2376c04925a91bae37591b30dd91d4e2b787b50ea506ce0d992e4a607055c0bf834b1f6e065a980c4af0805069e0c281a6a5ff3edc8c040e58776039420952df81224b7a8a9c70922a54bf633d830c834b06040b081a48c9f193c3e552fb8cf60bf2918c18124614be612b8272a5ef121c25e87410e7a41dc0c883ef18214bd616882fca5e71354978c5d70da14bbe01f80cea5db173436852eb84ae0c9a974c5eb0dbd4b9e0c382c4a4771914162416582ca48ea7aec2cd1eb94b961ab80e703514b8e2e686cc8bbb144c2ee46b38d661bc2970d08d0e4d4b7e2c583d6a5bb01340f7c54303dd4b6e2e6826ea5b3013c85d52d7891a48622abc5570aaa1212954c6110521468e8d1841288b312dc22c51a385161042812c53525513fae7f582d123453fae8128feaa5ab14fc13581eea5a70e2c60852d1813a4352812c2cd20494b3e1a79064a59b095c13652cb84ae0cba964c67b2342201a852d0a50ed54b1e78b8edf02163cda962cb6d18294b0e26a85cb08054b0607c906ca57f161c1e752bd857e0ac433a5123832e448c22c52bb8092033295cc0a900594aa629986cca54b14cc34f527781f21062939c339179949361a6924ca193168c864524d8d060ac434d830b05d60ba40268539047a07aa914c6010c6d485624e915aa41b410c905d2610f7147ee02290baa3eb0e1c25a518384c200b28b1c70f138d44563878bf09f6f458c8214f2386521b7a5f9d10503152fc61a7837897df1c144e34bd58b061a7a377c20300591ac637586ef17aa1a7435986b117db154c29a851e8f031e043bf911717d7201c8c14be983f6090a5f3c53b17cb167428f4bd58dfa48325e1c60f18152c062c6869c94df098c196419581b206524e3c35506f1117e112900687d314f41d342f782fe47f20c5c3e908be44e40c58bf123f60bda2c2c17f032d0bde22f83e92272161417b47e7877a12122c2c45f0316132c335917c8317117c1f484f307d2117c89c8bf114de1f9c5f58b01178629bc0c58147138e2fa42c28be5074a2f9c5f883e908be2f543868bee97ab0e2c30985af0bbe3eda2c2c09307660f442c283d4938f0fa45f3841f083610845f78be5249a271a5e1cb0107d22f9c5f58a6f031605ec04680930112271c0688be5074a02cc1c58f2296030fa41c6845e917f055c4d8867b08e2201a33bc3bb01ee41aa232c5d108c90fa633b83e89177133c8f843e988be0fa43a6c4cf22b519de22f870307d319dc93983e88cef117c1f484cb17e229bc914917c89d315041d143e988be29bc0c58bf103622c040bf83e90e1a13a43f543e987d219245f8845f14de062c5f584c903622c040bf867717e61a8c5b68bd502be1a0c3a68177026a22ec19c845917861e94171920b2116456488a86da9177057c22f8a6f03622c040bf846b08d241441a1922c8e9b117c537818b17de06ec4e38093087e2f9233bc45f14de22ec45f86fb0cfe1a742bc8583230e1ba419c8bc30c0a45ba1f4c3e902d62fc422f8a6f03622c040bf83391786115c5f98b6d23322f5222bc6fb24190fa65f88a6f03160fa40bb833917864aa422f8a6f03622c040bf869f0d361bec341845687d3117c53781b1160205fc241815f0d322f5437d83e888bf117c3a688bb117e48ac33b845f0e9a2fb45f884bb23ea2f942458a6f24321ee48459159242a48a40ba5073a0e648628fad2a523ea2fc233bc74d0cee22fc45d845f2457134c3318744a453052c3f3521582a2120c0ad922916022fcc0bf8197068617fc3fcc6b50de119de5f88bed242a2f9424592a508be1d342c48a6f0ff21a6c33b922b160148a60af815b24522f5290ad2a523eb024c22f858b0e9a29bc90a906f0fcd46c623f83d48d970ecc208445f97de)))) (q (q (ReplayFast.packedGroup 6 0x165c12a4d579aae38bc6ae82131c21355e6ab820f0432354a6abcd57044a382a6bac5930b6517be20785ee9ae3129c25291689adb010404a46e1a14a0a92194c3290dc1000e9b280029acf0b8434d4d5b8a661a6a127c61b0541000e1278003015a4b326a7ce7106e23a626a5c36f06da39b2676c1fd04892eb697080b4914f3ab41b88e889143138c26f86c70e2513e625384a52595093e27c81dd03ce072c00180ad094e129412b936f065e0b7c15b824f10e737dc1b88dfa849f129c25184df08fa13940e089c102ee03f408c808f015600b412788a1115220f443988a7097a122c90549c189be11f427281c100ee05da4dbcdf706de37fa3e0c0210a3d13ee74083711d4913e625384a509f20b8496544f983ba296427c84fa8f0f1a8c8b044fb89be2e5424c917d1726121c25e84e515e6138c5cd82eb0562482c5c344f9894e129416f92ca8413147c0168209062113d608c91b904b202aa127c4e308fa270445791b902ed075e02c937883870bc4156405585ea4262003c09d04a9000e6c08787058e001c00181d70062074c3a4874b216e1d743b581c300aa09dc6cd8e0f1af2365202ac7871b02001c00181d7058e00c40e98749216e1d743a5876b038609a4051805483e7129427184df093207ca02ac4a509c6137c24c8055053e0a8c1b58613175a3b5c0f9d36d0e25015627084e501fa041412780fb050609ec13f80551c863ad40f982f51d49093e6df8bad05420dc46d941c380e2070c137826d09ea093c27c8e0f048e383c03884e108f2137c08882a3136e03241ea8ced267a2eaa27cce4300b207dc27d903a849f1384272824f013e019c07d80fd05120a1414f836f1d69093e27c824f1b7d13e627084e30b3a157c308861309f113d672f8e0f1cb61f0471682870512394c6d5836f020a0a7a0ebc003000e36043c382c704ae09bc13681d71cbe35d46b88d4f1b7e13d47218d5b1d8e14940ea8d4b0e91356e11f8109136d353e27084e51a9d075e27084e51c1e075c72d8d6d1ab6353c6dc4d5b9c1e13d471d8d7b0ed2352e3ae824e83af14940ea87490e961d743b581d71ab6359c1278d4a9acf1894150836f0516359a0ebc4e109ca075c6a7c09f1a9d075e29281d50e961dac0eb86250541075e29281d50e961dac0eb8625054535ee2ce84e109c60a242af86110c260a840eb82a29af335e413e8d849af3152c0fb805b050635ea6b8c11b1c092eb630984e109c616a413e86110506151c2a98bad0c4236f470c8e3e975b38ec70c8db88007095c00141d786e204246d94003858e36040038bad0f0e09bc00187490eba075a3a9c59b04a9075e0eb87529a9f04549af4753a1ce187415083711ca1000e16381d300060752290c5250c3615243a981d489f30444151400581fa033a001c52f0a4a14c427c84f70a420b1c0178003000a00c401c8d9f04aa1d843bb8d4f1bba3afc17182af1d19353e1ff83a71a9e1fc476593311af1353e6a783cd1bc1075e0e1876d0ed242343ae81d703a6075400180310072148427b85250a5e14ac6b8826904aa367e72b8dcf1cc60ffc22e92d89ae335c47614bad800e36041638d9f03aa1d2c3b58bad0c3a0a826cfc5250a5e36546cf86951b41001e6f28d810f0e0b1c6c58e711cfa09bc7258dd30e9242dc3ae80071d020a1c1458e2f09ea36b2003c59b04a609546d68007050a4de47174e7d9bca39c46c58d81058e09a473e852b03aa1d2485b827f04f20a046d68e2f1d0238a602d93789c4b0184016400d855e00343e64de5894e12941a190649ba7070c23c847b08fa075c0e990e5210200e474283ff0fe2374a6b8cd711bca3b4c75d845d2671386602d81f69bdf4c3c3a44d818f0e360412b93631bde38941378e0f8aa61384271859d0c4e18426f7ce0f1c520dac708935d1c324dd46f7537b8e3207da9aec5e509c213941a190e705260a3c3ae809f00ce1da407d80fd053d38a61638e111c1e166c81d875d0ed21d8c3c784e309be4d74150833d0c261aec3898e28a6f315440fb53778b36380a9b1d36526c54dd61ba8e28a6cf170c28f53638f0e36047088e1506e24d8c125808d09be13940e08deea6c7138426f84e5172a2e446f781c1019210745c7535d86e23852700c05b0a9607da3c3c2570f0d2eb61b88d8e8f0f129c25293610f0d2e8e0bf84bd03211e1e0ee8e0126ce4d8c9ba81e7058e06e46c7937509c21e1c6c58273136e2eb49ae842b086e2e8a9aec4e109be2eac2108ba6975b138425184df0932173c8818405267236543128bb708562eb24dbc4e109be26dc4dd935d0852173c4de4787812a01746bd8d8b02121e1a9bac4e109be13940e0808f1b1e362c1b88b951722108c5c6536f894e12949b7537385c20cba9b8c69d0d3215c48b753338cd64cca9b7c2b1065d4db633286d2a6cf38049b1811b26cd4dae26f84e503814da633d848706194d9e26f84e526ca070286ac75d21a94d9625384a5259d4d8e25384a508fa05dc9b0c2df065d1e1e1b5829f0eda1e1c190535f80ba03ea9aec4e109be26ec4db841d13694d4604e8e03a6a20a7a700c4a7094a138c26f84991afe09941358df31c0637dc9ae86130c42380470386950da64b3c389535d9bee37ec1b8859705424c3c3b4535b806a074a17dc2fb1d3e39b41138e14a6b3055c1a58e1f8f020c0217dc2fb1cf2) (ReplayFast.packedGroup 6 0x38a635786d0927b130c714493189c611241c2868b1c59236e1c1927511b524be497841d085e24c2497c93d084624ba721c383070e4b0a71fc383070a023c1e84e3b87060e1c26a85cb081538d61c18385257d38be22483850d0638b60af84849c5304e40bf91229c2b07741254e118cca483a702c915071624726f9c30b03fe080486e907d065537860ee82e89bbb03841f184129b671be494f4dad89961182582c0b31609363e0fc835b06252fde22e83a89393095c0f4826c881b15e494a42fb80060bec25384a508f611f419582e105be05dc3ab869a85f7103407e80031392000c17d8bf703e93616154893497ef024c2c6824a939710ac53c440d80060bec0fa84fb09be272c4e781b90819272e00182fb03ea13ec23d84e308fa13944e58179048641bc0dc89cd13aa26740fc89c522624d244e949cb80060bec0fa8093011a272627084df1392272c604842717f5272e215843d17ed272627084df139e272c21189c89abb1a5412543798e1e0de26a7c53b05d90bee6c28d5309f60bec6c083551ae134b634a82ec99f72e6c579834b170d229e025853d2185228603c8be890e717ec2fa851e89f7000c0f9818a89eb0b7c195440d88fa4a720f9c87306d6137c27281c1000610340f9811b03ea354c6a78db283e73784453840d06d607cc6968cfb070637cc08d92df114213ec27a8287049134b61b584df09ca070425284a7081a028c19781f3114e11f408d80c102ee41bc16f92930496228431584fa99f734b467d840d08fa37cc08d81171c0a00b402381769a5b129c23e82b7028204ca67dc4a7094a25460e881cf065d22866f0836b1142254413c8d8f049125462f288a1081a129c252832f26de254404f8dad0522103c0f882a9081a000c270847b0d360b84125811b19f634b449a8bd89a5b138426f84e5134a2d4c21e8b4299f7138427184df144e34b421e8cfa92a31294253832f056e0aa40e8936f081a25446f9811b022e092c7028ddc92a31384272802112a2045c07d49518bca138427184e51b5a0a4420781f111f2255444289358cf64d62450c58903e73784453840d06d6129423d88a103e64cdc34d85790b1a383c27d8df3022e36b449a8951039e0c8c2d186470a3d25461b588a7114211ec26f84e30d3616340f98e0f09f610346f981171b5a24d4207811b01fa4cdc389820d094e129419781d1056e3814148823d05da011c33883a9005a025c001895106e218749a98e5092a313846ae8e7507862fda49ac4e109be103c49a8951087624c2705c5ab0a3d381623c847d254d228645081f29bbb01240164db385f601240f585431c1535fe02493249a9f14e402481ea9a97046c0e0440d90e6352c206836b1b5a35fc6ee8d4f094e12946d982df1c0936ce6bf80031aa607d414282429b5b36cc1b88dac9c0b09fc197440d881a229a6f9c36b26d5365602181769b1f137c272808d0381362e27184df0b121c4a3abc5391c0910364398de101ae0dac00182c71b1e362c0e5853f1b2a1d5c6f984f50c5a381427d88a11bba3a1416f8e6923de18f4106823d1c5e10347144df38a7e4dac0018df3008602340f54df388f637746f2c2e50d351d5e1b88d94881b1d5c20690cc9bbb11f40bb4d9581ae37846c7853f06d64dac0018d951c0a035c08f4d959cda14fc06b8e9f023e03f402181eb0c4a083411d934d1c69362e06b88731bc2363c6c5836b26d6000c6ca8ddd1c2a00d41b582c709ea18b427d88a105d23aa429781db0e921d7412983231ca1365606b8de11b1e362c1b5936b01ae0dac00183711bca36546eec2fb1bb9365616384f50c5a228474282791b293796708836b00060b1c6c28e2f03ea4d6c122874909ea42dc71484fa9b1f0dac6f28df29b17363c1b88d8a9bcb4dac0018de50a72047c702c2411c0937960f98e0b05c237943194e0b88f61a6a702c04303d537ce1b581f326d6000c08f8df305620c8c70282870c66360611f8d809c0b361414881f50c5609126f9c36b26d6047c0b882e69bcb12942538281065d37866a58d4e9bbb07d46e9c08d0495373e1f88a729b8f063c2298a769b7f129c25290648f83096c12c82070f82082a6dec28d0abe18426dcc259005936ae2af820a8007129425392cf0005367e17286989ac7030c0164d539ac6354c70882291ab9354e11782231aa5358e7368e15044a358a5d6cbad03b535fe08c936a89eb383c31581f28007129c252847b04ae0cbc6cf82e10d3612942538257065e367c16f84f526de000c10682c71b7209cc6d58df31b8e1f646bf4dab89be11f427281c102ee04646d54db99b3e12942538257065e0b7c26f847d09ca36e40e0811b02ed36e625284a704ae0cbc6cf82df08fa05d2103c50f040e00b26d5ce0f13820a446d0c55904152706030805d052113d625284a704ae0cbc15b81d126de000c10684e109c6137c23e84e51b3e0b7c0ba81770382270408c84f50236143c28a827304160a443088629114d367e25284a704ae0cbc15c81d126de000c106847b09c6137c23e82fb04de361429985592646082c01080610a3e05dc2de82e30e261a626cdc02d04b209b2377c2590ddd13d625384a3023613d26cace111c9636b474080350a5e094c87981da9b0b36147368e11042238ba6c2cd851c16088c71a4d85842e083c70a4d818ab235ee030820a9af3)) (q (ReplayFast.packedGroup 6 0xc3aa30c2d70d85474635791d0a2a71abc8a9545f889a112c162545d8c1e511aa2dc31b06e513fe27f8650a8b319243e5545784c202aaa15c3db2699508ea159423197950ae21d942aa0a31c148f847b38cf64142326c58707ad192e325864d0f6551562bd869e862b1a2c1b48315279515f62be9454a15f0d6c0fc87b504860c2c124828d057e14e485747718ee20a8aa2ac5730a3d514e2148a1ea8a30f7c05551f5889247d2a27c17104915136a2689f7088232f2a26c43d08762802a25c2bd25294b760e892dca89301fc0bb544781d651161ed8414a887175c369445d880e102422e9280a8831cdc3d0543f896e1152a1ec44108563272916c1fb245950ee14b81f4a38713848e143a187421182a1cc3db2245415e27083db0bf2415c2e385bb16d550de1dc8564a86b0134121532581e24c92a19c3db0d951bae1b186ea8c130f6c3048b6a8eeb0d3c3ba4b6b8a3e41f45b552ab87664aaaa18c13520e5453626a914ca84710eca11542f8bae09ca839c4bd20e62e8aa16c20324594a2e83b928aa85710a465b4aef88ee05745775305886a4c12a14c2a90601498e86e9262a84f05640a08172a84b46045c34cb5887610d465a54238846334aa10c53d2175507e7bd820f1f0d5076097941b809a053aa0cc6a10d9d2fde0278bf6a82f2a741c58a98a82b0d6c834541389aa03242eb8800a8230d6c1b6540f85322f1aa06c33318dd3cbe0a08f2ea8170ccc6355409866630ca552c34506922a92a03c2570519014e0a48052a80b0af40a7431583a2073418a53cf85624f3aa01c65d253550060f3826ca7ff08640eb51bd80f605a48de53fd83a2073c19353fb8cba4f2a8f4c6f50d5247a2955c0eb25554fe62e78276a7ef13841ed839f0bf241f425a93f581ca43729f1d3e323752ad655a833918854fce19c8c3aa7e30a4c9f7c06704154fb629e853b22ed4fae19c8c34a7d3077498453e7a54e09b29f2c15703394f8e24091aea7c31ed408e50fb87421012034c06921f54f7e02e802ca7bb2b7c560838b15993cbe0c38f2ea7b702249ecc14702f52f1e1a28157178d13fe27f87e8a4c7498c01653d780ee4a9c09053bf8d6a4efa9eac52503b54f4e1b192eaa7a314c40ed53cf86b64baa9e6d2d5019d014e1ce904f25aa4c4402953cba2e24e9a9e4c363064e095c5e853c7a1ba12d29e2c17902ea0c4c1018d6ca7870f7413185aaa78312ec90c53bf8bfe4e9a9dec25704e13ed61ad8fb4a777095c98553798d160d7c9bc429586b607e414a53b9a09e05da9dbc68b06be1fe29dac53d07454ece1d991aea763024c0bb53aba13a4eac1d353af87660f429d6c1e904dd43a61c290e8a5db1c1c97653ab8a7a09ba3bac6af065a419c3ba53a983f24b2a9d3c68b06d21bc2996c3b326594e960fc8242a747180431953a181ae0a32337c349068a32b232fc66f0cbe45c29cfc66d0ba61b4a9cec04926ad4e6e16c8fe2a733158c105536f8a024dba288c1cd0a214e5e75e83f31da14e560af8312a5230144948449788e2125a9c9c04d03d94e463c0834b05f94e3e0f182eca71b0244124538b826a4e260ee82eca70f1a343439048a70b03dc0375235a1ee48d46d645dd8a0a17729c1c1cb039e09b29c0c0e303f60a429bfc1dd04d91bfe167902086a71bfc1a9537d8a7e07b29bcc60f0ff14dd62d185d8a6df142c2ec536d876e02041e9536b83f6091a2efc26b0bbd4d961018312a6c7150402590baa6bf07e4146535d8a0a144c2ec52b3876e0f52070c0e125654d6612e832ca6af150c0f64beb8e862faa9a9c2fd0c920aa4175534d8776106299ec6a90da14cde27083b321054cd612b828ea65b41c420b932581ee00b2991c5bd0a3d0d4e1a9837aa61f0d541bb46ef852a1bbc1495305883a334a970c903120e00b296cc53d25b137761d98ddca5bf14ec359d33b0d66176296ec1cb05cd283e2178a0ea15f098c13090aea5a70a6414e89be93a327440fa52cb86b6481a90ec6f724394aa673d8ec10c363b3a288c511039e145c95452c383ba090a95fc3850892121294ed29d083a2ae2953c0bf018a00b2884c14322114a7620d842f15a546f6071820323793cbe15b92949e373cbc2298f1aa52b0564099529388ee05d292cc207041548b60ae806ea42318b4376824aa3df07440e68310a37b0edc03751af87aa0f448bcc537217545a602e803f0129288621c8435083e28828a7c85f10c200b2425c84d109600b2891c6010d95441e0af929ca1e70da4345815f245941c60789070a1cb225c44c802c834f0d840d350c381d64952852c0d7235d42060b38367035112fe25f92d2a0df14440e681cf0a2e18441474521844e148277ac4bd24153b4e0ab9258840f07341034ecb84564d5a165c2cb26693b1e380914e9d03138c7404bf78a822fda75fc6a32275034e05180d286a3056c1a84ebb85ca4b7275ac2b9220d3ab6351834922c13aa620b841507764c126f9c2b103ca078c6f94351835e0d42752c68b23793a7e0c284e50d5e135425a4e8d8cf61b6a742c185034518fe0d6815b02f218fc8dc4e8188920e1433f848486db45e41b6836f1f2539f63828e758cca1b32736c70f06fd39a62d78805226a1b0a731c383070e484272fc4cb22ed396e1c3838501d6104a72bc4b30da1394e77a932c9ca30e0c1c283d29c971b6c716c46f032d) (q (ReplayFast.packedGroup 6 0x7440e6830aa92f17343808e28a90714cc2ec53c589a20e54201539b8d0646ac34c853529054b5e0ac814102e94876136818aa3630ccc0c551958e0a525a7f4c70506fd3f5e5e3834706e61e543cb915922ea3afc7eb833315fa19948ca8b0920863fa45855195868e0dcc3ca91591d7e3f5c5e383330ce22bf27f4c70323293f5e5878a7d178f05fc5e34f778142033a7a7c1d1039e0cc258bcb1707162c6a5d6c15f278927464e8818a81ff3c7c07f8ee896f305747bb4aef8a562eb2517c1cd039e0a42516c15915dd28ae0c181a285bb3d3c16e939a94530b6c7eb4a1585a23f6a4fec07f011627b601690dd26b127760d68b78939b13542eb90589373147c83e865b05724ad24c8c683061d20ae0af830e905327344fe882b105226e44ee8991069a0ac49038327279e0814131916f249926464c889ec934f13548284991939a27f44dc89dd243a28a48928a2f105620a41a889a7132205fc5b68a2d23b2414451584d5086a28524dcc99113724b5a7b3d11b225601040a74a1f8d060d340af830f14a646ac29a92bc937326e450f89ec941740a416982d51fd2407c7b349b9939a27f41a889a7132205fc90e8a29224a28bc1a58ef516da122c5168a0b0e0a52bc4dc80930b1a46c434e54af939a27f418c834f20515276280855928a719d434d521d939a27f40de921d13ba264489c92d7867228b294cc67d207148764e689fd0e224504414882b139a27f490e8a2d224a28bc4c88711036e269c0bf8b6d138e27b290ec711099e39f433294dd0aa9287e4e68bef13f91bf61aa81af06ed06a6a5781a88d631bf435849cd943e28ac96b921d132253bc51489cd2432122c50587010b0e4444a7049cda93a539c51789ed13221ee4845915924c244ec4d386a106c2273250fd49d13da539c51783470cf6514c3dc915924c21b7c4d385eb02b606141b09299143d514ea4e921d29ce28bc4f68347132219ec514843b28a610d450583b3142a48cc83685e501f21b7c4d38809222e412aa73d4e725ad273619989dd29da2732a74c18529d139d62e687011ce952764c88333293953be90e8a29097a2642a76c257279e27b4196904b030a269a5bdc1850d6a19fc5bd54e79c22539c4ee54e583ba1034122549d93ba4f3c4e6521da9ca4b5a82ec67f0df64882458c363293a133c37b86af0da214ec90e88b120b953ae927851ea9d30d8483351498d064522a72c703099e47c4a7289dca9cf44944fe94e58666264296bca2d066e2642932c79525ae1f8c8ac846924c91556367869f0d3215548f654e382ba01fc0bc54e186662772a6fc47702ed171e2e3851ea9bb19a495254db8186032c0164e0b8892112c25484ab1c153d2ea6d8f4705ae3d2aa6dc2d505ba3eba3f7c52d0fdd536629b83a8800f165c0034dff8eba09423f7c45307221fbc32a471b88a61c6c1c84dfd9bfe37f424254d7813635e2a6ac55929a1534e2e78406a9a341ec105806b0909533e1a792eaa99b006c0098094a997040c78f4d758c2e35d2a64c09d04a6036c3988764a98f004c12c81ea83b308440ec54c5a62e4c541e854c382ae066aa60c1bb09e152fe874802d00fe0f429c8c13508b106060c081a28f6306f42784053811e13441ca910300a60f440a190e901821ec21c9c67b272104f609e9441072504ee093813a9fbb084c1128ff09eaf52fc7ab82cf1fb952fe16c82cd1ebd0b8e1719038a97b0d3c1bb510ba0e611ac88554bb82fe4bfaa5cc1cb039a090aa5bcacd083a2b5a885c17f22162e8aa5ac75903da14e41e954b395420ce461754b18372023c0bd54af82f205d402e8041014d52b602194ab8a7207b29c9c44d088e053a80ac61d0c3240520d9c15b0365407e17293929fc7061435a8b7a9be70d346f94055842e01527edcfe31fb60b4c80f4fe385920b347f154a98d06363aa2ac6810cfa147c88c94548bfb17f43548db2a94f168c2cf832ca94b118433a54a38066063c05a54a19fa23f8410d8fcaa93f063c53947e78ac61f9aa4ec6a9099e1bdc36742ff8cf60bfaa4dc8730c615266223844b0ce952262c68093226d1b6e0749489036a127425084130902068a248c601288d067624886db100e2024238911709260672248c495092233e40ce46e98d6a1ba27b1c0fd289a32ec21f8ce09e9f3d8c16d8f4ea92f134c331919281bb03740c0863ea92b12f490c446d869211b2a49c15f0d06523294fc6a90de6183c94f542b81ee50aaa48c8f1291f057c34191eea91b41b4a1991e985120a2c1895167a2ce47a2928c16f02d64942236d159211611b2317c5870b9618baa45c70122a1200e3338802a91306d48434459890e1162a25c187289550fe243943ea5371a1c94d44bf891212fa8b4c11522d11f060e687c09be7072c6f9400d83920032756c4bb1d5922fe26d88bea90f0f742d5548585c2520e3218674a9030d242f594708c13138c30447b382ae1ecaa3fc3450692329aa3ec67f28e5514e8219452a8f719fca3cc60f28e5462695e9188a8ef15ec34d519d86924672236c19903361254236547586b6363c1898203012933de245848719ed51ce1b187f8a8e3422c8ac86dd0dbe1254716546f8a8619d296bc3490f2a1e5c3f2915922ea4b5c236546d84e64df4136546b877241c2978c6af0e0a4bc2a34c40d0495519e0fe8248a8cb15dc34e5463857a) (ReplayFast.packedGroup 6 0x1b7c8c28c070bca0e7420e932d1815444e0af835b229242a2823c3b10d6a19fc1b18c1d0de2183c2148c0a9e6329f41a4834518422f848ea90a89953055c3c082fe836f32a40db81bb13a50df638687ea836f411c0c58f310e1a30740db842d18160df43ca843f08722ffc603948903ea477ca498be086fb1bec610870d01fa0df2798cf3117fe416c2198c069e63411c07e8a7d0316416c60380d10166444c605948928763cc2889d05b0842301a823c1bd195316643c28c1d071a10c4603437d8e2230744e9842d18160df458781b124cd0df64e98c1d03160a749308be106b62fd41ad9000836f0d0c6548c21036e1c440c58349068e2c3c5f084ef29e906de1be83431952308482381b7161e0d240de818a836f0d0c6548c21208e06dc0c58a7d068e2f8427790a986662f42823c9d309e2133460380d1208e29f21bec3431952308485494f3161e0d240c5871106f942a60da81bf161e062c1a2834917c242a46104bf582be52a48a481f5063a2f425e1c48328e610ac5e1459988de16640c591f3222644e419b908713a60e34603849d17ea10848918c0aa2270e3488951f3871a29cc3c28a7b2a161d7c24e91f2aa17260c1c68a73087229ea5fecb0d15fe0a747eb4bf5983a274c21c8c06917b0cdc51f4599a2722ffca85818b0b321c442668bf50f0a22f45fe550b94e244e419b8bfea4cf03e40d351f3883e47cc53a515182ce1a0c9334541a2b6161c8a884cb0d3e11fc2a051fb874a494c0bd41efa62207ba85cc1cd039609122a0c3cf07aa15048fd47e7a1721f9aa84c5872a11536606394d8aa131a7423f869f079e0f54331866123f50bf6059867b05ee055c1a587410e861cf43bf8ba3059e0b5417e51438fd61624a2a85b90bea18c2171c64305c5435e34085710d391aae8a182928663098c19845dd8d56435c2ee479b8f363e8aa83c09f20690dee1a6837aaa0b06e44c15319811e46eca71817b02b24c62a81c38b14e554067f982271fd91ac633f86b0a9ff08947b643a5809e0e92a7dc1bb0f0947962c391369dff49d433184d31dfe4792a7cc1bb09e553d65e8833314f9459632c9164a4ff14dc93f439180760e423f4d0b70fd153c623f8696a96719f41625441a88204faa2dc29728b551c602593aea87b41043ea52a1a12246126c7c15f1b1d49be1a49470a46f471c91b832aa2174854365446780a2119a86fc1c102b64972762c16509093ab634191ab21be1a62742c6170c423b12714c6bf1d0532c626a85d71c5132be0da94f299531bec33f926e9947061425a4c9d83ba4b3264ac66b22fd322e00d80ce990313342024aa1836e11ba2ccc71109e10d66550859906b253e25efc17f1d592cbe0dd913893e3051c0458176920f04d40bb490582b606b4742490382b60d8492e464b8cca27321acc59906b232c455089051952240c4f88907165e05fc7568caf0ce2328c82187b908da035c3254907920627c44828ca9120e03e43254907920627c4482943d1951240e481890717be03745974bdf954216644828ca906b232c40bf8ead195e320433289cd17bd320664a8905195216641ac8cb106922a840bf8ead195e19c465190430f72422c2c2815108da035c79794f5185f020c0a38176920b2a842cc833709da32ba2cccc81015e4414654446f8e220dfa057c0af190216640dc8aa1097a11bc1ac8cb106a22cbc1bf83770e0a0d0c3c38cae92031a0433e90488b3327c42cc92a08f5b02240bb45998b32434c6574599954212f42cc873d08de0d6465884db1206241c3518351165e45841a189011946111419c87ad185e0f642158c9d20da0ecc64a84190f7e181c306813517be45bc17582ed057207a428f490197be52cc38ec2572616197e33591ca8b3316644f8864b887a322c21b943d20da32522ccc1b90f762a8425e92190916322c047812288df2a840bf8351165d054e19394fd065902be640865f13e2035c1ac8cb115420d441a78b2f29e2434c657910b015a02c405980af17be325412b826d04e60c9c985901f0b5a17542e18153194645dc8e5875882a71a8c550817f097a136c4818905120e240422284870672410c9218c2f0f721eec237815302aa0ae48ac87af226a1c7428f86d90d86151c2cc864aa2170d6465886a31542442c09a94fb2782490c3dc846f22b21b642f2843d086e50f464594331929434e1a790d2a9fb061c99f54f1869e53c48698caea9e30d44597865f13e2035c55094f1026a442c0568bdf04ae4dfca5954f1954253c4a7dc48b090e322c651843729f553c6921815102ee024c950c43d191522c62eb92f88cbf197c645842301d6327232fc1b91206241c04791bb02f612040ac83d1009e1ed21acc3591952240c483865f116232ba32fcaa10cbe0cdc640465f86b232a40de835286b319fc32f835926821fe4a7889f08d630d64358465f8cfe32045508337195e4a8455083330cbe30ba950c6a906c61bc2944d2892541197e3058903120e197c75a917117be41240f49308a9f7440c64a54f9866630baa7bc08d02ed044e06b8112a9eb410c3dc94710bca240c483841d1d523272a79c0e7034d53c6215860f193953bea19828b20d953b629b8696a9cf05640ba54e1896212841cc80c7080904561ed906d0766101408a83d0a03f150c80f832726160b843218759294953762a1901ea95f))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2426a88ff1286055c1a58919026a24be2638959105d246695881b9084220ba454c7051bd9129e24c886511a222341a484a7115223fa253c49911a2223442e82f70e8e202c75f84a712d922a6341835b1c5e363c0f98e9911520c7446f44a786920bdc33d83330e8e237c40588c91cea129a468c49911a2462c432833712da53a446448d1a316234247dc5af1f85234624c8351124122be88a8968894f4ba44b444998932217445784a708522512467c1b9297922de0478176915f126471a892e915b08c41158ef68dd319fc37c86e89063220c2d788989033437c0d344a7883a217224cc85d093222b425388331062135400c80271c76525c06644a78932129c4138337101d129e24c88af102e449441a88b71046057c71784a7070a1a0c25292cf103122de4d88809222e0bdc40748af89320e1c2248e9f106613941c1895306a238bc41a8827104619ec1a38335061a20742438c21105122b6215885c90ab17ac33d86d88933217442a88b7183a24dc717849902be1a0c1c18019070e00ac283835b1b1e45240f69341119e4cbc0bb814f24ea354c45788a517be22b2467c0190a0e07b47178499070600ac7038f6722ee1a543ff89b7114922de42e8855183a24dc42e85150a1e22dc46789331216390c30888d0919f05fc486897d12324bfc1a2892d0e0a32c446748d1870624cc1ac890b11a217ac93a88f3228e23ea499c17f06963bd497f848b1c7e24ca468c383003200ac1ac890b0bd649d438284d520a223ec0a78d2f11a122de60e817f126e217445b893b16da10a41ac48b78706302c4678383181605fc5b688b6983b411c60e885c9a5f04e47b54c1d9c7e108c4404c19866e21fa49bc7a70df2217421484231c7e24da458c0c9116120c621584291061302e06494d29277108c214893b1c6a25e242ac4230852215471a886894533f6c51482d71fb5301e049858d1ca12576387837f83720dfa443c383003200ac0138021110e49d48724933870624cc93a893892b306e47f4495590b24d1c407495382b63a024a7c38312ba49d44ba494d8e1a416a48cc38312ca49d44be48f9870625b493a895891b30e0c00c802b004e00848a7927510d923063578c0a910b1a0c95f485d910a253c42e8c07123223044a984cf0e060ccc8f888d89183301c48c833710b9221660e88f9180e246442e8d2f110a056c7408955068e30644a6848725fa254ca7488c09833301c48c838324ea3062697cc1d11f2301c48c885d070605fc199834511b24bfc4a68c218cd6461260ec85d180e246471781f30666236260cc33712a5302e272818523e9301e60588f917de301a609c2412959301e6098c069817304c60580190a3200ac2838c19129e1c440a7870b268a19d48f54c19983244944aa4c199816253425b848724160d444424c1390ba304c47c834d1ae238ba609c351110a44944aa8c0b129a4c0c882894e98170e0c605866b22ee127c25092cf1181302e1c19275180f254c46c833910b9131e0bf84c70b09129625584a509092ffe51c8b6501b234ba5fec4a11cad2fd6269917697c3172499147938f261d9a5e8c09102452f0e2a19484854f188c08782a696f702b41394b0f82023b6a582c14b02e91f3677f838324e911a69e08469247107160e285510f9929f61118ff0943f13b40d948778376260a383c18b133a2bfc51f846310ee2c34383905b01a22c147638afd062e3cca4e9c6f7267921de0c5861315fe133c3818877062e47c457e4877947e062c4ce887710ea2ff45889289241d23363da8290919703e495646b18422400a27fc15f295108e629684fe836f1a0c1be41b384722c3c0d98351031506ce0d989d30d622f8460381b71832410c3e18799143e30841a3945b03ea08e4587815b119a232c1b0925d14fa03e41998c0b17a2108c7978bff2082051c9d84a1f84722c3c37ec36502b606145bd81aa8d6308e4587815b0d62062c34186fd061e29f415890a88dfb08e41b38b0e8d6308e437e8b0e847306dc60c81b313a608e42158c0a88b31a1c15f830e852b1c3c50f42398d622f8414a834d180e06dc60c81b313a6410c3dc908b14fa2f0c3de875b0f7641dc2278bf517a204e422c82d705b6192450f86830e1e52a434d8313183a07d42b381f1053608e25fac34d240e0ac419391c704fa09ec20c84af246d1ac653e8c07036e306482187b92116233446582f720963084358818a852b301c0db8c190366274c82187c30f321ee40c5937918420d24236926f01ae17941ad8bf506e60a54a1d4c078366274c0db8c19180e304c8f98bff2206050c0a484d1072a06cc4e981b7183223344658441085652fc60e8c0b0312415a603c437180d46160a59184a3e706dc60c81b3087a274a5e1c1b7183206cc4e9815102be2f0c2c28be1069630828f2c34d26813cc60af8f67057a26420d9cf31031606cc5f091e5261d444e9a0818a836729f40d98b0f036e306425e8f310316444c3dc9261224a30820d9cf310366062a8a3d26f228d47960dc8f310315463e0f88ca8a22706dc60c88cb20864864609848b17fe023c0298c07086a107460e91e518153cc60db8f31183132560a58c949e633cc4587904782b606b48c74f3194fa12f446688cb02fe3cc48238c2122262f8482592ff24160ccc33d87471826122c5e8880b029619ac5ff8f2f192a) (ReplayFast.packedGroup 6 0x383415080b705c239841b587150b6e395422980391c92072c25584a908961124223847308ee126c36981b302ee4a4c0d781b903ba07a44a38b5b10522ed46d480d90536349469c8873083116de0188e0d05420b847308039058e39242239291114e0f9c72e85270c4616dc3ee878f06791c56730836b007200c470686bf1cba09ac25684ab1be21e2419642f185e21c543e340b7895612b4197403999e200c47068c1d007239246c382a1058e072c2258449088e11d423b8e4f19e609cc0f48d2f2672395401b8a23042e38ac2ac8d810f622f842c7830f077e0b8416f8e611b9a043c1f7818f016d288e60e84471a5e4ce472a8cf11b0e0a840188e0d095a12ac5118dcd031e29842298d71a6e63982697c2a10062383425684ab26e60c82679ce49006238343ab81f504623962678cc1d1b0e0a840188e0d08ea077411d824119e237340c78d671c56393c23a84771c9a0c441798a6c99e300c470684751bc9307615080311c1a306625684ab26c2537a5f2c3711c9d2bbe7278e4d1c9211d423b8e2b062228a610b82f3170d00e66c38a231b9a063c72482a10062383422384771c9e05dc1b8818b155a077452c82311cb24ce472a845300723982511c0311c1a0a84181c4ab095a4d82150c0311c1a111c226941b089a112c25584ad065e0b14177832d069a0c0c71582a11b0e392472783711b9a0b540c78a82854339247278371042e00c470686ed1cba288c6098e590c42152c1504a23806238340248447089a11dc0a78176942b11cc1ea49b7888e1134a0d49598a861a6a2b7c0452841085629282150a9615ba295c55312b1075622983f3180100c672780311c5639241b8822303aa1d2c3b5852b053d256622584490a662f923c4c18b06ea3992295ce49021236a4142889e83ab392411182d303a607543c4852b1cb91e26223803d006a39544538d86864311d434d403185a60844018874f0f1e1e247248371067a0c8419d4955895a12ac154832e92931b4c0ecc6bf036500c60188211088e14c42958e551cba229c9ad8d8680731a54732403183b200c401c8d591b9a05c46f8489f895a227a4a3c03f0892113404f93de928b0fc475c4943887a1104679493b891246d249cc135097d24de49b8439086a283249bca07088233c2499c49d082124be50a8a2885bb0b7416a82d305ae3d5227bc4f704a9075e2cd81d7214e095248cc7130d2a1b4a488c68721d5243678d8f2a89d30e8c27494ec91f70d2493247ef80761fba375c6b50dd523de01a8aee91eb0d947f147cd8e021f322a0c70d0a81234603e922c9183390c8b348bb89aa4bc2317c7010c5d22be13390c891531c0c45d43918a5a0e4237ac6f5243520ce35b88329137396c0cd480384d635fa304c4d11005180e30186088ddf28bc377445d89a611721c9c1570725221e273929c90bb03249fc48338d0e500a418c4cf25d91ec61aa8d808e7f1a042ac869c8e371a042bc869c8e0f3e847d882171f0d1ac682493870a1f0814189413d8d6e4a6a05bc52d08a602dc005813c86430cdc19043a189a20e8224cc52d0e350886110849920a608c41178f02893308847808fed04663fca110c4990442086410d8f0e8443126478382212005126610b821f043a3c2a115c22b0932528410b821f1fa508ae2879501044608ac7f7450f9f963f241188fcc8933083c10a86b0877b107451142a1854242c484c4329877e0ef209bc14f005a057439f40b1898602c409b8190837f134c460419b837e44540cd88d1065206fc892889b0e22217428a850f112618442f58499099a1ec224cc8930e221454283870b093106fe468819b0652217428a850f037e20cc308889b107206fc44985eb070600640158c191132221c93a8703117621ec0a78d2e893317644189032837f53ec41c887f09be38bc19b8899094e1c1a0cdc19b093206fc419892c837f449424c83290e2221743d884cd1292108441a81bf09e51266194910506521264266819b10ba245420f841b124a38d4488449983360ca442e849911521c34492875f085a209a454c32929821264454885d0336209c06c802111a2009c07d8329070622bc4a68e351222381479e48a983360ca44548850915f1b5c42e85150a1e249430885eb1e7d22a61c18e5f0cd6235493a884d867224a224cc3290e221ec20cdc32909be38bc194885d0032145401580270a1e00840cd849925c220cc486861111521c0c4858337109922a62f58fc7085a06ec4114833a0ba0ca224cc94d11ee38d447a94fb0866208a0ccc17f0331066e194905d065221740cd8337093220cc4be8703099e47c419988ee9067412c3a3880b068a19ec4198703099e47c4974833311c520ce97489748933126450f84a729f620ca253c4cf292d126671a894d0932133ca4b8a1e8933251c219893883370ca40cd84ed10d9066e438834502ae3afc40491170d760ca442e85150a1e141c0cd80d912aa203c1f394fb0376176443486110bd623ea194c499065225c41b18499065225c4606896d224a248419b886486531264253892110ba0ca42f588ae86531264468888d10ca22a4351832911fe0ce446f93cf11910ca61a5867b06520bda454c499094e2484468888d10ba006401588f912da113c38288651232237c0a78139115238bc47f815706962324658892f128524663829051237e)) (q (ReplayFast.packedGroup 6 0x43c01c859d0a56377c312812907ce101429e851f0a8e157c6e5821b05464d3c3b6800126f504a603a81d1001202d401c852b049a02b4223847302520fbc6ed813fa8424ed402283d4825307442958ddf0c4a111c239812904da07749488dd71bb60f3c11883c1173904a660286291bd500e6056849b0136093425482731bc610242cb83f10c4637ac602862b1bbe148c01c85b2816b063c056849b049a02d413984a9081229cc1638447025204fc948818d87de251209fc0330136111c08783ef07e2528c7108eb91d821c9c99c908d1ade08940e94129858e4364056849b049a02d413984a9081229cc03a813f02520fc475041298ace00242f2823105da07d4122828707e204a209fc56708ea359a05ac0750012063c04d8033021e02d4395876f0e521e3c393908d03a214ac05682c708ea436409f818d0c4a29ec314869c831b0744295859d058e3abc7668629031a38740e9820f050e38e20c6c2c70a7e176c74e86bb06e20d0209fc1d10a561674126844b089209b40f4851f0abe04fc74e8e3906e2085c14f413f8c4a0a8c10d82311c6501d6004818d01360934056844b089237540c7810f29461cac3b780750b3a04fc13681e90396147c295855f1d1e38c4312821b054504fe4208e950a5618a4747862514f501d605684a909363a44139800d8812373a004c24d095a12ac19781c70386026c12682c7088e0b840eb81dd03ce00246eb8ea31c663a9c019818f0ea61d843b287190e564ffc05d8d6107ce04fc9488e9a80130b1c1b880090fb2379a004c1c3038e0dc4170809b049a111c3a987650eba1cac3b4800d047a372c7228e390066063c0048075017508f61b8809b042e043c9bb41d7838e0b840e1809b058e075c6f38dd71b9637ac3a983710aa21d840c587191b8a01541ba8dd883af08f40eb8ea2847b111c0c78a770066026c3a987650e5602ec1f3929103aa075e1b887d883ab3a9c2298e9a838f026c0e38dc91c461d4c3b2872b021e528a0e3c1c3058e00d40e2874900b2074c1078e32838b026c86a41c3831a070c1b88dd71d160dc4751818f00660dbc1b8809b049a0b1c22387530ec21d94846872b2946438c05d810b052e0f9c9ad81c505c24a446b08ea71d3608ec021813e838b385c1428da48387026c0e18559038a379c6ef87530eba1da40068dd6838b0b1c3ec41c3858e1f6404d8de70ea61d743b4824d095a12ac196834f031a3754158824d095a12ac19680ad031648740ee820b1bae0a140308da31a9a08bc868418d849a2552094c1cd1d663ac42af80b7889611245f340758e2a38da039c21b1c39016601a822303a50036118824e80130c0c1c480ad0a7212a4223849b0012102c00680591ade0fcc5bd81eb180201342298d4c80b302b413980ad09360e24254840b088e07ac0fa804d045e375c0ea8ea0801b00240188303006e026c006810b00b23a841f994d7213e02e202cc303001211dc48380310a7208f40ee800d041a14b432480370702072c255844b0892126c03a85530a3e164402c89491c790166085805926961d843908072801b14b46b783f30b2e0a82004c031060614b41c0809b039611dc2958009041a08f4006890700eb08f4106803101361e242cd87530ece01d46a68d5505be071431e8d5e80eb026c085818c801b358475181d71c6500260e5852b00620c0c29680370702026c1638539038e112c2248739001a35846eb8ea30216013416f859b0ea607ac74587610c7a1ddc39087c9055e151c0048be10b1e0efc03a400d860600c40e5852b0e72026c0068129021602dc16f8de7031b0dc49bb41298062026c1638d731a9a166c3a982df06e2380c3b08d5f02021ddc31e8d49038643346b282851aa900360e5852b0a5a00dc04d82c70a72112c2248443045e085c6a38d731a9a35542cd8753009a0b7c2ac83710ec21d9c3b181eb1abe2f843bb90930fda1e3c31e858f0ca20cec157800d0ca60efc36086bd031a04a42a7854d08a20e3c1f584968e7311dc48345b78ea6427ca514303858e072c02182410b6e14ac181813f88a600dc018809b031e1ce43d18391077e1ec4a5187270e6a04fa3d8c0fd1382025239cc739027d0c0e1f783028f1312b425593611bcd0c0e0e585b70a560904021852d00620c0c01b809b1bce37442cd82550ec21d94849872b071e02e41df865581fa040404a805d1b4516de5bd87568543026c35f85b500731f5c3ae8d78806300c470684ad09560a849b08e4917ca16dc0188e0d054200e40ee818a8bbf184c2ef40398caa00c47068039054212b425588031cba1afc6b846558b6e00e41508e4900623834255849b0caa393c1b8818b03ba1e2436986d105c22bbc34a8e5904621ec450a8d59078a2e323d8c0311c1a01240e58449088e11342398061005a4a9c04a80c326c60f3a3c4ce49006238340e58449089a2e6410b822f1c5635640308947254e36a40848a028e2b0f9c9484655807200c470688030b6e0a84724847508ee393c1b8865505c23934a6f823b1c560c441798c830d8e399232ac039088e229c72a80311c1a200c1358dcd08ee3984229852d0ca916de6e680311c1a00e4150847706d602dc1708e610e2a16dc72a84530a5a1e2413588030cab05dc106803905420b1c0188e0d0396251c3ab823b1b5239647158e010fd219523c4cdcd0062) (q (ReplayFast.packedGroup 6 0x372401a800f001200c40c780591b4a09ec122410180e60154711800d1c3a186c6e48035001e0024018818f00b2369413d8128816f040415140598202070a006c07300b238846e480ad0952126c13b818f0019016603980551c4637240078009006201640c7825703ea15d403ac61d14f501ce0e3807300aa0024018847308ea02dc039805500ea3a149544075838e0774039800f00aa072403a84ab088e11d453b8843107e29ec1be8db30c6229e453f87010e1e121c0d9818b06e20dbc7508ea3061a148c2c985490cf215b20e4c1c703ba01cc6ef8ecd031e29ec3878e9d06e2062a0e3c073001e0154004803103ea099c0f481e7038e377c760818f1d0a07520e3c055001e01cc004803103ea099c0f381e9038e075403ac18f1bce378c0e485490a4601d43db90c683ab073c2258449088e113423a847714c229943188e750df21c3c3868a6714d22964531836f090e4bf452b825d04be0ac410441c9888e379c6f18ddb0a924a4484d83e7077e497a0e3c6212551070e87187250545049e6f18ed108a63ae205bd307038501ce056807303ae063402a800f00e602b424d84a903ae102c05b81c7031e379c6a68de30c2e049a0e3c241008602b424d80730952075c205800f00aa02dc0c78de71bc6376c6e2852900ea00dc3ed87df21261cac1c783bf0caa26d405c81190132368a093c0ad093601cc25481d70816003c02a80b7031e379c6f181271bb614a403a412782161f843b840b794ba07745394073801200c413385a3001e073c2258449081a07d2007c055001200c42398475001e02dc10b821900e6049c0e182670aca1d5c6b04127816e083c10b8e1280e702dc10c820f015a12a4223849b024e37240398d511c424ce42058e1b07e609dca4f4127816e086c10c821700aa002401881cf015a11242268dd71d463a846b08e9d0066063c021875703ae3a6c29480750fbe0964395802d21c601746d840b7816e02b425484470936049c0e3800f024e38f405b8dcb0066015472082c71c6e14a41f980750fb6424c39a90c11c8a063c170813b1c61049e05b800f1b96083402a80090062111c239847504ce070c84885651c6e391c31688af0d8e371c72240b7801e38241118e3280eb185c2c983f30b6501660e7844b08920162007c00f00ea156405b8e1d0462384a05bc223044e3a7203ac00f095a01d41068055001200c4255847508ee09ec13c86f1035602dc1058061024e095c0c7813f94da29fc1a58a3e824f385c1128d64816f003c15882e6801f002401880b700ea08340e782c7031e003c09382e10a86531c0e48d5f1ac20dc417882791ac9049e0c781c3039e112c22481270a3e531c0e48d7704b604fa0e4c449089a010c7124127893612ac369818f015a12a4223854503d2102c53b81b314e64e5c22986bf1d71015e35f8ec8801f070c1178057031e00cc05682e11d160724093827b03ae36c40078e9a80af0754753400f8132015c8718381001d075624d84ab0da602b4254844703ae102c74d8ea103aa1afc1f98d1483af12a4223849b038f102494841c3839e112c22485a30a7e147a05bc559016e08bc1198e9c816f156405b8d6b0462358209fc447212229dc2298d68816f140410680090062073c224844d008601846dc81ea80eb0b1c004803100ea02dc6a6822f1bad02de0e78449089a010c030918280eb073c2258449088e00d46e48227044a377c6a6827b0ab24ce46d18ddb0132040429881db0ea21cac05c81c700b3168c9024055801200c402c80551b9201d410780b680eb00240188059006a01546e480751b460b1c0e987490ea21d2c396872b0ed6070c05bc27d1b9501d6004828300610156004803105060152039c20f00e501560048031031e01540ec813f00b200d40048031058e026408090e30e4e423403a827d1c1223dc71e4075839e14ac03a80b70abe38241138e3880eb0b1c03a81d683b3015402c8035001200c4163813f21c61c9c846935b03af09f4704413f84fa369a02ac05500b200d40048031039e16a409f820f058e074c3a5876b0ea21cac3a4872d038636c209fc0ad1b4a438c3938719027e387410d8e00827f12ac24d852b027e09dc3698e2103b2389a0e1c0990202016c05c82a3016b107c06d405980aa02d474b8dd7001200c40c7836f00b20a0c0c58db106ee0404a824059839e16a402c8e9d0896112413381dd03d23a8428f86210abe38cc10d887314c902d600482810061016622584490aa614e428f4055801200c413e8059001200c42d481cf0896112402a851f03ca07a429c80b503e901560048031058e01546e581d7031e00cc3c8872b21c60a0c6d340558aa602d42a38059001200c4163844903860a0c0fa823d06e2063c19d818b0f1a37cc38c8a6d00aa38641798db5064636ba11ecda306e204048658e188387002412b8030816b085c1188e3880b3002401885a9039e02b40e182ed04ee04fc05b85470abe091411582e7001200c416382b1064602d402c8dc91c12385c0c782f514ad02d63a4874f216e1e3c0eb8055016a37620ebc0b51b95071e6f183f31bb5070e00480310b52073c176827d025204fe225844917d904a6122822b03e902d60c78371067501d69ea81db0a5e3b2201ac0350066372201cc44708e604fa004c07503a2002404d80ad0952112c224849b016a) (ReplayFast.packedGroup 6 0x3b4c49a80d703e20a323abcd1506722b1a3a4c749158d1d4656391250e9f33143a4c74f0e922d24a748c008e932b1c3a48d130ea234443ab8d1717be34544a0893f0666476462847498ea234443ab8d17097a23ec1a48749192219ec8ef8ef51e462e9424585eb088233bc683924110511d260af835b22921d223abc67f0ea234441d88d1328e6183c2148d068ea32b1c276874f866e34523a4c33318a11d16a318f668e7331449e78c008e6b4c4493c472d8d4619ec0ab834b228a201440391350efe1b0ca3092f482e706c40ad81728e5313348e14725839e074486d472189ca0b14a2f864519451a2607486888e330124a554715a2321b32384c123007e0482360d1190e891a261b0860125c919e6250832e8ce736ac146465585920b547af46538d5e0cba2a7c3870a9d185e24e84a10155176e2a6828e88bf176c22f8d810c2e401c1078ff48c2f084453e45db9fca3f5411782171dfa36047e745b388be3f947ea822f1df9117e22f8f1104463c3222fc22908bd164e1c283870822066a2bac2b7219d15b61c2838724f6066a2b3c5fb0ae618da2b2c70917e1154662d841d18a1153e1c2841303351536300819b10e51526a0f8fa08a63005c014814e8a5f435c88c94550d310d5e00e8011029d06a61ab81a88a43134c90f81ef17e913262b185570455125e009931e8927195c3308589293511c623b8475061d115e305868928e5114609a84c68887008c994440b88860b2420582d305ae3dcca6e8fa488873e8c3cd82cf05a23d1ca6e8fae88173e8c16a8f4487e326f44da85af137d0e8e193923b06590e061c08f7505b23d1a1c0c2d305aa3d021bbc37705b60b5c7ba43779f5e0b4c7bc437589aa510a1a0c1b9010605ea19dc15d28910c2e158820306150c0e357926285eb0ae432342f385e608a41178fd285e7400c1128fe085e305dc08d8174835306bc0ad81a922bd0abe0bb817b02b60702153c6150c3a3e6a151c67f0df21ff2150c1b1223d0a7e170935684ff14a401b838e849f093c08481111dbd093e77481071e6d08f632b86468413135420441eb8576191a0f2c67322f9076e0e681cf051d0406a6e810083b307243338696839314dc29a9176838f0d6422089f28387057c8dd41b7a866315a0c1c1b109e104a651e81b114c504063ac85432949035602694aa80eb09b40d9407383c209b413785d5019d01660b380e7035500e650f8337030601d401c805929f601cc9a38649143e1a8c5368a7b14e60d1c734929680eb01540e34073a68e287c26484c514e5016682e805900aa29fa02cca1f066e01cc0fa898300b2287c1a39297100a44d403a8a7b143e1a8c01c8649066a29ac335866914ee130436185ad0b5e29cc266842d14ea52241ed9269100101d601c8649143e25340db854100aa29b45398a71068e4a5c2628805066a41dc535893b0cd629da039c073143e0354094810100e904a6386894d0a82083401c84df09e205d40bc849b1d7635b45bc80610d2204a206ac0730e1a435c10684df08ee120c0af94d10e0e01d650f807501aa0d1c94b910f28b501ce039836b041a274406a8a1f02be44fc1ad914903860c7419b8a6a838740041a488bc81ab035450f4073943e0dac10689d106360d1c9049296807300e403a859900aa260c9a394fb00e500e650f81c9007206c445e403988ae072401c943b03ea070c18d918d16223f5c51f41d5866a29aa0e4c039287607d40e1831b143e0d1419b83730f2a49840e3d05d14fd070e50f80d50307057c50f8101866e0cd48cc8a6a81ab0cdc53640b79c5a48e203aca1f066e21da01cc03900aa016201cc05500ea02a44c1805508ae29fc01c807500aa28fc50f80a9256e43dc3518b6d066a3b4c0be849301ae0364422884114ee29ac53a8f2f05da52240f18a71005a122413083e3117e02ac1d6906b01a102a60dd92a280eb00e422b8035143e01d40dd816b066e04d450f898314f629fc51f84db0d4610b453a9489295229c4536867b066a055c5b6926117d63b4c53584930f4a035c0a58a77091212fc238925b14e501d601a80552a16166401a934700e729ec2188a7280b313fc5364055866e287a01cca1f02b606c40bc8175008201f419b815b02ea0cd40ad80390346210407c819b208205045354039825a060c4228841005900d63869256801f0d84957400d85ae0b543e54009806a003c0048031001a07f412b81f4806b00d402a847308ea1594006c073001a002401885a3039e11242258d4f0a3d00d60398d2d007100360078073001a01540048031039e02b413b81f5006a016431183f10896112484785910819016605682771bc63b3c0c78075015a12a4223849b0afe162c20483a3031a29ca01ac00f00e602b413b81f509360b1c01a800d03a61d2c3b58055001200c40e784a90892111c22680591bc63b3c76092a9016e063c2908dbb14ee02a4989805d005a011420595031d7101660078073015a09dc1638035001a074c3a5876b00aa00240188e85016e0a9c0fa83711b62073c224844d01524c4c02e8089005900e602a82c7001e01cc01a800d001200c40e987510e561d2485b8deb1daa063c8718dc304f609fc7238eb701aa3aaa006c07300aa388c0068e1d0c36372400780ad0202016413b818f14ca173c01c8a5d07de386a02cc07300aa388c0068e1d0c36)))) (q (q (ReplayFast.packedGroup 6 0x22849ed8141254e4f823eac6b506c6419c0c392628eaf095c79788ba8e730d6c04693a903f24644121873924491cb61998c628e170cdc69a456586ca206202cc16700b2039c8de94e10fa90dfe12b818a8683538486e41a98eae218442f83410352292a1a0c3410aca201c367875706821c2c56d843515b90d06396882906820dfc736472d92ba0d061a08829297a0dfe3ab88070d9e06f421b8ada86831d5c56f912515c22b7440386cf0b5e13140dc837f15b610a4568930f153a1cb4545843b0682250455d49498d0e0c3a4a2d3890d8e4fa24a0c08f276524fe21a842f19f91d5e40386cf0eae233c21b8828920f057c1a69148918b055c17b834b0cf6131c3a182cf05aa46823abd0d30ead0dfe388837e90e716bc3964757a24a1d5c462887308de34d2439d1250eae2314237835110e62d5a462c35111891d5e0af834d22923cc40de875691ef05740bc48c5837a230e5ab88731a690cc683e83310a3d0d060a38340917f107420f8d32917b004464548bb83ba22849f348af81f24202232c4d50cca119473e48779a0233fc45c8c86900f44144034873994222e469b480787ce02bc56d88070eae22ec60747578eae318a403c9a707ce02bc56d835116ae34d48928d37117232843efd3cf181d1dc61aa89908eaf0ce469a474981d2066a317c49f095e10122e5d48f0b9502be27386cf015e1d5c54e8771155a0d6c0af94a90d0645245308313061e2a2c18e82bd1ece18bc56e82990e92070486f934305122b449db90050bd62b823a4c62f02be0d6c8a48683061e0af415f83130406217c43080c12372453c0bb804d0e924e6c38986b5276e4f2c13e87fd14ed18be0af835b22922a2c3178aac8ee302bc3b886ce8eaf1d5c525818502b6411c1b081ab105203e42158ad08eaf1d5c3b887df15ba201c570945d08522b42403caad15ba0d1427386d724c21e548ef843b14c22aec046858d04920f540f8847f19521a7434d83170e26199454547df81821dc4556885f10c20ec42488ae115a218bc5458f2f23a246e456f86a308463b4c55d80d70b0e047c1ea80c721d11dc64678757905210ac56883db087a2aec891844115b918be19a91d115bd117e22f822a815f02bc31787570ee21f7c894835b02be139ca548683229216541898289276e201c389939a900f53a423147df8ee213bc36787df23a21e6a3efc6cf187647443ef477196721dc43c4479183f2464404682bd215e50d491240c181820f7c0c480df28ad172e341870121ae172a3abc6cf015e18bc27387570f22201c8c6904706c2437c41480f910ed201e59c878d0c962c223c8c757100e21cc3c8879a90ef11042158d2290e7411c414844119b5201e3c48b388b8f0cdc0d945bb8b76171a3d1c08904851e46a74883e8eaf12f427386cf23a21e443c6818502b64634823836121be20a407c819b0f363cbc3ab9219085633dc4a589f1001d1d5e1d887a30f861e648238829066e32941a3945b176a1d5c0d9479189ce2ce48c6904706c2437c41480f90856333a3b5c64913991b06a448d228c5f02bc367862f0d820d6c0af819309ce523c3419149061e0c4c15e82031ece07043b5879109c61ad49db893128ba09f4931832d29c212b43f347fd8192175413847b18a7225623c8c33318d22f7c633476b82be52a445884628b97390c2e546c189ce064c0af835b22921a0c18782bd1ece070461d87df1162062a2e5c4d50e02522c360928307ba172a317c6cf015e18bc3c887b107621dac1a287fc8f6351fc42187b10ffb0cdc40347b18f6205fc25e87e30ffa095c2e7827327d20324414833728b62ed2421cca717be32923d8c17f066631a45b68c668f23473c26a91d10f22199432590590ba216fc25e88c3118a30545ed8463233e482c87a848b17f11e463d8882911621e423f6c33318c91ec619987b08f2346c45e5462f8d9e31f448e891b02fe18bc3f684570cfe51cc302860f199e10ac414879122de1a6c4dc85330eda062a317c62f239e337a317c4bd0cf6482c791848b0bca32e4317943319b617ac667483f86662f2a403c17f097a1f8c6528d3923be2ed4220843b085220a467f92411a491ff696281b28b97172c26a914d29b2100a3f6cc7d19be2db466e47e998161d6442e47df86661f7619c8cdc815f02bc36747db867206ca3dbc5e52669106620c819a8e730134a0240af815e0d340af914913220af47b38739037220a40af834d22922fbc2208d390672319239cd153052902be89290d3015e34f488a8d3b0e723cbc4b189650876340422084291052349ca5883db1bba03945be4739a24a1ce2057c351222a02bc5ac88cf0fb502be88a90d306d61edc1a780af26821f6e22088288f931f2430686070fb3147c2ea93ac8f9350ac86282928f8f032ca0047b7897a19ec90588b91e46122c69c85e50bd633fca198d248f63110463247a3866e34f23cdc333066e319a3c8d3f319b91e3619b8b5a8f130ccc58d425b8b86096c1394771a79e2c223b7c67f0de11db606492f88ed70cdc65247578b9e4fa23a8cb5b209633723a7c48124b91d264588a768e730ce463446cf958e1d3c3a48d150d9e2b1c19c87388e932fbc367cc0119221d24662875118a21d5c12b834f26160c9c35787050d9e53f4833475184ae0d3ca6793bb05520d3c3a88d1720a2345435183511692) (ReplayFast.packedGroup 6 0x64409a92b705ce0aa418081f11e461e8c2f2802d013e0a42089c33710c2016c1388a250e8a044c8c5897d12f610b41998c3118c21a0c0af843918ae5234399497d866610b463094890e6710fc625411384e2016c43083370e8a28948c58f2f022625ec911805504ae1ccc21c8c968e6710b464f890b121219dc39980f10f8e00b2399c42d193e41b4399497b853a19ec4bd842d178e3c8c18d85e5175e25f421c8ba892fb11141ed943308222e841d68489015125ee33d834715f6477c216879516aa456436f85e512f610e45a7497ba86625ea089d3a9022610b464f94890e6710fc6464113853a130c33d805504ae077413680ad085a25f40bf92611e461ccc39d85e5032204d417382a9126a07c4121829100e2044a4becb55291225ee21f8b468e8b2bbc512918b24462d9c659904b0e821cf40d98745177e095c0bf8f2f12fa25ec26181dd04da02b40c88135256e2c4c68f87c71ac52c4e21084311a6252246824a25915628ec8c589ad144a488c4f94ae1a3ee0b9a512c349088a19ec9308f230f2a17942f591df144a26fca448a11091202a421883ad2466286a53ec33318e122ae19989e290c309c4227836b0e26218434191ab14a614d40af918890c309c402d833715c22c4c69f897512e60d6451b904310c20d1c19987c314fa31c43cc818502b63cbca2d88ab177908e682187bb20ee121c11c4b1395c209c402d833716262c6c2208b1284731f2c11c8c10969306141b0906496370a741b58713163607047d04b1b885a2c246954b13946627cc24390431dea0d1c33d87b9135a45649748a25161303e44814ae1866e2b82577c33318e92b861388d4500b628ec2208d4295b727bc45c89a895a327d482589ae91571eb4007487595f60c6c5984745853221d202dc44f15a2016c0dd873186b608060af868322921d1205ac201048902a633d84db05ee055c67c405b866e09c4568889b15b602a41b78caf16620d249a38c9712120d640dd80fd1e5e2b845c5829900aa095c7c4805b0bca17ac5898c9e80b73e547ce828b050e3cdc7be809d25a2016c3b28731016902a65688271066e2b6c44d867b068e06ec2618aef06663c8c2f288ab12e631c4797803904ae02a45de831b178e32a40f8820f04320a447ba8eeb00861ed2455c67b1e461794930873b0f2a05fc1a381bb0bd6477c01c8257161222ac5c18baf1e5e2c4e07587091d512c2604692a302f204d40ac8191015a047403a938303be1ed2577ccaf03762d8c44b8055129602a457d829906363e4a570c75700712b6e44d8cb31a8a25ec6578b6706660d148258c7521161e548ef803901522efa568c271066e06cc199836b0e26113c12b8ad106b645ac5634ad18366095c1b5871301fa2b4456d90430f721f0c8458799208e2b840bf904b228e0d2423683591862242448585eb032e1d5c0aa8b8b29920a647fd4ae195a22c8453e8b311132225c1a391df0eae2bea56dcc6d195634fc4b5896d068e411c5af92610f2a1d5c8ef8bb895a332cc6a190430f72422c825904716cd2b1e341815f27360c3a54ecc6f12b230ca430c17f068a4bfc4304a7d96ba0d645b28b6314970d1c9b44a238baa4d9a191c27704de02b4191915d032127469f89334937b412c1ac47ad828e1eb2400c4cd100126d682493e8934f00fca6680ce92bb2ff44a8445b898650fc22d8139163923d6137871904e52066137939d04e509c61d8905d04e1201e307819b22e10d9618d8317170109c6138836506d607041b1836c8ffb1034a72869b03fa45ba1b2c36506d62064302c67f11e909c613886050ffa2774403495582fe25624a0d2190f72422c82588b586662c7a403c6b5090e19fc27184c324420d8ca3986f30c1e48640cd87b921162554825835902be523c8868313057a0afc101827d22e2498c1968083095a05dc3f38135009e16043e5864922591ff670889dd23aa0d6424384c324321ee4845904b12811816138867f24421bcc430436f866630c20d1c4a1034509c63d3836f13ba19fc26186f306660cdc0d98807090e48643dc908b0c0a1ad44a593c911d6239c825836304ae30c40af8313057a0afc18a820304e1181619b81b313ba19fc27187fd116a412c484890b0eae1ad41b1845704ae18141b6832d022e12b4a68828c916b19fca39860f08522d52403c33703662774199885f16be25ac403895d10eb0c6c5e346058cfe51cc307819b0c0a115c43a916f1d6a1a6c8b88581139210ec5eb487583a24f4c45a47fd86d24434159867f02be0c4c10184e31c5e523c95387fd028e0b7c6cd47fd86d2443415a82b30cfe057c189820309c638bca47911b02ee020c08c91b90dde09648b882718cfe1ec4953827086df1e9c14c86f30ffa2774199833706de21d442f894b297630c23fec67f28e6183c0cd83630d6a057c879948f221a0c4c0fa82bd057e080c13e92a727961ec4138c7fd04e24b7c6ad487586c61ad44ee895d03a23d3c43a93d302fa231c97f88b493232cb458989631661259657b8afb15e2258e09c864e92bb19fca39860f0336181422b916f1d6a1a6c8b8840d0f6214cc98481f490eb07449e9887492b30d1497f495596c60ce458f494b86660cdc5904941866e2d8a450c33716bd218619b8d3e90bf0ccc19b8c6c900f31b49e78caa8aff17242bf8638815307740dd80a9011a)) (q (ReplayFast.packedGroup 6 0x171c48180f306c23cbc0ad84e525d6095c5a493fd057212ac8209399028e079c2f38d4f0bb51cbe797818502b616243d690b9001d1c7e25380548d9325342a0465186d639d4380866524ae118a2f3c25703ce09ba074c0e9120917460bb81c10106023408d91b904ba51b206ec0dd120916fe341882a81bb1d2406e41d38cf63c8a058c23d0cca135482c85d1209a16fc8cf85790d3502662ae85a680b7016c276809900b609c41b580b101fa179c0e981c10986113c398833306b231ac243894083a7074c2f3c3030bce1994261922306b21944243920b161a273421b8b4c8ca30d1c5ae8c1724c2055c4e687951a32516c263938b176d179e6a08b6520861ee4845904b05f3488c1ac41d3a9d24802058c09900b609c426180b10666074c6358bcf090e410c4be825712821ee458f835924de11b41ad90a483a7026402d827101620c0c33283330d76130c797922306b219ec1a381d3090e410c90587b90f7626ac4488893111e2c343be915920ee095c3ab815522761b7c57c87b50d4a179418d829103e20be45bb82a90ef60bac38f81350f963044296865083a70d1c33d8f2f16ba28c44b48967182e3c8c12b875702aa17945db87b50636463c14840b19a8228e44bc897720861ee4845833318e6411c8e089bd16c9026602d84ed0d92026402d82710e661f14220844f06d603f40e08731053a130c4bd817f085a0ccc46e88df18ba30b433d9261178e3c8c39d831b06ca17942f380b1179a095c7c4903b0ec242340e98f7103be1ff409a8175256e12040ac872e8ffb1efc0c88c53015a50ba3e2d4e9120603e43e2833308562f223e2c33317991cce07e844f06d61ccc0e0873106662c8c0bf8a9c8e6753a48e6472fa0e200b2364c05b0cca0264138922306061cbc36484410cca488c39989cd0e8b10e4649473388822f72364c733088203f414e836b0382055436489cd0e722f1c18d8439174d1b264e682570d5e07cc6f093e926fe0db47d08df5064a1b2481e80ce8e7310e45a5473386d603f40e08f2f08c64f6c220867b118e2c2c46488bb1e461794996843f17f51cbe1b580fd06060704911829d0e661cbc7d04733888232b2397c29d0cca0c0c39789cd0e7211045b08733178e04d418d894517751ce61a2844116c11cce5b08d1b02ae131a397cb1112aa306a04cc05b09da02622f4c15b05e30d9c18783130566080ca1e4155828e1cca04cc05b01320ccc4be8271089e0dac0aa848705e207044f2899f1dea1cc44eb42f1a0861ee4845833312fa09c41b585e920960bc48a3846d0bca035c39784ff282a118a397cbc1116219be21a8c2685e330cc47688ef05e22f4a2f4c33315fa22c42b4c43516310bc6341815f06b60c3c18982bf057a080c10282f082ab0ccc4be836b13be31bc58e88dd11be2f341a488b118a605544b78b81185a0a64341815f06b639c41878e6f06260afc15e856304060bc682492a725f105562278739185a19ec79185eb20ea49042188c4681b7057403b8178813309c402d866f24461994199897d0d76130c1b58569090e410c3dc908b0132070406d817f0692451c77a919d0b0a179c2f48821103e1a940a891ff0471036e82187c30f321ee48ac86bb102a20444d0899d0cf60d1c89d91df0dbe1a9c35287451335026682187b92116016c332833312fa1aec22787fd02fe0d248a3948108da46742c286a502a2055404c8135031e0bb445b82f1213618744864099a0861eec83b8487098641cc3e58c11013214b406d86510f8a1cba3fed22300b60dac3fe8463116220b421a8b28905f03ac047925520c244dc2c083e10c1a26e2416d0430f861e641a391df086a2bd23fed223011a52e43fe88b10eae301c441842f11011ff682187b9090e25cc920843b160515a611e9223066625f42b489cf105e27bc4d4882d068e49843ca91df13764fa44da85c10d021ff22b4d2230cca3cbc0f9833312fa113c1b5888902fe0d2444584631162095c4b788fd11fe324c5c4829912ea326c07585690e761e945128135031e0bb4948890d254e05741784a25898612fc0c88c89015a023c08f4569993603ac5c482990692422c9378585033217940a88155299241841488ffb0062322483d84850ad21a4c7fc4975883e324a4b7c3490cf6498479187950bca17ac8ef8bab174e03ac8308431173d222e911808d2972222c3ab8de1258623fc15481f10cf6055c70f488b97ba22ec33d92411e462fec2f294470862300a444cb2d111622344448b0b0cf60d1c12b875715ee0a6418d91df1fee1e543be915922761b7c97486a70d4a17945a9903b01d61d84148877703e22dda337d223066625f44ba8a250cde410c3dc908b20962f8c4588435193119be4b78cad12e2306c337904b0eae422c5dd879523bd28965888b61116210d45a8497da08e53a418189c292f70ccc58e4975946a3edc568423d8d5e19f415c823c92e745644b98ef529022f624b9caff0cf60d1c9748b0691772f74604867b0bd63c8a430c08d297222ea181c90301f2066c07986af06c206147a7815b1e5e19948ee83028e8b17a49c4813504711cce0f382ec82272c5c58c405b90c2016c1388337022629f451b8d4523162d8c1a48f2f12e625d4261922306b20bdc3a0874321161cf43bf87950366095c180945b17790c060ab867b069205fc0ee8075015a) (q (ReplayFast.packedGroup 6 0x13fc2e58337066631d45c1835b06920a64805483f907e0ccc6398bdf18e120fe25e8333066e31d4618883f069223ec8ef8b82907f210c920883e90c3204443085cb8666172a430c8110cfe20ac199833728f2210e2148c60907f10ec62543a182920e82416c32725ce0cb2415c81110bd208661688b918dd207e1b493a7295e201a408c23906d619ac40888158cd6472c610867f0d3614dc250849f06c63d3c3f348118e261df68f5877c8fcf3ad43bbc80728e508e601a879b006a06fc91182390762230c0578777066e171c5ad896112be34f40e98f2f085e10742f2832310ee4184692477790862caa11cc3371a6a08e421a8d388e9f074445941bfa31606fa181c36101f21d3c20941bf806a1f9c0ad86af060606fc8f1814302921dda181d4e9060620fa3fec48321e91f9e82380350e161f9c19b8b090f8a22ac199842b18c11f9e385885f0f8b056c335814b18423cbc8e581770706127c0228777830a0d843bb470b90521c2c21b80ae8efb19ac0a58c21192a05dc998869e8ef74cc434d47779e9e4aba3a4c4470c12134483e94ea8e3f050c0a490408d4f1a048cf907d249d1a9622393ed216917ce2bb869a8ba31bcc35490788b970cdc638445b839a073c14643e189aa1bcc87c4271a2f6163a11cc0af1a69066612b8f2f10c1044e0cd87b480b72b84174403580b600d408983330e3e53ec4a6833718ae278c2a084331895044e138805b047200d4089845b0332451c82185e50f7211b406b85cb06660f822e5c701291e294c86b86570a9e17148f043e184e20d2482187b908da035c0bf91470bca4bfc02d8701006a4554613841d185210bc8308c2483330ccc22d870102260d24261844f06d6237446f85d10d06294c297948b0c9207cc62382bd1ece07042e58c531276106c3d28c5d211617cc1f087490331174646f88dd08b61c0408984c3185a412c3a0907722aa2f3462985cd25c61924330865712761a94623445b8226217c1998bdf069205fc97f836f291e410c3dc908b0b0a05441b588eb09fe171c17f8649225e04d488d944b0ba10bfea47868314a604f434d857b0ae218b428f825f11e907ce0af9196822707cc19b82ff12f61abc380820d089e0dac82187bb20ee118c2e68cb125c6257432486610cae44bc22d813910f6044c352c587293517b604783d483e707cc17f85ed06662bc22f6c701089e0dac3f592570c9217b40e092b1026a14c4897888d228517b638092570c921fac2418589011a42e41258177026a3aec89785cd111a124a17fc333164107ce35d896509fe1aec4c88a4b12f502a60e08bac806b09c411c805b03e60bfc911894d0a8253ec2dc8337006a02a44f98c8d0866325a054c349129a1504261867b2096055c3a08743211641dc3bf87950bda02a4a2d8433174102a64a6844519ea12240548427075a34343008933249117b65088a1b127228444df8a1b06364d4c49d42ff866e16e44a68b4f29f626b42a08433168d07ce911827100b608e40f985b909860cdc17f85ed090e451c77a90430bca27cc3dc842b08da327c06b9061255a32342178c968bdb0dac0e085b9066e25ac4b68cab146617b45dc831b052e3e4a2f6d04b0e861dfc3a0873d0b72171c19b8f2f0b1207741b6824504f20c0217fc05b0b7208e413885c7066e07cc1a48f2f089e1dec17f8487228e3bd482185e5121624243dc87fd211611b464b858501ae054420e8c9f185e3aa217fc34912d625b46558bb90cf6412c0ab831b0e861dfc17f825703e20c8c14885e51e450c8e07187b5254e079c96641f3a44616e4163836b03e60cdc2e38b31112a2d7c33d834720861ee43dd87c30efa456483b879922761b7c3e286a70d4a179457d887528b60dcc7d889ad04ae3ff481d87610eee2ddc0f882190522046478841f38b72130c2f68323066e171c5a781f3086e26b20f9d0430f7245642dc8b31068e19ec36f85e51132225c3dd9077090e3cbc0f9877b1022205434d86490f9610bc09a8b470fce485a40ac76d0c65204612b857b0ae218b43498e0b29a2179c466477b8b121dea191c4c30bda410c3e187990f761cf43dc91590b72113c1b583370b8e2cc42e7867b068e44ec36f84950bca1ff40e089ad28b62bec0ee832306d91ff62e7885d181618cc2c3909a8bdb16e445042718472016c13885ed0e3e17b42dc8701281a0ccc8aa8c59085e542462645b98d5e1c0433291ad222247c42bd91c50d9a12842dc89510b26467a2f6c733244617b44a694fb0a820cdc68f8a3b08663412318d19f26e100d61be80350cd219f42c4870d21ae42e4914854d033618c48b785bd007117b62f6817f066e350c4ac8cb28fcf494445b47c58fd6495c2418649272253dc0e081748ef7023470a476d8d0219f45f047578b9e1db23a4c0d7082917b619b8b668473016c2f6823886cb0d945c4831d18591cbe2a6838724ee066a2f6c1850d5e1c041b5836129d22c247a7819b2286118a11cd18b00b608e434184ef089e0d745638595057e056c189949d2252523c272934304f60a242f68695257a14ec31945ed9f8a1a6c3f3857b0c5a382a11cd04704e21cbc399885f066e22ac584836f20861f0c3cc87b922b2056c261867b068e0ccc89d945b0dbe23a463088e50d4e1a945c185ed084608e4625813527611cce19b8aee8e5f016c584819b0e5e) (ReplayFast.packedGroup 6 0xd941e846e9827212fa343c3db278915a683e85688b2b1a1c15f85948d83157499a46ab83e21eda059c0b3171d19b633693fa8d230d6c12b92eb20ce0afc824881916e919be1ad8790856705041599230801f06140074651828e4e3a2f7c5cf0c6517760ee8244874b0d1c9744173a4a60e940b945cba7ae048a2e3d3a9279e50ea2ddc5bb0805068e0d181828b8b4f3c1ac4569a1fa0cb22a8c553266915061a58ca8893300ec24c452f8b263aa2290c6b92785129e30c85ee81630e14058427f87e609fa17ac6b705e911f60d48aac88a34ff44fe4419a7fa498a0cec4db03390dbea5c946886cb0e0c98c433788fa28b2198c5dd0d9903fe96380ff020a2c3a192d03f27990c3e2b185da83ff0adc91841c98286512a0a6c3df22060e540a194be8163141c28c872e80ab0e141c38418806b00d4058814d0e1a1fdc02a41bfa3da20c202ac055094e0cdca7d8829129a1b3c2a0843319fd05360a681c90cce06fc34180b109be38bca47815f210a0d6c6c78313061e081410182bd20fa0c040ff814924c507fe2658dad02ee413c1e48094839306fc058814d09be1a0c34d84cb0392397c0af9085078e111c2ab858f21ee05240ff83a686170d6ca57830a83ff38bca47815f0d0604f43a490dd215a07fc1928310861704f41ad92cb0616081486e8330837f02c40a684cb037e197c1b2836f066e11443a68a7c88a31c0c53e436f8996197c228833706de0ccc3a68c3086df132c32f870306dd118e86e874888a30cdc82e84ed0fee132c32f83012096422c3ca8157068a05fc223833323be23ac4738c7513c62e0c50f87b3085a1a8463094890a421a5439a846318ae114491a452184ae111c87b8e5f02924eac231c67721ba1ca21b2c4ed0996197c4a543018376178a0dbc0912145053605884ed006a02c40a68055279e1e6a0a6c0b1037e00d41b5878d02fe4174a3f833700aa1e6c69c8ca50ea2257c4b08d3d1e5e1d0484587b30f021cf43ca848d23be2ed412b8300816306fc0db80b1029a198c269870106ca118c338852f06661482297c17f097a0d24a0c91608a43174447687cc88c719c419988790f990d96338833311ba1f320a6c333036e02c401a81bf029a1c0452986570d06435c3f5948f0ca2236c29785c5224e097c40c414d8ca205343c4916d066602bc1f38c2b18d23bd42458551086e31149558828829b194439640b1836e06fc01a80b1029a08f634191e30286523c0af9275009e0e0c357835b0626080c93141ef89a6198c341869b0392523c93a838323c620cc4e69059239215dc82440b1837e06dc01a80b1029a08f41b286630d5e07bc231835906662f044e6866e88c70d248f1814324ea013c1c181350cc6055c1998ef503a6122c2f2846311c22f3c62489cd18aa131c20e89e118be0386070906088c7198c35784d323c61b4c0e985e51dea122c199814324ea013c1c1836b0bd6110421a8463139a235c1f4932d189d118e290846313862f142c68dd283df1744a04817f097a478c93a804f0706198c269834506661f8c63988ed23be1b4c5e98b8527da17042eb81ef07d10d9645a86af0cc6134c19986d315fa175c2b4423d92f6502c0bf823d06ca0ccc616940f170108f635791e324ea0e0c33184d306661b4c46e8bcd27da17044e691c903df467c87a414d81621cb405784350fd902c691186711c2202c425e86bb015e08f40a6817f28fe1f8c0f78359129e2ecc4ad945b117e24fc414882f1a4508f605880af03de22fc360893e83df10d4057414d886a2d62058c6650d760dac47c81ef047a134c8f19275211207240a680b108c619941589059139a0ba42e083e9039615dc4dc40b1a3c60534332908909a6072493a857924e2171c46380b08b8f37841ba81d123d908f63ef81ef8ce2473c35d88f91a662d5c4ab8ca128fe34dc93081d30f2a17942f5823d23be34845d88c0f136a1a040fe8579286d06de0df803506d607bc0e081b70d56171c2e586910dd20cdc88d912b0292057c34183330856318499b94748dd3171c2e593bf0dd20ccc38546e98b8e252a348c5c70f35172e2e3885e86630ac4965835b039a0cc22e3d3cf0b8d06de0f781bf006a172c355894b10be0ccc19b879b11d6239c4f18c31087a312c348873303a610ac21b85e5036e3182348c67f0df21ba434882a28e1727945ef89e28d5707bc2e586ab06660cdc638844113c51aae2e5885e8d2321ec8b245cb837e0dac0f781c1006a1c2c11cc66b02963254610817b25621dea0f7c2390b9607bc341815f291e218443a835b0d560db20f7c5cb107e08e4408888303de0ccc19b85c711d630c447382570eda074c3f9867d0d021a442bd85870a3e153483e887683df20fc44185cb047220440f78333066e171c42f8c310fd23bd462b841d091631849558c4a9107172c40883b10e6507be0468589049652e412488750d3607f432c854d0b2641f428f826303de2f8431941efa15619e40f7487b8cce15ec34b48778b56521c24e91f922f91aae0af835b06260c3c10286aa90c3066c27088848d57057c15e82bf10c21aaa43ac66728ed1aae2a686aa90c304643da8843829205da41fc1bf1022252a415c25713a1208619c8820902308e433585cb02963254610922f0bdb023c2c391d70bd91df6335877c8b9706fc1b588111056252c4308713107e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ba02ac0b70e0a204c4678055035212f43ed81390f96003432482d1113a1a647b2929920411f6e3829125090e279490589c713ad02de4099125119e06a424384bd016e1f6c19c8a3b24160a544f947db816e204c89288cf00aa06a424384bd13ca482c14a89d6816f06a44099125119e015424384bd016e04e419c90730f9628ec056864924161f6c4f98257069a1a0c985832700ea057c27f869b057a304c49b8176816f06a440990430f724564845817f224a233c02a8487097a27944f1881b103a27849058429016e275c4e189db06861a0c12b832702be13fc28788170d3623d42998b730b1e12b43d54817a57a14ec40c48138352015405888cf133e04e44098817067226b4382834f0f96192436691a50d32529c41f919e913b1c144a5483585ae4bd2411c14723b605ea3e4c0f711a1015688a88cf224a06a424384bd11fa05fc821805510461f2441a89f514764bfc382889c906b3bd43ba89f290470d649058a388f9306a424388cf11fa449425e904300aa1f244fa81572486035c0bf92ff068620d43dd907700b6208c50e89d5299e095c15c828d0526157c4a7860722de147c4e481e9015a50c4176494f883a289a411c1a9090e233c47e9125097a410c02a87c913ea055c92180d702fe4bfc1a188351e5e1eec83b805b13aa533c12b82b9051a0a4c3e3855f14464fa4137825905be01ac03081768f9323f425e84872086015479787bb20ee016c77a89c5299e095c15c87c9086a27a23e4c4871dea410c4e287b922b205fc84580b70686208c3e384290f9227aa02ac7bb20ee016c02a48fd8162253c4d687758cca23f473e870520a2469481284d50ee9253e89280b1135e204c40b89ab090e12f43518f2f120e268433d834f24321ee43dd9159226a215493689a50bca267447cc257052603dc078802d0bcf179c3fa88f880ab0d3c90393cf22d6081413e924d04f6098c02a916e80b707440e5805a929751645294365876637741b249498672332a486c6050ac902c61a88035121a02c41b093fc91a30eec468494386863a321f1c7b105d902c61f180b106a200d4584894306722c241a880351281250e2158cd4928310ac61c43e381620d4401a904713b20dfe19c8a02816302c44a040ef8b0e44dc045807f005a03bc1f1925481630d440ad80351e5e02c4007814702ee010c01f837f243925064a1894106a200d42208c3f128b0ce4673494386a2139c01a815b12823cbc48188fb028e05dc0458f62928300d41a8904714022c2449fc42913f516ee0a592dc829b13441ca917b029a19642dd45e989ca38bc45d82b302b60d9c2f488fb287a11fc03f942c9277052c3358c21192a48ba441c441110524e62158cd2926f53743ac804d26391f6e3ed89c2926712c42508f771006100a490c25d07452436a74818a92170ad44a447e382361f8a0a6c38702991ece07e87b2921300d4552490583624a3247ec70522211e4633e87908163147405846a788ea1a9a249c70109251ac6a5786b088cb1c1423246ef80aa1bba0a6c3a1029901661b3805891f703e40cd904091f3079c176804704d923be35c8a6e91db19c466d448d86921232432c865006a2482475cc7f006a2a7a22fc45f1af616ca474c55f0c6d239e59d8035149912363ca88fb21164564247848d1c952396675803515d9237601a8a4e91b703ac83048d78cd22f523f3c67f0eee196c3f348cd88a63e5a461c1fd048d22fe11882171f0122ee0af89f0916b0cd454248b3a62a3ca2346c68302be13fc1ad868d062522c656b803519a922ae673803515d1228659f803514a1226607891008f1347bc7128788912f36f414947b582824a520cac1570329096622d82590059172e3da85ca912b132c32f4857922600d442b4891934600d44bf488f966600d4522488b93ee00d44c5419d8cf60672444cb3f0696320a290c8b913cd076e22b836303b651cc415868514461484511851f03c24ef2442c109021e3b62086c10d1e3104ce15d8132910710d44fc487b84ce42422f0c53f04d61782068d04901a1218e1de8a3090bf217c217841d196d06060c0886290f34b748b74647a3da191c8244181806a247a0b0c161030120f601a883c90ef05b42ab485f9976106c66843318cae0cc2068d321209a034241fc53b25491e4e1ab92b6894f1e4c253483182364bba417c0a304ca4aea408c6a925e51fce4ca80351401041608293508fdb010c9ab47e3813e01748b49315033e53bc07d46d5893e1b52199cc5515960ccc66447df894248f23e8cb97006a29923e7cce1006a2b8a3dbc3f721dd1ece21f89368f3705bc24247918cb21a623c6c1cb22de4e720d5c4e51d8905960b281aa8f13058c188454b81f6152c85e41a38362068a3a5cb790129152e03280fa8a4b0efc1d3422787de0f0c55b421594e6107453a41f7930210dc52e4001844e14942a582150f9e1f4485b874b03ee000481b47518ea21dee21b8942877b0ef450c40bd806e0fcc13f909501791d463a88435141d1d4650c843b140d1d3621c84311315068e0ad81a28e9310c450b47418376023c9f1473f84323f3a346c73f1d59143e346850e8e6b0f6c9fa91c28e6704bc98d467384ae0d6ca03935f040a1a4212cc2590ce60a4a355c1d30d5624d2397cadb14651cb686e802d20fa4d62385c34b0f650c96223832486cb) (ReplayFast.packedGroup 6 0xd44234655907a2292327c8a3006a20ea1d3c4d30d8e175c1d391768c2b2bcc01a8a3c869b405480d862520610a5614a90110c2a404a14ac61f0c32405a11bc61d0c4640ba0e4c14923c501565f78055000606ca02ad1e500a901c6089829280ab1aec0e480550006260c0af81c90352410c3de875b0d760154001834d120e29ac3278135001a0b6414a8683295229ec189817703ea0a6c0f88071046d19467c982331dd5031e22384d1018e4f1a0e4d1630ca2241c0018655069a1a0c0af831304061164287886109fe0724a5780030672199c34d82712011199e333851f20fa098c98584190d5705249dc465586722f3a328c00323ca1942138c60904e119464c1844114f518fe0c4825d0ca5179e89081430c7d06de1ca81b68007233c001411381d6044a2c1c17f27c915a625d878681c3164c070401b80361d445068749146115462bc946685933d6c16982d505923d32001d0d30005078e8f6930c80e71d64988935722ed006e3bd87b31a0610cc68c4003800601cc0f1801a874714342bc868128a50d5632a86ff1ec9020604092b2867741f486e802d06560b0c2b4420780fa23da0f1c68303f20d549ca400380360d3c97582b917e21c94a5e800303c60cec95b93890d1e1a543348e150bba05bc0fe820686772fc4a5e81e3069e4bac15c872503ba000c0b8816b258638545f481fd0b061a4c103d2bf21ba15a2039d115224a006ca5e834f0e4a01ca0e3c2ed025e0ba2039d2eb04ae517c409807307460b14259850d0a32081c20c81c704de09b4065935c840f144c28687c903f6184499a4073805636fc9758257002a061c0ac812f058601cc47781770ad2467c360879a838f4ff40f081df0e59006e19d9115297a06f4a5e8551035e081c89281c700351546103898114ca1104531446188722b3207bc0f101ee0512103d10506a2081a1bcc68128c9081e103833b938e1c3c32842078bce071c892834f0e4a4bac1bc82a911c6081c6a18b5f0d5632aa103c72f0fb63cbc1038461111a2d7419d873888c3118445c88ff06b20cec3a2420784ae1a04103901f0d3615642a8420784ae09bc136936f0186032c41582070aa608aa230cd4112e20cec21c8d1a86774bac15c8f2f04ae1f1c51187d904b60cec137850311de0ea449941c780ea0d3c38e8379038e1182397c72f1469179e2f3835506f2179c328c35502be1a0c18982030ca2143ca5e81af295e4f3c12b82bf1b7e071c40b8e2f0d3623d42998a2316e6163c99d84ad03121eac07d94148bcf441488a94bd035e449447c85e7149a110452745e7a24a23e42f38ae508822ba22f3c34f04ae0c9c154912511f2179c54f8ae7126a1a8c0f893a11da5179e1a78257064e0aa489288fd120207c449a85e692031a8c14680d71da6179a47ec44115d523e6a5e81af12fe265c4c38993133244c41a781a911c71c7423046a58d4a2b8a470c43914b9234635a90dd0659227610f8f7c912744049774881890205e242ac43514b9207601280170396073c9c180cf0b9e09ba40dc4b1094210141358402864703ac0cd83228e7f207440d8fdd0e7d20ae12b882b266a4dbc3e382069043517c149828d0abe36aca68801d2965207640d8efd041e3c1240dcf0d1fba3f52409c189004624823fec15706964b244d847db8672208458e401b97762bdc5c48a6311722ee2009c0270036004c01187da8d4b2b54215899488c336fc12b930b064e1ff41718643267e040440c8461030e09b41ff86a48ffb4c2c8bb917d0eb2013c93e826d102609ba0e3d1e502be4ff46df82570a1e4c2c19382bf038e407c40c826d0a764b547178a231eee2dca0e3c25723ca45dc8be83830eb2013c136826f038e3ddc35246c183fa1b023b8c14b0cd624ec3b887fd27611dc6176877105d51c761a7871c90270ffc7bb47f59de21afc77747dba7fa27b23b8c2df25411b662ce86108ca3057c3b8427784ee09cc0f490fc85f71a6448086cc80eb434c02ad11503520bec09c82c700aa121c25e89630366194403a9072838f0d3c09e815f0a1e288a03ac0ad04ae01d4139853f069e4c2c19391250db2071c2208d44838f03f490581c68db313fc0af82bd03da24dc6ca465183520bec02a896301621b6217dd115224a06a424384bd00aa0bec328834f01fa02c44098bcf11c6238463982571b7e482c1938359057e057c27f86830a1e205c34d88f50a66288c5b9858f267612b40c494150f56152a328c2fb0162204c58f42fba24a44543ed82fb0ca2204c6a247db80aa02c417d86d988822d8a17dd115224a0bec02a80fd0352121c05884bd24321eec83b805b120e1b641a7881306b225e460f815704ae533c92182b901ae2ffc14682930abe181c3ec84371a391b6617d86518352015425e8487120e482c2f3c44106b10bee02a80b105f611045b2433b84de09cc16f80c3067600b217dc9070d4606a424384bd24321eec89a90770f724564058865110260d6433d86d90bca224c1a7805b1e5e2c3417d94bd04ae4cd414985e700ce1f6c3fa4813888201523fac2571e5e4cd403385e7005a301c92c47db813e106464e84ab1b4249449cc465180aa06a424384bd24321ee48ac87bb226a41dc02d843d0fb5078e0f18651011235723edc6a3069e3cbc05884bd164e2d14440867b10aa1b645818b430bca23e205bc2ed0fea)) (q (ReplayFast.packedGroup 6 0x95e001833111a6072c0e8892f00060cc4151949102ae213c46981810a36142413a8257123619d40dd81390e062094263905b122509d60018331109e234c33182748663060400186670dfe000c33381cb03a21c0c7ab8feb0cc614c2151c1cf03a20d0c19341818006060213ac339124d09ce9c1803884df09bc01c42578a36142489c8674842b000c33341b9939a00e20d9c035000630fa0cdc003187e00d454740cd893e4c02015c00d039e4ae2013c157068a121c1a94021801a1b3441f84cf0aa90066a748038801b226c001800d0032008401a833510d9008600c800d109a214200cc00d019a066c2708e2f0706006441388f310a223544948c21123a008443280b110fe44c4496851d0a0e1f9a010c38d0f0a245421c8924803300340668035101e21b44248019071a1e1442c843910d1006601580350042006401383831842453c0cd84e11c5e212c28e850710ca410c0dc87b9107249843f38870801b033489c838324ea066c2708e2f10ca0854006803510fe23cc48e81b3253e066a006c0cd2272085443286bb0336138471780190056009c010880f1096214441c88d9068a4834438867f0dea3844434800d10910856584819a819b066c58480cc83730064013802103361384717802b0162212c4a98871068e0e0c97e8335090e06e4610914e819b0334001c0030071033606681c08367483449640cd819a06ca0fac1bd03ab095c01c41b38366066c28a85070a9e164c2768601050617640dec273007106ce1c183871901033600c8027019a14640cd84e11c5e00ac0d982c503360e1c1c291a325d506ce0cd8b090032009c0668003019e1384224851d070a141c3f3864b03660704731905b20d648cc1358289037a1a4c34a848502d60bb20dec0030bba08ac32a41b38032009c0668003019e066c1c6856d09c238bc3898fb11f42469c0d9887f11e624b445c89288373237c058884883672144407829d10d106be1349226833b09d401c418b87ba42cc201413f8fce045633483e281d30d6c8b5400d890e12dc90c87c30f320a74006837280eb179446d40598c1a48ca02acfdf05b6409a01cc03900aa01d45e680e91836231c09f838300b200d40c581f517ba0d44585817f022a06e45b689cf036611942dc8c030872305a08ac03900aa03a460d8075179a016401a819d031501d601c805501d2306c02c803503160b1c08a9195035d01560de8059006a062c03a91950366449402a41bd80b200d40c5877100e904fe02c80350316449401c8059006a062c09f8075183606f408a81af97de00e402c8035031601d45ee8bcd0e0a4504357872d00b204e401a818b0e0a00e403a88c7119206bc0dc8b0b139e055c1a584c71806454c26a932706621b448c9904d0e360d3c50541bd8072016401a818b027e01d460d81d5035e2c2c0de81f580b200d4483818a83ab04fc02c8035031601d401c8c1b033b0d4401c8059006a062c585819d037b2f7445c81b30b721dd20cec059006a4c3c0c5413f8ee2016493a81b3022a00d40c5805580aa0ce40588afd17a622e45e04115836600e4939805881d3016401a91250315016602c8343027e444c0748a7f00b204fc1a3834914da44f451f40e980b203a40d981bd147e04540c5834514da057c75281d4822b01641a19341027d03a6850805980b2449402c82a314e203a40d9870503e903a610a8a790976067439682a314e229fc02c805514da04540748a7b027e211442085e70472014c51f8a6b10e629ca0cec2a314e2016410a8a7900aa29b453f8115027e12dc243819d147e023c8dd817b090204d40fa8705036626c4945880483eb045402c813f011e4a3c0bd91bb042a29e402a8b0106f247ac0fa8ebb08bd0a8e10a8a7901d210ec53d4215822a11bc02c419d822a53cc09f4115827e06e402c40e980b204fc0dc8e6d00b301640ce8a7880b3062c08a81b3054629fc0748a75042a016424387450e5901662118a710d4604fc422884125fa4f0453687b922b21b74207805908da28fa074c18b022a06cc151837b072e4f043dc8a7f027e03a439c8a3f14d60d043b8872c872f04fc24592ab14e10dee09f8a7b086a10ec53991b714e10a8e0c5867f054651e453a43538fca477a151c6b5022a06cc4228841084610a45388a7b1b660a8c2fb85f122de075208ac841022a29ec1a985fd118208521a9c8451082045453d922b0e5a0d4c8e8821486a7410c3dc8a7f027e0d043448a3e8683451c23685e501ae4184a228a71085e29ca08ac13f108a2104214843508760d4c53a8a7314e228fc26a83db0d96479c07281150bca1cb41a08397228e180c53f4353827e10a421a843b14ea29cc5b78a70837b277409fc03914f204fc4c18437087a29cc5388441287229ea01cc03917e504fe3a4813f033b00e40c5413f8e922a843a48a75130606f41a98599075e28fc06c8a7f0b3228fc1b5871122660dec3978a6d027e12240ab819c837b06f43a4ca751396260a3a2ca75108210ac21182151306014c538473983160cd40d9472f8352062a396c1a9031600d453b42378c4a08da392c03506d622ac19a8a8e8dff00d419a886a862b24c40af86a90dfe0c5238eccc7006a2b22336c03515890c560af89310d5219b435484d310660c549f686d28e1f134c9cf46ff8a36142418a46c1924600d4433466791a6) (q (ReplayFast.packedGroup 6 0xe2377c6ef0071146628c80388ee3378401c44f989f200e23b5c7c100711d2683380388e1741a401c43bd877a00e22e1c5c3007117062e0803884d709ac01c41df83be00e20f3c1e700710996132803884d309a401c40cb819600e2133c2670071097e12f80388187030c01c41dd83ba00e22dec5bd0071173e2e780388bab175401c45d38ba600e20f0c1e1007117262e4803883d307a401c426d84da00e205fc0bf00710316062803884bb097401c46fba2a2293a0d9c4cd22b619cc35180350d821cbc1a480731e5e488c1ac92611da61e5406c945b15aa299401c87c90e0a32720c1c76d06f2000c5588749115606cc33988ab0d462ac426686fb03061c2c59e46fb8ce622ac3518ab10df61c2e0bf870b05f11d6e0ea832686eb0dd401c45d78bae00e23a4c3790eda171601c870319610de6001876d06f213b445544bf8032293a1bcc76d06f212fc01a918b149d12fe3b68003156206cc59e86c103621bec15092d70346051c47d4379800611543398379006a2b2c25f80390ce6171401a83490d464984769879501b2516c56a8a65291210cc55f4379956205fc0d9803916da17120f1d1ab14a60de429a865703c5172e0f180388b07081425d4455800611543f9430b85d20bac3d8804d061511563b68003165e06ec45586c108aa2ac40d992d701ba036c59e858306b244ac04185cb0071160e67481bb069626c440491170b0600e406b85190241115659788ab006a2bac22a84bf866a066a22acb2f11564d1c01a8acb0376225456e8455026a051c3a08abf097e1e948ac8ebf05f1115601a86c101ba293c262911b254605ec1ac87d1011e3afc18d8abf100a1ff41c5848920ee0aa482a84548193032401c47178e2e202436f427784ee00e2339cce9006a2baa1d3c34725f50cce1ad841903df0d6c9b24073800601cc38188ab036607ba039c003033601cc37988ab067207be3928ab080e7000c3e780290df61c4c01c82fd06662ac4575807315ba121c82184b70f72482c236835901ae19ca039c66309a6478c0a486fb00062ac40cd80290d5e07bc82c870f06b20e9c2e083170bce0e4c87a82a900e624ba199c02900061bec01a8ce90d5e0ccc66d81ef23c605240a184d30cc61c3c1ac86d306ea074c1d38cc90bca03849824333806a12f4357819b090e410c09c90730f761f2c83b864918220dd41f78cc885fb00e43e7819b032607043f98749006a33a417e8cdb027210dc3e5876b19910bf635787cf033607bc331835906ea0bf4199474995622bac39687b924c20d640f787308df71d2437d875b0ea202c43b6c0030f9d1d6e8c5875a83670ce40d9475b8df61d460018b3c8e931bec3a2c00315611bee01a872f15d6293c1b589dd0df62432397c72f006a4634527473982b61eb40ba8207028223ec39aca2b00591cbe36b803506d6293c0d880190e251cb601a9043086e10f456e8acb23ce2afa38fc5e70d351c562d483ae818f1a0c0b18312801b003406341e3801a078a19dc00d067509de00682768e23003499240f7801a03da382c00d29b503d600680f4829b00340a640ef801a03ba17dc00d05f50bc600682f08dff00343c441db801a076a2e5c00d0b95096600682588c8f003432340d1801a034237ac00d10f11bae006878c8d63003439a41ab801a06aa0b2c00d02c918c600686308ce700343394691801a1a42337c00d0cdd0c2e006830a837f00340df4463801a118a353c00d0e3d1a26006943c8ccf00343b64655801a288a17fc00d05fd066600681988c07003435345fd801a1f522fbc00d26e117c600687148927003424945e7801a467a007c00d001d17760068910826f003409b45cd801a1ac22ccc00d17c111460068450866f003419b4593801a1baa2bec00d23b115b600694e48833003420c4555801a26e22a7c00d293514c600694be8a3f00342be451d801a2daa28cc00d254d058e0068162881b003420640a7801a029a28ac00d21b9141e0069288898f00348f644bb801a45ba237c00d22310516006814488cb00348cd4449801a461a207c00d20f90f8e006907e877b003482443af801a147a016c00d00590eae00684d1088e4fda1c0c40b06ee0b8c1c04249811a09221cbc00d11a10e1e29b80cc833b07540ce437b86f60b721c2cb35006a291a1c1c3bf0b1d0dee0b5837680ab015416b82d31fcd0dbea118cbb19a210946704353806a0dfa18cc35314b20c6454a4353863a0c5c52b4351a89a3d8c4ff434188ea11ec87842579ce60eac6e8421584ae08541a08421085634621a0c86304af288412b8429085a285a12bca211426110468442159a520ef421b8d0a805300a40018257042a249a151c6cd04eb173401c42578052000ca4788f111a6095c0e581d1109e02c443e81570546246c2438341125630341a1827512790d06427848701623bd443e42a3800600a446981cb03a2198c497421591a60ce4427402980521bfc10a42758c9224ba014c3410006199c19a8029006a21aa014c275054600d4433803504ae000c0148017004a007c43788370d5e0d44425800d0052005c00f835b08310d460068349091a00d428d8517039611048ef880d0c9e02341b74275839e074413a434fa7a600e21a0c1cf03960cc696d803885470d8c9fe425780060cc446981cf03a2213c12b887d0672249c13ac1850ca5) (ReplayFast.packedGroup 6 0x2a14546814d03364d1c2188a8688d700d42768a8c829b00d40a68a8d09d200d43648a85129a10cc543414d806a2a4c38f803514820d2401488610f72410c545814d0efe035c23487cd152111a69e0846908d6492a0a6d043151618042fd8a8908461074542814d150d1dfe01a88610f72218c3bf803520862a2c01493c109162a148308a89085610744c2886580a62a1a431c03510c21ee48218a8b00521f3454893c109162a142c3863690c300d438f8a4124c211b49378a8110bb035c2f287888eff1c0454843a58cf60e9238fc035208e2c248c58985151210ac546451b8a361dfa063d4af018d07be3a7871e80431c0c010414d8b76053205ac579016905a60b481ee80b7016c0144859822e541a01ec03d27a11d0e0e687428df7073c37d45bb8b7600a23a7c74f0051214696e802886570d6c9fe840f065623bc15f83ae909b074432183ae909700d445a469180521a4209bc029026d117e106845e8c8f174c3234741a68e1d02301c47b0c0521269118a96908f0cd44cb44e9806a53ec924849d0e1a1fdc414894d131a0dac364888b108e0e2c4c78601082211fc274902b06e2403a423c035131a0dac20d888a9083035c42042778b3209da33cc49f0cf121160ea82909083180420a483d996e00d455c481d806a20723e7cac1006a32fa037c06f00591ef63e7909b0f7920ee19c8b989073299c19a8a5885fb0d6ca5781ef05fa0c9a41bc55911d11cb671e86bf1c89015e25584a900ae1cb241acf150d7e3c4a419c949155120ae793810f1f3d209e5538339197d207619c8b148ff3017401547c38f863c5c0878f368f870424a654797956a33aa3bfc4bb05e91c560dd8984821b3e6c1f68f96820f12048eb86ab0745040e08381030e2a3b82083c10702190d4e1a98988841f3b9c774820f1dc9105690a841489fb175c20342ab81622962005c75d0ee60aac156800b09fa09523a1c09f00ce00b2397c515065d1cb67618ec109691c9673b8e7909691c5608888848df7154c38a467398fe02c454a45f993fe02c44c445c7a546441c81c44bf84463c2a119c6cf105210dc2108d20820704240818edc821b0444086422d85e608cc1168fd0815f00d40578cd8846708cc179430f8b920c3c2cc43518b8e12fc1a845c78b8e27fc21c876c8b8f10dc21a8a00897f171c25f94331106332225fc4bf127228022e3c76d198e50cc25f450788ca51ca0edd3b703b512e63098435085219b425c44bf897e334421689fe897f110449f429586de00d414a44b9a60a10a466143ab83f216349c642498b1209221d1c14300590d960478364873f141c90743798cfe1fe21acc50107450cfe8218a8a867b0cfc01a833c85fb0af401642fb8a5243b214ac29515a6109455e4295887610a455c4237846e0a520d9c5e72105060e2c4863281cb00d40588ce2801b13441cf83db01ca17e4270840f0756003487d40dda9a20a42039c67d0d02131c1de86d28073000c01c80dd187e2ac44a2803901ba30fc55886730d5e06cc1ac867b030602c459e817f02ae47f41a587430efe01cc83c8cdb090e20d449e41838072060a0d9c03901ba30fc55882fb0c92198c66d813903650bee06e807314a506ce01c8cdb0f96060a06ec039156219cc06e8b3d0366060c0bf830b06b20d2c97f88ec85f31a0c17e41b380722ac406e8b3d0ce606cc404911705ee0be20d9c6730072339c35180dd167a451417c40dd80722ac40588182807319cc1bc835903661fcc01c845501ba00d43388add096e0bea06ec67303661fcc01c845509ce00d43608ae90e2603743be8a4f22622b721bcd22300710c2e341866505fb0ac418540398e4a19cc0d987f308aa1b0417e835906b60754985807300721a3217ec6af006a01cc3e18acb09720bec83c8adc85f700d4243920b208e293a0d9c03501fa06cc273837905f6066c18b831d06b2299419a8ae905fa1bea17dc67305f60d1c40e835885f706cc33980350d82488c1ac84bf0efa2b7424392fd15d2199417d44bf836619cc273872f0e2649843dc872c86f306cc339837906b212fc40e87970b8e0dca40ec03506860d248a58a4e897f0de41ac81b30ce600d425f8349149e4d0c2158ad4897f139c25f4797806a1e543cb915922ea1cb42348ae8897f03f4392835b003207047d34379836619cc01a837903360cd4574872d0f72498425f4379806a19cc0d9834709ce1b041bc8ae90e264bf43be848715b90de639686650f72498439782fa83c71c0c3fb41b38eda00d41bc81b30b8a2ba201cc1e30071192e32580388c7f18fc01c470f8e1e00e219dc33b0071206e40d80389033207401c47058e0a00e205bc0b70071004e009803885f70bec01c41db83b600e212cc2590071191e32380389023204401c46918d2200e22f7c5ef007106fe0df8038902f327401c4813a6fe00e2333c6670071195632a803882ab055401c480f969200e217fc2ff007106660cc80388eaf1d5c01c4323864600e2402c8f500711ff640c80388aff15fc01c45fd8bfa00e23f4d2f30071096e12d80388fcb1fa401c47c78f8e00e23edd41300711f669c480388fab4b0c01c45cd8b9a00e22ccc59900711f3e60580388f8732c401c445188a200e22b6c56d00711f06a3680388f7b217401c47b3a61200e23c6d2cd00711e26a0a80388ef74eec01c4775a7d2)))) (q (q (ReplayFast.packedGroup 6 0x2f42d681e9039612b4225849b024e04ec118822f042e015c3968559075e08cc0c6825f1c1508ce35f8d76831b360414384708277049c01d871f03ba000c00482e50e2a11d409d8b8f0b5e3f145cb413b877e1c5438f82c700120b940ee80d300760dc405e4127877e1c5438f82c700120b940ee80d3007602f4001812704ca0414018412786e216b466583ed031a364205ec0031cd63a6c75386bf020a00c41328d8d07e6332c5d48035052e02f2082c33d1bfe1e2a069c4ab0e3e0024172849b0be61b4a01dc71f00120b7c23a8477020a11c4188803b04f200c201dc71f00120b7c08282ef05ca0b1c1df81cb024e00ec7538ea11d1618f406982ad0a561de4751876321cd049e7418e731cce39ec296826b001636243ce803707de0e3a01dc71f00120b7c08282e5058e11d4177804d03960dc40938e9104d61a6c126847508ee0c4423884ad095211342958e93050a166c05586ff0075049e1b8800b0f060c7a082c71f00120b7c25684ab065e1c7c0f481dd0006002416f804d04ce39ec7508e9106e204145148e3c820b112c226876a81a711cc1e981711bf100ee6af8daf045e0412004c71f024e0b8425684ab001200ce133832e8013002438f812705c20b1c1df803b0062034c6e88e731cce39ec6c4818f006609fc3d08737027500ee38f812705c212b4255824d065d002638f812705c212b4255832f0e3e0024093854301a635f401d82671b2d00ee6c8803b077e112c2398529079e1bec1f68d99071e1e7c6ba412788ee05dc0938ebd0722034c018826b1da214a46f4803b077e072c4a38dc1000e1d8484983ed071d049e1c8812704ae000c2558447093609ac369877f1cf5049e1c880d300621c7c38a81cb095611cc24d8127000609ac0ee86d31d72149c35f851f046616c43eb875d000e36dc4a383d08467184c96983f105362e62093c39101a600c40e5826b0466049c22986bf1022251c6d180070ece1f841f682fa87e30fc45018299146d147e226847310c20f42069c71501a508ce1c8871f0e2a072c2548447089a000c135826503ba20444a3886110521fb492a84ab0952112c223847309360f3c28f85ab0c56456c119486180f61462408c47307a11fb63f682970536336a3f6cb93053a2eca1c8c47307220f423bfc6bf15be00d466e447d8ec61e3c19e43918e3e0efc3f6839104ae1dfc0048d9c8723111c23e839100120dc46c64391858e36247418dd11ce60e4401994408fdb1c7c3f68003095a12ac223803510221dfc0ee826717260cbc15888611b12063c6e848618012363411882171b2636046c145f38396112c23a85f307791dfe12b80090efd1fb638f84ab088e126c369800310c200d440888650d7e33743bf84ab09361b4c22380350fda3372432cd97031e378a430c71f0e2a12ac24d86d3088e21843678adf10ca365c0048e7a90cb21941f986bf1d79219635f8d9c90c31c7c430877f0fda1c7a430cd9d0fdb002412b477f9afa114c6c8471f8efe304c021871f0396113423a88610a8652643f6869d26da1b1c016886384ba06f2430c77f18260c82408cde9031e36723bfc9b729bd0d7625684ab08961134196832f06ba0b1238fc04908e61c7c1e9858d29691c7e049804903da11d43d847158952126c201826b08091a16020802c8cdf10d4220898c838f08540e3812f125e0a8a2ffc2351159085617682dd0545006e10a9061003501be23b8473089a01ba22cc1c3150506a60d48c3a867f00fc023817a8547000c19f870108b2070c1518c37129a310c61e8a8301622c5462088b918461a0c01485cf03aa06f406580c302c60bf222cc6b50bfe4efca3983630d0a075441642a38546070c19f870d18790a8e21b82a2867f070c19f8c3d05462504151833f038630f422c8c37287210f461a445985460cfc0e1843718790cfe0e182a3129a30dc19f8601221610cc61a433f838630e44a68c3708420a8e0e18003067e0a8c61e433f8f0a1c5400181c3067e30f40da8a83162a0ec427692491886310445c8c2303aa0d6c985433f8006070c151c02903aa1164620870104ea0cfc3fe82a288b3075400181c30762310c54180b1162a05fc25e8715005222e43c38c23068619bc0af82ff0a1e11642cc87fc8e2b070c305c00313b1124e1a492610f2a516a19fc70104ea124c36641c3806a070c546905d0299070e01a81c3130a0534215947b1511070e0a681c30762066a0e1c035029a070c82e8a8c838700d40e1833f086a2a1c3dc908b0192053435a80350e3e2904014860b03aa0d8c0fa8327065a19540be82bf208a2a02379c6f310210cfe0149043087610d454588651509070ea3e814d806a05340cd81c3067e10ec542433f838605340cd8035067e11044c2446b83aa0cb219fc1c3006a11ac3dc833f006a05340cd81c3086a2a1c014805288d71c7c0a6819b006a2a4c520846d290249bc06b8b691511070e01a8a8d029a066c3bf846b15021a0c0e1842d1512057c3d584a90d9647a482f41c3806a11ac540877f151a261438a81c288d700d44308a87152611ac5488ebf10161e643bf814d03361c7c520834923be295443184391309218e920841f151121863bf8035152611ac54886a3151a05340cd871f14820e3476980d720da2a24216871485fb075417e477f806a1dfc4c2814d033610fc542477f806a) (ReplayFast.packedGroup 6 0x1e3400183550ae2161c01782a300520b5401a81bf067209d467187cf085e332a0dfc003006a161c2b8857b054600a40df84dd1066000c2c3927f0fee0cc4014857b0ae206fc01a82a30fba04e41c58f5305a63d82198c49729f640d216ac3550ae20b5401782a300520cc413a837c86630cc41aa8571005e0a8c01482750be2153c19a8acc8be30a8c2c384dc8a9f00bc1aa83310b0e0b542a789a70b65153ea7d8029005e0d542b8827505460cd42178ae48663000c1aa8aa90b0e2a9c1d88003086600c421794f9155d09d613a833104be17c21aac02906aa199c34e437d80060df401a883a86fb000c41c4355805e1eca16ac02f0f6600a433387ea83c30754402402f805e00a416a858903c2153c33e87ea85ab00bc0ea87fd100a1a7a017c0290cce16f42e4802f05460df486b869d0d32213406a8354844f000c4238030805f000c01486670fd64df402680430546089c01780fd055d089e77182d51e2100be13a85cf0052199c13582670fd64df40268043005e1d64151864d044e3cd41e184dd8006209c19a87ce844f13747ac8fff031e089a26ec09b09ba1d9439594a301720fbc7b446e184d245a414846dd84fa09ba09fc67f027d1aa61a4848d06e501661dc80588d4b000c52b8035170d19d60af81590589195e0018aa901621c7231ec159028205da294c003196a10d421d85288c3f000c1b78295006a2afc56a84230ed917e65338a6914ae28f48988a628be732ec0588aa68bdf00d40588cd08b9706141b0832c85b329645cd81d3170d0b3e16c8f51059e3f6216cc2d91eb916c62eb826e8b5311640e180b11879164e001905d0b250aae001905d0555164e27482aa829b05344c94543877e2fda29ac03515a914be098812b05d514ae29a884c8a5300d455b45218d6a133c37b917313a614ec2c944c5866a066a22ad05d006a13a42738455071a26343a680352272265c82e899909d2139c22a918b11220e344c684c50b5e1a8c1a4880d0a524b5c29086490d861fec8ac841f0dba44ec4c785e5130e22ec12b4529806a0cd422c4521a9c600d482e84e909ce11541c6898d101a4b5c411802d1132107c4c7451f839a42e4115864e87e7338c501843d197d08b611683f2894f42fca10403b807e027c01d4253894e094a003c6e1000d14261ed84cd0eb2484c376840489df131c1ba447589760ad417444718a12145c2ec835280431c0c8d590250041115e42f8035110d114e16f941c832b05fc0ca43f39e1e3b2c77c43a382920e8a1c8c3910eb10fc6096931a87db239c21a83848723163484d419b8546066a1bfc76d0fe61a9401a8938816702cc4d9436b99c6110445542db85ce0b240cd42d1972a00d45314021899e1c6c01086570b950b361668fe705a23f62166c2db059a408a1a9c1cb039e09ba191cab11552107c555432186c64ff435a857508ae138c91181d50eb60cb415c84ad28fa201c0f4832106461e34146851903f619fca6843218d6a203c001905d03810c7e524842d149d0c461a980310d52279c82e8c0d13fe0d0c2e88829090e26241888139134605fc0ab8197127a4bdc324837513f100c618f882900620c8499989d880630c444d182ab13fe262418f8829140a20944f3803103a6280c2f287cd06a10c864c4831f105208f41bf431f855627fc82187b92116113c5028989062207044d182f70e62279a155c4ed05550bee388934d00590aae4c48a030672276417d8a05140626241558311a31617e217dd22313cd0ab6797820727b61062155c8b9134509fe26582a3033609fc61c875f085a276213fc30113b20a8c0cd85e304fe0aac21f8c348557440c1ca8171275d09fe18089d90546066c21c8c3684af1c44297424d85920b9c1514233911233aa0ebc1cf04c6141a0c6c035066a2b5a0a6c9970066266209dc17709061a6a093c361261504160e080ef85562e52069c5a90b3a09ba05ec28104dd02064358035124d015e0018988807701740164033806a0dac27386d700660704448803b130e488c19a814c80770cd489881c3047220a2019c0330d7600d41b584e70dae20344c38347066a4bf40e1848b090e3cbc44588290efa3254389898d01de10744c740338dae0cd4277814c806302c42908890801300240188033095a21ec255832f08ea0024018803b079a359c3ac403b801200cc22392910396112c32a84730aee0f52019c009088e00ec99c80310066099460c87588077002401984472522072c226870500fe2852019c1d7001100c601886bb0012111c2a2844b08ea077433a90f48063111c0048545089611dc01d80312672034c0048447252212ac34a87e8806300ec00484472522072c254844d0062175c1048705010219949ce4031807600242a2844b088e19d4163847307aa4a440e5844d000600cc4538861105e00c402b80bd1155015e02b81051d8100ce01d8009088e12b49488bc3095612a424d80330811034e33a82e502ed02f62a685ee80af189430f8e7a8077002425684ab064200ec196844700124a440e5844b00ae15dc32a4057801200ec2239291267201442a281cb03ae030c2bb8e0b05160a1c037403b84ca099c0eb4009895a12ac38a871f00120b9416f800301a600ec02b8e731c5202f41f98d8904ca0cba05ecccb006a2b3202bc3bf0e2a1c7c163800905ca0b7c0ee80d30076)) (q (ReplayFast.packedGroup 6 0x2cc0ee8775016e16b40b886c30faa19240f894290ee104a627684dc804300840594107800602a401a81e3112a0632060c0c1000607645849047020a10ac44540c1800602a401a8129152e0d1c16a8abf03b2214c44781c1091a49848ef82950a521ee405980eb07b60304821808d0f92104c55d84d1020d04a600180a9006a0b5455f81d90252223c27f92230166116418e82990d5104a605482d52686187a054c12909da02a2094c00302522ccc8c580a88253000c65f8aa7067230d400180a920ba33045538003061902a6001890f015231dc0ca8003015231dc13a888f154e243c1d88cc1063222e4017857d197d02a60548129244600ba094c68d0153000c17b868304ea0cc438986af06b607cc18584ff02be0af405483330252020c19fc1770e66114c3c6433180061a0c0ec8aa704ea223c0bf84bd121e1c0437c8cbf19821e1c1a184ff244602a461a81b512c632e218cc00311721c0465f417389fe05ca186c8b9244631da17bc003121e2a9c1cf8369197e0ce48ab8c348153000c054419580060c348458275154e223c17b819519810c3600187b9197a076413a888f2086110465c888b06de14a422384d107420c343ed8cbe861b000c55388b919821ad43584195800619fc13a8aa7111e055c2c2834328f230340828cbf032a222c06d93ea860b162416cc1dd04950b560fb803503b22b0416a86f915860c1418c8a970cf60d1c186848705b10c669118305800600d422c81f7066a2b0216ac02f0f4e00d416a82d992762aea16ac1d903ee00d45608ac3090e00d49e082d18f72456475f884883ef16e4380802e83b3000c65d80351579063626e8458820b000c41e40ef891600d421e93c1132d00ce00180350066265c21588b0806700d4019842b086e06345628c950385038636b8035250a00e421d84410cde479c4c540b381c200d40ea81d914ce07dc98581050006038401a80ef14d23afc404917501660b4419a90430386197c53041f78006038401a81d914ce03bc05982d106c20d6c2fc8a61066a070c64a893b0efa052c0fb85ed0e25076600180e1006a03bc53480b305a2193c00c861503b20d6c35292610f72410c53087cd0cc61f440dc885483b3000c070803501de29a400c8615069202cc168874902fa0764338922314c24bfc35241d980061d6c15480190c2a038401a80ef14d229540ec86a506321e040ab83a683b3057c0e4c50f0d21041619886a481df000c07080350c9e51ec52f91cf14ce03bc4c080db060903be00180b308560b42070c00314b202cc0778af302fe0b4432780e107621f4408287b921160724606834306d250920e4c00301c219fc05982d1039226cca3c842b172107260018b990c9e2964070833916fe036e35a8363027e0c842ba814701b61062082c003208610d4220843b17262e3c4d980531719038600180b305a22964327810501c2057c911835b0a1e2dfc0da8b9312c61a445cc41b583e60af40af835b0a1e1a0c09481a30666020c42141a38006127c20788750e260762094c15f0d5e072419940e180062e6c52c80b301de2bcc0bf82d10c9e2e1c16c8cfb11723bd42f292ff1732122c5c987cd24ea478c5c687d1073a0e540a180e10971041600180b301de2bcc1688a591736193c0828173170e0b6445c920d0bca2e64094835082e7057c88d868306b61cc4287814302922eb4199849f0736103a094c7cd172502ce0018129006a0d545cb80b323a62e62059c003025200d416a80b3067e2bca059c003025200d40d88365171a06d41aa8b97129a02cc5c785e3172605cc1c5870d0542068ca838f3486cb000c094803506aa2e5c8e98b9905aa1e143868587036246ac57988b9170d0d560018129006a0d941be838d09da0d545cc437d800604a401a81b5136610e45c74365800604a401a8b7f09da0df21aac00305aa04a401a81b115e622e491186a4836b2cbc0018129006a0d5426681b5210d0d560018129006a2e3c1b287850fa2107c5c886db06a90d960018129006a06d60da835595e6000c09482d5006a2e6419fc8b906721a949118b7e85ab000c094803520ba2e6a094c4ed067e000c0948a6720ba29a43518a590d4a0b54274870d0d92296c2138ed31082297a16ac00320ba193c3e882d506aa06ec9a3836514ba10c452d4129a0ba28f409482d50db60d52094c4e702521e121c0c1d521860d6c25784b106590d5616a934700061f4452f841f14b90cc61988a6685ab0b5419fca6700062964198d223060b0cd452a42e3a446070a16ac0030fa226045338a690d46139c35282d5025210b47698a5f01ae0b8c21f8a5a85c7260483688e085ab000c4c087d1071a2382169cf9f119a3d0a157c03f00860672072c00301ca2aca13ac0030be506be0018aab085a2ac209bc275005e1c34151802903aa09b4137862d0b9218a42de813713824c5401f85150f120a441498361037e0abc0d781c7059207f41c042c9909a0f8a157c02908860e041bb933f19da0f8a0dfc0031a9504de01481d504de199c01786290b9218b413682750e020a8c90881370f120a44149907b07021a6ca4c81bf059205dc3218304837f05ac17184f9090904de017870d013e06fc19f817b02f2033c0ac8136837f000c08b8859055d06be3148709024604840d789c10a3100be01781bf04eb173c3d941bf805e) (q (ReplayFast.packedGroup 6 0x3f1c30e8fa088a309bc13680d30522107c39f87d501650856069826d04de085420f835b0525107e2e19314842b4e9420f82148893011c28985170a16027c0898655206908569d280b31aa60bcc137859f01a6145c285850304da0cac1ad85cb095a02840c3828f064e0a4c3a18203060e0c2402382150b1e1eac28c854a883f0bcc05986950b650bce12580b3045b08b42ff82f3097e3bea1d3ca43006a0e9a1e9c0910a9202ca083c245020d0e4e1df845708360aaa1afc4b7247d0c4613e82790edd0bee1d784490cb24ad2171c3d301510ab625c871d083e0aae327803515a5089e0cd829b053a15d208ec1210f86000a07fc11d01fe000a0e1c473088e229c1e7416382c653520b0c15b029b058439a40e187aa02a2018c19d26ea09b2010c3b30151000e01882ab006a038400189870ea2053401a8003130e03844cc8035101a00c40e1802105c5070e3cf834900620d6c381902880430c74010414da31600c2001c031231600d40708999068e19ec40680310b261b2c3cf926102ae1e548ef80b3000605340e183170a820e4c0f881d50552194c31f817d0962061c0cb874710160e9436f898f0bca0bec0ef87a2829b22a40184003806a03844cc80310b261b2c1a3879f24c21e548ef80b30006265c11381c303ba2db424786a324c21fec0ea8775016e16b40b886c30faa19240f88d850ee103860018035101a00c4290899700af0cd419081c28007000c018c057029a015c0188035101a038436587010afa00ba070c057006200d44c9899900321e7c246834903822034156882901c202cc8ef8173130d0ab60e0879f00ae00c401a89991326113c25b848724161cc44c341e58fce1dec0f240578aca07043cf84e308a21d3437b805702fe19fc1af86fb0622182c11c882925fe0d0c35a82ad027e07540a38397065a0574a7184ad0e9605e21afc67f0aca070488d912b00820d7c2df9395025e018435a841888a30ec401a89930aca07043658451087602a2228c3630d6a00d46068997066a070c79794e308a24f6420c45658c0a15923a8d223044e070a365c0db0f151b0635280351491036e06d8039181a0d8c01c40db8d961b0406d80388d6719ac33f8d5b0d651d1646e87508d97066c3e48339066a1d1229ac5350d951f8682e803888d71ad4822817d08ab0d8c235436595b200d435843558766531444940f183aa03c41aa826e81e303c41aa81f481e32534924849d0092491407883648007000c22a45ef800617ba28fc0030a3d0fce00183f28b53000c2d4436b80060daa22bc00308ad0fb600183ec8467000c119437f80060dfa057c003015d0c8e00183228623000c1884031800600c213fc00304fd020600180808ce7000c3394459800611623eec00311c91f6e001881c8f2f000c3cb438580060e123e8c00311cd1b0600186c08973000c25c471d80061c723e7c00311051f3600188ea8f93000c45547a7800622c23d0c00311411e7e00188908f3b000c42b478b80061fca2b2c0030ac91e0e00189188f03000ca4844fb800613ea3bfc0031b15070600181c08ef3000c48b47678006213a3a6c00310491cde001891e8e67000c642472d8006320a38fc00319991c560018cc28e27000c61b471180062cd2384c00318f11bfe0018cc68df7000c4f346f7800627fa376c00315551b5e0018cce8da3000c61c46cb8006334a358c00319ad1a960018b368cdf000c63d464f80063342326c00319bd190e0018c7c8c3f000c66c46158006246a2fcc00319a917ce0018ce28be3000c66e45b98006332a2bac00316fd153e0018aae8a53000c55444f980062aca26ec003187913060018c22882b000c38943a780062c921d1c00316710e860018b40873b000c58a439b8006310a1bec00319c90dbe0018c7e86cb03ac067435586fa0d941b783550c4e12748eb8410871718b4017437d86ca0d54316802f06aa25343168627082a13cc42c849d082211fc0ea8d9f04d90dbe1aa858906aa18b43138415129a4c542798119093a10441dd910b012a010c3c6436586aa18b48ad43558e1a48a21a8c1cd03960cc6729824701650c6615c872e829b000c018803502990c360a184d107461c1484b430b8bf615c43194009888e002484d42f7805a145428c945685ab023c05442d18976422214ac3d7015109d624e84af0da1078e7e083c11f71076604980a8831b10fc094c3db0d9602a2083c22b016504160de826d0a7e1762060c1dd10261544176825f0de902a60018107111604a40ec80a9018200d4561867f085651e408241298152030401a905d1585041e06080a9006a2b0c083885301b613740e14107815200d406091cf1585030608380c12272041c0c6812909a6198c93a91e320b2013c0dc83e8831b03048c641298006223c0548035157603040ec8487096e482c3988a96820f04a40548035020e076426e81c3031a2aec1689042831b030411c4107820e06320ccc33505c506360608731000602a4094818d006a2afc54b884b1e5e214c06081e30166066440b820711161c1421c8ab683c704a40548ebf10161e641a3818d006a477c55f419586c21d6a0c6c0a905aa030438691a8825302a401a8ac0818303040d88003111e000c06081bb111602a41a480350252070c454889524462b0455d8a970d46130433d81570f02498424981d50ff6) (ReplayFast.packedGroup 6 0x49843dc829915ca410c56f8033001a2b3421b842f00064aac054400d801a173c34380ef015100ce0b98aa3036e1f7427c802705322b940c992610f72410c56f823908b20c5c2a081f10f4e00cc20e82490fca2b3214cc4f90622009a131c41b015106de1d8802682e713e40c99410804f13e40c9802728222a8a013c2630006009c3d387c902e61f740c984f9068e0e94404880b22b2445c3cc91df01660bdc3d094c301ae06dc572838d159a10c414c42f784c6000c0c994f285332f440544263804e1e9c21687c882e7009c3d38173000610ac14c417389f21f2482e8ae50dfa1e8417b8aa3068a06dc845846a804f51ec0b980030f92098c17c817300061f240c98ae50632009c55142f98fba05cc00187c9032613e445787a10692098c20a8fb484c7064c1c69087159a12748618431015102d60fc81dd042a15b405a847482e713e417c81930f920a741318ae5062603f4040817286271f740c983130633499c3d0431389f22a8c1a3819324c2124c3ca80b306e652241c6831708b222549ee91fb1f2d0be61318299a0ba2b92131d47b0f92139c27c829d032610547d0419385322a8c0c987dd0102098c17c87a124c21ee41898ae50382410c56f831901524aac02994b6863310bc2118acd09221e9a189c26309f20c4627480f1129a1e9c2108acc85f306c457281ad00060a6455181930fba13e4040890305f21ee48218437087a2b7c56680a90d4e440a17cd15922761a84407426383261f7427c829915460d1c3e482630166477c3ca915924c20e943d08b090f4d0bce0dd800284c71f2413181bb000610b43d394890649098e0c987c90fba13e414c8aa3068e2b9420a826308b20c5c81483610f42070493081b684c71c6c14c8aa303261f74040877d11ae155456f840f04c6121c25b85cb24161e8214cc2f3000606ec572829901520be43d3843b085e2ba42488acc85f30bcc00181bb15ca0a6421180a885e70a6405482f3084e1e9a179c29901520bcc078843f0f910bce14c80a9087a2b9214cc2f30f42057c17c8003116e0eac059922303261f7427c81bb15ca020422c831d0d520a640f981b515d2507409b42f98d060bcc0af80fd03821b243e4842d0f4e523423042f383622b940d6800302be1a0c17982f90f5610ac3d342f98d06057c25683671e5a0c4c13d835c85e702042f4419383260bca0cbc7051001064e0c98197154641740e082f786d2057c34583130b7e1ad415f82bd103e0c4419987b1018a09b20cbc3b10f92065c179c6fd0f41065e82e8ae509f2064c1a28157038206dc845819702fa1ad422a41b789f21e543dc91df208610d421d80b315be2b340db80a8804f13e4040843b086a02a4566805324822b7c01380b2842b097c00d41138b1242e40ea877503ba01c42de8ced0aa9034617c82630b05015616787f100a9024e1dd938480e307a42e4826e80d70ebc2078318808f09bc02385c9005e206400d8630808f011c017826f0b92006c03885870ace15540e693fd06a201ac1e94071808e00bc13785c90b9e006c05480710aaa07443ce8679249210bc0c0407184da09bc41b92870bf602cc370873e80d709b41378117023601ac517406da7fa0cea035c627050e0cc2023c01b04da09bc06480bf2906011c41882f2808f09bc00d826d0192520c06d803d9f4218947e0401b81a600f400d83630525006e281850b0a2e00f4136801b018a02fc0718363067500f600d80d30a2e09b4035803d2702146201ec01b007a036c13785a10a26145c2858503008e01b42c790c30caa0ab2036c0d30a26145c285826f069a0ef420a4047808e006c03580d30a2e09b428c89c105e5011e01e806b008e006c06985130a2e142c281826d04de163c32a8519018a27041db91af21ee1a543fb406b803609bc28985170a16007400a844d0b7a036c28a806b2166195426f84e1055901ae00d826f0b42034c923826d04de145c00e80150b3e1cbc20082b70a16144c2de801b01b60854069806b0522082c15694f909d6171a035c26d04de167c00e80150a2e1cbc098801b083e045c0bc404784de167c28b826d008e01ac00e812f0e5d01ae28b80d304da011c00d806b06c601c2035c26f0a26145c28583bd01a609b402385170036044c148821504de16842858503007a0bdc4e0806d00d607ec059809309be0bcc22f86930b1e420c3a0409381a609b402385170036044c148826f0b4200f417b81fb01660854285841508bd00f62de826e803709bc2cf85cb04da00f445e826f0036034c0498293013e107c98b80fb275e02a413785bd0006417421f8038812700f406980d104da142c45e821504de107c148820b06c6024a208c439085a2b12049c26f0b7a00e40018093064b10fc05442a98d2a0bca068c26d04de167c00d803d064a229c45e84430a2e034c1b180d1008e11243978291055207c428b826d04de16f401c803d0886000c10a80d304ae10e42168c8f070a24d4687432589be132c19240d184de034c2de803d23ae16841e88411141100f62e1826e803709bc2e1826f04da16f428b85130a1603442cf80d3003610541b1876e803709bc2de80d3003609b410a845104de167c2c89317050a123c16385cb03823ee47bd8f8f1bde00f2247c59f08af144c416445184da110c10a80d30a260a442289507058a3d5c2d4819b0382))))) (q (q (q (ReplayFast.packedGroup 6 0xf0e18884848783253401c43bf80fe1a221a8cb79090a02541a843bd8042105a12cc1e703ba09621dbc60100710ed6179838c8767173c01c414d80ee020c0ad80e702990eb63c2803887570c5c24243a9811a05e21d3c2d502450e9618880a8873303ac08f439784c6070601080e0837703848bc836881fb0084209403980721f843b686cb0cfe06ea04ac0fd012903ee07e80fa824b03f40e04003824a000a090c1210005048e0918002810f021c00140918122000a03dc07b00050b5616a8002819303240014117822e000a042c085000503ae075800281cf039c001407980f2000a071c0e3000502fe05f8002818b0314001411b8236000a03bc077000506b60d680028107020c00140df81be000a08cc1190005011e0fb8046827f214409f409988f202620b3c68302cd0e5635c83e486bf121c1af43818cfa146a1bfd3fd072d0de62eb845c80eb02c403a41938936064a16dc1cb0a3d093612682da8413175c10443738c1a51aa04ac3bf01290dae1df83a881530f3c054436987a202a21aec39501510d561cc80a8810f021c0544351879202a21a5c3c701510d1e2c580a8867f161c0544091812202a219dc57301510cce2bb80a8864b0f2c054431d8b0202a218cc3cd015101ee03d80a880ff01fc054408b811602a218bc3b701510c461da80a8860300a41d742f78e1200d454c42f18cde00d454d42e58e3e00d456742b78ef200d442d416782ce0bc214cceab06e23a1a0d1c1d5065d03de1a9877d02ee4a441728531106a02a41e1900f045e40aa06dc2b70cf101d60d180750532003417b80db00720c5c3008311060201d406d80390eae03da18bc1a30532003417b807501b60c5c18880f700721d5c180c41d006a0c0218bc0f700ea0a6417b80db007205fc00681a3097a00d495580eb0152122ca4a87b921160c4c1a1870a86271e1c8c0873281ef01d414c82f701b600e40bf800d034612f401a800301ee0d0c3c3842b0622180421b843d02521c7a07bc00300ea0a6417b80db03464ff401c800d08560c44300833903360754335877b052603dc8be4311806a1ac445c866e81b7139c1b183b101b60de4307837e85ef01d43a28299001a139c3ed814b047224ec2f681c0853301d42e881f7007101d60d1803505320bdc18884d324ea478c331804f037241641f484350e3e1c2401a81d30f9e01d425c431185ee184c27384150efa003414c82f702fe068c01a833905f10c0638f88b90e110be62608b6d07350bde2e8867f001a0bdc19c9479006a10a436842f786c64ff42e886130fce182435981e90f650a6601a82f7053220541ce42f785ee00d4273861304fe10543be839c85ef139c33181b907d90a662e8827e834708f427381d506b61d6c15e868306b64c2c9fe815f0d56143c1998169072e068a13fc3390019098e2c680a8849300d432b8384846707dc0064201806a19cc1d3408d811a000a0f8c03509da2254006833904fd06ee21594790a6903a694886630376014407492710eb103a694880510a8a4cac8be81bb213a072c16f80e90da601cc2bb864681d342740dd8545039603a20ddd29100a2151499581cb0375070e13d81038206047e08f80028377198c039869a836f06ec0db87b2837715bc99885d3037506de9988545252206dc0ddc5c10cc607ba0dbc0450a8a4cac94893310cc61b4c35681ee836b070c05484ad095639cc1e08724832712a4004840282e7014428a84a680d71454859806a81df0f5c05480ef07820f1478440ef87ae02a478583c3201903a62bb84c681cb0f5484d40d18cda1c52067c1cb039e16c2047c6a506961ac2040c529086e153a029c42d0872104401a8714804f10f4219871c801b033c001800d006a009c07287a102fe17cc06887dd010203bc3d380530e5a08cc77a92ff091617c420e80e90151014e0068035019e000c040803302e616e40c9808f00a607cc0af833e8327009c06880cf0006020401981f3036a4e6c3de841482e7003401a80270be603bc20e87a681df003401a80cf0006009c06887dd01ca1e8407580ef015241842f281d307021cb2077c00d006a009c07785b9006a10bc2f940ef819e000c0068035004e03443ee80e50f421244a2391b7082a17940e9868d0e59033e0068035004e17cc07e836b08560fcc21b87a7287216e2013c0d101de1f24013817303aa033a0b9c17301de064c0db81bb20be12743af40cf82e603bc0c981b703764404303810506aa51c406741bb8c0e0ecc0758283298a04120dbc173001a00d40c985b901de1f2483180eb0872000a0c9c17303261e8496080ef0f920344013419381a203bc3e48193004f009c3d3419382e603443ee800d006a50cc2f281d329261cb20b9c00d006a05cc3d381930db6034418081bb036e0d0c1008232836f05cc3d381930376421c24e80a9001a00d418085f10912111436d87a101a21f7426d80eb248e1cc420985e50e5a0eb433d81570e2d064e07787c9015210fc001417381de1f24068802681df003407887a70d9200d44a682630b7103a602985b881a30d8c006803520ba17cc35a83b10ede1f2430784290f4d009e013842d0005009e0dd802680674b2c06880e8804f003401a8033004e1cb2019c7dd0bd60034a7981d30f41009e2f18730801b00343d08193231900360b98aa3004e13e404081b70fba) (ReplayFast.packedGroup 6 0x17ba084c6a508661c54080905d087a193a080c6b101e6192c2fc40f39172488c17840d5836203cc076890505424b5c34240b9805e0cfc31c86370b3a17ec25d869729e202e42f340bba3ae038201ec43d055500ee0258418804f01a407d4001804e001c7d0803d016600e41a3803b000202ec0488002807b009c003803d00c3098c059402789e6009c01c843f0876109421882ab0e3a03240758120804f009c2e780070c721624059402789e6009c00380b30afe16240f18525018a018201dc0390b9e18e2000cfa1017600e401d85c9000e02cc31b8fc104d603147bd80d5000202447c382890155035629281e281770444084810f1de622cc79d40b98a7a02a204ed0870829026e13783ff04d9021618b8b7901c101860018091010a149201dc03d0c7200e201bc3470071006e0598007800e006c01b8219045e3dfa01bc00700363df410e8f92800f00dc003803b0072188c03086951f4100de01b801b1f063e6c10b8faa80c3001c04e803b041a018401b826f0a7200e404d855307060c6440282c70036188c7be8f891f263e7c7cb810d0b2e149c35f87ef0b6a3d0c3eb82df0ee60b2c7c8409b854e3e743118fc2806f083401b880301aa006c08e8f7e806f001c299809d00760184106826d1826010c27d810b1bea02e401b8383012a017c2ab403780c23e2478f809b1bea001c1368c1309f60b1c1398533064a0c647cb83ef006e1d4c7ce85530b3a12ec1d785e7105618ec242849902da3d0a01bc03700c23e2404d820d0ec21d94849872b071e02ec296818f1f3e53747a140b982163c7c0038533013a02e40308f891e3e026c6fa809d0076083400383830aa604047ce85b71e8502e60308f890136001c18c8f9707de00dc05c87270e46424c3ae84f7071d042e003809d0a6600ec01c820d0536042c2a9838305a9042e00d803b0072042c10b861d1f09042e30e8fac8203001c030826d182613ec43b409d8036027201dc01b007602767748ee7042e3baa01dc09d000e0184106862d100a06f41a9862b00360a4496b803a80c3006c030810104ca042c76d8ee9021e000a085c0610036040413281a91efa3c7408580028353087410c8f928203083c080821304323dc2080c01b29fe3df2030c0610202047606a92031ee9028e05180048203018406a801b1efd035600d80d51efa088c7b640d5842e08447b8409d80361c1a030c00704ca010c60992d70ff2047200dc00700360184055809d000e006c2ac81cd041a09ec14293ef064e45ac15f8719100a166401c829b00050276003801b041a071406a8f3701fe200c13287191f363e24163809d1af21d8c3c7833d000e1afc7d086951f3d0356003801b0a7215640e6820d00ce09ec14293ef064e4c2c19582bf05621a441b6851501aa1d6408084671e960b4c0d441c58036001c030cd812446304a00dc007039a08340e38df71bea3dc47c982291dd2360403081c504de09b400d8533007e17740af82fd017e02541e341c5838e001c7b88f9304523ba46c0827b04fa3e7408e8269038a0a9c01c41c7800e15640ea826f0a66073410681c70156006c1d7826d007e01846c0820b044a14ac16082b506ee00b411380be84173e2c1118f6e838f001c0ea826f0a6609b41068559039a0a149f7832700360c1c29583af06ee242c1608227018a1d0a0e2c27d04f209a413d803f0dde001c31a8695038d02ae1278122812f08cc01c400b83ee00e2003c20d0ffe086c0038f991f2608d477480430416018404b880326fa3c7c16382671f12026c0058dab1f3a166c12a87650e56528c0558f4280173e2404d804305de422414f94dd1f223d0c00587232945001e10680070ffe0714118822f1dda010c9be82c710063c941338f8d0436082c10f8f4901570b7c055421f8136528c86c87231f661d7414387531f79071610687ff000e200c10d81cb1f523c84328804304160184133937d038a087c30d8fad0abe36ac2ce82d0843f087c15241c59f1607143b4421f86da0a14090421b843e22fc7d4821b1efd087e7cc889d1f25082e3ff820d03aa082c003829b0072010c2de821f053e02ae19382850155082e3ff8043041a01840ea81cb1f263e241058327053e3e7c16b851511de087c7cd82510d7e11f210fc53f03dd082e7c48f99050a0a1c79b82531f39025e0038f991f2608d4774820d043e3df403087ff008608dc1848daa800f08341ea83d70462086c3108f7f012e08dc144828704fa3ce41b680071f15025e3ff820d07ae08c4328804304363dfc0308df91bf60f543108523012a082c280850d0a8e157c2b18fad02be056492c876b012e3e2c3a987610fa615aa105c20d07ae08c43ff865104363dfc030820b02be05d4a6e908887af1ffc7d4822f042e3bb47c0806107ae082c1f2829b02be05d4a6e8fbf05ae488c0cd43e5808608dc184c28704fa0c9c0de8309060e02fc17e43d78abe08da1eacfab04623eea055c1cd04d603fc03080430f821cbc28a84af01560f4e797802c846f08dc1e94225864e0d6c1438285039a15646c08da1002203fc20583d5045e08947ba94ab0a72200c1f1840f096216ac2aa43d59dbe3bac96882230ec63b943c78803067a1fd434a8ef287a718cc01c43d1867e00e21e7c33307490f362e786d4879702a40db80e087930f6c07e43c7864a12121e2c0eb0779)) (q (ReplayFast.packedGroup 6 0x5dc0ea815d05260a346d5826305b103fe0418f2f016a016c42880d5001a01d426186a30cf603fc0bb817b03aa22e40ae81250fa2121c82192fd0f721eec1a19159226a49b405b85e503ce043414940ff816a003c060c2d503b2049400d40b580b6020c428800f02b605dc04581ff023902b6041805b027d020e05680830b5102b6177800f01aa003403a8035010613741ce848702fe055ca5d82f924860d0c271867f0d6a035c3ad81d502a62084044c2630d35020e06a800d00ea258c041405b801e0354006803500b61cdc0418147028204743e888b906fa1f9c334831d0ea9020e06a812080b704d406a800d00ea130c222803509b202c482187cb12c60d7c3dc87bb07121cf435e8023073a05fca5d8ba303aa1ebc1a180ad07b20fac98584050e25008e03a813506be0e2406a87cb0c9202c4007802305aa016c19f829480b701d409a80d5001e02c43e5864906be0e2401182d50e9e03fc19084150d3211fc1b44023824a008c0ec801a80471d3c4408179251e0b8c8f582f5067e0c743bb8414803b056c91282b306ce022c1df401181aa09fa007c00f002210ec01c40118022003c03a848901aa003419c82a320861eec83b84c300b603fc00e8119010602c40df807702de008c27d809324463cbc0ea8515273200b430b81bd21660a4433386290bed007600880750912035400683390546008c059800f20861eec83b84c300b60ec431e806b003a00b4071842f24460304088406b81be02fc08f4023811a0c12008c43d001f02d4008817102de003c044803501aa003419c84dd09f61cdc01181e703d2025408c811b0126043c09c81bd1e5e01ac30b802c8273097412f802d09760ebc15d82ea821f1a042b184850aba2112049c44d095212b4a2b802c804705c40b780b309f60bb417382150cd22134264844d004600b404a825d017e09b2011c4ab0106203c0924011811202cc01a80d5001a0ce426e8011003b051c0f385b305520bb2008c03501aa003419c84dd0c7a003c05a8737005a008c0d687d102fe0c84911837d16da0dba007c0b50126057400e8011006a1cdc00780768127057400e8011016a00d406a800d0672137439b809304060dbc00781ad0fa222e4190837c812700d40ae801d002202d439b80930c9e106c37f810f001f003c092410f81c60306064811e811302d401a80d5001a0ce426e8089021e01f40fd87d48113051c3d6808902b6049406280c0821f02d401a80d5001a0ce426e810f0046097405f88128047008c01a8737024a04760ad800e821f00d406a800d0672137439b83d2816b00d406a800d0672137439b92d7016a001c05993db040e00b205ac01b021e00d406a800d0672137439b87390fa200d439b80d5001a097405a881306de030c45c86ff08420df4a3d864e821f00d406a800d0672137439b80ff821203cc07f810b811a006a07fc0df017e03fa084c15d00ee05e2079d2d7005a051c041817a81ab473c06a80f30cca04240dc92230221042608580d581e600d41be810906de0354332815503ee00e401a873703a617942f58f2f04ae193a084d22301e5040624e928081e701d4261803501e604e42d484dd073a0e6c243920b02121302079c1f7007201d401a80f3021e04741be80190fa2049408081090dfe0dbc93081d30f4a17942f586e9078a193a08ec0f303ee00e405881250202042421a81108213057c084410f80ea130c01a85a909ba0e741cd84870f9641cc9058649015a13040fa815f06b604f42e640f380ea130c227803501e616a426e839d0736121c9058731098103ce079810f000103ce03a844f006a02c482187cb0f7219248ac873103720444079817d092a05fc3a483a112860802088c075090e130c01a82490e3e482c17b40f380ea410c3dd90770e7a03cc00d410f83ee00e403a84c3089e00d41be80190d5e075439887d106de05fc5f5926103a61ea439d85e50bd6064432780ad021e0dd437f88c501d61ba41de410f8d8e06f203ac03500ea1cdc30f810f0222047435a8161062a1c3c0a4865d100e0d8c0eb882c82931c3c26984e3088e2dc41f086d317ea052429285c108ca17f40b6c15d0755058608e8121806a09fc26e411d8296044401a873706c60792088c11d006a137401c87370672003411e836f02221f441be81d30bca17ac327927523c6013c0a18256822300d4088811d8ce210543be410f806a01d430f810f0fa21f1401a811189ba006413f410f806a01d430f81f7076200341be83391172137499987cc821b037c01641018bae02be06481f480eb01d40578101001a042e0fb84350071042627f835b0391040603a80350202193405883a302fe185435d88b90ad2190c1a1815f244613fc0f981d5158e143c15f84150b321ff417f410180ea02bc01a867f28f2107436b40f3827210bc3df82d5090e12f409c842f0f963044131864907121a6c23f82e281ab00643e8408f81ce069a020c0410da2023c19c84ed0bf1023e06a808f06c903562f786a50c9e049403a87310dae4834337408f80821b443bc839f067217e2020c0410d4a05fc06a864f024a08e436b90430f721eec845873d011e04d43df871502020ec42208038811f1a940ba911b02a219bc2c2813f011d035602086a520ba22a435880f30bf101063bc85ef0362241406a82a10082058403f81092316) (q (ReplayFast.packedGroup 6 0x10fc1da40e9804a10241ee830081cb1a7c3aa8414811701943ac854500a21494131808b03b203640bb87f10d36035623f80e0811701943ac854500a214940ec8263251e1a6c3f8817a810b003c074407b80ca1514028875903b2149404681d9048210fc01a80390b9e4e8a032c02b252219ac32f88950472052c2a280510a4a072c032812505aa05dc31e813b02ba0ccc0168139017e037c30b406580561f14948405f80b6108405b403f807e1a6a015c1cb00a23cbc00484fb00ca021401685450056017c03d80e504be02e406a407b80723cbc03d81cb00a200b427d800907fa1edc0c2812522b6022c27d8009017205b418b869301c1039602f81cb00a23cbc00484fb00ca02140168545005606f42e180e50206179c03440e58072022e21f8022810b0624061825d217e06f202fcf2f0b9e017c03d80c310c501ee2a28051039600b40ae817900462c141b5405f929a01442e78f2f0a8a00ac03284fb0012072c09281850f6e06f412f825d005a13ec0e5805f00c7179c5bc405f80be067c081405f82b6061427a8176805700ac064805f023d00ae02881cb011601947978051019213ec00490bf037a038c015405f80f613ec02885450396039428a805f00c60212072c0c909f6002403290bf03e9021606481cb0fbe170c0d9407b8192019427d80510a8a00240e5836b00f605cc0fa4065821e021406485450396103c27d8051001203942ab8319023e019406f83d281cb021408785450396103c188835d05aa0392042c5450396103c087831109f6014400481150b9e253419d83cd018608dc2ad808503561c1409292d6822b15140e5840f021e0c44259849f09f6002408a838d0c060ccc06c8484822b151408a85450396103c0878332823b110421682aa822b1abc35a84150966127c0e586030d390446335869a821f15140288c9506d502061108287046d000e0018080821b000ca0b40ff800606ba07cc003064503d6001831e81e3000c22c40db80061d9a05bc0030dd901fe001854e80b7000c294403d8e9e1a54729402583ea0c2c01c80c9004a15e411b855d087e00f2012c0250a02032c0f687b2807b003c054835d06b100960128406806b109c01e400f83ee003a012c7590339003e0078025037219848f184ed0de613542eb80290f2600d425484a3095e12c41ed83dd07be09d43c185e700b613542eb81df005a056406d4035a3c613542eb82090806032c382836b02b207640bb402589aa175c82c807f01964e4c012800f0de613542eb86630d8a1a3c34a83f1006a470c05b84030946036e2428099046d02de1fb8543096a076423c80e080ff00942eb802906f213f4104849706ae013c25484a307ba0404016846f0d1e150c0ac83c2801f01fc26a85d720b24e7400740258bae00a43f486cd0d5a1b5406686630cc211bc98d85430bce0564012407f89fa1d64007405b800611642eb85b105ba1a5411b805984fa041a01ac12b029d009618884a4801f07542d84003801e009405b8059000600d435d805b01b501660078025129a00e40018029006a0ed402d918b00fe00343cb83390fb605fc5b6842d09821b4415f82bd00b102de2e2800c80b3016432a80b681b70ce43cb81950eb61f6c1ad88b90981022e0718514804b00940f8800e804b000c01a80250072022c06d871300b6000c01a839b001e462c3ed817f16da1304398843905e5036e19c808b80fe003203ac70300e901fe276800e809301240024075899e0bcc27840258006003c151833923a60032011c08b0049000e03a800f004613348ad84df00061a543498333063a1d3c0ea82f50aaa103c3e3865507ba096c10a8403066e064c01fc34b0909000e0018075001e008c266908709be0b6c01f80b3244607543e380d900fe11cc054800901350366240816f01c101fe797803f01b208ac11081e900fe1454382802d0c060f7c1a8840481b34e6483d807f01c1008e00780750046000c00b80ac807f076416c40238072003c0018023006a4174454800d08721c4438f88b9007d03562f3816c8183077410a87d90cb61bd42068cec816f19dc0cb4075800602dc03a80b9887e00e203ac42700e902de219800280eb003c01a80f100e902d63868038815b1c3405c4003801e0bcc0014075929a1c5201fd2230e11000e03a800f015a000c01f80bf018a048c07181d50f0a421c23880db005902c61b1837e80f303c401c403f801e421c0ea8003017e00fc24f84a101b6254401680790035000e0858002815b44e40074083818a000a03ac38d001d016e82e800e808303d41e4402580fe00b2011d18b001d0076280850504ed005e0128017000a09ca008c0f90791003e01a800f00821e0401180b10ce6004426e8167028e0072011c00f00ea113c011805b02be1cc40f98125057a0b540bb81d52636114c136405b808203540068075006a016a011c00f018200d4020878100660dbc100817f004604fc03a84c301aa003482187b921160c4c1a187330d461eec89a84871e5e05dc0ea815102ba490c05b80d704b1016e260896306dd010605a80ad00b6020c428800f00ea00d479780ff07420df40bf8157090e4bfc9218343021a0b54045807f024a036428a802d25620104477811506e61552086c035015a03fc1be80b50742055c03a84872486035c041817f25fe0d0c02d82ef001e) (ReplayFast.packedGroup 6 0x4a40ea842d08820f9c01d80ff056e137c266802b01ea033c149801506b60d8c178836509260182067c1d5019e175429c826e819f005421f81d5085a04a415b83e7088200ec26f84cd22b600ac84380130d6a4edc190836308ae141a009c0d7002a03d421682b7001e003421f83650d260ccc351840f1da60bc41ad8169002603ea015c1850b9612bc35c831d06661472014c00904ce101a007c5d709aa003c0148237019e1b4c066802b02031b7408340cf8cca003a014c00f0052154c33285d709aa033c369838709dd00a62eb800f09aa00a420186650201011630986d88073011401c4139871600e2053c0a7007102b60568038803b007401c409d8c260272023c047007104de9d180388227044c01c41058c260412038c071007103fe30980fe805f00bc01c4135826e00e2098c61308e103e630980f88133184c04c40f58c2603d2097c631007104b618780388257199c01c41218c26225a08bc61304e104562ed80388223153401c410f919600e2084c599007103ce309948281d3184c28840e58c26169a070c61320dd03562de803881931be401c40bb8c5600e205cc629007102c63138038815f17d401c40ab8b1200e2052c5fb0071028e2b880388143184c308409f8c6a00e2045c5c9007102262bd8038810b18b401c407b8c261052034d0190d7e4072031c1bf000d007e00f8062804f03ec013801f0bcd01960ea80b106c646ca02ac10901e501162e78044802b02bc2eb80c90b9e005402a81db00960ed420a4059902e02ca02ac0c9002a015402c826c80ab032405782670012206c03280690c5e09cc2ea825b0bce175c2e78015065a0cbc1458363023e010c02a84150d39015626f84cd0e5202645bc8485026200b2028c361030a116c0b2404d85aa0da200ac0c90f1a032405785330b9e002440d862f00a2015400a804d0086079c912807b0706475c1b4407b8a1a0b140d14055819202bc133800910360194028805480cb037ca284055819209cc29985c30bce099c3e084fb001201a402a862f103600b403282e10f6901a624d84a90809019606487c109f601540324051819209cc05785330b86179c2e780390bae077c12082630af2103408183990896038c06f802d065205642428e0f0efe0142032c2730f8200b40f586550a5e155a022c045080d01565bc8069023d013e73b86191cfd0116004819c807b112c34a83330e9e0eba01dc71d02520aaa002c009005200141158029046e00f401d80b9001208540e685e703aa022c04d85d9022204da01ec029000a0024116403b8bae06da018c637007100a60048055006202e40028009042a4cc485d8525088e0ccc01481cd0bce0ebc32c820d0012354c01f815f29a900a601880b90a4a0cfc01c90bb088e4cc401480050012355c39f86930d2a00f401f80890256095c1564031800a0024022804f00761cfc34a80888053002404280b9000a083426f80290a4a0dac4a6838d20b6111c1c186950aae05ac87b402989da002410a80b9000a083401485e709be0d2c19980ad075e112c242806526ba42ec018826f0bc6196412e90f702c62164422406580120152014c1d1039e00a49aa808a809718dc0324005800a0024059824300121e34004804b00ab075404d404b808a02e429293150122028c14840058172002401d800504f2026c292804b03b202ca025c0090076001406a80b3050a002401d8279042a07f40fd80b90012022c13681cd0096028405f80a500aa137c265851c80ab0494055404b817207341d7802d058601ea01dc04b008a070c13640058076073405c8009042a02cc0fe81fb075e112c05d80e501d2001412e8269005a0384095812d00aa1edc1fe84df08f611e408a8dfc80ab00b409790bb00aa051407840058116026c149809f0e86001408b910881d308fc11b83ff04d24c5414940e580121e32070c089109a0b3c17380f081ab00ec059836103fa02e40048215039a0ebc40780bb8012191432082cd05d203c201dc03b03fa02ca01dc343039a02e40048215075e02cc0fd81d5064e103c161803b04d902e629e8537046d029e18282a2811709bc453826c81130b7417680f0810b012c3c6407d84fa0cc203dc51507c501961a6803880a33a2430e8ed6801301ec03287590012076413180d50111002603287590116029c012807b0176151402881cb06d613448bf8143061a01f410381150012144c07480c9017215340c1400989a2019404287590a8a00240e583010bce07bc3c880690b12105408182fb01920fdc09285950e41029e03d80bb011601942a28051010a1d6400481cb04d6173c2e183fb07ea03841b5917f0bce039434c8c130efe105408180690d6a029c25a40e18bce022203dc54500a2019404287590012072c087826b00f60dac1c8879328de07640708641020611e48eb80a7094d01ee045810f0b8602ec2a280650eb21964180807b0aa1045627284a3024a0324204410f80ca022c01280bb0eb201442a281cb021e0dac2a184d10cb24adc07480c90e0a539c09284e508c5043e032875901160144042800906ba0764131946f01c2190423c888123ae053c09687b7289e08dc14481028177022c0288065010a1d6400484df129a133482e810f06ba07641c682630382038406c80bb08fe053c01f812d28de026432090bf046d043e045894d0072)))) (q (q (ReplayFast.packedGroup 6 0x403c18d810c8027143428983808023002405982970eb6005400882b90989004600081d5113e022c3ad84df0012005c08481150ac2004c83d8011090900560ea86bb04de407c05a80688023137c23b848302be05bc33a80710222045400294d501dd003e000800703aa002400b812509ca0d84481815b0b9603b425586b7025a000413780490379002e08984c48013003c064800b001246a2007c001002a0074008800f0e3a03ac1c9401d801200740438082803b00440078181002a037c071802d0016002416a942703360cd404b401180020024008801f01a2007400380b3084600240488122803b035c073800100220b9400583850692007200fc0eb002b00240858122802300240088123000e02cc2178090802303ac00a841d00161b041b283490022035c00ec46d0f7211a404b4011885e004200ac009011d004600483a680170044007800b00fd0046000800f00fe016c0048007016610bc04680370381003e00483ac8017000400840098012488c0008009058e003c005800d014e02cc00a81cb03ce01ac797802d01c605740bb82df29ba1d6c00e8699025603da00ec1cb001e002416380a703aa01c427d801d0102028c05d86931c16037200ec00101aa17840814015801e002416380a7016607541378047010a08b2008c05b083a02da004c00f002a0bcc0cd800b026a003400480110529005609c80ab03c1004e102835b27290046000833500b610bc03f400f823604640088013002a00740078205014a0a4411b82670269003e00e811b023200440098015001e08dc00f826d0522010c0fc87c0803f099c2d190890a7621340b8824c803b046c0088013003a003e05c800e803b046c08c80110026005411b801d040a0a441338106803b046c08c82730022004c00a823701aa0b4200ac0bb0f11004e13980130112005404f80d5025e00ba00ac0b1001f06f4157800e802700bc018869f015e029425d4011823609cc08c8011005e00740ea81bd1026035400980a50aa9004608d81f5023202e408d8011023604640ea801384e604ac13682911382010c9be907b012613ec3cd40118f1a090411d823704ce0a42007c27d0502097406340018022004c00084cd071a003c06c801f03960024014881b080e101414a83a507be010c0b881d90caa008c09987c0801f009c21f8014800300940008027001e005401a804b031a00aa01ac00f004e01ec33f80350026001431786f0806b183c015c027023a0052013c01300710096009801f0052002431785ca803f1e34009c011003e0ffc00481010025007e015905d006a00ec01e80b3006a009406180cb00221754134889f003e230c9b5806c803f1754009803501a600ac01284df0186032c00f80270c1a01b2013c02b078209a42ea802509be004c061801501c2028409085e70e0a15749358026807b004c01a80d3005613341e084df0196004400a820d053603bc01d85d507f206d400f809501520f3c01080448077004c0088100806b0094132826b103600f2012c02b0782133426f80130022003c00a828b004a02cc14d8035017a00240c9881b01de484c01d86e7013a039404c855b0f3500ee82d802a806b00ac1e084cd0026004400a85c307fe10fc8ad83c90dce0e94050402580260a1c1458011020e00ac1e084cd09be004c065800904d6064c0ee881b0316484c0128065014100ae00a802b00260edc01a8011076602bc052804103b2013c141826f00121bac01d404f8056030c00a8013076e00d402081d90166018c0658050808300440098041001201f404d404180560ecc0088015052a04dc01a403d865a09bc00480cc8057003c015807b00260054307811c805700f4007800d0196005400093fd087e04740158041066a3cbc078403d802a04740078013009600f4000404b8dce01ea01ec3db0605004e008823704d6004ca228107050a004c008823724660ee41dd85d50186032c0364013802208dc1d9800f0096004ca3e807a8027004411b82690186032c00a8013051e0a4c3a1806701f606c40d240138022013c00982db002208dc2e1826b04d217542f38011048a1a6c0fe82c88027003c008804b046e10041d9804f007a1b8c04e84ab00260fe41ff85c304d6175400a80b3053603bc0b787e3099203a428e404f802208dc1ff83b304d2032c00a804f01660a6c07789c105b61452027c05d039a013c02ec011046e09ac13480c3002a091c148805d034203ea027c0cb03f6145201ec00f002208dc1d9804b00260054878834108e6112c027829b053a02cc06d93070ca900ee88e80a880570054220905b00fd004e26f84e300f5004600a80110782004c0928007015602ca000c0010029004e008810f002600441e080350029004e1e88011802a10fc0ea802b0aa600ec00984e5030a172c008812709560392009c02b002a075401d8441001e004c03f807b024a46a2009c02b0aa6004c3038015087e00841ed91a30eb614ac9fe81d5261613848ad831d0d26098c2aa803d090a14241bd80f080270754015803b0aa6005421f80450142140c28b83dd0b4a047426f84cd22b6102420186950d26098c08b80130186032c004933906960cdc24286dd00dd00ee00a843f09c61ad41a783630c1e0744985832d023a12b4258818722b61b940b6837f0e0a0d542024001824a0002015c015087e) (ReplayFast.packedGroup 4 0xb541cb402f8006473c00640038022066400880050062002435d8003000e0d1402b800b066a49840788795005602cc40b877503ba046c10a802f049500c600281ad0007000c0198031000a0104004814d1209010682e8005008600440058349006200140af8007066a4984078879500aa00ac05f805880071aec27380050062010407884fb0472015400a8261008611dc1ca80bf0005010e1d4801a80830cd40084013803e004c019403d801a015c007400180020f2a01dc0010375000e0008105000500e60018001055900de0018001026100d6001800101f100ce000871c806300043ce402f800203cc001402ba3be000a014c0030002177a013c5af0005009600090e10005008e00086ce803f10c4001401d886a000a00bc4390005005600084d6802710ec00140118002016a007c07b0005002e00082e4801300041c2400780020bda002c003000210fc21c84410e3a016c02980210f3a00140d88385000e0b94276800d00120bdc19a849301e202cc3ba889504c6030496c80a880130cd401980f0800f000c00084390882417438e40058006000421c8441087e014c38e8021210e12748d1877a800700040028009000601e402f4005812e0004004801703aa002c0598297000e003c008835b098a004c0388111000a02d444a80ad200e)) (q (ReplayFast.packedGroup 3 0x1c0048017066a03c4007801a8013000c0058008801f075440980bf0d7600dc02a40098006001c35d8027001200f4007902d06e24062007c0070d760014004833501e200f43be80151e5e0a6401b84fb107e009410a839503ce00a4016807701c6040a004c0070d7646a41b68363001d001e00880070011004600480030017005c17940098006007403f40078006005c00f803501d6421c24e80fc80070044001800d0032001c0028033000601d4006400780260024003802b004600bc005800321fe0032017d0430f72451c42e846c8057000c11e800c80270bbc273802f000a0024484800b091a00ac00980390166) (q (ReplayFast.packedGroup 1 0x1c001800500120314006801f09c2008416a804d000200ec29b8333088e134c33185bb098e01cc19b803e801300140758003023e007c16a40078006) (ReplayFast.packedGroup 0 0xc0008038800713b4003800c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34095 : (runProg 6 (evenMask 217) (s34095,get4 s34095 0) p34095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h40 h64 h76 h78 h87 h88 h92 h93 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R (R Z7644 u88 88) u92 92),(R u1 Z3 1)⟩,⟨Z971,Z4864,Z971,Z971⟩,⟨Z1989,(R Z5482 u22 22),Z1989,Z1989⟩,⟨(R u87 Z2823 87),(R Z6276 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z177,Z4220,Z177,Z177⟩,⟨(R u87 Z1189 87),(R Z5115 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2239 107),Z5668,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6484 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z356,Z4497,Z356,Z356⟩,⟨Z1386,(R Z5212 u22 22),Z1386,Z1386⟩,⟨(R u113 Z2506 113),Z5806,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3301 124),(R Z6796 u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4752 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5347,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2668 124),Z6044,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3578,(R Z7315 u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4003,(R (R Z7696 u64 64) u92 92),(R u65 Z27 65)⟩,⟨Z999,Z4884,Z999,Z999⟩,⟨(R u40 Z2053 40),(R Z5508 u22 22),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2853,Z6334,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z225 65),Z4268,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5134 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 Z2317 109),Z5693,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z6554 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4572,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5245,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2522,Z5838,Z2522,Z2522⟩,⟨Z3353,(R (R Z6922 u16 16) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z764,Z4772,Z764,Z764⟩,⟨Z1775,Z5388,Z1775,Z1775⟩,⟨(R u113 Z2713 113),(R Z6100 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3637,(R (R (R Z7342 u16 16) u64 64) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4130 u22 22) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R Z5060 u78 78),Z1031,Z1031⟩,⟨(R u40 Z2069 40),Z5615,(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨(R u113 Z2924 113),Z6390,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z277,(R Z4344 u22 22),Z277,Z277⟩,⟨Z1296,(R Z5163 u78 78),Z1296,Z1296⟩,⟨(R u45 Z2335 45),Z5760,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u30 Z3177 30),Z6674,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u76 Z488 76),Z4628,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u30 (R Z1545 u22 22) 30),Z5276,(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u113 Z2556 113),Z5865,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,(R Z7173 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R Z827 u78 78),Z4798,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u40 Z1849 40),(R Z5431 u22 22),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2769,Z6162,Z2769,Z2769⟩,⟨Z3763,(R (R Z7391 u16 16) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4168 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5082 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z2203 u108 108),Z5636,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 Z2983 124),Z6442,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z330,Z4454,Z330,Z330⟩,⟨Z1342,(R Z5182 u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5779,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3237,(R Z6736 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z551 107),Z4688,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5306,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2616 113),(R Z5990 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R Z7250 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z922,Z4834,Z922,Z922⟩,⟨(R u109 Z1930 109),(R Z5452 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2785,Z6216,Z2785,Z2785⟩,⟨Z3817,(R Z7448 u92 92),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R Z7660 u88 88),(R u1 Z9 1)⟩,⟨Z982,Z4869,Z982,Z982⟩,⟨(R Z1993 u104 104),(R Z5489 u22 22),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2830,Z6294,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z181 76),Z4233,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1193 87),(R Z5120 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2244 43),Z5675,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R (R Z6492 u64 64) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u40 Z363 40),Z4506,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1401,(R Z5216 u22 22),Z1401,Z1401⟩,⟨(R u113 Z2510 113),Z5818,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3305,(R Z6822 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4758 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1731,Z5358,Z1731,Z1731⟩,⟨(R u124 Z2672 124),(R Z6054 u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3585,(R (R Z7320 u16 16) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4026,(R (R Z7747 u64 64) u92 92),(R u65 Z31 65)⟩,⟨Z1003,Z4889,Z1003,Z1003⟩,⟨(R u40 Z2057 40),Z5591,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2868,(R Z6348 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z5149 u78 78),Z1254,Z1254⟩,⟨(R u109 Z2322 109),Z5698,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3134 109),(R Z6564 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u1 Z420 1),Z4584,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5250,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u49 Z2528 49),Z5843,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3376,(R (R Z6931 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z775,Z4779,Z775,Z775⟩,⟨Z1781,Z5395,Z1781,Z1781⟩,⟨(R u113 Z2720 113),Z6118,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3710,(R (R Z7357 u16 16) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4140 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5066 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5621,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z6402 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z289,(R Z4352 u22 22),Z289,Z289⟩,⟨(R u30 Z1308 30),(R Z5167 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u45 Z2339 45),Z5764,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,Z6682,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z500 76),Z4648,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1582,Z5286,Z1582,Z1582⟩,⟨(R u49 Z2576 49),Z5958,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,(R Z7183 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4804 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R Z5436 u22 22),Z1867,Z1867⟩,⟨Z2773,Z6174,Z2773,Z2773⟩,⟨Z3769,(R Z7399 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R Z5087 u78 78),Z1131,Z1131⟩,⟨(R u43 Z2213 43),Z5642,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2987 124),(R Z6452 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z335,Z4463,Z335,Z335⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5188 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5785,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3258,(R (R Z6767 u16 16) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u107 Z558 107),Z4696,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1616 87),(R Z5314 u22 22),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2647,Z6002,Z2647,Z2647⟩,⟨Z3545,(R Z7277 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z927,Z4841,Z927,Z927⟩,⟨Z1949,(R Z5466 u22 22),Z1949,Z1949⟩,⟨Z2792,Z6226,Z2792,Z2792⟩,⟨Z3842,(R Z7467 u64 64),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3981,(R Z7678 u88 88),(R u65 Z19 65)⟩,⟨Z991,Z4874,Z991,Z991⟩,⟨(R Z2043 u104 104),(R Z5495 u22 22),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2834,(R Z6304 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z186,Z4238,Z186,Z186⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5125 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 Z2307 45),Z5681,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3080 124),Z6518,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u40 Z372 40),Z4556,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1410 u92 92),(R Z5221 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2514 113),Z5823,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3309 124),(R (R Z6847 u64 64) u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4762 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z5375,Z1755,Z1755⟩,⟨Z2681,Z6074,Z2681,Z2681⟩,⟨Z3603,(R (R Z7332 u16 16) u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,(R Z7847 u64 64),(R u1 Z38 1)⟩,⟨Z1007,Z4894,Z1007,Z1007⟩,⟨(R u40 Z2061 40),Z5596,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R Z2888 u88 88),Z6358,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z258,(R Z4318 u22 22),Z258,Z258⟩,⟨(R u93 Z1281 93),(R Z5153 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2326 109),Z5704,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3143 109),Z6614,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1518 93),Z5256,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2532 49),Z5852,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,(R (R Z6981 u64 64) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z810 76),(R Z4784 u22 22),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u43 Z1792 43),Z5403,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2756 u22 22),(R Z6130 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3733,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5071 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2169,Z5626,Z2169,Z2169⟩,⟨(R Z2968 u60 60),(R Z6412 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4424,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1314 30),(R Z5172 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 Z2360 109),Z5769,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u94 94),Z6694,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z512,Z4660,Z512,Z512⟩,⟨(R u93 Z1601 93),Z5291,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2588 49),Z5970,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3495,Z7194,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4809 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z5441 u22 22),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨Z2777,(R Z6186 u88 88),Z2777,Z2777⟩,⟨Z3794,(R (R Z7424 u88 88) u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4188 u78 78),Z141,Z141⟩,⟨(R Z1144 u88 88),(R (R Z5093 u22 22) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2225 43),Z5648,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,(R Z6464 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u87 Z342 87),Z4474,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1361,Z5195,Z1361,Z1361⟩,⟨(R Z2484 u108 108),Z5791,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3263,(R Z6777 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z602 76),Z4708,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u30 Z1636 30),(R Z5319 u22 22),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u124 Z2659 124),Z6016,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3551,(R (R Z7295 u16 16) u88 88),Z3551,Z3551⟩⟩,⟨⟨Z936,Z4845,Z936,Z936⟩,⟨(R u40 Z1959 40),(R Z5471 u22 22),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2815,(R Z6242 u16 16),Z2815,Z2815⟩,⟨Z3849,(R (R Z7511 u64 64) u88 88),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u22 22),(R (R Z7684 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z995,Z4879,Z995,Z995⟩,⟨Z2048,(R Z5501 u22 22),Z2048,Z2048⟩,⟨(R u40 Z2846 40),Z6320,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u1 Z195 1),Z4248,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,(R Z5130 u78 78),Z1219,Z1219⟩,⟨(R u109 Z2313 109),Z5686,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6540 u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z384,Z4564,Z384,Z384⟩,⟨Z1415,Z5239,Z1415,Z1415⟩,⟨(R u113 Z2518 113),Z5828,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3322,(R Z6889 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z748 u16 16),(R Z4767 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,Z5380,Z1770,Z1770⟩,⟨(R u49 Z2693 49),Z6090,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3619,(R (R Z7338 u16 16) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4124 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,Z4900,Z1011,Z1011⟩,⟨(R u40 Z2065 40),Z5610,(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6382,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4329 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1287 93),(R Z5158 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2331 45),Z5755,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6638,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z478,Z4616,Z478,Z478⟩,⟨(R u30 Z1538 30),Z5271,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u113 Z2552 113),Z5858,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3420,(R (R Z7058 u16 16) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z820 76),Z4793,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u107 Z1827 107),Z5410,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2762,Z6152,Z2762,Z2762⟩,⟨Z3758,(R (R Z7382 u16 16) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4160 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1071 87),(R Z5078 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2178,Z5631,Z2178,Z2178⟩,⟨(R u124 Z2975 124),Z6430,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z309,Z4444,Z309,Z309⟩,⟨(R u30 Z1324 30),(R Z5177 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5774,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),Z6713,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4676,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u87 Z1607 87),Z5299,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2605 113),Z5978,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,(R Z7226 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z907,Z4828,Z907,Z907⟩,⟨Z1890,(R Z5447 u22 22),Z1890,Z1890⟩,⟨Z2781,Z6202,Z2781,Z2781⟩,⟨Z3811,Z7436,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z173,Z4202,Z173,Z173⟩,⟨(R u87 Z1185 87),(R (R Z5097 u22 22) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2235 107),Z5664,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3011 43),(R Z6476 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z346 87),Z4488,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨(R u49 Z2492 49),Z5798,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u124 Z3295 124),(R Z6783 u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4720,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5323 u22 22),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u124 Z2663 124),Z6024,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3559,(R Z7305 u16 16),Z3559,Z3559⟩⟩,⟨⟨(R u87 Z967 87),Z4860,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1979,(R Z5475 u22 22),Z1979,Z1979⟩,⟨Z2819,(R (R Z6254 u16 16) u92 92),Z2819,Z2819⟩,⟨Z3868,(R Z7573 u88 88),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R (R Z7647 u88 88) u92 92),(R u1 Z4 1)⟩,⟨(R u87 Z979 87),Z4866,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1990 u104 104),(R Z5483 u22 22),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2827,(R Z6280 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z178 76),Z4224,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u87 Z1190 87),(R Z5117 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2240 107),Z5670,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6486 u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u40 Z357 40),Z4498,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1397,(R Z5213 u22 22),Z1397,Z1397⟩,⟨(R u113 Z2507 113),Z5807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3302 124),Z6801,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4753 u22 22) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5350,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 Z2669 124),Z6046,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3581,(R Z7316 u16 16),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4004,Z7710,(R u65 Z28 65)⟩,⟨Z1000,Z4885,Z1000,Z1000⟩,⟨(R u40 Z2054 40),Z5588,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u40 Z2856 40),Z6338,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z226 65),Z4274,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5136 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u109 Z2319 109),Z5694,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3108 45),(R Z6558 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4574,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u93 Z1503 93),Z5246,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2523 49),Z5839,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,(R Z6925 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z772,Z4774,Z772,Z772⟩,⟨Z1778,Z5390,Z1778,Z1778⟩,⟨(R u113 Z2714 113),Z6102,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,(R (R Z7343 u16 16) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4131 u22 22) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5061 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2102,Z5616,Z2102,Z2102⟩,⟨(R u113 Z2928 113),Z6392,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z283,(R Z4346 u22 22),Z283,Z283⟩,⟨(R u93 Z1299 93),(R Z5164 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2336 45),Z5761,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3179 u64 64),Z6676,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4632,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1572,Z5278,Z1572,Z1572⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R (R Z7176 u16 16) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4800 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u40 Z1850 40),(R Z5433 u22 22),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨Z2770,(R Z6166 u64 64),Z2770,Z2770⟩,⟨Z3764,(R Z7392 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4170 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5083 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R Z2204 u108 108),Z5638,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2984 124),Z6444,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4456,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1343,(R Z5183 u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5781,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3241,(R Z6763 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u107 Z554 107),Z4690,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5308,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2617 113),(R Z5992 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3522,(R Z7255 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z923,Z4836,Z923,Z923⟩,⟨(R u109 Z1931 109),(R Z5453 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2786,Z6218,Z2786,Z2786⟩,⟨Z3823,(R Z7451 u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R (R Z7666 u64 64) u88 88),(R u1 Z12 1)⟩,⟨Z986,Z4870,Z986,Z986⟩,⟨Z1994,(R Z5492 u22 22),Z1994,Z1994⟩,⟨(R u87 Z2831 87),Z6296,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u76 Z182 76),Z4234,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1194 87),(R Z5121 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2247 43),Z5676,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R Z6494 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z365,Z4508,Z365,Z365⟩,⟨(R Z1407 u92 92),(R Z5217 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2511 113),Z5819,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3306,(R Z6824 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u30 Z677 30),(R Z4759 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1742,Z5361,Z1742,Z1742⟩,⟨Z2673,(R Z6056 u88 88),Z2673,Z2673⟩,⟨Z3598,(R (R Z7322 u16 16) u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4028,(R (R Z7753 u64 64) u92 92),(R u65 Z32 65)⟩,⟨Z1004,Z4890,Z1004,Z1004⟩,⟨(R u40 Z2058 40),Z5592,(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨Z2871,Z6350,Z2871,Z2871⟩⟩,⟨⟨Z244,Z4306,Z244,Z244⟩,⟨(R Z1275 u29 29),(R Z5150 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),(R (R Z6566 u64 64) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4586,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5252,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u49 Z2529 49),Z5845,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R Z6975 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z776,Z4780,Z776,Z776⟩,⟨Z1782,Z5398,Z1782,Z1782⟩,⟨Z2731,Z6120,Z2731,Z2731⟩,⟨Z3716,(R (R Z7358 u16 16) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5067 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5623,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,(R Z6404 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z292,(R Z4362 u22 22),Z292,Z292⟩,⟨Z1311,(R Z5168 u78 78),Z1311,Z1311⟩,⟨(R u109 Z2356 109),Z5766,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,Z6684,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z501 76),Z4650,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1591,Z5287,Z1591,Z1591⟩,⟨(R u49 Z2579 49),Z5960,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R Z7186 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4806 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R Z5437 u22 22),Z1873,Z1873⟩,⟨Z2774,Z6178,Z2774,Z2774⟩,⟨Z3773,(R Z7401 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4182 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5089 u22 22) u78 78),Z1140,Z1140⟩,⟨(R u43 Z2214 43),Z5643,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2988 124),(R (R Z6454 u88 88) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u87 Z336 87),Z4464,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5189 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2477,Z5788,Z2477,Z2477⟩,⟨Z3260,(R (R Z6769 u16 16) u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z592 76),Z4702,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1625,(R Z5315 u22 22),Z1625,Z1625⟩,⟨(R Z2649 u60 60),Z6010,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3546,(R Z7291 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z932,Z4842,Z932,Z932⟩,⟨Z1950,(R Z5467 u22 22),Z1950,Z1950⟩,⟨Z2795,(R Z6230 u64 64),Z2795,Z2795⟩,⟨Z3843,(R Z7488 u64 64),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3982,(R Z7679 u88 88),(R u65 Z20 65)⟩,⟨Z992,Z4876,Z992,Z992⟩,⟨(R Z2044 u104 104),(R Z5497 u22 22),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2840,(R Z6310 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z187 76),Z4240,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5126 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 Z2308 45),Z5682,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3083 124),Z6522,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4558,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1411 u92 92),Z5235,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2515 113),Z5824,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3314,(R Z6880 u64 64),Z3314,Z3314⟩⟩,⟨⟨Z724,(R Z4763 u78 78),Z724,Z724⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨(R u49 Z2682 49),Z6082,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R Z7850 u64 64),(R u1 Z40 1)⟩,⟨Z1008,Z4896,Z1008,Z1008⟩,⟨(R u40 Z2062 40),Z5597,(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6362 u92 92),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z262,(R Z4320 u22 22),Z262,Z262⟩,⟨Z1283,(R Z5155 u78 78),Z1283,Z1283⟩,⟨(R u109 Z2327 109),Z5707,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3145 109),Z6618,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z455,Z4600,Z455,Z455⟩,⟨(R u30 Z1531 30),Z5268,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u113 Z2549 113),Z5853,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,(R (R Z7000 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z811,Z4789,Z811,Z811⟩,⟨(R u107 Z1815 107),Z5404,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2757 u22 22),(R Z6132 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3735,(R Z7372 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z87,(R Z4154 u78 78),Z87,Z87⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5073 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2175,Z5627,Z2175,Z2175⟩,⟨(R Z2970 u60 60),Z6420,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z4430,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1318 30),(R Z5173 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 Z2361 109),Z5770,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3209 u94 94),Z6696,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u43 Z525 43),Z4668,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1602 93),Z5293,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2602 113),Z5972,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,Z7195,Z3496,Z3496⟩⟩,⟨⟨(R Z904 u22 22),(R Z4811 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1887 u108 108),(R Z5442 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2778,(R Z6188 u88 88),Z2778,Z2778⟩,⟨Z3795,(R Z7429 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4192,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5094 u22 22) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2232 107),Z5649,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,(R Z6466 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u87 Z343 87),Z4476,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1362,Z5198,Z1362,Z1362⟩,⟨(R (R Z2486 u104 104) u108 108),Z5792,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u124 Z3291 124),(R (R Z6778 u16 16) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4714,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5320 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2660,Z6018,Z2660,Z2660⟩,⟨Z3553,(R Z7296 u16 16),Z3553,Z3553⟩⟩,⟨⟨(R Z957 u23 23),Z4847,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1962,(R Z5472 u22 22),Z1962,Z1962⟩,⟨Z2816,(R Z6244 u16 16),Z2816,Z2816⟩,⟨Z3854,(R Z7526 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R (R Z7686 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z996,Z4881,Z996,Z996⟩,⟨(R u40 Z2050 40),(R Z5502 u22 22),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2847,Z6322,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z200 1),Z4252,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1220,(R Z5131 u78 78),Z1220,Z1220⟩,⟨(R u109 Z2314 109),Z5688,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6542 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z390,Z4566,Z390,Z390⟩,⟨Z1418,Z5241,Z1418,Z1418⟩,⟨(R u113 Z2519 113),Z5831,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,(R Z6905 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z749 u16 16),Z4768,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,Z5381,Z1771,Z1771⟩,⟨(R u49 Z2694 49),Z6092,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3620,(R (R Z7339 u16 16) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4126 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z4903,Z1018,Z1018⟩,⟨(R u40 Z2066 40),Z5611,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2893,Z6384,Z2893,Z2893⟩⟩,⟨⟨(R Z272 u22 22),(R Z4330 u22 22),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1290,(R Z5159 u78 78),Z1290,Z1290⟩,⟨(R u45 Z2332 45),Z5756,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z6640,Z3158,Z3158⟩⟩,⟨⟨(R Z480 u12 12),Z4620,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u30 (R (R Z1540 u22 22) u29 29) 30),Z5272,(R u30 (R (R Z1540 u22 22) u29 29) 30),(R u30 (R (R Z1540 u22 22) u29 29) 30)⟩,⟨(R u113 Z2553 113),Z5859,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R (R Z7067 u16 16) u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z821 76),Z4794,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1828 107),Z5411,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2763,Z6154,Z2763,Z2763⟩,⟨Z3759,(R Z7388 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4162 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1072 87),(R Z5079 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨(R u124 Z2976 124),Z6432,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z323 u23 23),Z4448,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1325 30),(R Z5178 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5775,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),(R Z6715 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4678,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5301,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u113 Z2612 113),Z5980,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3510,(R Z7238 u92 92),Z3510,Z3510⟩⟩,⟨⟨(R Z908 u22 22),Z4831,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u109 Z1918 109),(R Z5448 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2782,Z6206,Z2782,Z2782⟩,⟨Z3813,Z7442,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z174,Z4204,Z174,Z174⟩,⟨(R u87 Z1186 87),(R (R Z5098 u22 22) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2236 107),Z5665,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3018 43),(R Z6478 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z348,Z4492,Z348,Z348⟩,⟨Z1382,Z5206,Z1382,Z1382⟩,⟨(R u49 Z2495 49),Z5801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u124 Z3296 124),Z6788,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4730,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z5325 u22 22),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u124 Z2665 124),Z6032,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3561,(R (R Z7306 u16 16) u64 64),Z3561,Z3561⟩⟩,⟨⟨(R u87 Z968 87),Z4861,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1986,(R Z5476 u22 22),Z1986,Z1986⟩,⟨(R u87 Z2820 87),(R (R Z6256 u16 16) u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3873,(R (R Z7577 u64 64) u88 88),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R (R Z7649 u88 88) u92 92),(R u1 Z5 1)⟩,⟨(R u87 Z980 87),Z4867,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1991 u104 104),(R Z5484 u22 22),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u87 Z2828 87),(R Z6284 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z179,Z4228,Z179,Z179⟩,⟨(R u87 Z1191 87),(R Z5118 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R u107 Z2241 107) u108 108),Z5671,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u107 Z3037 107),(R Z6488 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z359,Z4499,Z359,Z359⟩,⟨Z1398,(R Z5214 u22 22),Z1398,Z1398⟩,⟨(R u113 Z2508 113),Z5816,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3303 124),(R Z6805 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4755 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5351,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2670,Z6048,Z2670,Z2670⟩,⟨Z3582,(R Z7317 u16 16),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4010,(R Z7732 u64 64),(R u65 Z29 65)⟩,⟨Z1001,Z4887,Z1001,Z1001⟩,⟨(R u40 Z2055 40),Z5589,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2859 40),Z6340,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z227 65),Z4276,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5137 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u109 Z2320 109),Z5696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3117 45),(R Z6560 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4576,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 Z1504 93),Z5248,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u49 Z2526 49),Z5841,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R Z6927 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z773,Z4777,Z773,Z773⟩,⟨Z1779,Z5391,Z1779,Z1779⟩,⟨(R u113 Z2718 113),Z6110,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3707,(R Z7351 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4132 u22 22) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5064 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5619,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),Z6394,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z285,(R Z4348 u22 22),Z285,Z285⟩,⟨Z1304,(R Z5165 u78 78),Z1304,Z1304⟩,⟨(R u45 Z2337 45),Z5762,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3185,Z6678,Z3185,Z3185⟩⟩,⟨⟨Z495,Z4636,Z495,Z495⟩,⟨Z1578,Z5281,Z1578,Z1578⟩,⟨(R u113 Z2558 113),Z5871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,(R Z7177 u16 16),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4801 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u40 Z1856 40),(R Z5434 u22 22),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2771,(R Z6170 u16 16),Z2771,Z2771⟩,⟨Z3765,(R (R Z7394 u16 16) u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4172 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R Z5084 u78 78),Z1127,Z1127⟩,⟨(R Z2205 u108 108),Z5639,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u124 Z2985 124),(R Z6446 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z333,Z4461,Z333,Z333⟩,⟨Z1353,(R Z5185 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5782,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3242,(R Z6764 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u107 Z556 107),Z4692,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1614 93),Z5309,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2626,Z5998,Z2626,Z2626⟩,⟨Z3524,(R (R Z7256 u64 64) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z924,Z4837,Z924,Z924⟩,⟨(R u109 Z1936 109),(R Z5464 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2787,Z6220,Z2787,Z2787⟩,⟨Z3825,(R (R Z7452 u64 64) u92 92),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3978 u78 78),(R Z7668 u88 88),(R u1 Z16 1)⟩,⟨Z989,Z4871,Z989,Z989⟩,⟨(R Z1995 u104 104),(R Z5493 u22 22),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u87 Z2832 87),Z6298,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u76 Z184 76),Z4236,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5122 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 Z2300 45),Z5678,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3045 107),Z6508,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u40 Z366 40),Z4512,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1408 u92 92),(R Z5218 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2512 113),Z5821,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3307 124),(R (R Z6828 u64 64) u88 88),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4760 u78 78),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1745,Z5373,Z1745,Z1745⟩,⟨(R u124 Z2674 124),(R Z6062 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3601,(R Z7327 u16 16),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,(R (R Z7765 u64 64) u92 92),(R u65 Z34 65)⟩,⟨Z1005,Z4892,Z1005,Z1005⟩,⟨(R u40 Z2059 40),Z5593,(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨Z2877,Z6352,Z2877,Z2877⟩⟩,⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R Z1276 u29 29),(R Z5151 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 Z2324 109),Z5701,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),(R (R Z6568 u64 64) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z437 65),Z4588,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5253,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u49 Z2530 49),Z5846,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,(R Z6978 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z808 76),Z4782,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1784,Z5399,Z1784,Z1784⟩,⟨Z2734,(R Z6124 u88 88),Z2734,Z2734⟩,⟨Z3719,(R (R Z7359 u16 16) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5068 u78 78),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5624,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2963,Z6406,Z2963,Z2963⟩⟩,⟨⟨(R Z294 u78 78),(R Z4364 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1312 30),(R Z5170 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2357 109),Z5767,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u94 94),(R Z6686 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z505,Z4652,Z505,Z505⟩,⟨(R u93 Z1599 93),Z5288,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2586 49),Z5962,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4807 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R Z5438 u22 22),Z1879,Z1879⟩,⟨Z2775,Z6182,Z2775,Z2775⟩,⟨Z3774,Z7406,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4184 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5090 u22 22) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u43 Z2221 43),Z5645,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2989,(R (R Z6456 u88 88) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u87 Z340 87),Z4466,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5192 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5789,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3261,(R Z6774 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z593 76),Z4704,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1626 30),(R Z5317 u22 22),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R Z2650 u60 60),Z6012,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3547,(R Z7293 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z933,Z4843,Z933,Z933⟩,⟨(R u40 Z1955 40),(R Z5468 u22 22),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2804,(R Z6232 u64 64),Z2804,Z2804⟩,⟨Z3845,(R (R Z7502 u88 88) u92 92),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R (R Z7681 u64 64) u88 88),(R u65 Z21 65)⟩,⟨Z993,Z4877,Z993,Z993⟩,⟨(R Z2046 u104 104),(R Z5498 u22 22),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u40 Z2843 40),(R Z6312 u92 92),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z190,Z4245,Z190,Z190⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5128 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 Z2311 45),Z5683,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3089 124),(R Z6530 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z380,Z4560,Z380,Z380⟩,⟨Z1412,Z5237,Z1412,Z1412⟩,⟨(R u113 Z2516 113),Z5826,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z6883 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),(R Z4764 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,Z5377,Z1768,Z1768⟩,⟨(R u49 Z2687 49),Z6084,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3614,(R (R Z7335 u16 16) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4048,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z4897,Z1009,Z1009⟩,⟨(R u40 Z2063 40),Z5608,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6364 u92 92),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4322 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1284,(R Z5156 u78 78),Z1284,Z1284⟩,⟨(R u109 Z2328 109),Z5753,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6620,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z459,Z4604,Z459,Z459⟩,⟨(R u30 Z1532 30),Z5269,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u113 Z2550 113),Z5855,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3415,(R Z7021 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z812,Z4791,Z812,Z812⟩,⟨(R u107 Z1818 107),Z5406,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2759 u22 22),Z6138,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3737,(R (R Z7376 u16 16) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R Z4156 u78 78),Z88,Z88⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5075 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2176,Z5628,Z2176,Z2176⟩,⟨(R Z2972 u60 60),Z6422,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z4432,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1319 30),(R Z5174 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 Z2363 109),Z5772,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3210 u94 94),(R Z6706 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u43 Z530 43),Z4672,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u87 Z1603 87),Z5296,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2603 113),Z5974,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,Z7200,Z3498,Z3498⟩⟩,⟨⟨(R Z905 u22 22),(R Z4812 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1888 u104 104) u108 108),(R Z5444 u22 22),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨Z2779,Z6190,Z2779,Z2779⟩,⟨Z3800,(R (R Z7433 u64 64) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4194 u22 22),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1146 u94 94),(R (R Z5095 u22 22) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u107 Z2233 107),Z5652,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,(R Z6468 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z344,Z4480,Z344,Z344⟩,⟨Z1365,Z5200,Z1365,Z1365⟩,⟨(R u49 Z2490 49),Z5794,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3292,Z6779,Z3292,Z3292⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4716,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1661,(R Z5321 u22 22),Z1661,Z1661⟩,⟨Z2661,Z6020,Z2661,Z2661⟩,⟨Z3555,(R (R Z7297 u16 16) u92 92),Z3555,Z3555⟩⟩,⟨⟨(R Z958 u23 23),Z4848,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1975,(R Z5473 u22 22),Z1975,Z1975⟩,⟨(R u87 Z2817 87),(R (R Z6246 u16 16) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3861,(R (R Z7530 u64 64) u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R (R Z7687 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z997,Z4882,Z997,Z997⟩,⟨(R u40 Z2051 40),(R Z5504 u22 22),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u40 Z2850 40),Z6330,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4254 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1221,(R Z5132 u78 78),Z1221,Z1221⟩,⟨(R u109 Z2315 109),Z5689,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6550 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z400 u88 88),Z4568,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1424,Z5242,Z1424,Z1424⟩,⟨(R u113 Z2520 113),Z5834,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3325,(R Z6918 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z750,(R Z4769 u22 22),Z750,Z750⟩,⟨Z1772,Z5382,Z1772,Z1772⟩,⟨(R u113 Z2708 113),Z6094,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3632,(R (R Z7340 u16 16) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4128 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z5057 u78 78),Z1019,Z1019⟩,⟨(R u40 Z2067 40),Z5612,(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨(R u49 Z2902 49),Z6386,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4331 u22 22),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u93 Z1292 93),(R Z5160 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2333 45),Z5757,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u30 Z3165 30),Z6646,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R Z483 u12 12),Z4624,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),Z5273,(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u113 Z2554 113),Z5862,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R Z7157 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z822 76),Z4795,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1833,Z5413,Z1833,Z1833⟩,⟨Z2764,Z6156,Z2764,Z2764⟩,⟨Z3760,(R Z7389 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4164 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z5080 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2201,Z5633,Z2201,Z2201⟩,⟨Z2978,Z6434,Z2978,Z2978⟩⟩,⟨⟨Z328,Z4450,Z328,Z328⟩,⟨(R u30 Z1326 30),(R Z5179 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5777,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),(R Z6719 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4680,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1610 93),Z5303,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2613 113),(R Z5984 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,Z7240,Z3517,Z3517⟩⟩,⟨⟨Z920,Z4832,Z920,Z920⟩,⟨(R u109 Z1924 109),(R Z5449 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2783,Z6208,Z2783,Z2783⟩,⟨Z3814,(R Z7443 u64 64),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4214,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1187 87),(R (R Z5100 u22 22) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2237 107),Z5666,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6480 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z353,Z4494,Z353,Z353⟩,⟨Z1383,(R Z5209 u22 22),Z1383,Z1383⟩,⟨(R u49 Z2499 49),Z5803,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3297 124),(R Z6792 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5326 u22 22),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2666,Z6034,Z2666,Z2666⟩,⟨Z3572,(R (R Z7308 u16 16) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u87 Z969 87),Z4862,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1987,(R Z5477 u22 22),Z1987,Z1987⟩,⟨Z2821,(R Z6262 u16 16),Z2821,Z2821⟩,⟨Z3874,(R (R Z7596 u64 64) u92 92),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u1 Z8 1)⟩,⟨(R u87 Z981 87),Z4868,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1992 u104 104),(R Z5486 u22 22),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u87 Z2829 87),(R (R Z6292 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z180,Z4232,Z180,Z180⟩,⟨(R u87 Z1192 87),(R Z5119 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2243 43),Z5674,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),(R (R Z6490 u64 64) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u40 Z360 40),Z4500,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1400,(R Z5215 u22 22),Z1400,Z1400⟩,⟨(R u113 Z2509 113),Z5817,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3304,(R (R Z6819 u88 88) u92 92),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4756 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5353,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2671 124),Z6050,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3583,(R (R Z7319 u16 16) u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4012,(R Z7746 u92 92),(R u65 Z30 65)⟩,⟨Z1002,Z4888,Z1002,Z1002⟩,⟨(R u40 Z2056 40),Z5590,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2867,Z6342,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z231 65),Z4280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1227 u22 22),(R Z5148 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u109 Z2321 109),Z5697,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3119 45),(R Z6562 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u1 Z414 1),Z4582,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5249,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u49 Z2527 49),Z5842,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,(R Z6930 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z774,Z4778,Z774,Z774⟩,⟨Z1780,Z5392,Z1780,Z1780⟩,⟨(R u113 Z2719 113),Z6114,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,(R (R Z7354 u16 16) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4138 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R Z5065 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5620,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R Z6398 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z286,(R Z4350 u22 22),Z286,Z286⟩,⟨Z1307,(R Z5166 u78 78),Z1307,Z1307⟩,⟨(R u45 Z2338 45),Z5763,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,Z6680,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z499 76),Z4644,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1579,Z5283,Z1579,Z1579⟩,⟨Z2575,Z5875,Z2575,Z2575⟩,⟨Z3467,(R (R Z7178 u16 16) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4803 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R Z5435 u22 22),Z1866,Z1866⟩,⟨Z2772,(R Z6172 u16 16),Z2772,Z2772⟩,⟨Z3767,(R (R Z7396 u16 16) u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4174 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R Z5086 u78 78),Z1128,Z1128⟩,⟨Z2206,Z5641,Z2206,Z2206⟩,⟨(R u124 Z2986 124),(R Z6450 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u87 Z334 87),Z4462,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5186 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2435,Z5784,Z2435,Z2435⟩,⟨Z3246,(R Z6765 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u107 Z557 107),Z4694,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1615 87),Z5312,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2628,Z6000,Z2628,Z2628⟩,⟨Z3525,(R Z7271 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z926,Z4839,Z926,Z926⟩,⟨Z1943,(R Z5465 u22 22),Z1943,Z1943⟩,⟨Z2789,Z6222,Z2789,Z2789⟩,⟨Z3833,Z7466,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u78 78),(R (R Z7672 u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z990,Z4872,Z990,Z990⟩,⟨(R u40 Z2006 40),(R Z5494 u22 22),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u87 Z2833 87),Z6300,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u76 Z185 76),Z4237,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5123 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 Z2301 45),Z5680,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3079 124),Z6514,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u40 Z369 40),Z4554,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1409 u92 92),(R Z5220 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2513 113),Z5822,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3308 124),(R Z6843 u92 92),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4761 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1754,Z5374,Z1754,Z1754⟩,⟨Z2677,(R Z6064 u92 92),Z2677,Z2677⟩,⟨Z3602,(R (R Z7331 u16 16) u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z35,Z4032,Z7843,Z35⟩,⟨Z1006,Z4893,Z1006,Z1006⟩,⟨(R u40 Z2060 40),Z5594,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R Z2887 u104 104),(R Z6356 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z249,Z4312,Z249,Z249⟩,⟨(R Z1279 u29 29),(R Z5152 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 Z2325 109),Z5703,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6610,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5254,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u49 Z2531 49),Z5849,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3384,(R Z6980 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z809 76),Z4783,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u43 Z1789 43),Z5401,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2748,Z6126,Z2748,Z2748⟩,⟨Z3722,(R (R Z7360 u16 16) u92 92),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4150 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5069 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2155,Z5625,Z2155,Z2155⟩,⟨Z2965,(R Z6410 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z295 u78 78),(R Z4368 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1313 30),(R Z5171 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2358 109),Z5768,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u94 94),Z6690,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z510 u78 78),Z4656,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5290,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u49 Z2587 49),Z5964,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3493,(R Z7192 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4808 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1884 u104 104) u108 108),(R Z5439 u22 22),(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2776,Z6184,Z2776,Z2776⟩,⟨Z3793,(R Z7410 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z139,(R Z4186 u78 78),Z139,Z139⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5092 u22 22) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2224 43),Z5646,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2990,(R Z6462 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z341,Z4468,Z341,Z341⟩,⟨Z1360,(R Z5193 u22 22),Z1360,Z1360⟩,⟨(R (R Z2483 u104 104) u108 108),Z5790,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3262,(R Z6775 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R u76 Z596 76),Z4706,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u30 Z1627 30),(R Z5318 u22 22),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2651,Z6014,Z2651,Z2651⟩,⟨Z3550,(R Z7294 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z934,Z4844,Z934,Z934⟩,⟨(R u40 Z1956 40),(R Z5469 u22 22),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2810 u23 23),(R Z6236 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3847,(R Z7507 u88 88),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R Z7682 u88 88),(R u65 Z22 65)⟩,⟨Z994,Z4878,Z994,Z994⟩,⟨(R Z2047 u104 104),(R Z5499 u22 22),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2844,Z6318,Z2844,Z2844⟩⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1218,(R Z5129 u78 78),Z1218,Z1218⟩,⟨(R u45 Z2312 45),Z5685,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6538 u92 92),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z381,Z4562,Z381,Z381⟩,⟨Z1414,Z5238,Z1414,Z1414⟩,⟨(R u113 Z2517 113),Z5827,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,(R Z6885 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z747 u16 16),(R Z4766 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,Z5378,Z1769,Z1769⟩,⟨(R u49 Z2688 49),Z6086,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3618,(R (R Z7336 u16 16) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4122 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1010,Z4899,Z1010,Z1010⟩,⟨(R u40 Z2064 40),Z5609,(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6374,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z269,(R Z4324 u22 22),Z269,Z269⟩,⟨(R u93 Z1286 93),(R Z5157 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2330 45),Z5754,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6626 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z477,Z4608,Z477,Z477⟩,⟨(R u30 Z1535 30),Z5270,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u113 Z2551 113),Z5856,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R (R Z7056 u16 16) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z813,Z4792,Z813,Z813⟩,⟨(R u107 Z1819 107),Z5408,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2760 u22 22),Z6142,(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3756,(R Z7379 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4158 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5076 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2177,Z5630,Z2177,Z2177⟩,⟨(R u124 Z2973 124),Z6424,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z300,Z4438,Z300,Z300⟩,⟨(R u30 Z1320 30),(R Z5176 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2381 u78 78),Z5773,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3211,(R Z6708 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u43 Z531 43),Z4674,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1606 87),Z5298,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2604 113),Z5976,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,(R Z7201 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z906 u22 22),Z4826,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1889 u104 104) u108 108),(R Z5445 u22 22),(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨Z2780,(R Z6194 u92 92),Z2780,Z2780⟩,⟨Z3810,(R Z7434 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4196 u22 22),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5096 u22 22) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u107 Z2234 107),Z5663,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R Z6474 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z345 87),Z4484,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1366,Z5203,Z1366,Z1366⟩,⟨(R u49 Z2491 49),Z5796,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3293,(R Z6781 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4718,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z5322 u22 22),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u124 Z2662 124),Z6022,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3557,(R Z7302 u16 16),Z3557,Z3557⟩⟩,⟨⟨(R Z959 u23 23),Z4859,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,(R Z5474 u22 22),Z1976,Z1976⟩,⟨Z2818,(R (R Z6248 u16 16) u88 88),Z2818,Z2818⟩,⟨Z3866,(R (R Z7568 u88 88) u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R Z7695 u92 92),(R u65 Z26 65)⟩,⟨Z998,Z4883,Z998,Z998⟩,⟨(R u40 Z2052 40),(R Z5505 u22 22),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2852 40),Z6332,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4256 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5133 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u109 Z2316 109),Z5691,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6552 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4570,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5243,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u113 Z2521 113),Z5837,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,(R (R Z6920 u16 16) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z758,Z4771,Z758,Z758⟩,⟨Z1774,Z5385,Z1774,Z1774⟩,⟨(R u113 Z2712 113),Z6096,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3635,(R (R Z7341 u16 16) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4129 u22 22) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R Z5058 u22 22) u78 78),Z1025,Z1025⟩,⟨(R u40 Z2068 40),Z5613,(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨Z2916,Z6388,Z2916,Z2916⟩⟩,⟨⟨Z276,(R Z4332 u22 22),Z276,Z276⟩,⟨(R u93 Z1293 93),(R Z5161 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2334 45),Z5759,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u30 Z3176 30),Z6648,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R Z485 u12 12),Z4626,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u30 (R (R Z1544 u22 22) u29 29) 30),Z5275,(R u30 (R (R Z1544 u22 22) u29 29) 30),(R u30 (R (R Z1544 u22 22) u29 29) 30)⟩,⟨(R u113 Z2555 113),Z5864,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,(R Z7171 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z823,Z4797,Z823,Z823⟩,⟨Z1837,Z5417,Z1837,Z1837⟩,⟨Z2768,Z6160,Z2768,Z2768⟩,⟨Z3762,(R Z7390 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4166 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z5081 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2202 u108 108),Z5634,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2979,Z6440,Z2979,Z2979⟩⟩,⟨⟨(R u87 Z329 87),Z4452,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1341,(R Z5181 u78 78),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5778,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3236 u64 64),(R Z6732 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4686,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u93 Z1611 93),Z5305,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2614 113),Z5986,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,(R Z7247 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z921,Z4833,Z921,Z921⟩,⟨(R u109 Z1925 109),(R Z5450 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2784,Z6214,Z2784,Z2784⟩,⟨Z3816,(R Z7445 u92 92),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4216,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1188 87),(R (R Z5101 u22 22) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2238 107),Z5667,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6482 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z354,Z4496,Z354,Z354⟩,⟨Z1385,(R Z5210 u22 22),Z1385,Z1385⟩,⟨(R u49 Z2505 49),Z5805,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3300,(R Z6794 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u45 Z622 45),(R Z4751 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z5342,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨Z2667,(R Z6040 u16 16),Z2667,Z2667⟩,⟨Z3575,(R (R Z7310 u16 16) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z970,Z4863,Z970,Z970⟩,⟨Z1988,(R Z5479 u22 22),Z1988,Z1988⟩,⟨(R u87 Z2822 87),(R Z6264 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩,⟨Z3875,(R Z7617 u64 64),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34095 ok34095)
