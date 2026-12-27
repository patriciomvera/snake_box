import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s30449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 139646432870428) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685041819) (lf 14966587448) (lf 12685041819) (lf 12685041819)) (node (lf 942187) (lf 8781415872393642328084) (lf 942187) (lf 942187))) (node (node (lf 79791760605869320014209030) (lf 3359103) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 105564391079976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 950367286131720252) (lf 1614019) (lf 1614019)) (node (lf 136904835670185) (lf 1044932980823097394) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 16644595832) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915728511117) (lf 12885426222) (lf 103915728511117) (lf 103915728511117)) (node (lf 100948774286038799349235726) (lf 8560226073697495678984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523800631) (lf 9002857874867945439268) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 7379472332187444281368) (lf 3691192343) (lf 3691192343)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 1826967) (lf 1062926485121597452) (lf 1826967) (lf 1826967)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 1117009263874179100) (lf 352291) (lf 352291)) (node (lf 1423172670715232300) (lf 1004406082002976804) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 8929278100447367282850) (lf 8781496937186935144468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793297612932) (lf 123158389325852) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 1008900880973807660) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8707493781512778776584) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 936856485370658884) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 6715389541134645952528) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189316623) (lf 954868679756480564) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523123217) (lf 7010429357724455305228) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121032761) (lf 7010609516003201613862) (lf 8121032761) (lf 8121032761))) (node (node (lf 10330573011789929414664) (lf 7084369463003828371480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638464533) (lf 1004392885984198664) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272277) (lf 87970460139534) (lf 15101272277) (lf 15101272277)) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102818) (lf 864777994169122846) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216607263) (lf 950362886877184042) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443613413) (lf 1062939682751217700) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 1144021519279570988) (lf 13624500363) (lf 13624500363)) (node (lf 1053936882281627786) (lf 9150404810258172526636) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 1098966279136378888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13503584176538450182190) (lf 765702100364902436) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 114910844690577) (lf 9371765723749927010320) (lf 114910844690577) (lf 114910844690577)) (node (lf 91277957943850287122137102) (lf 17046683700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 679955) (lf 6493992581253686394892) (lf 679955) (lf 679955)) (node (lf 16376496316) (lf 846770192461004842) (lf 16376496316) (lf 16376496316))) (node (node (lf 1269787) (lf 9150539907251877609496) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 1004399483322499084) (lf 105015642841255) (lf 105015642841255)) (node (lf 679963) (lf 7231970431693979353102) (lf 679963) (lf 679963)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (node (lf 1035920284480454790) (lf 9371900839435329765406) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356228145) (lf 1098994319367241776) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 882798996190953514) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 12214362166) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477755949) (lf 9371900847131911159852) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027415693) (lf 6936768480020026228744) (lf 14027415693) (lf 14027415693)) (node (lf 2007157) (lf 7674647265562168016932) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 927825091356753944) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132547092496) (lf 109964048269376) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1098995421161226388) (lf 8560054939110678544396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8120967233) (lf 1044931877552980016) (lf 8120967233) (lf 8120967233))) (node (node (lf 10551960965571011592206) (lf 11274616860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542185) (lf 116009215361044) (lf 35737953542185) (lf 35737953542185)) (node (lf 778271) (lf 1098966279941685268) (lf 778271) (lf 778271)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 1116992771199516700) (lf 106113677861009) (lf 106113677861009)) (node (lf 12013887643) (lf 129756533358700) (lf 12013887643) (lf 12013887643)) (node (lf 1990885) (lf 6936768486617095995412) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 13087408144) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339370061833) (lf 113260972589096) (lf 31339370061833) (lf 31339370061833)) (node (lf 55531042054213) (lf 1071972722408276028) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117020816129196200) (lf 104464342564920) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 44533509398543) (lf 83572547584016) (lf 44533509398543) (lf 44533509398543)) (node (lf 130303739076749) (lf 1117009263874179118) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 720654015100207116) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130791) (lf 9003074047650059616292) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 9150359763266782461976) (lf 10268893319) (lf 10268893319)) (node (lf 31339638579237) (lf 123159127523406) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002143725928598) (lf 7674692288364302270476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3375377) (lf 1044938474622779448) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 1144037459110920220) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 1098994318561935396) (lf 1548461) (lf 1548461)) (node (lf 7047258181) (lf 8781587009179482718228) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 878294296917508126) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 819749693805723692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503777927) (lf 720657313366704136) (lf 15503777927) (lf 15503777927)) (node (lf 1639370194860933164) (lf 1044949473497514064) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 97317584773263) (lf 94567664025616) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026184060943) (lf 1144019866924613684) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448521) (lf 747685508469276684) (lf 14027448521) (lf 14027448521)) (node (lf 1121531563521933528) (lf 6567833617236861780010) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560971784) (lf 7600923333064909127704) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 64325524299813) (lf 950362884595482632) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101272265) (lf 1044923084010487822) (lf 15101272265) (lf 15101272265)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 950373881993625642) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443547813) (lf 792724804620124198) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 1597486) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 6936714436824497684488) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485263) (lf 8707628904894762926116) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252850316) (lf 113259361976336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189365777) (lf 105565330604086) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728659) (lf 7010501415318493364236) (lf 1728659) (lf 1728659)) (node (lf 8523735103) (lf 7231970447087142141994) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671579283) (lf 139648178307096) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974220161174) (lf 1004406080392364044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608356753915930) (lf 8781505941087655018510) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3228021) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 139648580960286) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575929) (lf 1062965522482430002) (lf 4362575929) (lf 4362575929)) (node (lf 1908841) (lf 1098971778305130538) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (node (lf 59926403915789) (lf 136350985551916) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513093) (lf 7674647250169005228040) (lf 15906513093) (lf 15906513093)) (node (lf 112434528969722038816768052) (lf 855774093315080228) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108257235091) (lf 1143997876691763224) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751733905) (lf 8265096213702441074752) (lf 106114751733905) (lf 106114751733905)) (node (lf 729111) (lf 792710503989641228) (lf 729111) (lf 729111)) (node (lf 3219847) (lf 7010609521500759752752) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572064459407374) (lf 94561490010140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279119913) (lf 116008409301012) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 738671706507608084) (lf 1826975) (lf 1826975)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 12885426204) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 103366039781530) (lf 1004396186398179364) (lf 103366039781530) (lf 103366039781530)) (node (lf 1990887) (lf 9002803822876323872788) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 954870333587488792) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824421) (lf 123156577386536) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 1062977069569114216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8255299691) (lf 134151156957240) (lf 8255299691) (lf 8255299691))) (node (node (lf 44533509398537) (lf 9663905808) (lf 44533509398537) (lf 44533509398537)) (node (lf 8707709976289488486540) (lf 16643981358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 720657313635139596) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114783975) (lf 7010555472807673069606) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 1116976278525034520) (lf 10671546503) (lf 10671546503)) (node (lf 33538661834773) (lf 136353669906516) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901717) (lf 720657313769357326) (lf 8120901717) (lf 8120901717)) (node (lf 3522833) (lf 1099008059235991608) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 92369580261406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356211743) (lf 122606687027238) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693605) (lf 792723705108496420) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1008900880973856812) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 765699906710355976) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 6272640672762163413028) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316510998665) (lf 1008885487811018768) (lf 97316510998665) (lf 97316510998665)) (node (lf 34637770743823) (lf 1008922871206674484) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858284177) (lf 846764700271607820) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905708339416) (lf 7231916403891613597738) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 88520954912905) (lf 9150449835259330035736) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568025198314593222676) (lf 1062965519663857672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564270233) (lf 6936723447322287325198) (lf 14564270233) (lf 14564270233)) (lf 3522847))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 7822284265248361283614) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 1098994318964588586) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 882796797167697958) (lf 7986864231) (lf 7986864231))) (node (node (lf 11610988683) (lf 426019) (lf 11610988683) (lf 11610988683)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 8707610875103090622472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877774) (lf 6936768495413189017636) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 116560447045686) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762089264516544363790356) (lf 6936723446222775697420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204243271902) (lf 8781496949281563050026) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269899) (lf 900806791724777500) (lf 1269899) (lf 1269899)) (node (lf 31339772813353) (lf 122606285078542) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 792721505279934484) (lf 1663131) (lf 1663131)) (lf 3359023))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 864783491727212584) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691421873) (lf 116011093688376) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807751456828358694338600) (lf 855780696961564720) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 711647915559436422) (lf 13826023502) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304007577771) (lf 123151745187886) (lf 130304007577771) (lf 130304007577771)) (node (lf 129756332376260) (lf 7010609499510527197192) (lf 129756332376260) (lf 129756332376260)) (node (lf 16443662549) (lf 1062939679261130788) (lf 16443662549) (lf 16443662549))) (node (node (lf 116558434312338) (lf 756688303771942936) (lf 116558434312338) (lf 116558434312338)) (node (lf 105564995944592) (lf 123158187999296) (lf 105564995944592) (lf 105564995944592)) (node (lf 1827033) (lf 8560081960708442816524) (lf 1827033) (lf 1827033)) (node (lf 3293443) (lf 8707709976285125509168) (lf 3293443) (lf 3293443))) (node (node (lf 105014031999119) (lf 116553870065692) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023577) (lf 1062972117538930708) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709958062288) (lf 9002749779680795328532) (lf 123709958062288) (lf 123709958062288)) (lf 3244349)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624741008) (lf 954876376337989660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 1004400584444756004) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 846758097833099284) (lf 1925315) (lf 1925315))) (node (node (lf 110512261243017) (lf 107214597963804) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 94561490026540) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369674949) (lf 6272523563778688778248) (lf 15369674949) (lf 15369674949)) (node (lf 15906726091) (lf 1044938478381236284) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605734408) (lf 7379454313390888255504) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34637904994347) (lf 900819985864507444) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125265038) (lf 6493920523659648335884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440393785) (lf 846767993437749286) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1253401) (lf 954846689523826712) (lf 1253401) (lf 1253401)) (node (lf 64324987412501) (lf 139653010145376) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288921) (lf 738678309348737038) (lf 6510288921) (lf 6510288921)) (node (lf 3424537) (lf 8560172059089269456956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 864777994169073694) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823350956063) (lf 950356289807319082) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 855774099891798052) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 13087604776) (lf 10403045515) (lf 10403045515)) (node (lf 10994736873683535806474) (lf 7084369473998944649260) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 882793497022201864) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 1143993478645448720) (lf 114910844559501) (lf 114910844559501)) (node (lf 61027123585063) (lf 15033172020) (lf 61027123585063) (lf 61027123585063)) (node (lf 15101206673) (lf 1062937482385784844) (lf 15101206673) (lf 15101206673)) (node (lf 16443613373) (lf 801734195918815274) (lf 16443613373) (lf 16443613373))) (node (node (lf 972865490711134356) (lf 109961363914776) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638441930791) (lf 1004392886252634124) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 6936768483318561112078) (lf 761931) (lf 761931)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 109961766567966) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 1004406082808283184) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 792727003643379754) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 139651063988276) (lf 1171471) (lf 1171471)) (node (lf 33538393350181) (lf 113261241024556) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695947) (lf 7010528434717234380808) (lf 1695947) (lf 1695947)) (node (lf 8255348851) (lf 9002803831672416895012) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403094675) (lf 83565970948120) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 9150593966940080570422) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 6936741460621285212172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1148553160883421374) (lf 9002812845468741419056) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164998020038606868) (lf 1144001175226662940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558553) (lf 122605076414478) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 882793497827508244) (lf 6241820701) (lf 6241820701)) (lf 3244337))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 7084369471799921393704) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624304816) (lf 129757338239032) (lf 106115624304816) (lf 106115624304816)) (node (lf 136904835915945) (lf 1062946279820984368) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927828394321764486) (lf 1144030864524427348) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130303739125901) (lf 12214255662) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756332327052) (lf 8781496930589865377800) (lf 129756332327052) (lf 129756332327052)) (node (lf 1117027414004498644) (lf 7674692301558441803812) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (node (lf 11289650596080848748562) (lf 9372062987713613070400) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1728711) (lf 6936777489418304241676) (lf 1728711) (lf 1728711)) (node (lf 3547567) (lf 1044932977064607794) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 105557411659804) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819341491) (lf 122606956314666) (lf 12819341491) (lf 12819341491)) (node (lf 1013431976446263456) (lf 6567806583544469602324) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 106113677910161) (lf 864791188308672540) (lf 106113677910161) (lf 106113677910161)) (node (lf 12684976283) (lf 116011094507580) (lf 12684976283) (lf 12684976283)) (node (lf 106994141370981130044981282) (lf 9002776801278559600660) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209028) (lf 3383707) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 9150449844055423057960) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 1044951124644003900) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 1062947379332612146) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304007577741) (lf 1116998268757737518) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 8707800026287440527368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113039213253971786519593014) (lf 8707718976887310499876) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 3691241495) (lf 7822194189957278826520) (lf 3691241495) (lf 3691241495)) (node (lf 16308953267) (lf 136352864600136) (lf 16308953267) (lf 16308953267)) (node (lf 2023623) (lf 1098955282677432332) (lf 2023623) (lf 2023623)) (node (lf 3178765) (lf 9003074055346641010738) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 1144030862041055260) (lf 417827) (lf 417827)) (node (lf 11658630518499183001628) (lf 1044957720103157796) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399558) (lf 1335324) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 11543101484) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 720654014831771656) (lf 13490512007) (lf 13490512007)) (node (lf 1071986469458493610) (lf 1044942876427747396) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 88520417992841) (lf 7084324422609508073488) (lf 88520417992841) (lf 88520417992841)) (node (lf 61026184060967) (lf 1008911876090232884) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412305) (lf 8707529812508821061644) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643491687329514818043960) (lf 7674692302657953431590) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832560988180) (lf 7379517368183718068248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64325255864357) (lf 950352988990685192) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368585) (lf 846764700405825550) (lf 14564368585) (lf 14564368585)) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 10603626526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 1004406082405629994) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 1071946882005975076) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 13086654510) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 6272631650169745866760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503516619794991923246) (lf 6936741473815424745508) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6493974569610265067656) (lf 7600923328666862616592) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450033) (lf 1144050653250650164) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 6567779557548658819084) (lf 1745107) (lf 1745107)) (node (lf 16376496316) (lf 1062942977796014122) (lf 16376496316) (lf 16376496316))) (node (node (lf 2080612379) (lf 9371900836136794882072) (lf 2080612379) (lf 2080612379)) (node (lf 100617327796375) (lf 116007872430092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 7674692289463813898254) (lf 1007691) (lf 1007691)) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 123155906297886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592313) (lf 116010422566962) (lf 4362592313) (lf 4362592313)) (node (lf 16577781927) (lf 936842191719497770) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 13087719478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926672416781) (lf 123156845821996) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906463941) (lf 7010555456314998652936) (lf 15906463941) (lf 15906463941)) (node (lf 66528306159701) (lf 8707664933691781955620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190542357) (lf 954846689523630104) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 9150485886046581620800) (lf 106114751766697) (lf 106114751766697)) (node (lf 778329) (lf 8707628891700623392780) (lf 778329) (lf 778329)) (node (lf 211114689232960) (lf 1062946276330897456) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 10551960982613777399830) (lf 1116985074618007580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953542169) (lf 950349691261059092) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 6272631656766815633428) (lf 1843423) (lf 1843423)) (lf 3506485)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 900825483422728220) (lf 123705863905425) (lf 123705863905425)) (node (lf 104466222563498) (lf 134154579869812) (lf 104466222563498) (lf 104466222563498)) (node (lf 1876163) (lf 7010555462912068419604) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 107212584484888) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728186064937) (lf 116559507521576) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734143692805) (lf 1071979319478042684) (lf 46734143692805) (lf 46734143692805)) (node (lf 1117020815994978472) (lf 107762877497400) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 26939175837705) (lf 9371630615761105649680) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936768500368374268044) (lf 15033172014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 6272532573176966791180) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712130743) (lf 6936741474914936373286) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 9371720692151699734552) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579221) (lf 136353267253326) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 8560136003903971360780) (lf 1777753) (lf 1777753)) (node (lf 3408145) (lf 1062952873400696888) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 16643981340) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1099000915631702052) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 9003074038853966594068) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885787659) (lf 107212987285534) (lf 2885787659) (lf 2885787659)) (node (lf 1044928033423917192) (lf 864785690750517292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 7674512142180183867400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639370194860933164) (lf 1062977066146562152) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114909770817679) (lf 9150359758868735950864) (lf 114909770817679) (lf 114909770817679)) (node (lf 34637770743847) (lf 13422362676) (lf 34637770743847) (lf 34637770743847)) (node (lf 15101206735) (lf 765699906978791436) (lf 15101206735) (lf 15101206735)) (node (lf 136905708437736) (lf 792726996664057898) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88520954929301) (lf 7822284261949826400280) (lf 88520954929301) (lf 88520954929301)) (node (lf 64325524299797) (lf 1004406080123928584) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950553) (lf 1071944681774759950) (lf 16711950553) (lf 16711950553)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 9150404802561591132190) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117047) (lf 1044951123436044330) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369543845) (lf 801732003874881574) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652990688889487364) (lf 139651063988270) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416811) (lf 9371810775139363586092) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 8707601867903835865096) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452495) (lf 9002776810074652622884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252850312) (lf 116557896908816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35737416622121) (lf 9150449851752004452406) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 7674584201973245181964) (lf 1744981) (lf 1744981)) (node (lf 69827243729007) (lf 7674692304856976687146) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10671579275) (lf 86864908501020) (lf 10671579275) (lf 10671579275)) (node (lf 1107986125593821334) (lf 950367282910494732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 738678309751390228) (lf 1827019) (lf 1827019)) (lf 3195179))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174565) (lf 9372062969021915398174) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575921) (lf 1062972119552196658) (lf 4362575921) (lf 4362575921)) (node (lf 66527500509225) (lf 801737501433020464) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 13087801408) (lf 113810124972175) (lf 113810124972175)) (node (lf 59927477723149) (lf 139649520484396) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027366541) (lf 846751500763332616) (lf 14027366541) (lf 14027366541)) (node (lf 13724918087123332661300) (lf 882795691481956388) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 117108257235077) (lf 7084261376612771282968) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446778294416) (lf 116561118134336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 581655) (lf 6936768482219049484300) (lf 581655) (lf 581655)) (node (lf 3227907) (lf 7231970450385677025328) (lf 3227907) (lf 3227907))) (node (node (lf 88521357615247) (lf 954857684640038940) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279119897) (lf 950362885400789012) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 6936714443421567451156) (lf 1843297) (lf 1843297)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 1116998268757737500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 104465551409306) (lf 950356289404665892) (lf 104465551409306) (lf 104465551409306)) (node (lf 1892547) (lf 801722101290909716) (lf 1892547) (lf 1892547))) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940565910645915652) (lf 1099008065611399276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 855787294031331388) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389073414974177288) (lf 7084261372214724771856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8707709974640019669132) (lf 17046683694) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 6051198665889813790732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783927) (lf 8560081975002093977638) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 819738698689445912) (lf 12282224791) (lf 12282224791)) (node (lf 64325524299827) (lf 139652204838996) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973385241) (lf 6272559595874242691086) (lf 5973385241) (lf 5973385241)) (node (lf 3424531) (lf 7674701321951836094524) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 7600833264370896437278) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823350956087) (lf 950362886608748582) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852564549) (lf 801730904363253796) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 13087522846) (lf 10403029131) (lf 10403029131)) (node (lf 10994466657705893576714) (lf 11543150636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 792721504474628104) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 6494001601647080685604) (lf 1941733) (lf 1941733))) (node (node (lf 114908697043081) (lf 9664053264) (lf 114908697043081) (lf 114908697043081)) (node (lf 61027123585067) (lf 14227767348) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573265) (lf 855771899526365196) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905574121688) (lf 8560081977201117233194) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 119307280490633) (lf 9371810764144247308312) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 950340894631034892) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 6494019603950962294798) (lf 16711884953) (lf 16711884953)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 105563719991326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325151) (lf 116010288349232) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 1044926383753330726) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940485) (lf 1335348) (lf 9731940485) (lf 9731940485)) (node (lf 33538124898317) (lf 9371846803936382615596) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 6494019600652427411464) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139654017663182) (lf 7010555471708161441828) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 3422773267) (lf 139647641436176) (lf 3422773267) (lf 3422773267)) (node (lf 26941055115281) (lf 9150539923744552026166) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 6494019602851450667020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204243140798) (lf 8707718980185845383210) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 33537050976269) (lf 927828389891653660) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813337) (lf 1004392886386851854) (lf 31339772813337) (lf 31339772813337)) (node (lf 122059885199514) (lf 801728704534691860) (lf 122059885199514) (lf 122059885199514)) (lf 3457327))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 11274666024) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 122608163455032) (lf 106115691421857) (lf 106115691421857)) (node (lf 13282196222757367775272) (lf 882802294725836848) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7600770206283894702214) (lf 1008922877850550356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915460059301) (lf 426030) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362766885004) (lf 7231970428395444469768) (lf 114362766885004) (lf 114362766885004)) (node (lf 16712114405) (lf 1098968476816965668) (lf 16712114405) (lf 16712114405))) (node (node (lf 954846693886673028) (lf 6715371531134182948888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105564995911824) (lf 9150593972437638709312) (lf 105564995911824) (lf 105564995911824)) (node (lf 1777863) (lf 8707655913298387664908) (lf 1777863) (lf 1777863)) (node (lf 3318163) (lf 8781496952580097933360) (lf 3318163) (lf 3318163))) (node (node (lf 8191075032088930599054) (lf 376860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94298575369917379513745432) (lf 116009483894820) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1013431976446263456) (lf 747678905762365460) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277117)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 1008911880453030032) (lf 13825064988) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738221912093) (lf 116009483042852) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925283) (lf 855765297222058004) (lf 1925283) (lf 1925283))) (node (node (lf 6198790635083801870468) (lf 107215269134364) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 819749693805674540) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 6493884492663606050824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 1062952876890751036) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 92368640737296) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189349391) (lf 1008906378532012084) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092016033906830) (lf 6567707499954620760076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131113) (lf 855775192826708006) (lf 8121131113) (lf 8121131113))) (node (node (lf 31337759301641) (lf 10200973336) (lf 31337759301641) (lf 31337759301641)) (node (lf 33538930286629) (lf 139654620758136) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901705) (lf 747685508603494414) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 8781532987974186729532) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 1008893184392413214) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638307647519) (lf 1004399485335765034) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443580645) (lf 882795697656070180) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 11544059948) (lf 11476787339) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 7600878308063751618604) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120437257) (lf 936836692550746120) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076637231) (lf 8707610890496253411364) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 97317584773257) (lf 8264961079325340647440) (lf 97317584773257) (lf 97317584773257)) (node (lf 61026049777679) (lf 1117015860944044084) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085524113) (lf 1071944681640542220) (lf 123709085524113) (lf 123709085524113)) (node (lf 1999084) (lf 6936777505910978658346) (lf 1999084) (lf 1999084))) (node (node (lf 972861642219094152) (lf 113259898847256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 950352989259120652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 8781442890692871716878) (lf 1007709) (lf 1007709)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 113260301500446) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260921) (lf 950367285326413872) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257831) (lf 801734202898137130) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 878307492667850806) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941055082509) (lf 9371873825534146887724) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925323) (lf 7674611221371986198536) (lf 1925323) (lf 1925323)) (node (lf 7852679219) (lf 801730897383931940) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 83566373601304) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681343016) (lf 9371954895824997842998) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 972894631594852500) (lf 7010528436916257636364) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817057) (lf 846773490995888176) (lf 8523817057) (lf 8523817057))) (node (node (lf 10478164998020038606860) (lf 92362466721820) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 66524816023607) (lf 950362884998135822) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1044923084413141012) (lf 794719) (lf 794719)) (lf 3162419))) (node (node (node (lf 79791760533807327459983364) (lf 3195259) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 100066832859176) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624304800) (lf 134154579509304) (lf 106115624304800) (lf 106115624304800)) (node (lf 128108608430249) (lf 1098975076840013872) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394254614662) (lf 1144030866671910996) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915728511141) (lf 1116992771199516718) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 7674701293364533772296) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8560136017098110894116) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 774702702281457688) (lf 1677910035) (lf 1677910035)) (node (lf 11289920813158069854242) (lf 113263120072776) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 2023635) (lf 8707664920497642422284) (lf 2023635) (lf 2023635)) (node (lf 3178761) (lf 1062947375842525234) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 113254932578332) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819341483) (lf 116010289201200) (lf 12819341483) (lf 12819341483)) (node (lf 843877) (lf 765693304271880212) (lf 843877) (lf 843877)) (lf 3440961))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 123705863954577) (lf 954863182198259740) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819259563) (lf 116011631378500) (lf 12819259563) (lf 12819259563)) (node (lf 1892581) (lf 6567833605142233874452) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3178881) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 109962437656616) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 1044957721713770556) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 1098976176351641650) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 26939175854089) (lf 17047249022) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915460010125) (lf 1144019866924613678) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 8781587002582412951560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130803) (lf 9002947946860493013028) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 8264916047727113371672) (lf 10268893331) (lf 10268893331)) (node (lf 1089971177395601554) (lf 139651399532616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 7010609501709550452748) (lf 1630359) (lf 1630359)) (node (lf 3293453) (lf 855787287454646328) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 15033171996) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 1062972118612672548) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 8781505944386189901844) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793767399556) (lf 1597468) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 792726454291169416) (lf 1116987273641312300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503843527) (lf 6936615357632695353352) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 1062957274937262148) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 7379472327789397770256) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637904994319) (lf 12885426228) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750363153) (lf 9002677717688710758412) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775554793) (lf 8560136018197622521894) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252196339615170568) (lf 100065759117336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 64325255864341) (lf 1004399483054063624) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711885013) (lf 882793497424855054) (lf 16711885013) (lf 16711885013)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1026913085091496068) (lf 7084369466302363254814) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575583) (lf 950363986388828202) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1098968479770247204) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 116561319460910) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131685) (lf 8265006130714777223212) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 6567779555349635563528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503584176538449985582) (lf 7010528450110397169700) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674566190327676371080) (lf 105562780467216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 26941189365801) (lf 7822284278442500816950) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 738667308461096972) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 1098971775351849002) (lf 2089087) (lf 2089087))) (node (node (lf 1946378259) (lf 123155503644696) (lf 1946378259) (lf 1946378259)) (node (lf 135801968418983) (lf 122604942196748) (lf 135801968418983) (lf 135801968418983)) (node (lf 614427) (lf 8560136005003482988558) (lf 614427) (lf 614427)) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 9371954882630858309662) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592305) (lf 122607492333618) (lf 4362592305) (lf 4362592305)) (node (lf 15503777959) (lf 1044928582776586282) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 1144021519950659638) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538124849165) (lf 9150593961442522431532) (lf 33538124849165) (lf 33538124849165)) (node (lf 13624713357) (lf 7674638242969750470664) (lf 13624713357) (lf 13624713357)) (node (lf 66528305913909) (lf 9002812838871671652388) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 10200776728) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390276241) (lf 113262583201856) (lf 97318390276241) (lf 97318390276241)) (node (lf 729159) (lf 9002776796880513089548) (lf 729159) (lf 729159)) (node (lf 3162371) (lf 1071953475719856176) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 1144006672784883740) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 66524816023605) (lf 950352989795991572) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 6493992585651732906004) (lf 1827023) (lf 1827023)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 954868679756480540) (lf 123708011454617) (lf 123708011454617)) (node (lf 104466222563482) (lf 1004393987374891044) (lf 104466222563482) (lf 104466222563482)) (node (lf 1876131) (lf 8707655917696434176020) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 878288798956634136) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128457) (lf 9150539916047970631720) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940565910847266882) (lf 1098994320172548156) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 127554087092280) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 79167924437008) (lf 44531361882121) (lf 44531361882121)) (node (lf 8707709976289488486564) (lf 1117015860944044078) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 6493893502061884063756) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114783987) (lf 792724797640802342) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 83566373748760) (lf 10671546515) (lf 10671546515)) (node (lf 64325255864371) (lf 139651802185806) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288981) (lf 8707709956493916209164) (lf 6510288981) (lf 6510288981)) (node (lf 3440913) (lf 1071960072789655608) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 17046683676) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 950352991003951142) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 747687708834709540) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812062219) (lf 819744752982736926) (lf 1812062219) (lf 1812062219)) (node (lf 1044931881915957384) (lf 927836086473228332) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1646665) (lf 738678308946083848) (lf 1646665) (lf 1646665)) (node (lf 1639370194860933164) (lf 1099005863165591656) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114910844559503) (lf 9371720687753653223440) (lf 114910844559503) (lf 114910844559503)) (node (lf 25841409253391) (lf 1117002666804314164) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 792721504743063564) (lf 14027448465) (lf 14027448465)) (node (lf 136905708437720) (lf 6936768498711723900970) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 64324987297813) (lf 950373879711924232) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272217) (lf 6567779558648170446862) (lf 15101272217) (lf 15101272217)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 7379562407478526738462) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200686117023) (lf 1062965521945559082) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449944167) (lf 91270202982438) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 100066497314868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124898341) (lf 7600959372857044434988) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 6936723444023752441864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1144045712696983758) (lf 6567833613938326896676) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7674638256168252833928) (lf 123154966773776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941189333009) (lf 109963377180726) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 8707601870102859120652) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457101795695841518534718) (lf 8560136020396645777450) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302683) (lf 819741997224149020) (lf 1302683) (lf 1302683)) (node (lf 1107989974220062870) (lf 1071979316256817164) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 747685509006147604) (lf 1728715) (lf 1728715)) (lf 3244331))) (node (node (node (lf 13745036271621) (lf 3211639) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 774711498374479912) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362543153) (lf 1098994319501459506) (lf 4362543153) (lf 4362543153)) (node (lf 13282196222757368004648) (lf 96767761121328) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113810124955787) (lf 1144021520621748288) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513037) (lf 936823494652919816) (lf 15906513037) (lf 15906513037)) (node (lf 16712114419) (lf 936838887815708708) (lf 16712114419) (lf 16712114419))) (node (node (lf 83572884127876) (lf 86871619387416) (lf 83572884127876) (lf 83572884127876)) (node (lf 105564995944616) (lf 9150539929242110165056) (lf 105564995944616) (lf 105564995944616)) (node (lf 103367511432038938879508502) (lf 7010555458514021908492) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3252619) (lf 7674692308155511570480) (lf 3252619) (lf 3252619))) (node (node (lf 105014166282383) (lf 11543085084) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953443865) (lf 950363984912433172) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600517712) (lf 7010501419716539875348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079192) (lf 1144019866924613660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1548349) (lf 1004399484933111844) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 8707664924895688933396) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 13086605340) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295834821) (lf 720652915320127496) (lf 14295834821) (lf 14295834821)) (node (lf 7449960491) (lf 882808891795603516) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 8264852992934283558928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8707709976289488437388) (lf 1144050653250650158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 6124985642184786214924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577781943) (lf 8781442903887011250214) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 864774695634239512) (lf 12282159239) (lf 12282159239)) (node (lf 29140480991253) (lf 9372062998708729348180) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 6936642382528994508814) (lf 6510288969) (lf 6510288969)) (node (lf 3375385) (lf 8781505966376422457404) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 8264916051025648255006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356146207) (lf 1004406082137194534) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852564517) (lf 90170691354660) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 1144021518340046878) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783114616866) (lf 1116987273641361452) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535120453641) (lf 87970057486344) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 747687701855387684) (lf 15906676909) (lf 15906676909))) (node (node (lf 97317584773261) (lf 1008885487811067920) (lf 97317584773261) (lf 97317584773261)) (node (lf 61026049810447) (lf 1117009263874179124) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206729) (lf 882793497290637324) (lf 15101206729) (lf 15101206729)) (node (lf 8523833451) (lf 8707655929791062081578) (lf 8523833451) (lf 8523833451))) (node (node (lf 119307817394313) (lf 7822320290746845429784) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638441930803) (lf 116009215295500) (lf 34638441930803) (lf 34638441930803)) (node (lf 778333) (lf 6936741461720796839950) (lf 778333) (lf 778333)) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 9150449838557864919070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 122607358115888) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040927463) (lf 1062940782262845478) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611021453) (lf 548916) (lf 11611021453) (lf 11611021453)) (node (lf 59927477723179) (lf 7822347323339725979692) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 765686707202113544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139654017630414) (lf 8560081973902582349860) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 82814444134824463330082835) (lf 9372062961325334003728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605713) (lf 9371900852629469298742) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 6567806579146423091212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203706269886) (lf 801737494453698608) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10478020865789331144716) (lf 954849988058529820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524279136309) (lf 950352989393338382) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 87970862792724) (lf 6510321749) (lf 6510321749)) (lf 3178801))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 954855485616848936) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691323553) (lf 127558314950712) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196222757233557544) (lf 936845490254381104) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 927820697673220230) (lf 14228414548) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 95119232770189) (lf 139646432870446) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332376204) (lf 7674692286165279014920) (lf 129756332376204) (lf 129756332376204)) (node (lf 16712114389) (lf 7010609514903689986084) (lf 16712114389) (lf 16712114389))) (node (node (lf 116558232961156) (lf 7084306412609045069848) (lf 116558232961156) (lf 116558232961156)) (node (lf 864788446778294416) (lf 136352327729216) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023641) (lf 9002803818478277361676) (lf 2023641) (lf 2023641)) (node (lf 3326211) (lf 8707718983484380266544) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627843104918) (lf 139646432821276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94300641405253634983526424) (lf 122606553661476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709958062240) (lf 8781397857995132813332) (lf 123709958062240) (lf 123709958062240)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 1008922871206674460) (lf 303139) (lf 303139)) (node (lf 33538661785629) (lf 122606552809508) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 1062930883168108564) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 116559171977244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 864785690750468140) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 6936606350433440595976) (lf 5302198343) (lf 5302198343)) (node (lf 16040943819) (lf 1071960076145508412) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417992845) (lf 774698303832293392) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026184060971) (lf 12214255668) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712209) (lf 666609714423037964) (lf 1712209) (lf 1712209)) (node (lf 8121131065) (lf 1044926379994841126) (lf 8121131065) (lf 8121131065))) (node (node (lf 31337759285257) (lf 1116976278525083672) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286613) (lf 1004380791356112904) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973286937) (lf 765699907113009166) (lf 5973286937) (lf 5973286937)) (node (lf 3522841) (lf 8560226102284798001212) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130181) (lf 10603577374) (lf 125905424130181) (lf 125905424130181)) (node (lf 69823216672815) (lf 950357389318963242) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241477) (lf 936838893184614436) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 13087637548) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 8264961094718503436332) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1044923083607834632) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808201775) (lf 6494019616045590200356) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 114909770817673) (lf 100065222246416) (lf 114909770817673) (lf 114909770817673)) (node (lf 91276186993368266130636814) (lf 1144037459110920244) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1008921229322158224) (lf 6125057699778824273932) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1999036) (lf 8707664936990316838954) (lf 1999036) (lf 1999036))) (node (node (lf 972865490711134344) (lf 8265096191712208519192) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 93696104703966975552176150) (lf 1004396184787566604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761883) (lf 846754799298215950) (lf 761883) (lf 761883)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 819747502366670982) (lf 8265096195010743402526) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356260913) (lf 1044957720908464176) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577847527) (lf 93469226237994) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 12214255651) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926672416805) (lf 8265096202707324796972) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663115) (lf 8781415865796572561416) (lf 1663115) (lf 1663115)) (node (lf 16443662515) (lf 6936777502612443775012) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 819738698689249304) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 136351656640566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098997070630109332) (lf 7231889365801174908940) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523817025) (lf 855780690384846896) (lf 8523817025) (lf 8523817025))) (node (node (lf 10478164998020038557708) (lf 864783491727163420) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524279136297) (lf 1004406080526581774) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 1062937482922655764) (lf 778319) (lf 778319)) (lf 3195187))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 9150404808059149271080) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115489988768) (lf 134155384815672) (lf 106115489988768) (lf 106115489988768)) (node (lf 136904835899561) (lf 97867272749106) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 927847081589604398) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028331806735) (lf 8781505937789120135176) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523817079) (lf 8707709969688055742500) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080579607) (lf 6715389545532692463640) (lf 2080579607) (lf 2080579607)) (node (lf 92487031301390908245950482) (lf 116561655005256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728663) (lf 9002812825677532119052) (lf 1728663) (lf 1728663)) (node (lf 3227913) (lf 1098976173398360114) (lf 3227913) (lf 3227913))) (node (node (lf 88521357598865) (lf 426012) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819341467) (lf 116010423418930) (lf 12819341467) (lf 12819341467)) (node (lf 876647) (lf 6936741465019331723284) (lf 876647) (lf 876647)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 12214255644) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819194011) (lf 127558315409512) (lf 12819194011) (lf 12819194011)) (node (lf 1925349) (lf 792714902036152340) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 878307490117713936) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 9150485872852442087464) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 1062972120223285308) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 103364830920760) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898505) (lf 6346364587667236257808) (lf 44531361898505) (lf 44531361898505)) (node (lf 130304812884133) (lf 14227767342) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967755) (lf 9002947931467330224136) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114800375) (lf 9003056033251550101540) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671562903) (lf 94568200896536) (lf 10671562903) (lf 10671562903)) (node (lf 33538930286643) (lf 116562057658446) (lf 33538930286643) (lf 33538930286643)) (node (lf 2023575) (lf 7231970430594467725324) (lf 2023575) (lf 2023575)) (node (lf 3244303) (lf 936852081955274808) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 1117015860944044060) (lf 1368227) (lf 1368227)) (node (lf 1581245) (lf 1071979317867429924) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 8560226080294565445652) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 139651063988252) (lf 1138699) (lf 1138699)) (node (lf 1044931881915957412) (lf 1144008871808188460) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893165191) (lf 7674485120582419595272) (lf 13893165191) (lf 13893165191)) (node (lf 200118431989860) (lf 1098986071956291652) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 114908697059465) (lf 8264916043329066860560) (lf 114908697059465) (lf 114908697059465)) (node (lf 61027123601455) (lf 1116998268757737524) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513254010252492816) (lf 738678309214519308) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905641238745) (lf 8781496947082539794470) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330573028832560988168) (lf 9150404799263056248856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33538661720085) (lf 122604673761288) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368537) (lf 936836692953399310) (lf 14564368537) (lf 14564368537)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 8264961087021922041886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 950367284923760682) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 765703206855852070) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 1335342) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350187) (lf 105564659515436) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455598217) (lf 738665109437841416) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538181550126) (lf 7674611236765148987428) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7674638247921714299016) (lf 109960827043856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416622125) (lf 8265006136212335362102) (lf 35737416622125) (lf 35737416622125)) (node (lf 1990867) (lf 6936714439023520940044) (lf 1990867) (lf 1990867)) (node (lf 8523800639) (lf 7010609518202224869418) (lf 8523800639) (lf 8523800639))) (node (node (lf 1946378251) (lf 136349643374616) (lf 1946378251) (lf 1946378251)) (node (lf 105015642742935) (lf 950362884863918092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007643) (lf 8781496933888400261134) (lf 1007643) (lf 1007643)) (lf 3326247))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 136350046027806) (lf 1384489) (lf 1384489)) (node (lf 35738222010417) (lf 950362887414054962) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 1062942981286101034) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 954870336271843392) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477723173) (lf 9371954890327439704108) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906463885) (lf 8781442887394336833544) (lf 15906463885) (lf 15906463885)) (node (lf 13724918087124272316468) (lf 846766893926121508) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 46732801187861) (lf 1116976278524887064) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 9150512907644345892928) (lf 106114751766673) (lf 106114751766673)) (node (lf 974937) (lf 6567833600744187363340) (lf 974937) (lf 974937)) (node (lf 3187075) (lf 1098975073886732336) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777367054) (lf 94561087356956) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339638497305) (lf 950356288330924052) (lf 31339638497305) (lf 31339638497305)) (node (lf 2089183) (lf 6567779561946705330196) (lf 2089183) (lf 2089183)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1008911876090232860) (lf 123708011454609) (lf 123708011454609)) (node (lf 104466222497946) (lf 950352990869733412) (lf 104466222497946) (lf 104466222497946)) (node (lf 1925351) (lf 8781442893991406600212) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 107212584681496) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 9371900844932887904296) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940559313576148996) (lf 1062965523690389572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 129753110380600) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398541) (lf 864770297587531792) (lf 44533509398541) (lf 44533509398541)) (node (lf 8707655931444491223180) (lf 1144037459110920238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532717199) (lf 6936615359831718608908) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 6936768496512700645414) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 10200924184) (lf 12282159251) (lf 12282159251)) (node (lf 33538661834789) (lf 123159530176596) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973385289) (lf 8781496932788888633356) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 1098981670956531768) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 1144050653250650140) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356211759) (lf 1004399485067329574) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315693637) (lf 765702107344224292) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 878301993499017246) (lf 2885804043) (lf 2885804043)) (node (lf 1044931881915941000) (lf 954857684640104492) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535120453701) (lf 747685508200841224) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941739) (lf 1099008062188847212) (lf 1941739) (lf 1941739))) (node (node (lf 88520417976457) (lf 864770297587679248) (lf 88520417976457) (lf 88520417976457)) (node (lf 61026049810471) (lf 13825065012) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 87970325921804) (lf 123709085573321) (lf 123709085573321)) (node (lf 1121531563521933528) (lf 7010555475006696325162) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929289) (lf 105563317338136) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337364) (lf 1004417075240370184) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885001) (lf 6936714440123032567822) (lf 16711885001) (lf 16711885001)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 7600923336363444011038) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 1071972721200316458) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 846768000148668454) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940491) (lf 107215269134388) (lf 9731940491) (lf 9731940491)) (node (lf 24741897609229) (lf 8265042159511796252716) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 7674593206973476683784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139654017663206) (lf 792723698129174564) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1204243) (lf 9150593946049359642640) (lf 1204243) (lf 1204243)) (node (lf 35737416622097) (lf 113261912113206) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 9002749775282748817420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310388927) (lf 8707709972986590625834) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269907) (lf 864777994168942620) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 1098994316951322636) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 765699907515662356) (lf 1728667) (lf 1728667)) (lf 3326251))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779568176) (lf 1099000916571226162) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282128667113555558440) (lf 846773497706807344) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318390292621) (lf 116553870114862) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906414733) (lf 1062924286098341896) (lf 15906414733) (lf 15906414733)) (node (lf 136905641320661) (lf 1044925280483213348) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954846693886673028) (lf 9150296712871999160344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318323159184) (lf 9371900858127027437632) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777875) (lf 7231916387398939181068) (lf 1777875) (lf 1777875)) (node (lf 3285391) (lf 8560136023695180660784) (lf 3285391) (lf 3285391))) (node (node (lf 105014032031887) (lf 3490037788) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524816023593) (lf 1062965520469164052) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622460577) (lf 8707601874500905631764) (lf 123709622460577) (lf 123709622460577)) (lf 3178813)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079184) (lf 13422362652) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738221977645) (lf 950357388916310052) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990891) (lf 9002812830075578630164) (lf 1990891) (lf 1990891))) (node (node (lf 110512261177481) (lf 100066497314844) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824393) (lf 9372062974519473537064) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495621) (lf 6051162634893771505672) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 936852087324147772) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 86871082516496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189349415) (lf 864791188308672564) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 6272559594774731063308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2039929) (lf 801731996895559718) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 900803493190074392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987412517) (lf 136354475212896) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967257) (lf 7010429358823966933006) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 7674728343549600366652) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 94568603549726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956079) (lf 1062965521677123622) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778560549) (lf 846766900637040676) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 11275624488) (lf 13624254603) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 1144008871808237612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 846764700003172360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 6936723459416915230756) (lf 1941677) (lf 1941677))) (node (node (lf 114909770817677) (lf 9664102416) (lf 114909770817677) (lf 114909770817677)) (node (lf 34637770711055) (lf 1144030862041055284) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399313) (lf 1044923083876270092) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936633921642) (lf 9002803834970951778346) (lf 1702429936633921642) (lf 1702429936633921642))) (node (node (lf 720660063086346376) (lf 8265042148516679974936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772796967) (lf 950349690724188172) (lf 31339772796967) (lf 31339772796967)) (node (lf 761939) (lf 792711603501269006) (lf 761939) (lf 761939)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 9371810767442782191646) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019871287656606) (lf 950362887279837232) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16577798375) (lf 1098969579281874982) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 1597492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 8265069181109560524844) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 6936741458422261956616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144045712696983758) (lf 8707655926492527198244) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 711652306021744664) (lf 10134659219) (lf 10134659219)) (node (lf 35737416572945) (lf 123157516910646) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 765688906225369100) (lf 134704470204565) (lf 134704470204565)) (node (lf 1148553160883421374) (lf 8707664940288851722288) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164980977407000588) (lf 10603446300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558569) (lf 950356287928270862) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 846764700808478740) (lf 6510321693) (lf 6510321693)) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 11274715176) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115557105825) (lf 129756532932664) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915977) (lf 1044931881311469616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927828394321764490) (lf 14228676692) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 130303739125925) (lf 1008906378532012078) (lf 130303739125925) (lf 130303739125925)) (node (lf 129755929673868) (lf 8560136001704948105224) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443547861) (lf 7231970443788607258660) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558434312324) (lf 7822176175558769311768) (lf 116558434312324) (lf 116558434312324)) (node (lf 1466419) (lf 139650862661696) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 801717703244398604) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 846774590507515954) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104910) (lf 100059182432284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94300641436780481642561560) (lf 116009886548010) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123709957996704) (lf 6494019607249497178132) (lf 123709957996704) (lf 123709957996704)) (lf 3375425)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 14227767324) (lf 319523) (lf 319523)) (node (lf 11658630518499183001628) (lf 950362886474530852) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1990819) (lf 1098959680723943444) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 116561319460892) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 954857684640055340) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 7674476113383164837896) (lf 13893181639) (lf 13893181639)) (node (lf 16040943787) (lf 1098981673909780540) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 774698304234946576) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637904994343) (lf 1116992771199516724) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412361) (lf 6936642381429482881036) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528306077753) (lf 1062940778772758566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428896601853558792) (lf 1143997876691959832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64325524332597) (lf 116009215262728) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901657) (lf 792721504877281294) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 8781695117560772362300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 774711505958748292) (lf 1116979577059917854) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 116009885696042) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241445) (lf 1044925284241702948) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 1144008874291871788) (lf 11476885643) (lf 11476885643)) (node (lf 15772000427) (lf 100067101294636) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1062937482117349384) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 6567806592340562624548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559497) (lf 9150404794865009737744) (lf 114910844559497) (lf 114910844559497)) (node (lf 91277957943850287122169870) (lf 16643981364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 696403) (lf 6272631652368769122316) (lf 696403) (lf 696403)) (node (lf 1933500) (lf 9002812842170206535722) (lf 1933500) (lf 1933500))) (node (node (lf 972865490711117960) (lf 116558433779736) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93696104730989123407757334) (lf 950356287794053132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 7010609502809062080526) (lf 680011) (lf 680011)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999074) (lf 116558836432926) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4362592317) (lf 1062972119417978928) (lf 4362592317) (lf 4362592317)) (node (lf 16040911047) (lf 846770199171924010) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 12215148598) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538393350157) (lf 116559775957036) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513099) (lf 792708304966385672) (lf 15906513099) (lf 15906513099)) (node (lf 1108019665060905138) (lf 7231925407792333471780) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1220629) (lf 864774695634042904) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681310224) (lf 139650191573046) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9002984002601856041108) (lf 7674611223571009454092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523620417) (lf 936845484885475376) (lf 8523620417) (lf 8523620417))) (node (node (lf 1302559) (lf 1008898681950502940) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 1044957718626762766) (lf 66524279136281) (lf 66524279136281)) (node (lf 1040479) (lf 1071944682177413140) (lf 1040479) (lf 1040479)) (lf 3227955))) (node (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 7600923341861002149928) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 950363987596787772) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 846774597218435122) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 15033983072) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577765) (lf 1008911876090232878) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 7674728314962298044424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147447) (lf 8781496945983028166692) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 7084324427007554584600) (lf 1677910023) (lf 1677910023)) (node (lf 11289920812058490978322) (lf 9371900862525073948744) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 846753699786588172) (lf 2023647) (lf 2023647)) (node (lf 3293449) (lf 9002857882564526833714) (lf 3293449) (lf 3293449))) (node (node (lf 106113677910169) (lf 136347495333916) (lf 106113677910169) (lf 106113677910169)) (node (lf 12685041835) (lf 14161281080) (lf 12685041835) (lf 12685041835)) (node (lf 942183) (lf 8707628896098669903892) (lf 942183) (lf 942183)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p30449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32ac11290211f461b74683839f085233d2813c6990ba540868108cdb0c46409415987c90ece1f54161826719ca409c67a83f919f611841ad50278586099c3118ce508ce0d6a159c2c30c460acc672502599b633943458319078233ea810c6a919560bcc67a823b080a102415e82bf04b61b7481050238f7e21e43ea50219a0e407e1cf8cec84b708947d1815b00962eb45d7825b203312142e9425b8c42009412d8621004a1c54806c19507991aa63548ff919b53fee1798cf51fe70e7467649e7808e327c3118ce505be3ff23eec3a519d91ab611286490dba091c00683848d531ab43548cec85670acc15a8c9f0d1e0c2468146a985860ac4311839d19ea0c141838c9f1a0602ac34782b90f921d9c3ea88550fba0a5468086250d511f761338ce50d1611b41ad46ad99da0e741d28cf50d5a341a159c0ab05920aca356c62319ca08943248247008e327c1fc82c919f60c646768461084e2a72311c2250d5a33b43118cab0fba0e2c7fd839d074a279c6748cdb19ea341c1338291053e1b741108649199e3404123864f001a011c1c28c9f07f20ecc67d8ff304a240643e0900390fa1f2a3eec7dd0522279a7fbc291044a3fdc12186050c0e40327fbc0090016098430782c093cf1ab48008cff044a0904801823e8edf00e423f876e90cf1f6c3b3880309251f7e34d82c08fbb188c65586ad19da0894667821f10ce341c32487df19f60ee44f38cf50482091c133829f008e340464f864f1fe609443e087690f961f7480c8cdb1fee40760a88378a03302ac15d868f0e72340a7f9c32b1fe6336a4f3c6ad199e1f7c80c8cdb0c4632ac80e8c9f03a6279c35688671a0e1924112800b048d279e1128cfb1fe60b0434d8d0305d6279a7f9c339066e3fca80ec6ad10ce341c80dc64919c7089467150198d5a33b43ef8cfb08b6333c4338d070c92087c3118cab044a0cac7ff841f83a602ac169841f0566405e80887eea02b089412347df90ce341c3ef86490d5a089412380471fcb013c27c47df90ce341c3ef873919e91f7e4338d070c921ab41128bad175e1f7c7f28cdb05a63ffe64f8ce3808e091a3efc6ad082a338c1128bad175e1f7c66d8fe58d360b047e4c4071fc91f7e7ff8ccf0d5a1f7c653832d1539219e667862319561ab411288671a020a7c31f9001048633fc013854d1f91219e676871f0c4e09e432788670cd9404e240804f0c96126a433c6ad19da1c7c313862319560894427876910ce1bac2a68cff009e192c12347df8fbe32ea2afc5a50abd404643c87c89f9318cc23f8ced0e3a1dbe375886b0ede202424947df82520dc2311c6ad044a012c3118d030c8a091a311c7df193e012c3568ced044a2eb4123823f0c4618fc3258649052234046838ccf2022336c809838d19d2056c0ba816d0b4e3f22809cd070e3e099c80980d7026a32ea809c64f003602c46538feb0f7e1d9c43281750a961baa808c6ad044a3e9c3ef900f993e02d4160500d84c2401600982c08fbf030c352804b0d5a0894123864b09f11e0e2bb83cc8d5b089416182ff05f60bf41768d0319ea327c66d868f01561e0c8028cff0c960914148829f199e33b4680900d19561f7c0ba86250a96155c683839f0e3e1bac434876d10ae1ab23efc221029e056c67483b705721f3443783870fbe0de2806cd010c4a327c67a803103a602ac34782c30d5a033442c900b90721e12804c86f100d401617e82ff1a0618bc1768cdb0d1e0b0c802876710aa1ab2802cd03193e02ac347822120091e0e055868f04420b0c013804b1956074c0668783200f1d9c802c7c90571400e0258cab008e327c013800b08fe089430386230c8a19246818d070a9a124c403876d10ae0b0466d868f05ae1ab2800c225009e192c1214fff88ea32ea7fdcffb19563fe67fc8cec9ffb0ffc67a4ff9873a0e2c7fc4ffb8096091c3248ced1a0e0e7c1c68ff999ea3fde1ff8ce89feb1e0c40180cd02ce124a7f9cca71a0a3fc605d869f05813fbe35587c910f221527f6c5a10be53fae1108055065a094a7f4c78919fb220c3d340f98ada1eac43a883281ef03dc00980f899cf1b7437c4ce399ea11a46764cdd80a6193c1294cd9897e2e0a193c32719b2338c1998ce699b30c7418c8cfc864f334c66e832719b13f9e15682a50c7e1a0a7f2c0c10ba53f8e2b8856f017202f42e9481590c62052345cccf19ca0c5c66d46898d1618143444fe1869e263a7efc5e31fbb16ac2fa4fdb8bc614ac26c85149fb302d417780d69faf1a7c36844d783960092268c4d70ae613427eac69d0ba53f4e2d881ba9fa316c40de467590fe2092339c6750bf619ca7e7c82710ea1e8a7e6c5d703ae17b43d0887f10793f2e20c83e508dd3f26112824702ea19242ac4fc78bca127c26c85290a291b562f185350be11b4e36a860f0da53f160d38fc38f4e220c3ca4fc18b6606f27dfc6a10ba506fe20185d2836f06fc2bb81b69043201443e88209f7b1a3c3544fbb86d2090c7dcc00b05813ede0c681c903f53ed6217834f1eb93ece31d86829f631abc35986209f5f17840e185b49f5b1ac435a86209f5707340fa45b588623ea22b1c53f0ac616d42a94b1f9f562c7c5a583d3164d3eae4d889a7079e267258fc3e307b22c7a7d4c18303c502de05980b70ba53e9e30d86071f4b012c1234fa382b60e127d0c21d0469) (ReplayFast.packedGroup 6 0x21ae2d7858890b716cc0dd480b95562aa41eb8a6c8fe7198434f900504c91fc631c865b05321a123f7c65b05321aa23edc46908411f2e42f87f28f931954367477384560f0412f47678b5e1a04397473381760b02249c47f0925139627285d28c4720e4405460189ce174a192c15b05e701140b642b98946009215ac85f10d61b9a159c47f0a9a1242066c04d0aae05d2018c62319ca0ad467682b319ea119c066803104ce1f240668bad0fe10ace06682b50fe20acc14a8d0105e6336c1108031060e0c146818c9f0d1e189419240cd8e66188c179885b204a33a466d83b30fe2088401880cd05721804347837b1a061f6c18387670fde33d215cc73305e61fc466d8221006203343b98307061233d464f80ab0f960ae23b9c733056a0acc42d82570c460bcc8128cdb19ca0c6c653831919f61fc411c80cd044a110c4678773060a02c44f384108ee70bcc66d82b505660a546808d030c4a08840188773193d1cce3118ce508da33b2395c72b0aea1cca3e4c7c90ece1f541ad485b85660bcc66d862319ca089442d4baf83a2279e0e7802490b70c7418d8d05194e1984345c05f04c90ace42d862305e61a2c66d82210566188c67682f30d16279a5d6c2f319b608841594a998c7e40523f7c7ef0841279e3e487670faa188c672846d00620ad4133862306b63392434c44b0d9d219e30b86ce90b70bcc311868b0062033454c47658eca001a42bc05f0582183c13242f385e61fc601880cd15650bce17982f70e7d091e10f83b706f507c643787f0837f07c407840318c46339401886451a060b2c66d860705860894171900e80630b0c3118ce5044a00c467a82df058e0b8464f8cdb1a0602d43ef40318586188c67287791956091c0188039193e33fc2778d030596336c5d68baf037d091e161862319ca08941238d0305c63ffa0dfc4e5037d1f764378856848f0b0c11282471ffd1efe811835e848f0b0c3bc8cab048e1ce46834779844a3e92123c2c3044a1de4123479d89c6174a3bcc62319ca0b2466d80cd009e279c67f8ce908fe18cc2a682230db60544433837e856b089415a82c304820ad43118ce50c8a340c17182e1193e1e1467a476d90f21f6a15ec7790f390ad667682bd1a0e0ad4319876919fd1bae0308588856b1efc3228225048a1f7464f862319ca0ad467a8467057a341c066804f009633fc65581d30a9a108c3f8876d10d21c74375485580ca16223dfc7690c46339415a8cf508ce0af46838d030f7e1f7464f80cd044a33fc42a8cab0096091242cc85f10d5215601a847f0c5a074c2a68423092640243f847dd844a011c3df82448f97405c21047bf819a188c672863f1a020a2c53b46e987be1ba215ac769056a191427c8785844a011c182823e8eef1a3c110832581560c9215ac2bd1a0e1da467f863308fe0894120824505e60c1418380270096336c15a8c9f1a0632ac11080ab0d1e153415b84930f9221e440146a980be0982346c87d0fad0af615e841f05ea192417b82251fca091220fc649057f089412042bd8c92089412086490c46089415e82bf19b60af4681868f056a08841828769193e33fc055862f064b3fbc15b42bf8622011c12242b599b6188c672868b06360ad402f8ca6857b0c2464f830719ea336c1108649019a188c6728225048a00240258cab056a11ac20f42b599b6188c67282250d160c7413086611a09033606682b484b71ddc42d423b90f21efa066c2210446336c67480cd19da0c9411d82f319ea0e741cf8cab1a0e1b7415e82bf080a102412d432599da088c674822119b608947fc8cab0096091c3248d0707fe0e7c67a40cd8442336c1128325019a191417b8240864b088c674822119b6089416189e7047d033606686a9064a341a15ac62319ca089415a868d0586090411f8645008e340c1718c9e8d1b0ad4112868d0c8a09041228307009633d47f98caa8d1b0ad43b48cff08fe089468180cd1a0e18b434686a9064a336c3c28245004e011c0258c9f195602ac8038ff48f0b0ad40668d070d520c9466d868d1a0618b431182250c121dcc64f830519ea0e4c1d58ce919563ef47d18855204a1d9c3e482b28ee702ac7fe4769844a013c32582448d5303346838225047e012c3ee8caa8d1b03346838d03044a1a343478cdb064a3ee411f432585e6407a066cd03044a19241208245004e011c027804b193e33fc65580cd0d1e0c92066cd030c5e11fc355885710b21db43b988070f0a124c0b380cd01560c967fd8cda856b188c6728267056a33a47d38ced070e1aa41928cf519b60b0c18382b31a061f243e5868f0ece1da43ea88550f820d6c35583cf0bf618941288d01052a333a3e1c76d0f853e9e15a8ce91f4e0b0c6768325844a0e2c1c68cab064a341a7d3c2b519d2188c1128fa719b61a2c14a8ced1a020e1c1c5838d19ea32ac683804b0c92091c1828307193e340c05586250d1e3ff67f782b89f4f33b4354c225070e0e2c1c68cf51956341c17983258096192412342b58c46339411286a91956012c8108fa7048e182432286491f46340c68390291ffa0ad481282c1080a02ec67d8325194d3ff616582e11ffa336a15ac26706b61f543b387c9056a336c1ff901fa03e33d215ac68f056940a63548cab044a012c81082470c92341c3118ce5203e33d41fc8cfb08c233b2810cced0d52)) (q (ReplayFast.packedGroup 6 0x3d7e0b38ff29e2316cc6818ab29b6f1c1c3964d038bae070c2f083e108322afc2da8fa50f4e057c0b388830aba1fdc54e8a9e999f059c0ec4ab194de0ef40e18ac715362b941f785e10eba2b9c2f3900715422af421a824b0b6a1bfc0c187ab0fd20efa54dca9b15d11dc600388390ee12a6e3b08ac6930318e4310492b82fa068a48ec1d109ba174a483c435153521162f0843f1f5120ae2f390069033178421d8fa88dab1e843c543bd877a1b5451b47df908a20aa3c8c8010f211b562f18a6f158e1f7c7ee82010daa0fb41f0897a8f1b067c820878c8fcf220c40c46d58fbe178c2d58fdd040a08045638a6f12520d5c1ba86d513011f7e5638a6f0fbe0fbc1f08ab48fbf1e643ef8ac70fce0814483836b1562178c4958ccf12392ac653783571a0524763ae892c920f29bc4bf836b1eba340c490842f12391f9e2f18fab0aee17d23efca6f158e1e640e6842d08a6113c3ef820503da25fc1b58db71562105423787f711061f9c4838d039302337e2d486d4930329bc0518cdf00e201d44c04927807a035a483c9071256248448e892d0dfa06044934ab18bc6314c2e9873f09be18047af8d69020624a23efca6f212e0db473641a984521f7a0cfc1a90ad2067a493c43d211d1e662f1820120dd0ef651b83bd158e1e644938ab11a0640a46744d0388a633a63af8ab69597092c54e83bf20e21fda2ddc5c70b760762493cae3158e249c227902915871d7c5754927958e29bc20a892707c21d7c565902915852b2e1f084531587262c5618aa70b3205840c08a9d03462b2682087fa92ff0d5c1a5891c8abb150c2ae4927830e29bc0e685e90ebe249c8148d0303f642640fe88bf1586424456549278ebe114c57547998f3217a4563844f124e25fc5724ac58a7e16440b386e50bb2154a55cc543206d2aae2a18ce8954b19ac2cd8075093a1484261497f8eba333c5734927889e17a43b0875f199e2bb23ccc3bd158e1054537892712fe0f845528abd15ca26142cf81610302068c3cc88750ff62a745504aa587c21d8456089890b3205840c081a30f3221d43fd8aa5153b0d2c217846e924f2b1c493897f956a1d845584927958e17a453783e112fe2af45728a9d1a0607f44938aa106d63ed254ec4530eba2b9a4bfc5e912fe340c0fe8761158224ac1b58fb5154925fe22987610ebe2bb2491c5770b0e1cb21decf11146e114c0e6840d081e08ac7f883bd12fe29bc55e83d70bce248c550497f877a114c0e6840d04563fc4207876114de40a456083d70bce2a94491c42f04963c6c3f98754877b114c8148ac515920734229840d04563fc455c837714de165c49183dd0dfe25fc0c08aab0f2a220c3f383bd04962a727f8c7131fe21d62491c4530bce340c0fe81cd081e061c0fd80bb081a08ac5378ab910ae0f744918a6f153a0dac1a6824b1e193c4684a8aea95972b2c5378aa706d610bc788509986962a9a84ad095158d157637a855ca12f0d2c5514f1184963c4284ac75f15c5424e2c99062a123017c12e4aab83460584555508f84960efa3e9c8630fa542360b181d88ea71c4c22a87529fe311440e6908b1fe2103a845c5e9032607340fd508989b2174a843c79f03b542160b385d90dca3fca841c17d1ffd42063899024a0ff062c2d381b8a01317a4804507d8bc614e42fb507b8a1603da83cc5e320dd41de04a8fd0a0eb022c0428024a0e7179c389844b0ea541c644187e6a0df16b42fa506d893a20be441882f0ad941ae38687110c4141a61c78e348fff20043ff481d90c62072833c073034d41963709052a0c7058c0d150618bc617d282fc5e908a63eaa82ec0eb1f8d416e2a385d2a0b3196c3435057816e009282ac70b0e59414e213873ca0a301cc0d042418c7e0902825c5e92095413e0e48024a09b165429285eca09711147d54cff8a8633fa3d8c8010f6141267438e9f074638da823c5390be541163d583bb0fd321d43f45043907e410643a8798a07f1c243828620a07b15b43ca8883105d407e80f87a68dbf151c36f455f8a86157a81dc3351ee51d662f384530eb140e62a1855ca06f12542ac4e898a5a13642794e719d12119c73850358a861562819c1a3206307647e1c7a10f2d341e0e1817d1a0e078a052cfc30345028e0518009014940be32a86390d0d40b63348730a057058c7f9c53f1fe540a638390258bce1d4a810c5b30371407e441883a9fdb16cc7f65017839603940f9482587c620927ffc5930a7e3ffa421c8430ffb21143fe48258a7e164c0be816503461e543cb888310fe1e9c41281e30b7a154a440c8831101403e07f81d6a013113c0c98faaa00f11446675005904a21fc408482790ea209a7ffc55303463ff6412887f0f2d3fee3838ff98bce111c3a94ff5904a21fc3d44ff38aa6209c43a87a303b13fbe32a87509fdb062c0dc4fe58dda1bcc3104fbd8ffa16d442287ae8f4321fc3d04fb98f4e220c3fb4fa783161c4c1e44fa583863ebc683c1d91a0b1e9c441879e9a07061c7d54d018bc63fb267fc5a50ab933ee2d2872c99db16642f64235807608d2674c4950ab533961f8859f034d336e33286630b11333e38987529957189c38d866c994f186c307805b04c1327e31c8684975b047c06b4aa98c723f1c341468d8d1a1ed2345c65b0d1529b6390866c93cf198436747b7817e174a0f8c1f10f6d) (ReplayFast.packedGroup 6 0x5b240dc7ab1036218a0d3c56b0e3e069a84dd06b0ea142662d2855d0dea057c81a81a1090e15ac260509789ba13ca84ac18107be069a848c6410e5d21b626d85d2832b0654436508f82fa070c0f0508b9a0a0782837c5a120c1418e0c68024a09b07340f945598b4a15624bfc675102641042a981a10dc215ac4bf4fa189b2144a346cfa10d1a0d82823c5c50a01401680284c0a06f1984132502b9faa1b42418c6a50e851dc63b88830a03b16a42f8500d8382174a7eecffd0341095e12b900c9f9b16842f84aab8b462aaa7ddc71d0aa53d7e027864b2029341e21690809a07175c8034cdd8fce13fa573c5830e612b3e26c851492ff3f7426148838b5e1a0426985830e5d21fe26f85d290fb16ac2f8487b8d02134243cc03f0086156a43ac499206921be32086430e52160c266486d831e0092431c5dd1a0521862d38ace90bf17647af485d8bc2341a42bc5d92055214e2ed8fcc90970d9c7dd48258bc220923bbc2d70eed0eae1d58ae686a30d444bf48498bb6413211ac637046920e61148856906f18bc24947f384521fca111c2232039200613d8cdc83cb17840f2424f843e093a1bec22306f90dee111837a86ff088c1bf437984460de2129c21f04a5094610f8250856f088415b42bb84420aea247c47f091d124623f8490891b11fc24645558a7e1552119c21d046514062ee85008aa714fc2a9454f8a7e153a0f4c5e103d107862f081e083cf17840f3474d8bbe1d32282c5dd0a0913fe2ee84fe8a0717742814237843a08da118c21d04611f9640087e48ed721bc3b5477d90de1df239bc87d0e6d201643e88048f6b21f43da478f90c61e3a2b6c8750ad9055643a81548fc321fc3f0479391061e4a3e8c8830fa11fd63fa8860906b1fd4429480d8fea20323bfc8390efd1fb642f87ec8c0721e4301476590f21d92419c87910b91cde43d87368e0721b438146039092180a418c84b0c05172641b85c88f2720d42e4456d906615b23bac8310ad905563c98154800f1dd4003476b8ed6001a819c64f04ab087c12a50178306078e2f081e2a00f16642f6c5db0bd92ae62d18ab88b6b17842da4c618bce31827fbc5e3208d26262d989888beb179c2fa468b844e1a2a399c2290e651aa611386a899cf19246734245844a091224dc4810935090e1128242847f089411f4263844e098a132c22704c917de2f185f68be3178c2f84261844e098212fc22704bd0976113825c8ac3150c2b0455b8a86156a28ac5e50a2917e62f185f88957120c25542c184520b0228bc5e50a2d144e2f285128a33179428c451b8bca146a3a8c5e70ea11d562f38754870b08ac1c24fa384563e8a7f9c18b1f8107e62f481f883e717a40f94fab8bd23eaa0fac5e903e907de2f481f68eaf179c3ab45f38b5217ca7f8c44f21153fbe38686de8fdf089c3f742ed85da3fda7dbc5e91f6d3f76334872a83f717a40fd4fbd885a2a7a788c4a10b11340e0f085c50a0133b62cc85db034e410c6764c618e223fba576c5e5093e1622573c3a5075a3b9a567c1b9037a05a483a4acb8bd2405a564c44f03260f22560c54d18c117ce2f185350be5201e38387308fbb1f744034abd831606ea55dc0e501ce0092553c18720bd2a7e2f0817d03c509061128240953b057c0cf4907920e2baa409c87510251ff62378ac9034d1ebe3d787fd08dd1e9640087a487af0f5c54e498b8f4641040cf49898e161cc23d3c48709e51d4e09b84f08acf17a43a9455181a600921f7c53f0aa10ef61de81df0ace178c3d383ef1fba16ac10885390be10fbe5748567077a077c56387a71312262c2d4836d07dd262e2f185f50be208440a0853b15d20fbe3448a6f07de2a7a4c4d09714dd25f60b085d90dca3ffa1f7c3ef07da2622490c5d91017058c7ff47a7958e159c1de8a6f12fa2af43d383e1101620ac55b47a794de1e9c216843520522a9a3d3c5e31fba082c2d685f112fe2aec2f18921038617843fb88830f4e3ebc0f280dd0a56262a490c1c30bc224b448f9029200e0f8420c842d12423ef42374abd94de2b1c2b3897d0bc63f7410583bd125225fc55e83e115652af621c81c30bc22aec3fb88830f4e079406d8aa2957711bc20c8ab2956b1e843fc4ab18d2e41aa4bec5670b5a178c2fa820b077a2b1c0e185e114de25f44bf8ab115da401c56083d70b6a10c43d388830fee11bc20c8ab49563159c2d685e30bea082c1ba8ac719be29bc1f7897f0d122a7e568866b1ec1262e56d9007157525f656389078eba2ba22cac49d098515662a186f50ab2162e274873a8acf0ef45378ab1158e16542b3898507da05f44be87a711061e54483858b0b3a164c5678acb15b925f60e185e11f5e078c55e843910562b9a483d06303462b740af855d8b4a15722b3c3bd158e16545588a6f15661d7c483858b0ad2159c2c68599153e262c4158abe920f1d7c20c83e10bae070c483882b131605f40b09032920f10642eb8d030b4a241c0b081671305241e2f08fa512fa241c68345958b2a2b8a674c5d91fe516565588ce90b1a29bc1de8ac70ad2159c2ca8f1115653ea62d9872c9e2316cc3af8a9f157e20ac5698ae115971bd455c4a9f88320f842eb84311f4a2b2c0af855d153d33a655885b3077a2b1c5378f110e1620ac7d48ce89f6b1cc432c85889f53175c0e184190ebe1cb437086f515c2))) (q (q (ReplayFast.packedGroup 6 0x349a8b5c2e91d8543be023823e9563109c81285750eaa40a4877873f10ea2ac28b4c4270eaa103420581d12215459e86781e0a2cb0b1416582c91db63dec8828d76a2c702dc85148758dee21d23f2cac502ce20b43f283b0a2c3353c78482e31db1457e1688ddca2bb0a7411f4f819f02457416882cf1af5457677182d71a853e0679e8ebf05d23552709ce131f023d5c1628ee29f030b2c1688ecc9c2f006c0ba4e139e7a3ca416e8ebe83ef02dc0fb80d69bcf384c70b8ee5074a379a70bc3a30742385a709cf7d1c260eb476d4f79a2ba3e0438e8f78a2bb1c8438d8f7ca2b7456c6a182c51acd42162c89084a2b70b3c1648ecca2b3355479482db1d7d455e32282bea1a301140ba41dd8cc243420eac1d50b7a07728aac5030b7217b28a9c04b0ac14546025804f0ab5453e30986190da1453613287110cc21d5a8a5c08d0552011c0a65149845608a420545bf8f5a20743d585e101ba12742b685bf0a0142de85b87a8a28f167c0d141f9a06a07e481c4abb839a084a26bd039206a056c0fcc04d02d907de02280490ab507d60fa8abb03ea07e40fb819109ad44160239104a28b02c407a5043a086424a259c5250965450e33788350f7945060e681f6a27f15dc2c284d2a27b1c4489dc70d1f6144e641f8d0281d3129c0748514a26f0b7476251358c2e1be2886c047221907d60e4818d03e944ce1c983baa26310746eb512f8d6e1cfa896c3230e99446e063911aa25718ac34651298efe2142893c1c90ba544960e783849497060452550efa04a1c3439e90ef0e7d418e0c89062a227058c2c981c30149425635f8daaa10706040be89cca0db1774836480b8bb206044054f3783862a7a6bac59f00e64252052c183014a405a3efc49d21650ebe2a987df075d35966ba82cf1e6d21ce43990831aca3cb41728d52a1070b1416d82d91ab1359616682cf1ad521ce4398ed11a820b4c75e487390e634fc16f8ec299db0b1416e82d91e9d21de16682d11ee121ce16482c71a8d21c616282db1ac9065e0ab81968e47184437c4563809612de32490148963175484141a58a7e12c4411882d0cea20bc15e8873034a12dc391455582fa029454f44b380e633b2258c53f0ac6155425981a50f2a0af44178877096112ce25984bd105e21c439150b380e642ca888c6590cae1622887c5d50aa526de2c685930b1e26da886d1050e7d43ce8798b3e884718ec88841f1846607c421151058c8a0c2480a510181d607ca879cb390eb62d02807c1810345400e00582c0949705f452547e385f206a23efc7df0fc53ef680187d688e711cc56f4983884e444a4bfc161220911ce4c38ac708e627b4103820f1252403c51b497b99be2b42239c473130d05de80f90f882e305dc006817088e711cc4f68983158e2b8c8808ae3221a2afc0b185d90e163ef41018449032625ec49483cd0bda25fc28e852315a22b642d784d9093e3f1c289873101de195434082609f7b443455f81630bb2084c51b817d221e1b847de8fff15660da4879510d8302058c2ec90530dc23ffc1e98ab288e727b44c18ac702c617645759073157e06042398ae907be3ffc3728ab288e740a4886847308ea28dc3708fbc92ff01cc424852512fd448e32d82649f7b070c0b185d90aa6215c411841519fa3ef423c50f1884e111c8789052a243002c04e500fa0ca3f760be81c30b26058c2ec8fdd0aa6208c4168cfd0f4a403c0f0511f85320dba7fac1e31fea154a88ec6e11b6d446e0629119891e445e4068006a22b011c06b4839817620e2889c44308f1444631c874288e740a4239873c92f7176441e867522264444370897b0aa544460c9870b089244441e6497b82ce25ea889c83d0cea064c3858449079a17640b185530dc244463958449084e3fc43f78478a21f1c2c395872d0aee16bc21384430e8611e41e6863906d24162886c44d2051442e34f82c0a21341040d0497f907a25fc41f510780e62b42882c3d30345440e05a82c0a2031d6c57450ff877641c43ca50fd81c20782258c4b10e4543ee216847880eb01d408b50f98baa17b287bccfd1076212287ac43b01b6079a879c3e714dd19fe33d867f0c4143c639f8641204a2ac43aa50ef8c821be2876c64121d71a5c31050bb81ba42ec2814add8d021cc24c2c0dd03c1260e4c289830b322b724c2c5930b1a2612874c80d0f79439e36586c90c411ec63a890250d7210b43d88504a1cb070c422481f8386078a255c4ab0b111ec640f87b103c942f685e81e0a1c733f40f246a389b61a8a7d5c42d1f5543860288006a1bf02c406b50dd831606f286dc49f0a2543667d8873aa1af070c0ec41b98b0e06e286ac6470935434e24d864309e9434602f8264a19f407c2f650cd98c21a1a865c093036d43263838750a18f024c0de50c587061b7a33ec67d0c41430e2c381bc9083207442050bfa17e154a860c3ef217f19d441e85eca17b15ac28050bb8b8a078285cc05b054d42de3d081d6a087410c68150b583020f7c84950b382fa03740d090b1a082206a262c49d01ba131440d4fdd9fba154a262c8130985069e2ce86e10ac2121c26281a709813eee7dd819ea15f015c04e486382fa037443150ad802a05b2855d0250ea210b435c81e70a0642a640e87aca14f2b9c26950a588a64092851c04501ad428626d84f0a13f07340fd509d8036) (ReplayFast.packedGroup 6 0x14242e952438c8a0912251c5750aee0f22044c4a30112134a91fd23f1d1d490632482fd18f148fe6ee819d197d48f60be8984a4770e2470a52398ae2174a91bc645202948d63248244888f111c3aa50b9a1720aba919c3830df11e0e2ba8782a17342e404e523181b60d2408a522f91be238c01251358c0e44d2916c0db03c948ae004800b01e148761a8835514dd471605a8024a2873b5c43b8f34a18f285c33589e0837315d40dc489fa2ae0afc324873a913b08ac11383ca9133062c90e81bc912f227444f80248107226444b8024810302040008082915f062c86348ad915a22bc01250f58e261c341c250d7844e471285fc281228525fe0c0897e90df18e44374e718baa42fa62ec3a518b921de1628876993f060c87a45418bae435a0aac54102a92b5e2f38e708c8f191c56b43c78caa327a0cbc063078d016602c8196a2bb01048ae42358b5636da10ec21d046943062c685d52181489e0c39226a45316842ad51718b5a45c2913c1ff2095489628f849d09fd488e0e685e90ba548860fe8187037a2b2c83a4e718a8a120c2d987070b111176738845b08ba39b290fc75b120948762ba83caa437024c34352198afe174a90bc5a12069485624286190906184c2999214835b06b42c452158d9e144a909cde71c3e0e246f852118b0206f2907c6cf0a35483614e8242a27f120424185b109a5357e89f8fd09a97352c6af442b88560d9c23e520b845a45ac1739184a413101c2e95207a40a3d0c16e8f2aa40b0b141688f629feb17647fa51ff8e2647fa901cd691b020b2c6ab51d5853e4752900c5b30a8a120c38591ff831616228fec44d081105de0bb81e29feb059c0e18ff4a3f7159c10a51f3883247ca8fcc481231947de0c983cca3eb16bc56e51f382ce17647d251f18b6636da8f7c2ff0e8547b680a8363048947ae213847ca3d3111c20451e787e2451a56bc557093519f633c867c90af164c42b4aa18b5a17d251ac5e50bc617a451a8ad701c22a828ecc0bb2215317e6398c5f0fc6321e64391d918860b6460851d9858e4762643cc59182a0b3461d4c5f990e479c16c82e718bd479e60a82e1184947965b78b690eb62db28f1c6490e81478641e90f897930b3c5e451df8012002c07d51dd85460dba613cb1316161d6c5884bcd8cb60a4431f8243001209825b3cbcd05ca309a425c6bf16cd200611486450d36212a3f1c0b50fc5087e10f8800a3b7183c16051d9858a3082643cc8718b20b746105179808e45e28ebc135042d475631f8c79808e090a62acc5505c631e28e9c12901ed321632d825e98e731cc5e08bc905b22ee2639cc73182a0b7c6104c7385b60b9462c4c318c7e0a84020824284c70a6c1314c2f8f761dfc03c435d85920d725efc4cb013d283e5078a130eb628525ecc217025e06ea3bbc62f0eed098e32d805b04c52c165168a250eb628aa57fcaff160a1d6c5814bd38cc2097a5cec26717b22f4c142828317be47345ce4bab98b22eac6428c72981b017c12e4ba7824611f257ecafd01ba24ba5d2cc2118b209a461a4ba198462e845d38c5504d60a0c5d24ba19846099c60a8c1d04e20a2460691cd17412e9e133826904fa09fc61891cd174d2e961338c23185e47345d251d180b609828e7c05b04b932161388c349757099c62c8c7305120a2c5d58c85239b016c8dfc65b04c12a262f285e7152a29cc35f8a8898eb31d405d91bf0549472e07f805100f1472631a86db0dcd471e2f185e9042d471613080190c4127964ef875f13c946ce02991b2a3871984130437b8db60dea8e0c05304a946d62f285e9236946fe2f285e900ae03ea8dec4cb0a7946ee2f285e70da546e634a82b6a28718ac3269143046546de02a833b236546d608d80f6a367194c12951b181260aba7dec695063a02bc7de51af825e0a928d6c1c30bae075a8d5c83b21f3163487c51a9906a1f1a7decfbd06b1469e33086a8a34b00cc1184c758bca17a405d805f01f5308e6118c7518aa0a0460e51a38b661cc262ec39d07423c02611cc2318ba0a1460a4c2384fa0a2c61151a18b5e16cc0504197835a065a8cfc06500be14528cec69b05e21cca1aec0ab06b945de34b866122ed0d7634a831d06ba3ef67de82b68d5717ec2fe86aaa33701f48ccc80d0f01465e2d6820b1fed465624e851f0a010f1e2c38751204a19841e38264a3271b741c2519187420e2c766518fa31e0e841c58ee2a31f3bc41ca8f7aa31b169437a9034a317132431e80430935424631c9090a2eb017c8a6501f8aca15ac2f6901f03c545a66b58ed105d23dc279dc12f027a13ca558c24b087a3c6a204c4270e7e179c79d8ab1090a40942bd85d30d6e45d42049168a2eb3cec558902500461c34839838522e9462627485f0a30f003c00e80d69e77109c8a44ec78d661cfa6bccec71af23cec1728d549af30b341678d789d8f3afc76e82d31a85352e6a58ef9059e36226a5c2d3059a352a6afcf4b1abe0b94763516ba30e45ac6ac82d11a8d45ae16b916aa30f363477e82cf1e9d46168c282d305ca3b228c2cd63059a35328c1c45906ce08242395181823e04e428a517f84de09d4768517d83d602e4078517b802e006483551798c8a090a8bbc50b0da142fe2c690be82ef16340bb5175884e102a8b9c52b0be145c610690608fcb1b943f2516f88461a128b6cd2b059a)) (q (ReplayFast.packedGroup 6 0x16cc56e535d8832175c7d251d383da474a248c02b0c4e12f42a68491257a19c29adc2fb22b94d6638583c8a6af3fb47f9803f02e94d567f881cd084e260c207919d0e7d4d4e1038fdea6a305d40dd534f8cfa0a9a9a6c86d0c414d2e0328260a693114c8145335885e11bc7dc9334810f06240438fd0a68f1abc39f534588521cfa749c3cf0f5e405a600c57d0ade06ea22ec6390e55095e8a48713081e095c5d7445b9d26117422d8e8681673a1c0598e6d058e0b8416f8c00816702cc71a82e7059a0b94600ce8f1cba1f8c69740b398022ffc9a38dd503a634bc023934504860da47ec80d71cba02cc16a86011d1d4d1e0259015268b181c3228e8f05aa0bac72e91031a5d4d0e2778560a68318f424d533f8976123a995cd991c720cc47174b9796ca2e243af8b8c96874cac5cb4b2996862ca43b08b3c813f004c005809ea30b39bc1348e4e8137004c005809aa2d745ac8c282eb05aa34fa99ec131007a3f6299dc6db06f94ce63158236a66f0edc98e42b784d608da001c25300060ada807c3d9201d4cd6070818303cd4cce29d901ca0cf167483342b98b620ae40128087099d4cc602b9144a65f1284269435792660d5c580532d897e251a5cbcb75172e1d7c5cd532ba6522ddc3ad8b70a6531d743b08b98a64f089411382a4a2cf1b443a8508b8386422c8d645978386165c2eb916688570824215532595264c8e548875b15294c8615782a700b6099298fc453039a40943aa858723b207ea98ec23b0eda47042ff837ca61b18a425e8081233346642475175808218fc12251698a92150c0ba466b94ee19ac595514d8c524c3410f4f8f821632da7bfcac502ce20b43d281d49a8f45a46a34f7d839a1d648ec840e832345348ba819103f5066e2ce856b0336130a780cf011dca3dfc1cd8f7c9e034c7478083891f1d4c761c3838f1de54be629192f88683092c1a044a78a26145c25380f0a63701541908252a6333b3c77782751d6937a66f483991de545a698c916905b20b6c6c65169a63235cc1729168a6330b9c17482dd1ad5351e98c8d471a820bac8b44d4785c2351a98cced71a9a0b7c77e44ab99b612aa98bc45924e62c7a98ac701077d4c4e0b0885ca17b1f9c67e90bca62305640b6530f88a240a2986c7c126172014247530980521894983c4bd091d4c1617b9236a59f03f49678b70a607386470f83a91bd14c0637a90528d431a8416052ff82c6155297ec16310b94bee0c5870b113945561e7846ea1771f9c67e90ba80eb0d5c03a45658f5a455440e85650a0921be2d7886ea21f1634887454f8b1a153a862c70f218906962ce81a483ef150c0fb45bf8a4216fa97cc52516f54bde2d286f520a92b9e2b98ae6a5eb148c5c552f3928a1d7c4a948418bce2102978c431086a2bea976c52323574bb48d552efa5be1032976c523208d16f607085bca5770f4c95d52eb82ca39c26a3c2e31a8d4ba6384873096cf2d9c64552e78cfa0aba972c63f0ef14b8e1fc83cc893312dc24c9014a5c30e041e452df8a92151c1c252dd8cfa0ab296dcb4f01c22be2301c6030dcd4abe9578b60a5b314b40a350478fce33f406e81e703ca15ac82352d782fa079a58bcb17132a0f544d0526d81b649b280cc545203148ce919840ca59f4b3c5b052d58cbe1b42969c0ff1b154b4627b84f909b214f2967c52512894b362a386f89fa7021c7e952cb8d6e1d022a7c5d50a9d49f626c927d0a354b261aa8abea58f148c5a752c58bca4222961c4ed09ce144a960c4e10ba54afe79582d31ad14af6402884ea177037485d856b0a09210626c86cb20b516f63a890250d7210b48aa81e50b7a17142f688410a05416e82d86208eaf1c4c2258756a17b037485e51558f5a33f440e883b22a94aee0b284b0a57315f40c49056a56f12942c452b5809a133a861c57521854ace0b1855292fb05f41f5897ca563058c5904021801e00840b652af8a3e2d92956c2d11cbd4aae02581749f6731843418fb30e75191e0268646a5530ba473c52a78dca2092952c64b09351f1e3fa87c6a547012c11f52a181c2425294fc1830862079a94ec2d9217d4a6e2fa857520494a660e181610aa9118613991b288b7116c2308e6ea52f03647e34e9388ba3a4a94ac04b24694a4e0748baea52328544158a02a51f01140b7528d9f8624aa567c52d159d4a2e352920305ae0b8c7954fc582fa3f140f05289845e3b9a943c05700494a160168236a1a7434c27952838b72076a680c5391a01180e3018864a4cf499c0f2521d869e045a24cc4990ac10d461a8921d12354a0606481daa4ff017c0784fe19fc2242293ec5790ba549ee1f885548bf316b42fc5279975e174a871d0e30fed49de2c886e5038649d60b3841919d149ce1ed83e507e2264a938cb4907aa2c92937c879037549b61a78114a4d715ec3a852698b4240e215cc48305712c5e1f583df162d499e7f48114a4cb1c4c3a85263812e1a0e31c868296b710e42188b5aa4c32c2c1a38ae2a4bf2c2c1a58a90a4bb10e421a8b0ea08b10d42188af6814b05f405290170722411292dc09709a949667c783a71de5495e8888682a4ab0a9434582aea41f184c2418619090a483a929c0b1249d490614e9240a4a3062c1e6524f80ae03c2926cc6122dd492e0259236a49302c407852478aea15dc1e55245855e0a9432d8fb28a13) (ReplayFast.packedGroup 6 0x1a4039807114f62d3428e8cff203a2d5a67fcb4d0a3a4b1c24f83ed16ba1d843ad8b4923fa2d7a1f6c681271d001e035851d07da1b8449e8007169233fc5ab82070bed33fe28e8525258e2d3426c90db039a1114213840f0e820dee35b91d8800f11640358a07223a26940038b5102c60fb449e837b16ae086c96380ed01de1364911854917c22e7c01f922e86f7147443e904c80d7281c88e89a5000e2d440b183ed01b21b8449e806b16ae0dec84c8b49163a10649d38a07157e4b2406481170b171b540ea437b80d62d5c0e3c93d223a4eac4d2406ba23a26940038b510b26281c0b185d907da036449e88e111ba43e4860883d107e211c31987a120821e4403680c701922afc0e38b490b1601cc035848f2236200c0e2817b02aa1db40ec9093070e0dea2c5d21d15f1071e3708425259501b6089885300da01cc03581c5038e4462003c3ed01b21b84503911d134a24f42c58b570b32001c3b3c5252731001e681883f108e204c82087910a961b84503911d134a238446e8ab9034e2d340af80730226067c0d080c7018a15ac0bd817f0336001c2608627101a124a0d3c6e1223a269455c8cff169a2d7403981a68b171b8455c8b4d24d2057c2d083ed223a26944418b490b161d9c1f88b5c9107081c8304767927a44744d2807301b2067c3cd878f127a2be4441921c87db1b843b383ed242e16848c4873a8b17485c2c5887ca75f1afc3a648838a3a3f321f6c76716a242645a486e1127a220c5ae85ab223a26942f488df11c64ebc1f6872d0e5629ec2bd87050cfa136c0e685d2a75f16ac2f8851d140e44744d2816319be2d34039819f0f361e3c2958b4f15f2037c90e488391062d429d5c07323cf337c5a65099840e3f7c826cb5d11071b9458e4767927a2d5c84c8b51110624f45ab81ff140e44744d281630bae16642f6883f208220f433a8b49043641340bc85872126479c1f68b5d0ece29ea441c1ff16a2281c88e89a502c6430424385d70b3217b441f90410dc2111484f817921260684034807300e22d3453d888327471c745ae509996ae24f40ff8a07223a26942eb85990bda20fc82088130dc22ae45a68073034e42645ae41a7834e057c0cf81a10e3e066a9cccab9169949b65af875b26022d7288ec087223a2d7c936875f0eba4e8c5ab526d810e44745af9399040249b29d3c42925954e660438a07273224f458e841908b244745af8a49042e10e40e185ad0eba17c45ae851d0ab22d44667879f208e45cc5a745598b5a15642f85399810e44745af9399041649b29cfccfd103d082e1058fdea733021c88e939f16bd4e560c381fd209949b63af8b5683ff07fc2928b4c8bf3082c2fc408796924e9c9d58b49223a2d7c04386752732281c980905327662d420f9c0db2771021e50385d7223a2d7c41e875b16ba021c49e8849169a07fc0f985ec83ff3f1c9634087a23a2d7c50385d7107a1d6c5ae85b3010e292410481f30bda14740ff939520ee06f45a680930a3e2d3c26c85170a2a160c32f91a30e5a1bcc34341ff885a109c23d41f38b1a4eda043c83d223a2d7c46f88e3030e07fc0f981c90396021c49e93990b664882043ca070bae237c471884924da2d345ae85b1204206f4043803f00494eae5a493af223a2d7c06c8af9276a1ea49d593b9888207929dad26d16ba4ed49dbd30116a14ed6503867520a64ece3708b1d02ce443a9d7ca0703864eae9138a48a7331d6c5ae5395940e05e449186e10dea2c747fa8b50a4db4e6488ed11d24da47f45a4526da4da2d5c88e90a50e0e4e52936d11d15430804550511d940e29249d58b49223a2d5c2d681c3275e24f42f8851d27622afc0648af91fd348b47f4926ca7631adc9a253afa23a2d5c9d6c20b15414eae88e93a7a2e22d5a88ed3a71ff244729d4c58d10bd44765248b49223a057c9ca85b315f210d450385d70386237c47190c9163a10640ec879f19fa079496d86c90d963f946db511d9692281c52481c3272a281c2d9855d163a2d4420c858d223a217a9d3c70716ba1d848f48b48a45b10d491653a581b62be29d1cfdf16b94e863af8b5ea73f1d745ae47678342154c03986e10ece2d329cec5af0e614e6e0c29020a7331d6c5af53978b1a175c3b0875f16ba2d7c814842d0aaa11a497e52758dc249d29cac76116b94e4e8618fa8a723174429b849701a613ca9c7c5af09a94e3628586d2a60f18a4983538b839a114c20740038ca61a541978002a7133d34792832d1b894e1e0e180dd1f894e1624a84f0a70702647e84341869a0d029c0c4e90e854dfe1c48f82a6fb08ac1148412a6f70a8c0db41e98b7e07a29bccb11069e25421a8c351158e2a041a98944a6ef02f407a5375901a1e0403d51ff8bce47fa9b9c2d71d794a1631a9284a5ab16247ea92d4a573061495c53718d7e2b62284c1ef0a114dbe2d5936d8a7217c29b5c4c1090e4632457c18112fe058420c87950f2e20bc3d085c10b6e0762435c5ad041622ba342c6870d0a1c2c4354efd826a047c0f948779dfa33b443b8f2c9dfb3b4477e82cb1d854da62c9817d0386059c9898555073e3fd2981c28304ee3ada92ccf2304d63be21d5d303075649629b3c3a91db53dde1c98f009dbb3ddc1c683a31db93dde77383971eed4d9614f8240a6c7110c7d14ccf8bb2333a553c1fd154d4d8610085f8a6bf)))) (q (q (q (ReplayFast.packedGroup 6 0x4543c4878b217a1e84941456b8b5e429a282c5af0e162b7210ed0e9043912d602791528943086c10b8187213d125621883d922251096039852102250fbe3838db721921bb4398873f0d2e19f20a1c3690126050a0f4c1830e0210fc0f441ff893a148428241c58ec22cd20d3c75f0eba2cea0d1c75b164d05fe20d834708dd05ee0b183ee815b150c37a918d0f3a1cea054d11d134a281c0d3800701522d5c0568b4902f3083c83e40ad81522d5c00380ad14920556102907c815b02b421a8af8815b281c0e1911d134a02a45ab800726662d342ce81a30aa902a60568b4901522d443af8b5f0ec22d74071c6f50b4a36da056c0a916a2238c46f90f124d902a688e89a5140e02a43cb8675221e1b840718a4903864e5c05640e381521e5c33a910f0dc2038c05640a9a23a269400380a902f205f452480e302aa2d22071c7610ebe2d749a48b5e815344744d28a070152424c071817b1492109488e8b4f000e152c8fe820316be2be436986bf02e2377a0bdca070f56070c96d81e081c744744d28a070b320684054883f1a061eac29f85db01c62d340bd84b50cea1dd40bf8a490386078c9cb842d0e8e2d242048b5e82ff136488e89a5140e340c28e800701d614542bc922281c702a400380e320ba2922071ca070f56070c94b81e0815344744d28599140e175c0038827221e0fbc24380a9169e038c84981a100d205ec5a6849f0a62133c2d793a282f7281c2eb911d134a16641f78487000e237c47184bb1a0614b426c883d01d213cc3d080c301a6033c8d680251492152491140e38bca281c2eb911d134a16641f78487000e237c471817d149203ac29684d90a2a03a4279857901a6033c82785d2815344744d2800701c62d24054817902fa29240aac203209502a60548b4d104e443c50385d7223a26942cc83ef090e1b8484981a100d24e8c00385af0e5a160c29b84ce81c74e840548b4d104e443c3708a070bae44744d2859907de121c071883d0f42281c46f88e30e761cf435986af082a41ac2a090a51491038e27d8a070bae44744d288df11c6340c28e873b0e7a1acc357841520d61d44812842d25fa29248fe86d1169212846308761099a16bc5ae40a9940e175c88e89a5104e443c370851f1a0620f43d080a90b8a076420a92cb157e106c056d053169102a688e89a5140e147c681883d0f4220ec3f3849d0bae166441383ef0916443c319853f0bb648948ca817f0152038c0e2817b02aa1e4c821856d0db61d2c34887190ca21cdc38140a9815202b403540e38d7214fc50385d70bb6001c07e911d134a238446e876b0f0e07fc24a87710db21b8c3c98b5d0386432407186bf16bd12562eb85db0d221aec3c981c301c507fe2cc85db0d7a1944071817d0ad905fe028817f034101b61078fde800f24f4036851d000e3f345ab81ff0a4a4b1c5a684d9093e12542d19385099e13cc43c819b8d6e437a003c06d127a2d440cd8b57258e1364503911d134a001c7ee8a4902c6073491181710986086c5f044c3a446109c22292ee833744744d28007140e24f47ee8a4900da147443e819b16ba17c45a4875d0aea42945af41c78bb24aca0cdc06d0a3a066a063c16100e3262c0ea406d80e22d240368007140e44744d2893d19be2d340e38b510b4245cc5a7856b16ba2c741f8849d00e6167420c8161033e1e5c3cd87a10fc220540ea83b10982130c55280c7019218ac10e90e9092515ae0368cdf169a071c5a885a122e62d3c24e893d223a2694039859d140e15ac58e8161033e1e6c40a936a8ad744744d28071084b068c5a441c7927a44744d2806d19be2d34039859d00e22d240038a070bb2058c959882d057a067c0d1c3e31639066e003893d223a26945038fcd0bee2d441038fdd149101c60368a07223a26940cd8a4902fa068c0e380710f5641040d081a782c22c720d1d11d134a16748f34071940e24f488e80711349066e03680c5840e412c2bb888280db001c503911d134a24f447088dd16ae175c2cc8d03107a1e8433a92b316a2069c0d18b1d02c20734222806d169a2ae4555819b03aa032455f84250189066e20a80c58de23e8c206406d9a06211c3c8883f2082204c2cc80730342067c0bc856b02f605fc0cd909f098218a406c806d018e03143b288030925068e0d3911d16ae24f45a4821b163a44744d28a071a06211c3ff883f208220f43d08599083205840ea83e30346067c08581791f5611ba0d3d11d134a281c5ab8d03107633f449e8a4900e305f40e18cfe800f281c88e89a5127a1b840038a4902fa070c03881a700e62d3453d8b570bae340c41d883d19fa1e840f080ff00d6075c5a8815f0b4640e253dc93d223a26949d581a7927a001c524807114f62d4488e89a502fa1b845038ab9169a167480e81a102be49a40d38b57102644e280ec93d000e292450381c3223a26940be879519fa33fe9d281e094f7281c0e1911d134a05f42ec81630b2606843ca8797208233f43d08675107e261403583ef1a062d3c061848716ae13643b3c52b09e501c650380071492070c88e89a502fa1b8449e80710ece2d440b1859303421e543cb8cfd0f420784081806a8ecf24f4370851d0ece3f345ab4071940e070c88e89a502fa01cc0868107169a07843d487a100d62ae45a8406b8bb2058c0eb4007927a44744d2806b000e) (ReplayFast.packedGroup 6 0x36641e180fd026232b40178051260e20343c0807d051e38d21e1c2c300720dba15ac11f06dd00e6317849905ae1ba41618267056a009c017803907862d4432786a71a4e32b46e5813101ae437c00d8d991fd61f04402848d0a9605d2353c3c316a2193c133862f05ae0b2c161829d096e32d45a68cc11fd61c7c3b843c384ce18bc16b82cb058638c465984b705262cec73d8e491cda1c7c32787711fd50ad624c82d705961ba4161876b0bfe193c3538e311a5a39240238293096e39b46598e7b056a0e941c68ce31ba239ac304815b1f460f0c0ba816d0b4e06f2353c76b0c9e17fc24c82d70dd20b0c5a78b510d4e0a447268d29008e12dc72b82b5074a0e346718dcd1c9618240ad8fa302ea05b42d390dc8d4f1ba424c82cb0d1e0b5c3b586a70c9e2d4402880af04ce18bc1108d270f22123c23f8803101a1d943c0814f00fe06640ce82f31b951a9e326864f0c5e2d5c5a88add1a4e36647168e43023e017c8a2850b1c7a1a9c99f4add8c9e0b0c1488d2915ba366a5abc64f0bfe0b0c7188d2d1b3e2cec7248225008e02c402f8b4d096e39b473d82b5074a0e346718dd11cd6182c0ad802496a32d3c657829119592d3e14b829d1c592cee1618e311a5a367c0208b3a8ed7099c317876b0cdd2d361618cad196632546518add808e2922427c62f09320b2c16a86e90d4a24f4737884f04ce0a7414f82911d0e32dc74c8e4f005e12f4029864f260e200c311880d047621443c091c10ce20f7c03f4971897a00bc8a6484f8d4a1ba4427893c9063011c404c2c3047d0ad638f862f005e123c15a88088933397456e84990dd238bc35282c310621d2c734823f057e012c020863f1b9e32c46af8e65074a0a3c0ce8970909f0b0c877871890631ba471786a50e9620c41338add1cc218bc24c84ad0dd238bc35282c3109e1d2c9b2935b052239a47328cb11c8e1c7c54cc64f1531213e3748e2f15ba39843178499095a099c35282c30d761a4402384b71cd2338c31f8e650e3e19cc42788050566373c5038cb101322ae40b842b380720aca56ec6e91c5e1cde1618f5e8c4b054499b44998dd238bc16184991ebe398224cc6a50dd238bc56e84990e6e099c14f8e650c4a0a44723864f196212f472e874b1cd21c7c54cc671109e2014503473789321ba471782c30e6e4d9473247378dd238bc16192a315ba32c43748e2f0586400473084bd083e39a46e78cb11cba06dc0ce83a5132d12663748e2f0d4a0b0c35d8691008e08fc16186e91c5e1a9435d8691008e12dc7348add1962099c24c87790c7e192c7328e61097a281c31188510e6e19ca503c02f260d126616186e91c5e1a9435d8691008e2b746588dcf140e398424c92a4940f00ac13382c30dd238bc35286bb0d22011c54c880d0f0239740ce8a07097a3994593c63f19c52a6601582c30dd238bc35286bb0d22011c25b8e690c5a0acc25e8a991cc92b763748e2f0d4a0b0c0208c311cca189456e86bb1cb21a4425b8e69164e099c1498e471cba193c38f866d109a08ec98d8d9d1677046c86f4b2785862c76020823e95bb1ba47178aab8586457253dc01301ad262e098809f807a027c06b48df81ae137435284f08dd30b741688e5905d234ac3748cb1026200f45fc86a511be23761618879816e035a374c2d105d234ac16e8e590c621a9411682c300d200b437488dd0f220a0c4c58dcf008a29ec73184bb10f2035c26e84f094f7011409c80d7003605d40b6854b0b4e124c0de90350c46062c3dd9193046e0e2472d48e1876e0fcc22c83708fbb0a6482c46a78fba1a9a43cc0fd023e04e46ce8e6300a2466c99f46e98d4a0b4456e8a7b0dd221e40ce8e5c8dd31a9416882e91a562b7453d8049005a01a4318822d11c208dc3d987b910b21e443748af91cd11ba63b6819902e205b42a5814f02b6396c36d86e9267529ee16882e91a560124016806905ba396431886a50586262c6e78aab11c208dc3dd877f14f601e2470caf911c20e8c72e4af98092155c323817502e206147e84add85063972555c0fd0092437c2758d9d020e398a53dc0511b3a29260588bac931708b44c54a0780fe020402880fd21be36724c5c791033a0e840af8069036e266a46ec8dd1c751e4671a82d11cb91d2e161841f0ac6192425b8ce304ce009c027804113161aec3c893650522281c7338ddd1d4a1d2c755923f1caa0884055847f0c9e014c03f877b04761d948e0815107661ab47414a0785ae373c7308e651cba391c25e9309033a014c4d2c80d0f0201fa4c5c267058634443488d391a6a32549b282910c5e34dc6948d2f097a014c0ce919900fd1c6638c8d311a560b5469c493d9c5e390416a8e3691c339a41688eae91bf2fdc1688c0891bb3a941688e6090f3457c6e748478c6a12f414392850f721ef442c88350dce17fc338481390260b9c95648139cce0b3474d47938bce2d0a3c8ccbf05ae32c23c5c04124191e1e3c38e2f05ca397a3c3c2d3059e38da3bac671225201fa3b8d1a90ce11dae985884e8e973aac25e8ea48e8f39941698e988e6f1c7c72e47198e32399c1698e9a8e330bac16b8e5e8e071c0c74887211d591c0e38e871b1d191b8e1648e5e8db334c41638d2a8d7b4af433946bb8d760b8c16b8e588d77399c1648e788d2334b469c82cb1a5519460498fc0822b03740e180c906aa)) (q (ReplayFast.packedGroup 6 0x2b8c3e68151010e3ea438287090ebe2b1c21388430e85021e2de8aeb010e1f3437a86e113da2b8c0a8875f158e24a456f8ab302ce443c411922719fa28dc0e181f31545021e57185bd109e20dc30980871181213e57185bd0c2a021c45f48378f9a20dc7f281510e12468c32c86550cee2b8c4278ad10a3a147c7d08ad8909f27b43e686f50dc22b8c56f8ab302ce39c20f1c1c30a8234140f148378c1e2b8c42780878ebe2b1c2138086871f1524893408782a22b8c3af8ac704121f3437a89ed08f611f456f8ab308860da40b380871546097c537841f07a20e3c12588371be5213e2de8aea908722ec45e8fb0906f4d8c3be87051f5120967df84128efb1b747d1438f84960f445588eb51e2e11c41c78f188c7b110c1e643b582fa15047e181a082a32b8c0a88ac70b7a2b0a0a8c5bd08b21df42399301076900862a1918d0dea15743958cfb090218f402680210afe1c24382931102a218823bec4270efa11ec3e6898715660f4c2169301088a2b7c51b911313d92066213844508f5200e73e90691d0d1fae22493548f9b16f41da477d81521df42de83b525ee2b7a3bec4590a9611cc317c427088611ea2dec77115c61d8457485bd269228da2decae30efa22ec551876115d240a421690c90e0e22f422c858d0f9a1b8437986ed1566439c4128ad9130e16f428f8ad126be18ba3e6cae30efa1d8457487071f5220ac0a747918bae070c86788188efb1df457191e915351df6383877d19f62b7a3bec6f515bd1dc68f48ac68edf3d7418b8f1a8ed705b42ad47659e3a0a04786474ba606333238cc1e1107615a42f646e988de3ee47d7468f9e1e36e41968f2c8c5f0ef44f6462d953a48a21e1c1c30b264bfa110c3c3044227a22aac59912fd132e37a873c896b097c5e987110ea1129e8ab841f0e850f0e0b083c28933081c51b4495a1c611ba246c41f096a08fa23fc5d925f90f0e0b18aae876b2ba4571875b15d50aee0e18554856b11bc42190f8844305940b089ea82a3409c39d414f930e2afc24a89ec82670ff430040af894e03da03dcb0116161d843af8b1121922c4a01cc6e909320b5c0998d27007238ec02482cb1c621a9449e82c300f611c4524932b00922fd45f980b70e76035c0988af913e62bcc6e581b702c2263a03dc6e909320b5c0998d27007238ec3c882cb1c621a9449e82c300922fd45f9868f149201ec07e8131027232b471e814f09ca366402880af0802073c1fe8e331c724cac1da82bb0f9a1f0c3be824f1c5a054403e8081005606640b68dca82a312b425f8e3f0c7a1f720a7c26706d904ce01c849905ae0b2c0a787371ce634d40998ea11d160b0c02384b71d4e04e40a88dd9074a4754751871f26b632e40db819d0e5626720a8c047096e1d2a099c2c3059639cc16b8d3523aa3a8c02384b71d4e18b4524878526b636941488cb91ca212fc099414f8072126416a86a505861c6474a864b19c504ce327827b0cde46a47f5407b809221e201cc1330072213c24c82d705961ba416182b51c62349c3c88e3f00f6372c0ce814f1c5a0a643f78d9902a238f409c836e82a30144017862f09764cfc0839374829f372c0ce82d71a4e0b2c718802f0c5e11fc0298277029e38f425d89a5267d053e6e58bf517e604e40a78e3309c210042e9414f84ee06740a8838b029e1fac16188e0829f08846cc87ef1c5a09dc99b407b8dd20ad424c82d71a4e0b2c7188133058601145248d9900a2053c5fa802f0c5e0f0c0cc81750a96169c246880d0f0207dc07e813900f612ec71e448d805e20da110c221015e01443b2414f805e18bc23f82210036053c06b811f0272366471e80af00a2445c99f43c3808a00bc23f822102e205b42a5801b029e124c06b880d023e366405790e0856b04cc01780690072213c317849905ae0b2c16182b51cee34dc7468047096e3ab41e187790c121e1413382911ca61234740838d076e132c0b8816d0a96053c249931d1005132e7298e8d1d020edc756838d00d2121c6af8899163212ec754813901ae006c3538174891b056c7d1816d07f2430c92843c38586011c25b8ead1d1a01a42438ddb036e06741d2854d0e06123215ac49905ae1a9416182b526ca1a4215ac2c3164d04ce01c884f09320b5c16582c302660ad46598c9523aa32f215ac2c318624d6c73b41338dd232b437480391c7e0b0c24c82cb1c620b5c6938133099600f4098848711bd04ce151898a8073213c243849905ae0b2c37482c3007212b425e84b9078604cc5f98bf51c62349c15a91628267012c2b1876b1a5a32cc73a813301ae004c00d809d02ea06cc81a476b8ac6012c9ad8c95056a1d2e06b801b02ea05b4353c5a720690f0e01c84bd109e126416586e90786372c654935b1ba10f0e374849905ae0f0c6938039097a32b401e84b9059638c415a8bf517e623722afc1b923450f0e01c84bd109e18bc243849905961a943a583c30a9a157c736871f074a1dba2afc3c30cd24d6c65a871f074a15843958b34891b26742af8998878739ec9ad8cc0856b04c409c8cba8073213c24c82d705961ba401c82b51c621e1469642b58072213c24c82b505ae0b0c1e18785047e4d6c15f8009192a181413089711a510f0e16b82c30f0a0f0c699847106d90f0e1958333066234a469d91a71a110ad624c86e9058600e416b8d27056a) (ReplayFast.packedGroup 6 0x184c29186190aca020c36b909511c9020e2f580110046007c00c8ffb11b6225c0418435111d15962918c9f0aca1ae43a8888c911f070c80f87b0911723c4494876b00322b4c00f80f30c262f44900861915ae1b5c4458daa911b1afc482488b8a46222c45a88e5130e232c2c68791114d222e35f88c88ed7037445545ed920217b449488f10ed62244008802302de222c56985eb003e0064079888d042603746c88167111d17b624285451202488c47888b30b32148c2f588970bda20ec67e817d130a070c4524ad981c24ee2569c5eb15a6269456c8897041224a4464890511662294449844113164da446b4ad9920a1d7c4754ad3925218643098ad315ab1b448644ad38c32184c36b8905003e006407d88f111924a844594ad182c6403a566c17d038643f2561d22304212afe35f843d1b911c662eb81c30a4603742b290bb0e312ade2eb908c9157037c4554ab383fa061c83b4ab192022abe3b088fe955b1d744824aa3840a3402496c92d1bce0e341cb8de8953b001c905916a9537241c7698ec50592352251bc57f0e5928ce78089eb26ce3b724f5cf01073e3b724f4c0990d0244fa479d0cf103d22861d08e7c912f225c45085d911e5225e2eb85d5112d269638386190c26459a4ccc2051fbd180e0fe8602931712048c688f68ed7120400880230b4a1daa477ccdf11dd261e240918d11f523ce240918d11e5225e24080110046007c00c918d112d25ee2408011004605b4914493d838640c4495461d8b4e156a305c4270902004430e80230c161cf40b692290df124b66f3921307160e547794929890a15149114925854245d2409c8131279247e1018818920f241c16d82cf1e5d241e6b682c51ab5238634d873291bf254c53480dd17191b1e6a28d5705a23602362c0391d1d17f636285fd0d8d237694681d491830bec20f43bd82fa0ef245fc1eb017249fa45ec47908fa048c45dc1ed249d1dbe3b7832b06323c32457c04b04851d1e3a38d36913335a46a282c51aad218e0108170902f0f4c0b08dd49023024c328470f999209cc75b4669a31e3872328c2a522460aba301c1870ca114068208854898b3f54835438384d63d82106c1c702f618cc30141e98ba213c20a8c70f07060f22043c1650dca0692003c08712f6054438b8007120e08340cc850103d22b642958086893301cc2cd817d098a1c8442741e9893a05442cd8669041a204429080730982203c67e87e710c6054438b8007010e27b40f48adf20de226424c80869023001c57581510eba08340cc88110a01083610689868cd3021c24386692452057c7e6906f000e2bac0a880870eba2b1c103820d0a3a12740a8859b130e20448598a368cd3083433489ec841b021c0a88717000e205c1068899920e2b1a40bd079010d19a64c38adf0cd201cc44c84731022205a44cc1510e2e001c483466982a21c5c00386690a3a205c4838472902f17dc04346698cd20542408c0870a7224a2334c1630bb2166c33485950e421c6c0cf8ffd256519a640888170cea0af47dd41e98bb21674802817a82a307a457480870b5605443348ac722e63f7c10289290f32261c0038ab315460dc436983e3069e4dc47b24669a6a6021a0f4cae9146e07a40a885df010e16ac4c3817d19be45cc2f88ad115b2147429c859d093a24a42e0c07301ba131440d86690e621bec2b6c5bf0ada17044c241e982a2021c2d5889922e22b1c49489ed0ab2337c8b981c315be2b4456c858f01ba07a455f870b0e5a49d455948998416021a43cc3e302ca24aa42bc34321f521562ce9050909f0374290849d02fa42c483348438aea1d423b8c7211b51001e00387709047454425b4501810e3f3423985f6877b167403984c4829f1bfc1de929e800f27b40438007029e0814229929a829f1d140a88087000e465c4c38ae907e228dc0a78adf078714e47e6414f930e053c68383c2800f1d140a88ae908b2021c280898707e2001c51b821120de4a6c56f842d0785001e0038ad9010e45cc26c856f2445001e3a2815115d214044c3859f07e2116404385dd1046159c00386ff19be2b4424e88af1565208e4c38929010e28dc10893870be6441a280c74502a224a457480870f3216b451b85f1038614742808ad912f6166c41145018a02021a411c49d01ba1ec437d871301520ef42da461b8bb24232280c5ad22e50ef60c185be846b0f0c234847e82a327b40a88ac7010e16ac2f18235118222fc66f8ad3077a1cac39886e10dea1bcc376857b0e122b8455b86210b1e059c20c84db201a33a21dec235010e16ac2f88539125a054456383bd0a3a45cc56d8cdf15a622fc46086690cf21404396873b0e0a3ec2280c49d0dc21bd45708ab70bb2163c0b384190aa633a44118829105a17143f388150f4a14042ca80ff03a908d604385ab10fa186c29c82348c3745cc043423582a2432435c80870b561c1c39883bd0d0221f428e82350dea1b8456388430c3624944a5891f093a17642c781670832154c67488230b8a3372421cac7159a2b54556858f02ce10646749349038628ca30dc08702a216ac3838731077a19e48649029158e178c9a48aa3229e0dc436880f701be0d3c30d84db17ae0fbc1fe85d2906f1a5c368480b83da03da255c85509551f361ec880a8b7b070c42b4151810e11647ef9171004211ca043c5bd15d6))) (q (q (ReplayFast.packedGroup 6 0x2eb45ea80552066093c6258321187211d4151837283e309ac00080270f661db4123822305ca2f5c5f281d308d207c25ebc03f22d1088e620822317ed2d7638b83f4844723b45f283f9187a0edc11148ed8a86152401f8b5c848f009c0248c4700761eec3bf800104d6150c5d18053130e208403c8be5033205c2024c7bb0efe01245dd88ed0f7a20d41358543048e2f5c5d1918b098e312c86a864f195631425ebc033000209ac2a1854900a6261c410807917ca06640b7498781fe261a476c00104d6010c0268ba317ca014c0ce882111da261e0858bd517ee269461c424780922eec019826b1892091c021804d17462f94029810d1041091e6248bbb0f7a20d43dd877f0b9a150c1238c4b0c9e19bc25690d2848f150c8c59341174612b4029898680931ef441a87bb0efe09ac2a18049048e312c8c59341174612b4016805300fe225c2fdc199056f2d3c5f242478a860124327866f0cda12b438f90d518a1009e013826b056d000613582490af615f41e68bd700021f043da8247056f18dc3188635188e313462884ef1776469417287391881091e00087c10f6a15ec2be8249079a2f5c013c2b7004e00b401b8ba317ca2d7c5fb40018af615f412483cd17ae31141dc826b0a86091c3b687b3000240cc12a8c4b0bf60adc01d802d188e462c5d1400184d6150c0008053056e4ce45d186371896462c6234bd787122f4696f8c3c848f2f442ff8bd7048e30f25ebc57b0afa09241e692de97a331141dc857b0afa09241e6826b0a8e152412a800517a20e1461e4bd1988a0ee41bc4bad807a15142a480b1250d2d7e2a1854916bb06c40b74b578af615f41158227113a30f461688cd876e23325a8c2e7059a31325a7c5430a924a3a5a6cbeb033a2ea259dc56f24712086136802d0742067461782b68a4f123c41085268d87194c8db87c70d852c9e1638d8c96330b0c16587791a2d2be657c8b191aa60b546b54b1985d60b5c7964af99ae63cd41698f7095d34a2c90182c91e852b869458f6295bb2b7416d82e305923b2256ecadb1a9a0b146b14adb85960b7469f4ad787464dfa56ac6050c0e1b3a569c019003e03c255fc3ab07f224b2557c5830e9e144a4f4c98b0e6114362f285790a1a174a1d5c3ab13d231746f583a31c4528ce5198edd1e012ab62b2821694673ddc51949e9875631741cd839f1be126960f6812908ea084410b85ad22e6474a4c5c70b0e0e115a4c3c10d00f9225614b8894930b25341a78b0a913322644c28ecf05923b024c2c2db059e3caa4bdd0e7219123ce2ec936891e3114c7be48ef805e4c32476c0292395050e104814282f7164c0bd48e7872e4722249c6370925239608d9252838f164c0e342b38c660aca471d20f00d9236e90a806c91b30bf48ea46a1861245e2060c0c10d41233e1a78349158d1cce354860f0e6521063648840814b0f4c05248cb8b3e49ea462c427225d230e2f2927c916b166449544938076124a456c7090cb6468a455c5d711e522a620d9280914f060c0f148a1807a437a44dc99f02c6280218acd47062a001a44bc19d00fd225602d91c2912710047ea48919dde1c6c779488785ba0b8c6934765a0c214f21c1c76507064c6413882791da91d96443876504fa0a1478948879d6a3acc1458eb8870709a4137838290873474692838d1a351f7e1ca88a08ed70d6c81182508eb3417c2c387588e33024c42d46d782ea00940c488608c334ec4563460b9a3e346416c8d128acb17dc2f885ad042101b603685650c1647a438c88fe8c171594036921f11fd159603685650fbe1c5c47591710c1515962b286190c2617d436888428acb221c41588e3114a15940368887155e1b5c3b583fd229e1d523b5c56500da0f6c3b58aaf0dae07042da8cfd0fee10c4447846f0dfe060c3d587e9077e1dac0ef88f10c32007c309801901f6232436880e10646371a447c4150836223639f888b8d6e001a443c5650fbf2ab403645658aca23aa38cc76111d5159603685650bdb1d6c8f489048acb109c3b588ff22e2083c39e897b1126229444486e11fba23da250c5872149020e250914080db24a445985ed010601b42b288ec8107240404185ab0be214e42f6806d010624042d585f10a3a1f7c47385e3125223c40088023003e0064079888701ba1b5c38c889b119e05d40e092010bb2059c46d843f1b2e411c20383fd0f3e4ec46c98d9503ae0b4c00347dfa3f22402036c08322e225ec47b88a5010624040368889010624048b885ab0be2147447880831126164c0b187df11dd17b648080830bc617b49008459125221f429c871984223f7a36bc5e3203117b60088023003e00642f6922e83cb070c0f24115800e106c08a45ed920217b444a8481231a23148f988c28bdb23c407084591202186430985ed15aa0064309801f125203ec47886190dae115c55f88a68bdb23c4070843108b20064309801f125203ec48088f10902004430c8023231a05d42b286d708ae2afc6cb898702ce23622b2c9a51201020e47f890115a622244808ad30bd617b449480830aca24143b588f10e32148c3a491ab13151c6638c88a48ed724a445945659ff6085a041c01915a6007c49480f311e2148c2f580110046184c3b58bd11b4e48041328d9b1116161c4648083115a092c45489e90a79020e47888c90ed60064569801f01e6) (ReplayFast.packedGroup 6 0x90c6238c3f0c7e312c39784d30e3e0a3c02a4221987e03445d18be50056000460785430afa15bc0ce81bb0442099c148829f185a312c029864f0c4e1c7c2488c47202612b43ba422181a22e8c0ce8001181e150c8008c470a9a25dc13b828f185a2f3462540d18002303c14e80d125460004607829d01a24a5417d91ee81a300046078041053a034417d82ff246a1d02068cbe5187e0004607829d0a8615ec2b7878b1862400430286491896311c628872f0a9a1c7c546827923a230b2065c62b04de193c33740a786461182024c655046100de0a085f0805b27f40b18b32800b04d410d4001987e08b40008c2d044e001401b8c41005a30e423382d904fa012432d80a70f721ed43f687d701a20d641108bd50652313c06582318a8e151431c90ea8443196c6208c3908ce150c34586a907660a6c1f98ba3033206745f28bf7169e0c2c23940d1987208845ea805f1882119c068422181fa0404082810917762e8c624803d00b60a6c5ef40d18cb60984132829b07662e8c1f9810b0332067415b8bba814f00b461c827d006e310416c8005046208cc0538631189901260168c39006e310416c822d0092032e18680068093029c0248bf6814f00ec0198c4709de2eea024c001185a01245d1805b005a30e413e8005006e310416c8c4b0c5608cc3de883504b61eec80582270a8a1524110804301a2131c277802518922eec053810f019508860248ba3005a30e401b8c4105b2312c1168c4704420c2c0034221800230b402d802d187209f4002803718820b6431582330f721fb401e812f16be2f9411084ad013a06641284221805a30e413e8005006e310416c862b04661eec3118001185a089c2a38545253a0acc6278c510cc243b2024cc4b005a30e413e803718820b641168069055e29bc110830b097a13bc623402d800a000461682270a8e15140248c4f0cc222545d1802d0d2e188431c86410c86312c6288c470e3e211a016c037000230b40248c4f112a2e8c0168283046e31045a8800504621ee43e58459084108de01b8c4108d200046168049189e22545d18661044e151c2a285790af615bc11b86970c4218e43208643189631443978c4709a61c7c25e8b62846f00dc39f4049809208dc35c8001185a15ec2b78751048e474432d8c4b0e620a143908a96848f1ae42bd875117460a0c54a4237800a00046168267052e0a645d18c4b005a18ac1274049846e091c01b8c41000230b42348049061e196c14c91d117460a0c53886bf14fd0c3e2bd856f18961cc4390884b1605012635c85cd0af2012428d42478e92311423a8bf6846f1d246224223897a12fc62384eb18910886016800504fa08c43dd877f000230b485f8051189e469c5ea405180a2041403e40d18086150c86a849b18a2190c38f8c4d0d5619b202ac4bd150d00de0028001185a150c2bd856f00aa2f941118ba3006e091c61c827d046e312c0688c510e5e1c7c59a816313fd034602a8be5006e091c61c822d000230b41118ba300b6089c2a285430a921ce462682dd061e00f401280d104410c3e39c8263861e001a11bc543053629d40b189da806f088c5d1805517ca00dc0028001185a151c2a18247187209f41b5829b2316098c53a8c47076618dc2a6823718a21ee431d87ed16ba1be21b5c055048e30e413e8be5006e001462593390f721fb461c8c4b04a31c8423683f6848f088c5d1805517ca00dc0028001185a22546278247189618ac142824fa67219343de883514d9091e14b91cc844700142b780550afa01a40dd8be5033a266a02ac5430a92009c0ba804d03e21ce402a8c5083e3173427b4055800a150c0b881990a9205d401f8ba3050601346238637004e2eec01982370f721fb442c871d07ea239c1d98bd0800b0e6c1d083a318822f946288027000a2eea013c04522d100162148739000e0ba46264001800200141cd838918820fe461e4005800209ac2a180270f761dfc00286370c6218d43158c47189a314462584ef23162eec5d1803300a6261c03e8079095a06743238be4800b000402a8005009326945fb400584d6009c3dd877f0092311c01d81f1177600141db8c3d045601545d68ba300a60dac00083f9188209241168c39054a0b641bc8a6f09da0c3202ac1f117760154111812f17ed088e5fb8027000200141db8c3d07f231043dc87cb044630e423382d90841088e0138001000a0edc61e83f918821ee43e5824e80ab009c0248c4700762f5402a8001000a0edc61e83f9188207c45dd87bb0efe1ee43e58ba30446091c0828bf71872093e23a837105861f6a123c26b104217ec03c422384d6150c2a480fd104201e45f28199251d00160f88bbb004e0124623803b0f761dfc3d9876d047600041358249045a088c6208247000a2e8c02991c1049e194c627837317aa0c8461c847106020dc407e813904a10dce5d18c4706d60dcc61c847106020dc21b9c343054a0de41b9907a86f32e8c62385790ade312426784bb022224621b5c0fd0242094603e84bb189100161b58c3906f2094412785ff000a01541be8bd5187a08ac5d6437986422f54472837383da2fda1b5c471060204c4151836a848f312c32790332382001402a8ba317aa2eb411583791879088e5fb81f11776009c3dc87ed0f6608ec000826b08d20fcc0cc8b4f17ca2d5c0ce8ba3025e)) (q (ReplayFast.packedGroup 6 0x120c242851300d929b6003887790ee29b453882c705c23b22538ced705aa3af2536c87719da0b9c8a149819302001a4edd0030485265e213873e931b26347738f41058a3d6a4c6c98d1e560b64760498d859a0b1c76749878de21cf24c0caf91302261c1648b26930f26047a782df1ac5260617082e3059635623bac6bb0eea200e4018de4900b0c84785471f874a39120d9c8050e3d06b60d99169035925de00a800902e9249647680b5110d189e01c862711da302405b91148e3f1c7c7674919808a011c49647cf8b4e208a3d9c7b30f9d23be81f872c91db00e447788ed1cf123be01c8e6691db0b14720488791da221c72082db1a7123b671892a91a59239e57789ef02c6263231acadd0c6923760208c31096e1caa411cf5f1045232e1648e051c220e3470348ab82ce05844e1489785c63ca2433c8671bf63d141cc8f3890cf219c701838b1e7d219e1d2838d1bf1216642c82c905ae383242ccd190596348a428cae915c1208e4119034909b175c989484b808e437a423c70b12460f323e4c6970f9118d631a884705d24dca423cd4105a2354a3e7c7cf1da520169038804906b353c1648eca904308244a548059d820b2c77848038d760b2c6f747f5a47619a23f6c5b30dc241523edc7db0fda381c1ca8f548fdb0e841c48e048fb73b3c8c88de48faf006c00680d68f9f3dd41688f2e8f97002c70b47c1871a305a3dec1b1007e05b23ddc2e318a51dd615882c50ee91ee61648de28f6b0eb470382c51bf51ece3d98f03058a3d4a3d9c2cb226d1dee2a185d28eeb1c7c1d08df70ed70b44706471fa40a3caa258c3e709611aee6ff8df705ba378a355c3eb02c2167c46e46918e0e4e721cdc17d0b3222aa1c8c3910d5639fc348839b073e38cc94a8e848d570e241c6838707163a7c71b92951bad0e467438e7d10060e441c98dd5252a3a42348ce7d1cfe0e746e9468b8c22219a1d3c3a71d0e38dc1d08dd6874f1a2c71a83a71ba91a2e1cd839d1b950ea6824868b07520e7c71a468b9d220e6c72246718ba2073c06684f68cdf2a4c20493228cdb06247e9464f890e153a326c1bb036e061c10b464b8b5645ca31acadd1dae3cd41678d72895712ac1e5447188e21022318c2c1018207442e9462b83864212313c6bb0d2118962c38575028204fc0de46238d8e0b5c1748ec08bff33541678cc68bf717ec2ff8f5907123b622ffc3a3071a3b322fdcf671d9e0e5c7aa45458cfa1caa263c2cf05a6307a248c6ed0dbd11ce08f914488cf0fdc5854461807234e473382cf1c8110862c481bf80ba06fa1fbcb010ec22c421fac5af099d0fce1e980a88767437c004914487071e7c2b4939e86fb0024856425184a233321bcc2871c6d0dce12c83cc86d7059c0b089aa86b3002c84e407182c201cc038430f82ca2832185c3eb02ca1b9470f4305860a4152183c3eb228d0c1631d873084a3094479242b7a6660842159c161119509f619683351e4d096e1858873000d0956670827b1edd09461438eb6849f16cc82a4247885e10cc589423b97de324c2a68c8e846308a42a38545046108de60f827d18e108ce11485470a8a1a6c322862084631a6c4c04223854e0e0c53740d18a8e1514876407985264742015c695005619343e787f50d8100ae18e91b880030004607802b124a000460785470a8615ec2b7807918a2192439886f880f301e4623802b17ee23b45f2854d0dc2312c2a1857b0ade30fc39783a50e3e2cd203cc001181e08c432582330a86000460790130056131c11885cd09ea0c1c7af402b987e2e8c1188001181e15f42b7807f17ca06ec0ce8079189600ac5dd8047060a034411184b7132e0e94628402b80f22e8c0008c0f00fe2f940ce856f0afa06ec0158c390a8615e408582372026135429b8908846f00ac61c8ba3021601e46258001181e01fc5f2819d051223bc623407997460004607807f17ca08dc5dd8079052a08c40008c0f0b9a09043b4830709ed01e66168053005200ac61c810b051208c40ce80790ef608ec61e838b0c4908ee2a385490af615f49718384846f0004607863f046208ce0238305202908c60008c0f0a8615249558c410a92151c2e78411070a0ecc2078443078230b41188bbb005630e461f846717ca0e740e989f8846300ac61c8c3f08ce09c40008c0f044a441462682e1046224945d68c4b17aa193c190876a846300046078047005630e461f84670a8615245d1822102e62f940ce839d132908862a185490afa15bc9a840d18af215bc26984eb09a901fe2a18549255500ae0688ba30002303c03f8291185a014c14f8c4b0056099c17e8bbb00520bfc62682fb0b9e151c2a18549081e10444c38385076640cc3e087c5100a1dfc984807d188e12b4809407f8002303c01582ff05f61d0461f80d117460004607802b05fa2eec17d8c410afa15bc94a8be5037601561ce81d3033a256a015c001181e015420f80d11746000460780550ac62f94015826705220a7c6168c3f1896014c327807f188e12f444b877b047609541d983b70d5a30f203fc0011ebe303a02ac0d10002303c2bd856f18a2088402a826705220a7c6168c3f18961cbc313871f00fe192c3bc407f9896193c5d180530af215bc62384d3005e12f4338884d10a208ec3bf825500fe0f4c59640558002303c0258c51174615e42bd856f2002) (ReplayFast.packedGroup 6 0x24d48f9893a87af17cc4de898b1056076e054888f205210b486485b30bb2201c6db8c610dc21bb437983d703863ebc0c191f30f5205dc46988d70f4214747f281db0d2e1a7406184f487af1c1c45888b3147a290c873816714b639c4887851f105a29643ff935f07ae28c24dec5f3154e298c59c91f3132f20ac054498ba3e21bcc30185b30e0e1cc455990cc91f710a41b647fd999e2ad48aa45f3a69217ca30bc6170da11e3e0758ace8be720ac2f9896d205210b42c98163015228f41ec900f20824ec43fd817f000d17ce814842d046a02a48f9899a822f01cc29081168b8302945b445b587c64a622c5c18107b210cc3fe44258b16109203bc29d00ee2dac5c888f70b822a842da45c1960e297c5b5843503862e448cb894b069e48b467e87f71f962cca2dac75d17250ade5c8878f16d507fe06f81fe85674ec41b8408388a6020a03bc5c111ee2e4403b875d11f22e4a03bc5c1137e2e441f888f7053a297c0e1817d0eba2e4c15980a90dfe16d421887ab19fa41043f487f719ca0efc0348249056e2df47d98d7500ee252c54582ad06860d94237841b8836001a15bc2b70be50ace5c8875d1726070c840842d05662cca47cc1cd0bc6114c81287550aea15ec3889173205523de2e08b910f1f1d845c745c1853a2daa261d391175d044e3d6878f02250a76052829d22e22e3a14ec4c311ee178c66f907d20c217dc4a5856f137e17040398a1f084e265c9d884ed09be001c0648d31192a028c23d847d24120a748b648f78986029450e89bd084e4ec400381711662058489844c38986170444f48aba762001a2e0ccdf16f9130e47b84c3040e297a261c8f70b8213640528a5d039a111421388ab098523de2e084d9113e083c8b9894b0ae63f6c06c89bf02fa2cec0e081e10f56410442a8a61143d170644f820714be227c47b887d0a3a16ac107894b137e17045c348f7913e081c52f89bf113e083c4a58b9109322e1a44fc0a5171d17060be859d0bc212742e047b181ba127429087b08dab112423c411983aa1b5408c4241812a486a052c0a5143d078e0fe9008838b43dc0f940a5848202940e281e316d507162aa934914bd029612081c50149213631f86490e5d078e3b08b90838b078c0e2889f1056213244fc1e316da1d6c4158a20838b078c0e18b6b038a10649d88761000e2d4c58492f1113d078e59a81e3085210540e18007166602a42aa9029085a2dac7498347160d227e1a38e9283c7070c2eb8b332762001c0548555205210b40f1901712961ea43d08b2883c7060c20e873f0d5e4ec42d981c303be175c21684571316179c864901703c61ea43d081db0186227c9af89e918c21b4426c852d21a6003c00883ee913f0db444f8873080a18c46338395183d208628d806c8483029441082410886062c9ac838126ae08240c584430e160f344c488c5223e260a120c241104320848f48b9290431d6c5c842419ff620845aa8ffb11f223ec21388c520a6265c7638007166e1bb43578fb1083a40fc8d1867904822a3c1e8928891eb03240034821a44e175c21388c520a6265c0548a5f11ea23dc76380070dda1abc7d88b330306070c872843f083a40fc3d481e323461e840af86790482076c1d380c9104102960528a1e968b20ac5a1484d8ebe2882052c84d014a2cd641585558aaa2e4a590c16107c6386a530c161166521364df80a50fd621324e0c1cd11573fc42078427132e467423c484da762001c42693b1000e109c83985eb02e22cdc5dd8161083a084c4c18e1906d20f9c547484d8bae2ccc52f8b0702c21074220885c902f33f49164551819e1542052c817014a21342f582150bd24ec40e68b93214a114c98f84130af61c443aa938b11264b14368484d814a15563af8b6a814b26fc40b80a50406252c2138171276207344cb8007143e2ccc20e80c9098605842738d1e814b02945d193b123d2001c5aa8a2314c22cdc20e88ab0aaa3f0c2a04817909a205c4e04a2196de1d845ca49c189422e4a40cc0c903a9205e40c875f135628345a28171102d206640c884d979a02944e08a21205210b44df8b3316d6297c50f8419109928865aa8a6114462cdc5b788ab26b927060b889c10ec226ac5068b45102f205c59049c182e22d4c4e08a21102e2cd25e6c0a5177705c49d891e9084e001c5118b37083a22ac6eb4ba3a3d2270a052ca5f143e26fc0548b330bae070c2cc8701087e02949894b6386060dba594c0c9083a076a591c0c91ad11286250905e8933148424c450da5c24d5a249c07307c61e3408c406180c215e42e9850d26ed087610e8492919b0e2446649758082490a1b5d2b113290c3e1b5830f12bd25ce7a0832d1b791b1e36383e3079e25ca363ca7907a625d20d3c1a70ec21d7c58a41a7961e1d7458641a39652069c0d18b228c47188c7a186c7059e3bc256bcb5f16ba0b7456b4b5f87120e348b047b99a261ee46f24b5d9a863b341718ee28eeb1dd47094b578412432a5a8d15b22b11dd60d9838b0ee92cb644c85fb07120e3441a4b27a46e12dc3a14b03825e11f257ccf51065236d2577cbaf08212ba6309826495c33ccc6b882d31edd2b767b58d6f05a63cc254bc2c905be3d32549ccd71ea22a360538f0a950f32746c780a71aa129fe53a8a7f059a0b6472c4a7f9c620b1c7174a759c6e397c1628e6e94e3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76e28a806c815b17a40e680ac82a7189c22c845f02a61b6c8cb85650a3a4de40ed850d1622299c4a880db0386163c93341db8c4e116422f81db02a61b6c8cb85650a3a29ac4aa85c916291b6e0a989c708be054c11a8a6688bf189c0ed81530f321b6c9bc854b08b24ec41b88b9b1622271c4a8843702c6117c054844f02e2382a36dc1550c4d19ce3a4846e8c4f054c0ed856988b22d0a286c437087228fa255cf6908da3e121c1c1630db50ac61fd83ff079108d60b1823483c30ba469840818ce644a4040415383b60ac40a984ab041621f428e845903c2143421b8735083215a4054824f0dc2189c1c1834f0a564ec436980f714b60dc406f876d8d7e36ea39aca430b9224da286caf30eda28f2255c1530a1a0ac215ac459049b4db4108415385621e643c6854b02e2076c15a899910fa16ac2f18459039a0fdc054873502a609347f084ab1211054e4cd88d111aa054a39ac98f067a24ca15ac9991626254c1a782b48b93070c2c78fe88a1b3f7c22c936f04210ad63cc87ed0a9605c44cc887d0b56178c22c81cd056a0fdc4a084aba762178c003837101922f9c9608d1887ef07343858193089e3fc4030858917da118c5f442b58fda10bc1fb841922aa1fe43fd87a120820ad44858465a762226a1fbc99f067a24e21c0c54b13d10cf63e6845f0dc24e9a158c1db095611943af84ab03b6119421b83f71672106415885c914c50ac659c816708ca10dc2a5850d0e6a23fc47e81c9129a1c2c0c38b39083207342278ff115920f3406c838104920ac423783e11522262414c82951ed2382c769842907fe4344483800685631fdc3fc87d10f420cf40ea82b10192103c2148ae28e6b02a42868b3908ca0f3c380841902ce10dc23787fd0fee1fe42e388810f421d340ea86bf17121b9c2c7894c8dcf03ac9ca450d930a180c92f43f7938a143453183f7167114364e284ab03b6119421b854b167205c412680a9089e2c82126c3e30832058c21b8701056a06043ca8797208241c444087a10ff64c542dd912d22a9054e21b8701056a0f643e681810f2a1e5c8208a1d20e2220433a8633262a0eec126815288cb119428686e688cb2d0420c81671732240c482854b08ca1cd412781c90dc2254c887882d0f4a4ec440b47358832059c0548247079e1cd44a9834f08de1fe49d887a1102d1cd6054845903fa180c9ca8a95181a0d2c1258e4911f6393a232cb4102ce152c0b889c907c61cd40548b4113920f8c22c9009089e3fc410d8129164211947034735848e0ad43e690410dc21fec0bf93a715d512ae0ed8b130ebe2c2a0e4c1870bd216cc0fe922109560724880458f819222aa2b4c7ff0ad2059c297d3b10832001c44d83550a5d15a62ec8a43115222aa297c7a10ff21cd20f0ca691682070c20c91f3199e02a43cf824f19fa1b8442f85690b1e07845c2852f11bd1e360b3816313351db621c84190b9114365cc8a69168216340e1841923e6143442f473588664552373c9c914d20fdc5a0445f82c60ad47e1889a846b08d422f86db838617640ec87a32082164c42e846312551a4e0c48085037906860d0810d00d517268f9850d07050dfe2c48cdb269508363c6811682a71b6c2c985df0bb214fc10686e70e6a21943a6876d0d260dfc0a985c89137106c40bc819000d1fb60b3889a8957061c2d9870b1fda4d5c559854902b612aa286c7ed01510fde0e185930832264219fc18b0e16143207cc7010bbe43940c180f8856b164c56841db934e10641fb81db10560ad40e191f3067e333a15ac2b512de2a840ed8a6687ef25bc9d682b4867f24fc57d88170f3d0ad64d381db056a11645338b4523e602a215ac1db134e0cfc4ce8459214a15ec0e6856708322544054937907ee0f3c21782b5258a4bd219fc567134e10640b381db16b20f3c4ce894f08b2020c40380d90d722c341a7842f08de1fdc3fc87d10f420cfc0ea82b101924e2c2148ae4934f076c59f499d954e25ba454c1c31f5e3414454499190f23f0c667496f9056076c4de899d1322269c8f988f912dd26f60ed931702c617644de8a4b212624843cb86e10f421cf420a81d90386299a4dec8f9132320ac2a5817103b64c5c4de899d134e059c8f9896f132210bc2298e1a937b11640ed93170a9605c40b18dd5042a262c0ed854b02e24c5c0b18e0708b2152c0b893171baa085422989bc943b17648498ffd02f527a60b388e6937b119470d498b8942086c49ac1290fa52456389845523ed235e3a886b120d522c66dc903b1e59201e22987548d471a8c83547d3a14a114c2c3909e8eef114c0e684128c2f070c3d845f38be63a1a186c30d14d9098e31a82628be711b47374341862e1dda0edc5f303b622c430b880703861c1c3a886b9205210b42d98faf23e61eb457987d301b60d0453b935f16561ec4459d173165d201e38387510d7240a421686170f3216cc5218419147a0d3c403915511634c3c05448078fee1f9c8b98cdf14b607fc52c46178f3240a421686170152093c370820b0c4f245c49b84190705185e8cb87fe8707070c667838310bd0f5e308861683b717cc1eb81db0c4d1ffe48b91f3126d076e22c9349042e152c0ed935708a20e047d3462787ae20ac9a487ff205211644c285e70566116410b8627111e39ba313cbfb08520fec00380c90c4e04cc69647ff922a) (ReplayFast.packedGroup 6 0x5fc3fd904112fe2ce20c8c82b148e4c7c22981cd13163cac0c8876e869f3a741978e5e846b08d41a741a382a6067c2cf8115041611643ae81a30b6a29921d7c2811c6d0d3e1c180a902a61d8408a820b08b2119c2178153033e167c1f8811508522ce420c85b51f0a114c531419f8bea067a180c4d90a5a03a421b419f82a61d740cf424999c23db425d8f6a833f067c20c81151671067e0cf823590560e0a0cfc34f075e0e0c0a981150602067c822846508de024c054811502a6082c37f81831f5e08d43d58ab106862ce493087e911fa1eb421483bf00ee261c12493451f5a3184156446f822a24ec4c2823488cb045492f823501510ebe08a83af14c50d3e44783af022a11bc232834f0925119608a815308ca070c249843501b612541f2882b1679124e4158b0e88df03f408a8985075e04542378153022a0c041d78493148e070c82287ae89270ebc08a823514c511be51d823515ed11964158a6487b7338407f8db8875f17d41d742538d2a014c329832f04a61f1c36043af833e0e0c5538383115620ac08a83af08b2082c22981cd02a60c040c8845305860dc47ae8f0d263e3cac1958466875f0d1c1aa893087070454994815286ef002c126430187ca0f6c58d41f7926a12820f2c3470469067e0a98761138a04560a9875d2762106c1bb8007022a082c0f2819f232e01dc2ec81f7060208d47d2834711cd0dde08a820b03ca0e0c03b4301933e20ac4c9423582a60f6c249419f846a16b42f8851d03ca077c0fb819e846b079408a820b00ee07dc11a899a83cb0794180433d869e29ca180c30103ee290a180c15503ee0c043cc8a42860307dc1d7830108ca23e41bb80a9067a245a232c1f716810ebe4158b4086ef25b447c89c8860304541058076849b1374869421d8602001a0fbc115041607dc3d6807683ef08740fb8799232e245a10ec153022a082c03b85910bb2059c372841907ca0ebc1bb87e5045a05c47bf8e191c3e10a439c800705d219a20fbc153022a082c03b8167158a20b43d28464833f1cd457941158b4209340a981f7015220ac0cf875d0be245cc9d88a690a3a04545c6419f833e465c10e41f7a762001c44785a122e6054c1ed819f232e093422c837103ee245c499894907630d1c99a41f78b42067c8cb85e3276207dc003835516450936313819f8b424db422c85a1033e11ba10ec1e512a5067e12681531546067c3ae8952833f337c2d0845901fa11bc29d8567033e07945a0419f8a76054c3fe859f07e2159c2d0854b02c210642f891730a3a1d743ff8b8d00e612740cf87970f361e843f0881511362a9426085950586087438d83b08fff07945c247fd8a76159c3fe453b8a76168422c80fd08dd14ee0a992730a751ff63fe81528a7716842f885430a76488a3fec75d13911fe61718ada8fdb047486f43058e160c12248c70509211f3608d88a082f717640bd47ada4ee054a361c29d141917d63b0815284171c5c105425788a2095a2c7d32725cd14be05d88bc8a13160495c43bd8bca1422059c2c301650aee29083bc840313f419d86c283a3074426e905a83cb1d740a9c1e502a6082c03b41e58a5e3f3428e906f0b420aec0f282010416299c297820b22e64ec408a8b8a83cb14bc2f18543057603f422c906f042207342e981e504162c7c7e685a10a774ec426e84db09be138400388230582188a15dc52f1f9a082c4a8852f232e079422c820b163e14bc0aa853b0152299c21889c717061fb42ce82ba849b168422c88f9049914360398cf4886f15440a341e58416054c03b81e50a5e168421b850c849b09342fa450d8a5e4db4297845908df08448304437886e159c3d6443783ca10dc237841904162cfa237c52f0b42082c286852f0416299c4e38b3f0386163c9b69378886f082c588888f041614bc2d08aa326f2079421b852f0416271c4a88b3f07c611bc3fb8cdf22e61f9c3e647ed938e058459f47d187c6067a3d7c0db092907960f2882b0f5b082c5cd41e58f5e14bc2d09197041614342978b1114ce254406d81e50f5a337c8b9881d0f9b2e0c0ff8b8a8f5f1e6429741ff8d7e07fa374c5e50e2a4ada36dc429000d14be10584590a5e2d0a2e4c483090a2082297c20b08b214bc5338b45015210c47d78cfd0fee119c59f83cf02fe22aa297c5e702a6082c03b852f0b4e150c22981cd26fa2ac4852880710ea1312297c4590a5e08541058a67168a119c0548b1f25e23ebc67e87f702fe001c2148e8708322cfa297c20b08b22d0c22c852f0ab3086c250452f841611645a18153041601dc2f48543039a114c3e98755204a03ac7ea87110da10fde7c68f41066a36f215ac6f5049d082e297820b0ab21722105c52f0b560fdc0a98fdf056a297c0e1820b129621f428e8b071fd203249d88ade8b9314bc7ef85ab07ee0ad2297c1530a5e4bdc44f458f953e0f8c3d7452f82a60fdc44f855d02be038c297875f015229a49ae8b408a5f298c0718b5b03861bd439e8415085202a459c92611d25124e21886e88817102c892840e87ef054c2e4858f07ee1e6401043f78f32124c0b885ab0bd21b6c1fb449390fa1e649a48493166626fc4a581610a5e02a2249d3b109251b6e53089be8927252c00380c906aa14744e18b3702c2124c29a8b7e8c4f080483745c99332163e0a980ad113d117e97d920110c1)) (q (ReplayFast.packedGroup 6 0x3f9439e49e984fa01ea4f2cf271dfe09ac7c6469f823a1a7a4e3c9c7225e090a4f1cb0304fd06460c88e6e93bb253449b858d10be070c2228916938f002402091bf051522c6064888c863b0c7445849c58cb6198c45691f506fd0d3661393250e1e0d34458469f80be07b4924428b85163dbc7ad828f19c10a1e61393250e1e0d3434f8ed084ff09fc7688ce1050e3dba11bc235046e315a3ffd03f234517d62fa87ff19c1264641581dc9317264465b48a9931622a2342c65b237e019434249c38cb645ba3c5d1a10e6101e63c5860500f126fe38984b486f30de465b49bd931222b4132437986f23a621edc00914f5041608283da8fe702c43f947bf8586237217ac0b505ea44523b7c2751301029e3b787bf193a029c6c746a38d461d423ffc7ff1ed9269e42d858723451af625e86bd140d26960058b26933b26741958d59021a3d2a4cecf93021a36124c9c32d1ab124be8978370921b24bc08a890c932334c407f8da29317262c6c480ff1b85262e08681071a1d223e44789a5196d26166e1832d1e9526064f981151601200e16183708d1f244418dc115128909d618d868e835f316462b81ae84e71a3477c426984d23b4212ac25504ea09cc67b471b9e1e1c6c66641af835e39ba138c80304e609c2401cce104ee3d6a134c26b04d23d6a029c66910063b42014c053005125ce8f1878a92df1e2c61886490e55255665b8d31021a3a5a4a7c313018213d24a1ce371c9e09ac74349418b4a16bc809490b9216278249fc11512c924ee6a88ccd021a3c8a49cc041246924d65b88931822a2892495ca7713c22a440b385d90b1a07547e7855292274ec41b747f792161fda0dac1b512170454540468580c61a12483c8ad0e6216bc0514905969a31c2481c6f311c609f4463866691fb238c13e88c70cf923ee8398bd291bf49647c348d59e823e2c1688ee691a3468c85782aa917b23f4474875f12051d2e45e874b1e3122f645e826d26063b9a45eccc904d633aa45dc1351025227e26c919e87db2b9c1f6488f99ae0cac678481f913e223a19cccd7103e33e2137c33904de3e241358efa915333d464e8103194911ce02f84729143227c7cc888f897e33ca198c331111d227e25c84bb19ed226e4b98f1886630cc46d8832b1b690cc619b83311e15223e6df8f21065a3d1a137c26f067121e643c8efb19920a3c773487990f20a0c1428cf690f33e241438cea84f33e7c7a683351b8909be13c826f1dcd205e40b8d5090cb097c12e86050012090a430cd8f1aa20cbc6ac485d84fa213e19989a5069d09ee67b92d31b89094613d8250903b097412f801323b509ee40e826f04f63322410ccd719f20cd4652481f865e333240ecefb19ee09b4792434f869e393a199c81d06663c9c1958f50903b3d1c7ca832f1e410ce67928eb7050a3c62199c33906663c2a40bcd8f0676343a189c313153909f613e8f271e160cd46d8427d902e09f41978dc6902f3d4419d8db4900b0854737480384da33821edc3db1ad51ffe0838db8836b27944ee41af836a06bc2c447fd941e1ff43b0875f145d1ff6513875d14511fde4f189dd0ec2277a050c01300160282377c6ef19f500c63e380308fe70ab423c88bb08f90a06140826904ea3bea140ceb705023c920d3c1a715fd0d2e32a865d0e610cf619e834b06ae0d344a2433d92360cf454047e19e960c5c79141fba0c607ea3eac82b0fe50c6e18d8db5062e36c218dc31b10091f1e088810b1b111ebe3608cb68beb17d467a810919491eb6153866126410dfe1bf82ae8f3723ac482875f11fd06560ca83ca8dd7213c4eb40cb81e60174375407d8176032a014c02900f91dbe6c783231aa10ca605d927e86430ca479383211b8d1dae9268b42806332740878030820b041464e810119490c461888980820b04140858d0e8e6b042c67c46679fca40fc39885730ccd0a3614682731e49017602e80f284e309c4675471b85123c62387c94d12a21d6c4a946c182223a5a10cc1ed04310d6e6468c810a9a2faa001ccd719f2333418b835b0fb21f543e1901100050a2e1458cf705123e22145c28d051633aa35dc19d1b290c7657c831d0636371a34fcf6f050a3d6a13fc27f19920a3477d427f850209fc67b46698e1e09fc1348ccc819707b493f403b8c6e00ec24792bd01950ca619183291b61194e3a886278cc609922fac111020a370a2dac11d08f9164634b82f10c6114ee34f82ee89bb1fc432d8299044e18e434d90d7190a12567f290c485df0bbc881449390561b3a237c64505fe1e2a232c911142e01cc4b2434b88b20d2c1ab44378b2621e2217c2c306e9106e20d8afd01b603844a1441b9226293c06f8a388833200c35d82c50ed50efe01c8ddc870735fc77382cf1e81078674d81e11c6d0dfe01e90b886e72c7411f804b036d08d65d0837e841714b426c9293258907960ad90d083473bfc6c782cf1ea106260678861030a06242a8419f8a1206f20c8cf8f1a6105fe5b286bf1601054e1019008822b08d420d85f5033e06440be823502a6167c1f8811503ca068c3898007204a10b42da881f19fa1fdc0bf8af08347064408a81df24ba068a0f2c19f032208d400381530b3e045482285b51636079457841998e2a0dca0c8c5f5022a082c22c8467046a001c0a9819f0b3e0fc40cc811508b20d1c1c18191085e) (ReplayFast.packedGroup 6 0xa9499240af96861cfc31c80030d3608a4178919d0b9209f419184df015e0da461381a9017e230c29e867b20b630d4645833b17b90c8e454870f06d202ba13ec73f0fc6000a057c74b2649029e05380af1eda1f1c67a40af821a043c67040a79ad61f1c64e4003815e1cfc00180410d6e48da015c9f3131e11fc51e40038056000c39f80af0c8a089413e80a70e560ab48f686ed00221abc4a640a78e7e1adc13e80030cf202bc14f873f000e20cc053832313c90cbe35b915684fb1cfc35b827c862f22e481f427d8e7e455c057425580821e2a015c0030e7e02bc3228225219200ac12a80410e5612dc358879b0ccd0956001802b219227a405582ad036902ae12a80ab1e1d00ae39f86b70006432439f80af186220cc0158679044a09c63cd8fb0805727a400190c904e206d2001c0af044a1cfc13e800300560cbc18b847d0246172419cd13d0ea10cbe18b802b04fa02bc23c844d065e089439f8751141a1c3438888c91f610cbe13e802b062e000c057873f08f2113447285c90f850c5e01580af04fa1cfc3a8870d0e22029c18b8007064601ea18bc22504a7235c10fcab111d5029e11284ed10c100ae001827d1686231c5d3835c80531adc593400384fa02bc39f800300521d1410f80ab005603f41298459051a0d7c053428d855a1a82129c00304fa00a43a2821f01560ab43fb402b800609f4156827d005200ac0018745043e02ac05782250e7e1a843378a73089a2832015c00304fa00a43a2821f015602bc39f8a0f062e13ec3d7873502160ce466b802b19ed087e7878f2d1ee6338412a82528053000c13e828d015600a2053c0ab043e029a055c25501550a36787825500530ab4992400384fa02bc39f800301fa0a340148271065e1164926834f06be001c6308fe7044a235c481853100d90d3e88680ae865f02bc13e8003051a09c401480fd044a1cfc50787f718c23f9c48181210a6204ac03685f311ae0d7c0034029851a000c07e827d0e7e3c3c7b9832f19c20d3c6b5924d04ce46cc3e2877f005212b434186570ea10d3e146874504fa02bc39f834f0d410a3600180fd04fa1cfc5a188c70b6a0d841468b4308b20d7c445428d84fa09c2001c46d00060d74057828d04fa11e422687570fb21d1413382250e7e3184481851d141a1ebc2cb80a8941b09d41918ad311ae001a2cbc933147a2c4458581010306165c4f9446d84fa0d743a2828d069f099c1a740038fb20d743a2828d04ce09f41a784fb0f5e042c66b8ceb059211b400149038ea21c34112886194e23ec23ecc35d015e1cfc3e184ed14e11f0e3228225109d0d7613e80af0e7e231c1ae86b7000e0c8c61347358e6a363a38dc2c919ad0d8613e832f184d0d7639f8317808e0c2486f428d84fa49341389324827b04f423e40ab851a3332015c0ab059200aa10fc36100061f643e1835d1e4e3d447cf8317043d0d761ae8a8c86bf0c8c1af87d90f862a1c1648a9284e309c438d4031806233846b5810d1ed91ebe6c78d511ab2094c64e434f8f5e3c3a191c32f10c20b2419140a79ad6029c6a8427d8e7e02bc32282ff069e09f40968a0d06d2090c004800b12061d5422680fb09b22882506ca0d04f90d3e057834f04fa111c4814a21955e1d4213ec0af0e7e191411285c904fa309c427c7510d5e41aa1a7c73f06670bfc1b8420185fe455a06ac0d504b502be1a7884f0402096c05791af08f9035606a8332918f09d461343239e160c8c7a8484f815e080412d834f141e046c152433394ea001a057c84f0402096c39f8a2109ce13b44638275066602c422680ae918f1cfc12d84ed14e21d4435786b3118e41aa510c84f24d6179c100825b0e7e283c05887550ea2160c35786b30c024b0c8bd81ef01e51ebe7968f7304a6338210cc2190f5e39ba427c20104b60d3c39f8a21144e213c4f24a279442080412d834f109e309a510cb430402096c1a7873f09da1abc4198a71117a4d3a427c2750666111447282a484030d3c100836913d108061a789e906c6080442780070eaa23f623a888484031cfc1818371109e080405884e709da47f405742018e7e0c0c1b8884f09da1d541a7826708ea0802427c34f0e7e23f4481884f13cb117446488330d5e231c4a6c5450cfa199a481c84f184d23f61a7827d184e1cfc41986af11fa240c39548fd84fa23f461344c78002131c5e34943a5e62532100ce9d1c9e397c1008e9690671bb439e44fb928a25443b0894c869f13ec419825b12860d3c5394943906613ec39f8a73065e246c1a4888a90bb307c62b82c500011176320845c906713ec42e8a728d2b3bec6c582cf1e9919a677a8f47059e3612100c6950402368a27dc4fb04b6014c50e866909f6096c029873f08f209a422288e504ea24cc1a9888a89f720cc27d48df826222163c38d3090671d2c3b1c13b128513ee1378669144e1d2c864871708b2250c23a8333144227943a48b990e9213ea2fecc33183e09ac63844fb92a61d8c44288330bfa13ec29191bd11bd289e137924d10ba309a510cf851e4209ac77a4a1d825e461471b46698cd206d486487f68cd327a412d8a0f00a6046c334873e941f09d403d466984d21adc1a8426984d23c3a1a7c275023a0d3a197cf0f1e5a0cbc7b9428185023c3c8bf8f6e80a7014c3348f0e93d327a4506c84f00f5235e35a88d6940f))) (q (q (ReplayFast.packedGroup 6 0x94e473838102ca2562126d1e9008501a62f3920880af1d7c51640438e7e000c3e4804300d2015c15682a70d6e23720d7c621207e1bb47d48212833722f43cd8a0681473f94477404380ae01a439f80030d2e028c3e486d30d9e19740218125023e3a240a4c73112820aaa021c0030e7e1a5c05186cf0cba185430986d30a1e4e3434587c900ae01a449783630a8a47d437a814909e6040c86980430555052688282ab007a2342053c6b706e1028e02b80690e7e000c34b91bb0f921b4c367865f0cba028c1b1836923461cc42b7857709b24b14318851509da029c23781491576262a0a4c0032376015c39f86970d9e19743e4806901461cc42b783630c620da4137806901460da402b873f00061a5c367861511c61a2c2a286f512961b8409ec9dd1221029e34b86cf06c61b4c32f84d90a2a13b4003868b11fa066420540a380061cfc34b86cf0cbe1b4c35b8acf06e1026e3cd867c80af01a439f80031686015c04d87c90146029a081cf5f09e5029e39f80691686015c04d80030f921b4c28886970d9e1974081938d184e1c3c053847908fa07b435b8b4308fa1c3c0038349035e084a081c7f302360a34154409b80ae1cfc04d81030082309c98282748207094c02b82a700d1026e02b806900061cfc15686970caa2aa43664057968601a439f80030d2e0d8c1b480070f921b4c3678c270e1e197c04d919d271a015c237884b1276255444784751339015e001806916861cfc1b180070f921b4c61383690e1e1a5c367865f01364e348ce84d92376040c02b87cd09e6131c442917d0f39040e00180690e7e1f24155409b89b246ec7e3851509da026c237898b08ea0cc42c88c3317b60cdc63f409ba376026c064836906c60aac081859122162f6c13e922701b6275a081c8fd0661026e6a88bc71a1e16444c940698e7e0cbc03483390206000c39f87c90502026c1bd825a81371cfc04d803d0236066a04dc73f027a048408e88b71d32026c54284ef103e3a5a09ec73f123613b439f8a91116e026c54284ef0a4a02ae7ce8cf5097a3e5a04dc6970b5e21bc9c7865f05f101a605581b501360ce41268069062e04f40a48a9114ee0824101897913c228c42cc816107690c5e05581b501360ce4581424d8156040c129809b0672000c126852d0da509360da873f028e13bc8c6829d01861cac370892a8157094c19c80ab0e7d091636f8fac81370ce439f809b0d42091448d89750209091639f809b0c8a094c19c82448137094c19c81030e7e000c140891b08da026c35b824c85f30c5c39488b91fc9093634b84ed04b608a456a824c8137040c19c8253123611b4001873f0142026c17c809f84ea29ca04dc697013e21bc04d446d8e7e04141b0c4ed0be90ce639f82530672467448981250252047c1b0820106ce1136442800686c306d41b682ff04a10d7e39f835d8d6e0dba19cc73f00061a5c48986d30d9e1294567432199ae0b3c664426f866224ca129c73f0f92000a081c73f00060f1c992810301570a0432280ab00821adc1214103a64a2d0c1e3869702060d9c36986cf094a14b426c851523020494744900104a1040e99283c706de0bfc13740a388fa048c15640a18142028c0814245850202ac0208244813700f48c3809b01ad076e1648d888213120c24281da8143042468740038142111c050873f000608a419080bb03524324129432181421cfc00185c904520ce2081cdb902063db20d6d19d0b9202be34d82292135028639f8003015e191419081ad01420ab40209304815f0c8405082a7015d0c8e34d8630815f0284190828101424c9439f800304521a6c45c80ae821335ac0848d8886430c8c001873f233a1724050869b04520c841b48801015e09bc992432380061cfc8ce85c901421a6c11480af0e7e000c178869b05de001c8ce870f184e205c0648b048643000c39f919d0b92028434d8229168602be22e80ae82030bdc322810084fb004c890424d8582026e00f87ff013502be333872a81431cfc001869b045218e405082f7035a0b0400f80af10662532057c0030e7e0284057869b05ee0b0405d8c270642316462b8630835b0bdc080c69b13b502be001873f01420bdc31c869b053e276a050c73f0d6e1cfc00180a1015e1f8c34d800718e60d3c23c8fc9058102be05080af0e7e000c15182f1267a040409f80c120a613cc8c584c90dea1a22080c003015e1cfc17891dc8147043c0808dc281431cfc35b8b43015e1cfc0018229000e09c430986790cee1c2432c81b5049a2e940518a1d069e02842d99111035a061426f87b720e9028e1a881af014509365a1873f000609c433c81b5015e1d8c1ba41ad8b66022c32c87090cee184c0d691110aba06141269074814302840d440af84fa0a9439f86b7000602bc13e805306461cfc3f1833b000e31cc26f834f0d361edc160434f983e315c16d8bc686772a44053891b029a051c104820301b225e44f08a310386423c3d487a10a822adc0af855d15150c8e13e8053054a06d2138c229106609c213ec0af0e7e18e4001869b045246742e488330c4219f433b865904fa0c8c26f851b0a7a05043a5847b14e60d3c9048c3317b60cec644434f9512322a191c73f00061a6c17882ef018206a498084f30016126a13ec00304521cfc34d80af05e220cc8ce85c90cfa0db2057c0af00a6) (ReplayFast.packedGroup 6 0x145c66c84bf16f61cac04084fd0c8e1aea134cdc1066a3d22129c02b06ca001c001829705320a4439f86970cc21b4436787d507061a54390852d1f8e13646a5851515ce3364128c321193900ce6c38ef71f3200cc7b5424d9f6e0852122c6370d1900ce019912a8077119c132831d002606a2015c73f000600ac01d87510cc6089c2e4913a8207006481b403b8e7e1a5c0018661005600ec36885e7044e040c10f82450fc61f5435a831720d6151c81292090a0e20ac0a3805b206d0916081873f0d2e000c33086d1048a096c7e3873d04fa4912122c293220a4b62081c73f0d2e000c33086d1020614b408441038e7e1a5c0018661044e281a01dc00300561cfc34b866120e640dc00c805b044e1b4400a830080571cfc00188e3029200ec3f1831d00f6309c23c847d099610b4222820900560a7201dc73f0006238c0a4803b1686260418e912f020606a4060865b0cc602fc0a1cb3b0e6100ee39f800311c6052401d8c27063a1a6c10c831d0d360bdc160809f80164c1201dc73f0006238c0a4803b0c1e027a01dc73f08ba000c11388e309960a740a180fd207e47d44db803b04331adc0038c7304dd06fe81f8fe5048900ee471822708ba40fc265829d08b2052413382950e5600a439886e104b215bc2b8803b0d5a0c8c208831d038227cc1298ce880770b0c17b803b063a27ca0a4c2270d2e198456a868b0c41040e5a1809f844e17244198fb080a720cc7f28544808715cc2c19090807705c43c68e211bfa38247de8d9480533f9439540038052093439f81030d42000c3b587f705020944181813106e9000e39f802902061a84126814900a6000c14084ed067a246c5488f0f1da23db47b78525007613bc7b5400380a61cfc021824d0052040c0a490290e0e1a8400186970caa40bc2d786d1013e02c40df8aed009217f445b409f8fc61a8404f827506ae09a2029c73f049a00a408181490d42014c140890a813f1f8c04f40538e7e093401481030292000c2768053023613bc146414986060db2029c0030e7e00a432a863902061a8434b84ed021220cc3108229116e09f40294103820600a4126873f0d6e0db2081c0290086000c39f85e70d2e1adc253826e8053093439f802902060c0c0a4811f06e1052639f824d0052040c181814902620dc20a4c73f049a00a4081830306e21cfc0018029020614ec09a84ef0432010c01481030e7e139c3598135000609340a48109053e195441b8fc723021a0c2c28583106625ec44e822b1c9e38dc74388cd1cfd0526181814582720dc2081c029049a1cfc0538149005205140948103049a08ce74c8e870e420caa0a4c0430e0e00a41b28145024a040c15581491d122c9c0fb91de828b00a4126873f014e00a402185e70e7e000c1b28007028a11bc09d82a911090516119810900520d9408180430bce1cfc0018697028a08a488580c1001602fc3bd86b303a2434c59d865f09a90516126814508ce040c9c4832b0e42226a195cb75054f04545154145846600a41b281030086179c001873f0e7a1bd40a28591221603042b78579001613548694145846605140218707020609341f691a30292085448a89812712226c153881f01522cac1e78b608467010c001873f005205042f382330553300c2c84233820600a409f81410e7e13a410ccda31d32397c7278cb71d2a0cb44b841038e7e00a412680a700521cfc081919d053e0d94094844c820700a439f80030caa20dc12680a70caa1a5c26c8fc70a5a1cf434181090dea281c00790d28053010c126873f000600a408186550d961f8c4c08275055a046c998410380521cfc88286b70fc6040c15487cd0465040e01480430bce1cfc35b800700061a5c12691050fc6217405b860102061b4439e82330a220cbc198868308ce13ec4678f0f1e5a0cac7b4874f037e07bc576924f0b620862198c5e70e0e40a43938420865f047406a427d825e0352119c24d0edd040e01480d189da1cfa014c0290e7e000c34b80430bce09ba014c0d10052010c126873f00061a5c1128645020601b483590250d6e08cc40589810d1e233c737423381421a3a081c73f01a21adc26c810281a3010c2f3873f00061a5c1378029008609342f3873f00061a5c1128645225e137c068806d0da214f48358655204a0cbc348846709f609d446780f718ae07bc2e940d18086000c39f873d049a179c34b86cb0a160344318827508ce2324419897a8053000c119873f005209f2119c331049a00a4233873f00061a5c11986d10caa0ce435b91d906f60ab404b8123126a17cc957437b8fc23db219cc14704ea023498242338e7e0cc4126802908ce010c00186cb04660cde28786b7020508ce1128109028e09d4046823304150cc602185e70e7e000c34b826f00061cfc34b852d0da21954126802908ce0cbc13a812705590cbe34b82f7134a0b0218bc21f1f5900a602185e70e7e000c34b802904df096c35b8007069e18c2014c26f008640a439f80030d2e0c5c368865500521adc593914b03da477a014c73f028e023401443178e7e089402180030d2e1b2c7448481140d09be02190290bce1cfc137825b0d6e137c904834f000d09be39f80030d2e14b403686d10c221adc13742f9a4e22dd2153c9851e450a3634b8655205e1b4428883f484fb0a9c152865524c509be11288dd25b9)) (q (ReplayFast.packedGroup 6 0x4ac14a83ed0e561bd48098ae708f207b434f805f044e00ec02d86630e623f8c74480fa80b729c43768fe51f5a1a64593851323bd00ee34b89e680571e6c3768fb08053046c149825a8033000c00c8029052e225418b85c900b646fc653873f08de00ac1b782f102924c94613827504f20a141fb40298006006402d802b0e7e00a401d91d1237e198418b834d02020a1a01dc0290006089c39f80630b9201945a188d70ea24994331803a80cb018c00c800305260a6c03287510eae198c99040658032000c031829300521cfc613831d0d361f8c10c40638032000c149829b0e7e1a5c33084930f5900a6001801900b600ac39f802923a2329c8df8613029100a6001801905361cfc01580532192172439586f50dc211741138063005201ec18e869b0fc640fc05087310ade16bc11b40298006006402d829b137a0a4c0158029138a0dfc282826480530064001829b0e561b8437a873f0056014c86480630b921174149822704b6028434d8029207e47d2031c02b1296250c09e847880a7016c14d89bd0e560a4c11386970cc21eb47f285050022027200cc0190056000c39f805300c601945b1873f0056006402980031386018c03280a700f22f4c99290730fed0196489810480c713ec38790730969014e00c802b0006089c39f826700a6019414c80630b92040c3a886632275040e3f18281184d018e181806306e1019639f8053003200ac053806506c213ea053c73f0fc600ac18e83611265019639f80530006018e34b86610da21b3c839903709da227a029c02b0e7e018c053800300c60a6413380190056089c39f836300ca172402988a9131609ec23a84df09d2102461381030352414c05f88c31676103429e86dd265e3ec2081c3f7104209a4040c7210d79014e00c802b00a50196001873f0d2e19848f486ce80c70064015810509f6014e8f4870e80330064015873f00a6018c181837080c7018c00c802b0bea1a3a031c0d100a70064015873f014e00640158003044e1cfc082894321921a5c33086d10d6e20cc3ea825b0c8a22244bd401980561cfc029806316c61cfc001802b00a6018c00c86a104fe11b448d406380a61c5c01580030e7e099c22e80630e562b9c37684ef020621ec08480650a3206bc450808125f22e020d7cf9719ea1af47ce40819142251a032c2270d2e198441b90e70d9d018e39f845d0056000c113865b053211e423e84ed021211140318697035d014e39f80530056000c00c808100ca0dbc17f88a910f2246a032c8a900c9020639f80030056014c08180198c7246fc00c86af0101014e01580030e7e014c11883630522001c081810911520fb412f86951a964cb41284103805213a42b5402995ce089c29e86af09be146c33086cf005240a4225810284631cfc001802b00a61cac37a86e108f2041409e894a80a7089c32d8299052a1a0412d869b046208dc0848052846f14f435b85e506450526113845d005240fc4834079820a1a8413f40658516246a031c5c900061cfc31c865b0056089c35781ae80571cfc001802b00f2018c09c813100ca0c0c350836d05520c5c0a481ad90f24c920a4c73f000600ac031807906060db415481390262019409a87170fc61a84277837914e609e413e882080cb196c31c91bf0d0e1fc403284ef07e9018e015800300c60c5c39f802b00f21a8400186970cc21b448e882610032052413f82370fee06b433742378d2e1984113802882931a5c129406380f21cfc3f1802b0d42000c4718149063a01ec5398c2713c6196c31c91bf190a1a1c031870b0b5e08da180c3af1d31094e3308227078e094c81741bf8e36327203cc1bf0056000c18b8078851f2ddc08a8a2c80f30c040df85c90056000c39f8079168606d422e836d00f60bc417f86b107ee020413c828504eb09d477f4081844e196c34385af014501e618081bf0056000c39f8367000e02043f89325184e01e4400881d10f204ec317407984f20fdc1478285104201e40d182759b5e0cd4761408186020d9c0df85c900061cfc040825f844e1a6c26e81a9018202fc13a4081800600ac1808367094e06fc39f845d0996001c040870b098e097c342872b13121cc434a86e10b5e0c8409d88de864321e45398a85152225e453b8a8b104212fc975425f98422f24621408186020d9c00381bf005603f4001873f04be32148e788650cc621e43988a730b5e0202180c1bf0056000c1808317937e1d42180c301005606d439f81bf00f60c74080869b175609ba180c479037e00ac001873f0d6e0c04221881c8603000c39f831d04b629cc32289c6851b0a2c99241bf80061cfc015828d05521cfc001836d05fe198413080190d2e1b3c5e987132376225411386b51f5a40942a387730d0a06fc43c87f68553198434b88fb0d9d0a36001802b0e7e1a5c33086d123a24b62129c5310212281a0d6c66110d22f4a015c0030e7e099c0158299052e0da40d687e304a601ec140c82104f20fdc39084ef04fb1af4134c2691f35094e01581ad027204241b480030532000c330873f0d2e04d41138029046506b60158365000e0da4001829705320a4413380fd044e1cfc12985c900f606b4040853709a20fb4321884f168506b634d82c1018202fc13a8b430d6606b213ac45d207e050a040c8210706068c34a87210d7a09a427484e31a96) (ReplayFast.packedGroup 6 0x184015936d0b5641f4107832a805701849b685ab0a723f34015807720fa08141078415007601ee08a8a528057018429c8fcd26da16ac2ba856f20fa08141078cdf2762001c03d802b13f2273c50581650dca0fac2f0817d034a1bf437f929080f710541f880a11056409421683fd258a01ec04392a7140a27c41d88a18810f27dc4f783b113f501ee841807b139601f44e6808713a5028605080a70eba288a053c75d14024a9c21a89f481431d744ec403b807616f204ed02d0575026e06e808d0f12045a043c6ff0bba021a030c42700c1023685d8749208d018603085ab20c208449a4808d012f24fc4d7408d80c216ac8308211011a105408a85ab22e6337c3478b6116ca2c94039816101360fcc9d88ff1000e03640648424811b2844030841519be025c04693b113d9025e4fe8cdf08ca16ac347906104220f8c66f8a170b5645cc50d93b1015a3fc40038a1f01b20d540b2820c811b1a3c5088a17145a119405483550b3a162a01dc71d0075018621385e300c214ac26c91730bee2ab42b785731fb607ac2e94061811a04544d7868f19be023404b811500c201cc04dc115082a4ec45638b250192031a04bc11516c102365088965011a337c488832b07e2285c3758a1a811b0cac47c80818eba28b203eca51022a275203dca4d022a2742037cb17163d019652a83eb148101865ba83eb1649014e8ec9140807705f40e185d902c640c48494033892e0fd2018c115087210cc4e6402b80ee1b0a014c039197d00660a0853c8007000c00c80290056049414b835e805700a4018802b00321cfc8ce86b7000e0dc408f8129110900c601580190052000c3f78031234e0c5c0d680030052006401886a90cc619948d38c0d0e7e1fbc02f87311fc60d7409681531f4203ea018c02b00321cfc014919d00061fbc02f836906c6001c0299073007600c401984732492179496184490af211ec8be908880670e0c34a81a30e422e6c3a48032806341cc01d87ef0e162b9c018405380520d8c00380030056006439f919d0fde017c0ee82650cca198c3a88031184e014c961847280a70e0c34a8721173602a421e803391fa19a2018c3690fde017c398856f1fc649fc07a92c51f420ef445f847a8057000c014873f05220802014c003005200648d383170e7e00ac01880330d52184c653805f237e30345a181b51312014c091814880a74024180880480671aa4331805f237e469c12a8317168500c64ba80608057000c0148019234e0c5c02f91bf005600a414581b4805700ac00180190052469c02f86a9181a46fc18b8663051a1b543988fe301e100ae00c847d023a000c00c8029234e017c8df8317051a0064014828b08fa04ac19d40298006006439f802b00620a4c030805f168600a4019825b00de2392019c065065100a61138029024e23844c88a7111ad00c601580030032017c0298031249200cc5a1806f8ace077432940318032014c08e873f0fc600c406a40659322201a029c0190e7e00c412d800311c200ac02f86b500662d0c5a2899115d202ba019c019000600c402f89830ca100c6018873f003202c41848003052a00ac88a8019023a11f4119403180f600ac001801900be1cfc0198b4309f600c48bb808c806701ec39f80030032014c14a802b00be11e4032806f184e1c3c01884e90e1e099c35b800700660d247b78f5b01023daa03dc02b0006006402f807b168601f4046c75124ca189a03ec0030e7e006434b866122ee0cdc368407b8e7e000c00c805f08fa04ac101807b0d6e3d7a03dce8909e602f407d406f8896194a032c6970cc21b3c22581dc80b72284055405385ee2382019c1bf19c100ae001801900b60a4c030803300be0a6c4de872b044e1cfc02990c90f3601948da803d016223945d6837f20c600ac2d78cda80cb000c02d873f00320a4c12d869b18ea09ba030c4790a5e11f434f825a80671cfc001805b08ba0a6c395829304ce006411380fd0052049c08d8097011a048c34d88e10a5e17cc16188eb16c240fc74c87310b4a43545b580330916122425c82731ed9016e00c806f24aa14140018259055e1cfc02d806500be089c03d90290f9226044a1809b04b60c9c8a284ed09de01842f986c104922d82030d17d0bca01840cd86990a2501ee00c806f24aa016c001873f078201ec86484550d2e1244569858e80f7006403792550a0a000c12c82af0e7e016c03282271286026c12d869f09da3fcc2f992cf16c214344d7406f8006006402f8295137a1cfc02d8065220a086c0c885f31289019602f847908fa01f434f81ed04b60a544de821280b7006403292551056006403292550a0a000c12c82af00b603f439f8267044e1f244c0807b0782026c12d8327024204747f9845b135e2d8403784ef049238dc53a82451d29026e34d809b0f36125203dc73f0032000c113827104b6048453884911f610196001829500ca1c1c398894100061cfc88290c90d2e198403cce890da10196001801900be0a544de805b0e7e260403c806504b202a403d8247095501ee5bb89af164a10f41e98f8480cb1e6c14a80650e5501e639f8003052a1cac02d9105003201e4331825908ae07b40f7814d09be050a03cc0030e7e1e6c032c6ed044e3ec2031c115142d016e00c847900b6110c92a405b80321cfc001805b219241cc0ee405b88fa)))) (q (q (q (ReplayFast.packedGroup 6 0x63c1e44195838642dc79b4023801a008c0ad8194835b02cc47f41a18e56211c82a84230391066e2d3876922a248d435341918cf24ba20bfc5af035d03be835902481d718241c240df95a6238a06dc66b167d031e719838b1c6902ce8f480af053a00d42f581d1018e070c0599085082a0752059c0b3006a02bc06381c3053a175c8f485eb184e031c07e8b9b03e6071422087a919fa2e0c976867510762e2c87c851d27623f1c26c90532456437c370864f09e5031e0778a68815b02b400140af81d602bc0c880b301fa037c0af80c70152060c57980db118a23d484540df815e06440e191e9016603f414e858d006a175c06380a920a61b845a08af321ca071406f87910f522cac597851d0cea19b426c8fc70a9e49243d340c78886260c385818b131205fc88f83cc815f17ac01a80b301fa084c317819123d20a7405480af133e2bd421d81c30b1a05f454f80c70735064601a8a42818f058c3d487ab0f4241040d040b3816617ac2138003018e24da0bfc5b308861c2c4c1818b13120c141b183cd0cb646fc34389770cd9049e1cf9132816703ac05940ef8eb6299a063c41d111902ce2f580c723d2109c0e880a9000603bc10485b3085611f40cd8693000e129c12e80b315e629dc1258e2d05ca0a0c6948131195d03be06391e901520a745a080af806a290c87280af1335031e14e80350bd6110c41584270c5e260c0018209026a0d9c1b4918302e2129c5218b4115e61e342208d2105ca37b2057c7a90cea41940e340ad883a001a048c3a31b9500d601a85e9006602bc0e684530122150c2d38755214a21d449484c4812302b404881ad022a01dc5ba8b25158a20b43d280ed0c3102b60198035035a17ac553809109f502962f58b42806700cc0d6811516ed024601981ad022a4d245bb4033822a06b43ad8033015a2dd2019c75b035a04545ba80a501de02443a281ad006a17ac08a88e911d607349d88033158e2e5c5928523018e03b2077c091014a06b42f58115259e43e49d8883d158e1e840768b2481231d6c3a281ad022a4bcc0488b7481db059c0df4091806a06b42f586e70c06048c9ca8c0d27620454563817f0da6260405481b506da092c1a28f148067127c2948fc7258a03bc0768549004a024401940df8a46037c35f90f910761f9c44085030b860642091c18703fa2b2c2f481272402048a00ac009002a05220d7c7091e2106b69138035835a17ac01a81af0ab106b6101820d02c217ac01a81af041e250c0d681bf1155083e2f58035035e086c804420d835e025a101c115164a06be8fe80eb084e17ac00187eb035e00d449b81d101524c0414e817102c64ec422281cd084e103c2068007106603241c2800d0fae3edc5938d211072344c3058d1505ce46741dc8e1c835b16643d19041035907be00381ed883a0776213800281d717ac07541d58346000a0e8c5eb21e507262d787dc837f107440c41af8bd6109c001899b0347107445540eb884e000c20e88c5000d00d601a87d301d6114c81287110af6201c2f48fd70da24e2c449877682f7107400140358346247c08a8b2502c22ddc2f58b430b3203f42eb85db130206fc0d78b490f2a1e5c82081810e020f4c21e80ad20e222043d08675107e0eec2aa817b038e401c1c9853f0c6607542dd882f006a06442578526837f247c2f5898103460454592816116ee2d0c0568ff1089e40240b8812b01d604a4369817f1c1e3894714831f06324abc6fa8e010a0a4ec439941af822a2c940d6c97f015106963c785792589068e48f809683370da48f541918e0210f49d7416d93621d6c4d940538eb2014c9c5411785c6045a040c115010101c608a807080df4c5c037407d853a01f20a9c7050ddd053e015873c82931b5c0b64143803a074209ec34315ad049e0c5845e82474bec0e4411b87461ed208bcb190ff104263848fb4820721c441a41018d020fb207ac0a9216a2dd202bc11500ad03564ec811514ad031e3d091e0817b061488840af845608a43bb40ab80de188a053d3170c450286302872281030d54488407180e2256c1e7895c80f7057c2ae830e80e30f641f189f680770fac038402b805645c48cb868f00f6020401d802b0b5a45cc3cc917119be04545ba8a5316c22d94383861680f701ec040408783fe42a456c4081805645c48cb868f005616b48b98a1b010e020401d802b0b5a17c428e917119be0374415832b142e02a438381830f6217148554087805645c45088081005616b48b9879922e2465c9d880070d1e0d545168a1b01ba03dc4c086d306e21db2040c02b00c31e644eb403b805616b48b985f10a3a45c48cb8cdf0076045404080870d1e2d845b280dd10560184054408780760454015879922e2294a040c03b00f700ac8cb91710f3216b48b9807b022a17c428e868f16ee2d940468789022a4ec456380c92462260201dc02b22e200ec5084061893a166c2f081830dfe15b440d403b805616b48b9879922e2465c66f80810d1e275c50b8a1b132e166c06e814e8057018483e936d041e16ac015803b12ce04544d8403b805601849b685ab20fa081410785391f9a105401d811500ee25ac3158994807700ac030907d041e257c4ad83e50eba25a4030936d0aea409483e820f0056257c10289570ade10549d8882b07fa001c4ae8959258a0d1c99a89608057) (ReplayFast.packedGroup 6 0x8a48e2413f909a22ba092c0db05ce32841418d8081b7325c69e82771a8902f62b7857d037902b600a842722e24ec405691e91609025600885508117037c098842704124ec4003808b12e60782045c0110372037c2378267012a02f4344813f0bf2109c04581312762001c8698987001e00547d8822f024a000c05680db036a3bba0dcc0df08de082421381312762001c06081c8817b004406f8427012a022c09f826f08ba16cc09881b90482185426590d306ee17342e580bd20e906e606f8427027e082409893b10e5626242d9873103721df413c85d10182104213cc72b012a16cc39881b90c8e13ca137d3b112de04fc098894e833f004409880d3033d036e13380db083a099c8638a2a832f4ec4881405984de161c2bb872d00562d0c0cb90250ea210a48528abf07f20fec1fe80590022161c36f80070b0215f40078fb10c02195401f82ab06d909be1d58a331f46261c137427587a20fa45a5426f84de05c2139c2e705d63512138c6c707a20f841f389a084df06ac1d44269a55e2dc2132cfb71fe2464a130c241037606140c591928123024413083a10e3d098674883ad1c69031e13087df018d09866e98dd50712372a048c0911bc1097e35390350b4a01ba12ac253183631ec1cb8c6284a7094c3e08c2884a70e241d18c6c849309245dc40b390ce02cc123425184a2360c1cb8d7684a30e241d18d7c8497316c5608be684930b2460a40b3874a0e6405942479196210a122ccfb1f5205c211fc571146d08de11b8f4507123cfa11bc3a3072e3ce211ac2fd052231e2109cbbd18220b6c61d411b8c6a226439c801f02360e943dc41e184260782113c3991d21045e11382350716045c6fb4235912e3552113c85905960b5c1c58d66843f2144113838b043d086610c82351ef60e647c8423584320e941c58f82844f3d5c6bd82c91e79087e42c8dfe843338ac70a838d1c3907e662a8bc4835b378c6f782d71a25066e78482d71a9d06566088c2505963052089c113072a0e848c782d11e71044e3fa82d11bf60e246fc41039dc23c141c68eec816745947aa409d90c624b201fcb2d16a1007e0818d651db1007601f92b4801f066c4748427229200b4112822b001e11d4519801f2762007200fc61f0c1a3f7c83786f8801f4ec40038229044a21cc007801d815a228a007d3b1001e007400f402d816600b452180af018a2ce2016c0b3015e2ce40168cdf165500b601680af167227f47e6851d0b424ec400381c3035a266c0fc8937019201cc45980dd022648f2016c9fd2762001c0d6899b03f224dc064809d16822ccc01685d9032a110457941f9815e05e459c41ad815e45c459c409d813a47a459240af813a2c948f48b410eb62cfc98080af13f902ce592809d822a27f200ac209084e005423e4085a2ae08fc0238310802b4ec40038427002a02741b4820906e6005c05988d3010902ce09881c8810b00440d08427036e27f4059898702d63e8c5774017802e021400981b6813b00540d08209045202740d68095010a022c00893b1018208a45d789fd01664c043bd868903f106b621382090e7e4ec406081a9017e06dc3e585a724221dea06fc20923d5027610493b106d22d5c0498013013a194413286050ef100568cb8b38802700440098014813b0ab497282a480db05f466f8a170b3a12642df8a2b0df616ac04e401181be24040d680110b4245cc03641ad81be087c2f688fe803f05e406b40118022007c452811511d64ec405991e911fe236c06b822681bf086406f8481231a06b206fc0df00da14cc43e423382ca1f4206fc219090246347fd80df26a606b60d688a4846311ac001422780da120424287668433229408a88ea815713b42f840a7814e02aa0e2c8e9033704544514125a762066c092836f0389066e0e287150c22062c12c81990796066c23a936320fd066e9d8812506e20712092c1c5024a0d941b48259012621ac3e782ab0cf22d12092c18b038a169c2a186e90e2a18440cd8219044e4ec4839922722e208240d090dd20fe0494098823107964d8c1e642318da6336c1188b6715122e745858b8901c2298a118ca6f146a2e72113c5a70a860ad48cb8b430e2a47fc32f87508433109c0c582270cc20862113c7150ea20ad4111c02b168507160e287150316169c2a1822319b6096432d819b1846089c39785e700564c92113c5e700561bd49924223838a062c10cc71503a30f341fc83ca838b1c540e2818b0b4e150c9d887cf03a20f341e582192222162411184a9080a185430985a70a8621cc43b84ef0ab605a482b42198e2a062c2a185a703a20f2c1e68007080a321a0e8c71519b6096411a8c5f14dd07160c581c48343109c0d0818b20e617ac0e880b3160a1c2c12788a50c7a089c45693471fc9074683993b10bd64bdc0e880ad1609084e10982e705ca34e2109cd2705d63902048c0911ba9068621384431382086421384430bd608c497b862f13060a741098369034227f44eb896502ca278437084b0846308642f59073160908662139073276217ac05980ad25ee0742107c353122108361cb8e348407080c16c82e71cf1080e71882e11c8107e606d8c06838b169c0e241f38182174a0eac54301a649e20e4c78722da22120e2c16b24dd06d60da89f707d228220dac3d107ba27fa0d7c39321fe22d20c7c1f909ae)) (q (ReplayFast.packedGroup 6 0x2daa052c70b00c22844039828f0066294c05286f50b4a063a052c9af14222c945b588f308822c02039c0611422029437080730dea01d401981a314a5029603a824f014901ce5a185eb00e5068e0308a1103862c945b580750b1a068c42f40ed96ea1d6c03a4061851e01843af80ec80c30a3c3af806103d90a16161828485070b0c14140d78586035a0a2c2c302890216161808483e70b0c0f942fd85861232029c2c300a50bee161892685ef0b0c19142f185861f3a170c2c3214506a616181a885b70b0c8b142d18586406a160c2c322290afe1618630857b0b0c41142bb85861f5a15cc2c30fd90ad616183b285530b0c1a8429b85864a8a14cc2c311c10a5e1618a4885270b0c9b2428d8586107a145c2c319c50a1e16188f084870b0c98f40c18586030211cc2c3096d08ce1619236840f0b0c92541ff858630c20ecc2c32215071616190de837f0b0c8ab41798586158a0b1c2c30d59001e184800682ab0bfc00341198472001a07cc2c3202903d617d800681e30bf400340dd85860afa04bc2c30485021e161836c81030b0c160407580da07b4039c0ed00c30184147807301fa077c2b2852b16ca337c5b08a110386021c5804073838a1d7421c832b10fa14742d581150056337c2958a1714360374823878900ea27840c8873d268e04fa030c28f00e61d7419580f9011a045403080970b2621f428e80fd00561cf439f86e1005a0f8c0b28cdf142e119411987950f2e410429586b70fce19d43fd8a1b000e154c24e8081082e16e433984fe80e700ac5088a5301e201cc458802b14221e6404b80f502c617640eb81190f4503d62a581c10e7a1cfc3708641038e20b415e80f5089e48ca08cca110656209c562802c80e701cc3cc89ae80e72844078828f00e6337c5b040738b5601cc8b98b6480e701cc0b185930a7e148424e811901521c2c39686e1038e20a440a902d0b2904662ef8701030240f442a40f1811a03c407ccfcd00561bd49c0918c81e30a3c19587991f9a025c29a8b610a562d9403980f9023203c44074119893a167c7e6851d0b2a130439084870c5903e63ca80f18fce07fc58040ed80da07b4076868f051e03c40aa8a5281e304543ae89d713320caa076c28f0d1e4dbc1e1808d06561d748cb8a11135e25f4016408d943e04545b5406d83da00ee036817922e2337c01d89c9121226e404685a122e6220c4dd896d0386021c4c7408da2e203b40368077007603c48b9808d137503c6036917101da01dc0bc803b19be15cc04689bb0a563f6c2fb820709b24ec47f180f124560f6c869408d80da4ec4003808d018b1074016408d82f245c401d890919be26e4290806d0bb24ec400380c9139203144b681c3011a421a01dc0ed19be01b49d8800701f200ec016817d0192058420e81bf0d561e8c2808b8280774ec4003806d01f203240768cdf22e200b40b0841d037e1e8c41381190b42220c52c803b14cd04669d88007005a1074015807702e22b146eb820714cd03e6076806d02f2254c07c80c5122d03e64a886fd19be251c2cd93b1000e05f40168161083a0fac4be8307127a0a743ca85b70b4241b48b9894881db01b40bc80ed12a63f7c10389170386337c4a3864b129212748b889090b3a026c9d88007005a107408c861b03b20a742db92f701f202a208cc9090f3e33f4566893281db21f428e8fdf040e192c8b8806d2762001c0158119139225b44dd808d005a1e7c07684cb053904660368cdf0c963f7c103887d0a3a4ec400380c901360a1c039828b005a107408c834914790a2e9d8800702fa21543cb87a1037e00b2143d3b1000e2e1452c8b7b011a00b43cf81be81370584016406d82f228b4143891110fa14749a989d722e22594015864b19be286c50b806d01ba026c42b92d6850f05e451580c519be285c8b8846512ca167c48889d70932286c8b9852b09b215cc28a80d9167607047e283eb00590a168518027016d07b649a93b1000e00b40f68a24850740541c280411579035e1ed80d703de02d420742819a5a0b8469c427d84fa0b7c1638c9884ff35c41698f3284fb326c1698cd284f7109c9d884a684f300e472042378d8a00e472083a1077d078606981e0840708dc75f8ecb071a3b020d6c2cf04a1044e089838b035907561018e9b1c6e0b74737401180220752077c01101dd028e00880a284ef0044351420b8022082a0fdc01103f50626008818884e700449a641438022050a137c011098509b6008903e829300440a4426b8022436212ec01107dd095e00885088483004412b422980220ae2104c011108107d6008867c83df00445d741e1802207d20dcc0110cfd06d600890e6827f00447f24125802241aa06fc0111f61022e0088620804b00440124015802a0da406f4015811645c409289df22e24ec40f78014824b005421393b104120dcc0d080db87220ea43be83a6815b0fec1fc877481174ec4003808b045e0052045c0112762001c04580ad041216cc34981b71fe6099c12e81bd030a430c09f84270e9604942c080bd10663e8c0078015064615446bc80db070e0b4c7604125837206d4022812505d63bc475d8277199506e617381b919de09ac66841b9850609b478f41b5802206e40f082771de209cc16a81b51d8107860088ebb05d60b5406d81b51d6106e60088ccb05d60b5406d8cc3036b) (ReplayFast.packedGroup 6 0x58c20083f919ce150c15e85710aee066413940ff812a0b44146802d02f2192411286a50242045c07f86dd02c6100412c813d19ce150c09782bc827b1924352809502f200b41688121022e1b7411280ff051a058c12c8295078a1004398856f025f15c4139412182420fec096d02900c104861fd809502061924112842700de0bc489a80ef00c1040e11c800b07fe0fec2518081057a44d2054c095005a0f54054882b00c103fe352809505a200b40bc8649022e058c1fc878301b60af467340db82f21b743248239001a0fe40b1878305060a3402082ad05a21c9434081d10afa16140c98427057a05dc0bf40d9822a0f3c504409d942600d45b9409585a21ce442881f9013a02540f9409d97861eec63b40958e72100c168885080a7114c029405187ca0f545a38035140500be08a83e507c6259a008c013071a079c4f5802b125a05c4017801120120084037401193d600ac0f38013071a00bc0e6801104a6086c028814110fe4582028c9eb0056086c49681e700260e340178359002207344f5802b125a094c028815f007e036c1218b4280a30e340078b5f033613e40948ecb009a0fec06c402f842a3912008c1e7125a094c4f5800f12320df40b8931115720a14962801109ca138481a825f020615d456480fa8027079c49688ab002600bc028809d025e38ca028c051012a00bc00988ab03ce27ac015892d007e2d741fd8e33053209343de40db834a1caa04ac1e7002624b40d88e32805f079c4f5820d03ce004c017813b1c6500be00981e713d624b4719802b02a5004e0f3802f002608344f54013812a00bc00988ab125a057c1428f81018213d204ac02f03ce27ac106802f03ce22ac04a815f1f0204d47194095915627ac12980da805f079c0098103198a22ac772825313d617ec04a80ff123200bc70980db87f6100c06d4051884e27aa017c28909de3b7c319802f0976123c406878100a236b415c8e3281ff00fc5ae8299028d02560f38013020633142fd81110129027617087cb06b202d435384ef1c2502564f584270d1d004e0968253125a22ac009812103ce02546628dad02ca03fc0ee89eb005611dc238870f27260272096c0950282079c719409593d6094c49688ab0026079c01f8b5d080621fa009c00f025a04dc00984e103060252096c2e10f960d6427586a6824322ac096891902420712096c1e7025a17ec45581fb053204f2096c8ab03ce27ac096820d100507ee0fd812d041e24640e2420f93d63e040af820d88ee38ca0fdc03f09da384a0f3c8ab03970e241d1825313d6072c0f385fb05ba0b147c18f3f080618020f3c9eb07120e8c0ee84771d0907760af873a83970e241d1825302ca06b41748f3f05ee3e0a0d7c1af07460e2463741af98560e3460c416584a205920d2c639001e08fc248902704da07d4045872d1f52196c923827082bf24b45198255034a06bc015800f02be2d0c12284910cae09aa0afc639001e3fbc630808b02be1a5c86441af911600ac00787171686021c2f38fb31fde06e4813869707fa1d520d2c1a51ef21c8438e83891e0d0696395815f946600ac5a185e711161054496815f04aa0bdc233812714262d143bb8b731696295421d88a6834731f41cb8c1c83434a5449c81ba831f464c3be939a830705642e9417f805a404c0bf830f1bba37446888dd91b9a0d046e7417f822a00cc4eb4177805608548ff806082cb350c1c68d4e82a706c410d414b824a1d42095ce91041a39f2093c1ed0ec20caa084c1150b8103ee0158269006607b452c851f14b5031e5f98be1072a2ff202bc21d00720bbc303828b043a00b401c83ff018d00ce02b882b08b200ca02bc0a90db61164084805720520fe4248800f024e432438385b3005a0f3c08a841513020ec450d86c90d9606d409f90910e75015e02b80fa824f1054016843108b201cc093843720821fec8aa83471301049e0848021022a287a084c0fb0ec20a9a080d0c90d921b2c09f8db681f700ac49840ed81f6052a073c73709ed0396038895f13f20f4c50140d9839a07ea062c061018a039407380d90da21c4485240e78fa60182072c0610fa604ac25040db904a0afa062c4d90a5a03a40d281cb0189036607280e70d3a03162f4838f015f08940128095009e13ca052c243271501ce03989c9127e47a44d740738e8a0182036c415082e2232030c03300da17ac0398a2d00c20a740528b0503ba02bc00a8911244e275c0d080a9087e4bb450d81830e0222ac20a80c501b2278413d83d1041e08bc06d8ecf08ea3ba206cc0990a520402062c91125da286c2ea8a171092149441d817719fa22040e085c703ce1d3406c86b91185029603989fd006601b40d080a900e625940c08061053a28b438085eb07a605945828427014a000c4eb843f035e4aea052c5e912ca05940d080a907a606042ea88a3088a0734213891f081a20cc48892df070a12cc7ff815d142e1b840bf80df0e850186019806d00e6228c2f58061160901ce45580c5006601b42f58003084e00ca030c5430dea169411f892302a60424135403380c22c94508828f00e602a438080750066294c0e18183108a10fc3ad87a90f562dd43d087e9014a2dac2c68ff5024e333a052c55d0dea057c39e8415114d01ce030828f01da01845928a1100e626bc03a8033014a294c21688f30042))) (q (q (ReplayFast.packedGroup 6 0x6940d981af007a03b40d1802d08320e2c70984010dba139430e86f881db04dc04982a50cb61ce431d81a3001e03b437c82730aae07a2076c02b0de22d140cf403d8126003c00b803d03de082c96080ec835f085447641a58e7218ec0158139026a2d0c5a28c611f66069403786c4834b003c8658017007a07bc00e41a38a864b320cfc977102205c200ec155033a179c007801d22d24b148158276833b179c2c285830af2127c96a875082b7056c0c9c3f921ea40920c1c02b0ad200b40af816d061602720b6c16d135905ce2bd80f082c7221c49282e0802700b4015801282ab16c42d18170812300b4015821b012104ae0178a1307d6257a06cc0d914260f5450140f981f2210a08cc1af02a9004e10a812b023239141c481af0025057e016802b042a02420aac1a318c904ee0dd813b2041049e3e5800f043a0b8409a819e82330e8c1c681da81f303e46be838b1b0503e61d283991aed02ee25e8a98816302ec058826281e3100c0f940d78b66064203dc11500f60daa035c1c71f9e01aa068c5870aea0bec17081ba814709a425d8062813f1d5481286970249026606f873e80ff08340fc4071824e0e0a033c06707c20f941e78a7c80cf09d454183d514f1015601580d1009e17dc09a8802809f3fe42ba871102a645cc41b8446808f343468782c71a1500de15187308033054c00785ab0e0e1cc484890c918c21a5c051400583ce0d3c16f82e5182500062a18005053a006401b800126b60462000c037008e013c09a80010056088410d4001806e03c400c800102be3002000c037009e04d407888d9008e2d3c02a806705aa3f640004067806e2d3c46c8019000a150c0039013191e31dc6488bb117de12f40ce89b480ab00142a18007202632045d48905190612f44da404f8032150c00390130b9a13c405e80370a86152409c928f006e03c40238019000a02f42a180711fb2064a01bc543000e404c0f88019803215bc1998ff70ade00da00cc019168605542bd856f00fd00660028543044a15ec2b7926b00921cc447b400580aa00142378201220a19140aa80f9009e11dc2bd856f05261ce4397802b0a86001c80982250b9a151c5a1926b036a006427940578282200a02ac067000a02642378057180215bc8308003176a2f845cf805517fd0266882800480cf00140aa822500ce011c09a80d708ea200a033c00502aa027c02b800502aa19142a180072026151c2bd856f0002019c37c807f85261cc2033c35b05a62f2c03f8bb280af00141038154800b150c2a492ab0e7e019c02b8543000e404c2a385490af615f407a800507fe0fe41c28001079a0b5c1488bcb17660a3403fc54d179d019e02b8543000e404c2a385490af615f403f823b070a1cfc0e882911181015e2e68543000e404c27b82250b9e011c078802700ae0264002841105da02d414b80668133009c02b8c0111b2150c00390130af615f46478c7717de31a411d8c911762192425e819d046a0f2c04c8c3682bf05e43a04057955603c2002c02b26b6015c6008477000902661db89a2804b1cdc07a4007800e009439b86da804b009444640898af215bc29b925a804b1cdc003c2250a8615242bc856f000e14dc29a88ab02be011c88282d110620a2c31f84d301122aac04c802502e602d40008163053a086c063416384760b2c125415f915608942e685470af215bc27b8233037e010426986af037104669208740800f17342bc856f09e213cc26784cd03fe001a038c29d135604544b1404f8a86046411e804f009601c414e81830a86151c2bd856f0df21cc414f809508f901c602580bd0a862e7c5ff8be1033a01c4601839d005901c6016830f022a00cc038900912ad031e063910502bd031e5f98163005a009c0638be107fe0eb401c8c0b0e7230220b1c1a502c61f8c000416382c6300a0d2c1a502bf0bd401c8c08824f049c169815e83cf079c1a740b38166219c12381fb05923d641c58f6683f702cc0fd8d82841f084c12482cf058a2f02106cadd05920b7c7a441fb8166210c1c58d7c83f32b741638d5c827b358409e8d8a82cb05941288d4483cf2efc16c8bb683bb224438e87211e0d076e76d8c19002507167a581db1ed906a61a38944834b30245f982e71805049e0938d7e83373a1c72e82d31a5d064e01c923e81cf030404f80e6830730145f0854d181505fe7318e97059a38f2033c57d0af21524033417780723aaa0b1c2cd17e5057e7608d5705ca3d020a9c02b0e7d05260609208825f04bc16f82d304fe1c84795412f825e35a41638d56825f04bc390813d858e35c2097c7211ac1049e6ab82cd1a8903ae40480dd001a03aa01ec03d008a06da04fc09f03510216042825a824311a400140d987ca036208bc459024d040e04088aa81ff08ac36e808a81b7003c0a4402380460092033c067004902a646a80a91d820b9c7a140a9859a0b54778409581fe0b4401681790e72025405480c1043d02a604a85d10b96173405486ed0e720a34324822502c60ffc06d825904e50256054873901fe0254168828d02f2040c0b1840107fe036c3858b3b052a1cc2081c02d043e040c20185d318d60e2c5f8410398d20e2c5f740a981fe0254168802d005610540bc86e10e72045c10f81030152109c06c806f16e602745098a5505e2070c9d48b6c822f0a3432482250dba) (ReplayFast.packedGroup 6 0x109c00a802d1056114c033801d2361007e0098033005a1cec01f811904aa1802008c427002600cc00f81b3002200ac0d785e9005e0c940b882850eee008401e402f8026007c019802b035e06cc01680ad08321ecc09684630256058401a401f802200cc0168739003e011401383252622104c08c8132803f1ce4008802d00564d0c496815f157e02440968169023a1f4c2b4818323c900460198013041e2264131802d0056109c08d873902e2004400f802107f2056c38e802f02da2a6c5bc809d00ca11040d340138026109c024804d00a200cc03085672692029a028c04d0066004c0248623084e00b401580151686159c08b805101390136015804d002a109c08b8033002601243118b4505f1015e1fc9193204a05742ba81ba809b00cc0098049084e00ac10a84608093013421380130056015c0e6805900ee086c024407780ae07dc03040598bd20bcc142818d1df9015e0268427002600cc016802b042a00e413c86c500920e241928e82809b109c01580151686109c02681f71005013641584270bce00540098033005a00ac8eb804d050a1cec098801721861d4481b805700ce1b1202bc131084e00cc0d282aa809b004c024c033046e00b2009c427005601245a185e700261ce4026800f005a2d14037805900ae0fe41fe880304aa072c7f79027012601dc9c185b1033a06e40a084d480ef00ac5a181171f6607745ba4057801e1acc04f404980261ce40168015047e00441fc812c8027018439c804d001e004c39590c918c2012434b86d103ea4b1420084908027004c401404f8056045c50840138bce1ce4019800f005a1acc3578125204a004c02783f90405013e01683f904aa04cc0d640138d5e003c35981250ea24094026802b0bce1ce4019802d18362d140fb83fd07f22afc0998059002621fc962879d02ca4b540498eed1dd6055405185fe809b109c043403b806643440b58174806f0b44882873a80671b6c01983fb0bce05cc8124033884e0fec09682228063045c03b8a108037053c015873f0de6003c01b803b10fa16ac00d802b0bc61a6c29c8033085e0374018403b90fa13b40a94037806e21f4015803b09da0c341688742807721f401b801b028900de01b801b1fbe015c43e4037805620cc00785ab010a0c440c880de8067064409f4031800a0bda00dc04f007500562d9801b009a00c40c581a10162005401586f50e72109c01983ff07f2098c19f81e517b100ce00d8427009a1bd42d980310316262438586db03a210bc047813a806302c400a804d003616cc3be919307fe0fe40068185205248d437a8739084e00cc36d813b005a00ac3d98419006200dc0b38108816302c400a804d024607f40c740b18036109c02687390dea005407681870b6600b401580330e1626240e8844f0db6099404783ff085e02c432682fb0235023e4bb91be8067109c39c91930db60ffc21782bb04c50056026801b0b66003c0168033002a01842f38707234640a43a883fd07f6318437a873902021b6c815828d010e152413190d10159012e1318e1303660b6c1c481948067109c019804b26920182025c04d0e721bd400d802b0b66193494a8217037a055c86886db085e221a019c6db009a006c49c802d084e10bc15487db036200b43ed873902c500c6019803101a900de50a8a03087e273a00dc5b3005a012c01b824f1f521cac49187050e3206ec15182a1125a0ffc1c2801b0db6034408d4037809600dc04786db005a1efc39c80ad0259023e01b804b005a216c2c386db012a1ce4056902500c100de213804b01ae16cc015808f006e216c4d38c010b02061c14f86db042e04d439c80f1022500de2d980370e0e0182047d37b0abd012e025804d8b6636dc030404b809616cc37a8739024e19c402586f50b66049c39c80d7001e04fc26d84f70c8e01349af91692431012e06b800f026e15ec2bf808f036a1c9437a813f055e012c0d541b5826e1c1406b800f04d5023e09b870501ae003c047826b0afe15ec00786f5027e06ae0ba815910d904de9af85b30e5a191c06b800f231a04fc39c81ab21a2009c022825702b206d47e0842703ce04dc85041e7a38e21b20dac09303624b1426d876509e106ae2d9872d0e724d7c323802b0356024c96841aba6be16cc3968647231a25dc0da81ab0db61ce404a8263056219420dac9771fe61b6c04a86508087145402181b483c71bc437b808a83c3150c0a441db808e36cc1698db8827b04f454b8ae0817f02fc0ed82df05a639620edc6e31cdd02fe36c8d2c816b2ed45fd82df1805001e05f800b0ba6067c003853d0169071e0e38e9b1cf20b7c69c41c7838e0bac14041c79cde0b8c698419f89c613a43ce877b000e434a05ac0b5212d0106020823281df03bc0cf8de107163a120cfc38d074a374a05dc629017505ae025826280ef059c03b40f981f2219c16b821882d3003c1fc81e081df39f41138dd481db16cc0c381a0806b257c01a89ac807b00b40158569013a0fac02881e302d9007601587930db61ce431d802b007a03b41318b43168a31847d980a70b62044c07787550ea20ff4312801c8227188c31d802d04c2044c7c040ef801e03bc2ab816902d6036c0a0822881df1ce400786f9226a0f5c077853107fa0072076c6db0c76068c078403d8db618ec0d180f10db61ce431d81a30056)) (q (ReplayFast.packedGroup 6 0x23e4000400b80c602145b04007806a00ac25d803a8007021410a80728003021402a8b431156009c02580430d5e003c0928751002a0004001800705fa078c0208661055a021402a8b430096009c357800f024a1d4400388ab0002000c02182d105e2005440181170116031410a8020800f021402a8b431156003c021800b1006119c0008003010e339c00385d1038205e400a86e1003e045c508808b056e005c06191d7023e004403590cb003a26a4070896a802f021402a8b4311560004001804b0016010c01386af001e200c09280170ea10086032872100b1005e050873700f1002e02a8001000600544558013022e022c023812e800f00a4000c085002a01545a1804b004e1abc00781250ea2409445585e700260304010806903c21f8c04085490016000400280871006022400b83770282045c508816f0106074c5da4001810a01545a188ab004e1abc025800f024a02040058751204a101c10480c100d21f8c2f38021002a025c0cf8001000e0ab479d8076802b021402a8b430096009c357800f024a409445585e718c2008c2a381491156004c00180470526005402b8067257d00560428055168622ac01386af0086318400780030466002402580ff1f6600a4508826f00290156455801300aa018400790292192038c01380df00863184330801f1056016c20380c116760d2a02dc0850e2e000c1038737037e0104168826701ae085402c805b05a60194688807b01c9022e5ba8085a3d20182041cbb305ca2f8a03fc6af0006065c0818005009a247203ec7e30005016e7308e47017632c2006c00d00b501de00680b480e7003405f4071801a04f2002c00d000901be00681c480db003403f4067801a0482032c00d03350166006874680af00341184055801a20ca029c00d020901460068310809f003418a404d801a31ca025c00d1d8d0126006825a808f00348864045801a2f1a021c00d0e7900fe0068d86807b00347a4403b801a3daa01cc00d18ad00d60068f6c806700346c44031801a3272017c00d19e900b60068d6a805700346704029801a1042012c00d19ad008e0068098803b1dc46d0401781260aaa008c0d3230215e4105400380c247a400688ab0022096c18684ed1056005c00e800d000600b40bd841714210076006801b0bf201bc4c64017801a00a4008830d04b613b4455856500390046016800d1156179c0158011056600bc0078023002e0724006806701260094409402f801a01c405481310049008e0118086804b034c06781b7017a036c0ac86008047003401240119156200c00688ab004600ac0088017001e00bc0988139023e139c277817f002600c48648833010e010c43d826900da00b2018c06f1cba0b3471a402b801a4e2c0118217001a008c00788ab042a00ac2d9825d010d00ae00688ab026a005c011802d00e200340bd80d88047003400b88ab00360154401919700de01c200bc00d056622ac0438017004600ba00bc2b300564db400b91fa8057003445582b3005622ec189402b8aee003c01585771156021c2288198805f00340e440258b66097200bc00d1156021c0c582b3001e005c12c8025062600ae06f845102a1009600680870047034c12040179156021c15980930e26003c0128135019e034c0db80170045009600688ab010e1c4c159809305560c4c3578c61001a021c0c583cb01260aac012873c805300349c54027801a1cfa012c63b01fd007e00680a4802b007c2f38025004e085c06380b70582200c00e87e30029009e0e6808300524b1415a4025801a029400f82170bce003440180b5001a200c05f82f7038d007e00680250b5a2a842f8873f09da00340a7873f0c82007c006873f0bce45cc00681151006106c07b82f7008e076c06481a91219009600685e7004a009c0ef82110aca418494d873f0ade052440184ed017d00a600684530afa15ec143909e804f00340128019022a20ac0a780a50dc208444b58a55148a41bc1ef8181124201f2012c00d022a086c0298a5300e607b40be81c3004a03242eb85990136075c84588530f46041c8844025863647a44878115122100860ec86610285007e00d81a2803b085c0068a7e802b003410b81d48027003400140119026003603086db002a004444582070e7208cc0069105002600cc0168193016500560098011012a1cea009c42700c2004407a85e7003a0a4c012800126b608b4007802d0056105441581f7002a081c3228739013e1cac2b083f907fa004c15b8fef009e03bc81381410116052c26886cb065603ec3f287211c4d005600880f5006600b400a878511820a6c07580f8802b004407a8293004a4d6c019802b04ce0a4400a8215007200a40bb86c51caa3a9439080ba802b004400e8025002a04d40a084f8802b005400880f505264d6c0db832b02f21c0a00ec011100603d2009c02d005600c2008c6db001e0074008873b0d66027c0304011803a109c0088015002600cc016802b0e7206cc13187b308c6007c2bd8543004e40948f2841902ce1ff200fc03300261ce413181b30022003c016801f0ba210040e78e130716106402580cd00761d4c0c4401f8066004c39c8263036600742138011002a00b420980610bce20ac0ad9025016e019c02b809301a100760088013006600b41fc83fd003e1ce40d98263015a009c02580cf00c2) (q (ReplayFast.packedGroup 4 0x4d842b780228007001c0018005009d000e007800305ea039c001c0010036001c01b80010bd6000c13e805119be002c00684e900da12f40048070801b0004007806100220052001c003000f006407e801c8007000c01384ef0026001c013807d0005001e013800309da000c01386a10bd60034003867b0cf200267d98074800f003401385f10b5216ac3414003804e005c00f8009029a001c0148003040a004a001c04920260bc47e68002800f002400f80070042002a003c06f000e00ac25d803105920092015c03f059200f2014c0210011005e00b800880434ccc009401f80120a640a380178a72004a004c01900a6009c14c801900a6005c0108027003e137c00985e30a6a14ac02480730bde00a432285d3017207ac07980cb00ba002402f8097055a1c9492b4029829e004a010c0390216011200bc02b00620d540648016803f007c0108035021a00b2010c111021600ca00fc02b005e043c018400d89a2003400540058092013400282f68033007c007c001001e0f0c010400f80c2000400c800f0a96054c0a7804b0d5e00a437c83d7029500a626c853901d2179c2fb936d0ade15cc2ba8b3b123a082c7ed9025080e073c0698129015e0122011c08515850086042808c803f0214347401d810a200a00bc0851421005604285648023) (ReplayFast.packedGroup 0 0x22ac01380010082001c03f4001804e0004001800f09da139c05585f7002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30449 : (runProg 6 (evenMask 217) (s30449,get4 s30449 0) p30449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,(R (R Z5126 u78 78) u90 90),Z810,Z810⟩,⟨(R u93 Z1498 93),(R (R Z6256 u16 16) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2499 49),Z7224,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z166,Z3880,Z166,Z166⟩,⟨Z1002,(R (R Z5378 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6574,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2674,(R Z7348 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z356,(R (R Z4712 u56 56) u120 120),Z356,Z356⟩,⟨Z1135,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1135,Z1135⟩,⟨Z2018,Z6869,Z2018,Z2018⟩,⟨(R u43 Z3018 43),Z7459,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4957,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1292 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2237 107),(R Z6997 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3359,Z7725,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5180 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u29 29) u62 62),Z6316,(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u113 Z2521 113),Z7262,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z191,(R Z4172 u78 78),Z191,Z191⟩,⟨Z1031,(R Z5426 u87 87),Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z6727,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),(R Z7377 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z4801,Z383,Z383⟩,⟨Z1154,(R Z5611 u90 90),Z1154,Z1154⟩,⟨Z2056,Z6909,Z2056,Z2056⟩,⟨(R u64 Z3070 64),Z7531,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4992,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1321,Z5972,Z1321,Z1321⟩,⟨(R u107 Z2269 107),(R (R Z7058 u16 16) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u90 90),(R Z5237 u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1592,Z6414,Z1592,Z1592⟩,⟨(R u113 Z2553 113),(R Z7303 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4368,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),Z5451,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R Z6777 u16 16),Z1859,Z1859⟩,⟨(R Z2809 u56 56),(R Z7413 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z399,Z4848,Z399,Z399⟩,⟨Z1173,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1173,Z1173⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6934,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7588 u92 92),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z618,Z5044,Z618,Z618⟩,⟨Z1397,Z6056,Z1397,Z1397⟩,⟨(R u45 Z2308 45),Z7138,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u87 87),Z5302,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1630,Z6486,Z1630,Z1630⟩,⟨(R u113 Z2614 113),(R Z7325 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,(R (R Z4499 u56 56) u120 120),Z320,Z320⟩,⟨Z1110,Z5498,Z1110,Z1110⟩,⟨(R u102 Z1973 102),Z6820,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2946,Z7438,Z2946,Z2946⟩⟩,⟨⟨Z471,(R Z4914 u78 78),Z471,Z471⟩,⟨(R Z1227 u56 56),(R (R Z5757 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2206 u110 110),Z6966,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u64 Z3283 64),(R Z7647 u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5084 u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1424,(R Z6170 u16 16),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,(R Z5135 u78 78),Z820,Z820⟩,⟨(R u93 Z1509 93),(R Z6278 u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2508 113),Z7229,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,(R (R Z4036 u56 56) u120 120),Z177,Z177⟩,⟨Z1006,(R (R Z5399 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1745,Z6590,Z1745,Z1745⟩,⟨(R Z2679 u120 120),(R (R Z7354 u16 16) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z363,(R (R Z4747 u56 56) u120 120),Z363,Z363⟩,⟨Z1140,(R Z5574 u87 87),Z1140,Z1140⟩,⟨Z2026,(R Z6885 u16 16),Z2026,Z2026⟩,⟨(R u107 Z3033 107),Z7484,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4963,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1309,(R (R Z5843 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u107 Z2241 107),Z7003,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3392,(R Z7736 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1554 93) 126),Z6342,(R u126 (R u93 Z1554 93) 126),(R u126 (R u93 Z1554 93) 126)⟩,⟨(R u49 Z2525 49),Z7280,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4192,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,(R Z5431 u90 90),Z1038,Z1038⟩,⟨(R u107 Z1830 107),(R Z6748 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7383 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z387,(R (R Z4809 u56 56) u120 120),Z387,Z387⟩,⟨Z1158,(R Z5616 u90 90),Z1158,Z1158⟩,⟨(R u102 Z2076 102),(R Z6918 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z3099 u128 128),Z7567,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z5014,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1325,Z5994,Z1325,Z1325⟩,⟨(R u107 Z2273 107),(R Z7063 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z5254 u56 56) u120 120),Z936,Z936⟩,⟨Z1604,Z6426,Z1604,Z1604⟩,⟨(R u113 Z2557 113),(R Z7308 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,(R (R (R Z4408 u56 56) u87 87) u120 120),Z261,Z261⟩,⟨Z1098,Z5470,Z1098,Z1098⟩,⟨Z1879,Z6784,Z1879,Z1879⟩,⟨Z2827,Z7419,Z2827,Z2827⟩⟩,⟨⟨Z403,(R (R Z4885 u56 56) u120 120),Z403,Z403⟩,⟨Z1204,(R (R Z5668 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6938,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3220 64),Z7598,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5053 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1409 u92 92),Z6068,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2312 45),Z7149,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3845,Z141,Z141⟩,⟨Z990,(R (R Z5309 u56 56) u120 120),Z990,Z990⟩,⟨(R u64 Z1638 64),Z6518,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2628,(R Z7330 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z333,(R (R Z4574 u56 56) u120 120),Z333,Z333⟩,⟨Z1114,(R (R Z5503 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u102 Z1981 102),Z6833,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2970,(R Z7445 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z489,(R Z4920 u78 78),Z489,Z489⟩,⟨Z1244,Z5774,Z1244,Z1244⟩,⟨(R u43 Z2214 43),(R Z6972 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3320,Z7652,Z3320,Z3320⟩⟩,⟨⟨Z750,(R (R Z5089 u78 78) u90 90),Z750,Z750⟩,⟨Z1428,(R Z6194 u92 92),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7192 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R u93 Z1517 93) u125 125),Z6300,(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u113 Z2512 113),Z7236,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z4100,Z182,Z182⟩,⟨Z1016,(R (R Z5408 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1755,Z6674,Z1755,Z1755⟩,⟨(R u49 Z2692 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z372,(R (R (R Z4764 u56 56) u78 78) u120 120),Z372,Z372⟩,⟨Z1145,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1145,Z1145⟩,⟨Z2041,(R Z6901 u16 16),Z2041,Z2041⟩,⟨(R u107 Z3042 107),Z7504,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4976 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1313,(R (R Z5857 u56 56) u120 120),Z1313,Z1313⟩,⟨(R u43 Z2245 43),(R Z7037 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3399,(R Z7764 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,(R (R Z5204 u56 56) u120 120),Z904,Z904⟩,⟨Z1578,(R Z6364 u92 92),Z1578,Z1578⟩,⟨(R u49 Z2529 49),(R Z7295 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4238 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R Z5438 u90 90),Z1042,Z1042⟩,⟨Z1840,(R Z6766 u16 16),Z1840,Z1840⟩,⟨(R u126 Z2769 126),Z7398,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z391,(R Z4821 u87 87),Z391,Z391⟩,⟨Z1162,(R Z5638 u90 90),Z1162,Z1162⟩,⟨Z2082,(R Z6923 u16 16),Z2082,Z2082⟩,⟨(R (R Z3103 u92 92) u128 128),Z7571,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z602,Z5018,Z602,Z602⟩,⟨Z1333,Z6014,Z1333,Z1333⟩,⟨(R u107 Z2277 107),Z7086,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z958,Z5271,Z958,Z958⟩,⟨(R u93 Z1611 93),Z6442,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2586 49),(R Z7313 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4453 u56 56) u90 90) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1102,(R (R Z5477 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1886,Z6802,Z1886,Z1886⟩,⟨(R (R Z2836 u87 87) u120 120),Z7425,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4898 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1212,(R (R Z5694 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2177,Z6950,Z2177,Z2177⟩,⟨(R (R Z3258 u125 125) u128 128),Z7602,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5064 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,(R Z6108 u16 16),Z1415,Z1415⟩,⟨(R u109 Z2326 109),(R Z7176 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨Z994,(R Z5330 u87 87),Z994,Z994⟩,⟨Z1653,(R Z6534 u92 92),Z1653,Z1653⟩,⟨Z2652,(R Z7335 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4660 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1125,(R (R Z5516 u87 87) u90 90),Z1125,Z1125⟩,⟨(R (R u102 Z1990 102) u110 110),Z6848,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u126 Z2978 126),(R Z7449 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4939 u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2227 107),Z6977,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3325,Z7656,Z3325,Z3325⟩⟩,⟨⟨Z767,(R (R Z5109 u78 78) u87 87),Z767,Z767⟩,⟨Z1432,Z6220,Z1432,Z1432⟩,⟨(R (R Z2482 u110 110) u128 128),Z7200,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z828,(R Z5172 u78 78),Z828,Z828⟩,⟨Z1531,Z6308,Z1531,Z1531⟩,⟨(R u113 Z2516 113),(R Z7248 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z187,(R Z4144 u78 78),Z187,Z187⟩,⟨Z1022,(R (R Z5418 u87 87) u90 90),Z1022,Z1022⟩,⟨(R u102 Z1774 102),Z6718,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2713 113),(R Z7365 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4790,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1150,(R Z5589 u90 90),Z1150,Z1150⟩,⟨Z2047,Z6905,Z2047,Z2047⟩,⟨Z3056,(R Z7522 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z565,(R Z4985 u90 90),Z565,Z565⟩,⟨Z1317,(R (R Z5865 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u43 Z2249 43),(R Z7053 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3434,Z7777,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R Z5225 u87 87),Z921,Z921⟩,⟨Z1582,Z6402,Z1582,Z1582⟩,⟨(R u113 Z2549 113),(R Z7299 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4300 u56 56) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1067 u29 29),Z5444,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1849,(R Z6772 u16 16),Z1849,Z1849⟩,⟨Z2787,Z7406,Z2787,Z2787⟩⟩,⟨⟨Z395,(R Z4837 u90 90),Z395,Z395⟩,⟨Z1166,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1166,Z1166⟩,⟨(R u102 Z2090 102),(R Z6928 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u126 Z3202 126),(R Z7578 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z5025 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1365,Z6044,Z1365,Z1365⟩,⟨(R u45 Z2299 45),Z7109,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,(R (R Z5281 u56 56) u120 120),Z971,Z971⟩,⟨Z1625,Z6460,Z1625,Z1625⟩,⟨(R u113 Z2604 113),(R Z7320 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,(R Z4468 u90 90),Z300,Z300⟩,⟨Z1106,(R (R Z5490 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6810,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2898 49),Z7432,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4907 u78 78) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1222,Z5699,Z1222,Z1222⟩,⟨(R Z2202 u110 110),Z6962,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z3263 u125 125),Z7641,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z694 u16 16),(R Z5072 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1419,(R Z6132 u92 92),Z1419,Z1419⟩,⟨(R u45 Z2336 45),(R Z7181 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3547⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨Z998,Z5353,Z998,Z998⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6556 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2663,(R Z7339 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R Z351 u87 87),Z4690,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1131,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1131,Z1131⟩,⟨(R (R u102 Z1995 102) u110 110),Z6853,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R Z2996 u90 90),Z7455,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z512,(R (R Z4948 u56 56) u120 120),Z512,Z512⟩,⟨(R Z1275 u29 29),Z5787,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2232 107),Z6983,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3339,(R Z7692 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z775,(R (R Z5117 u78 78) u90 90),Z775,Z775⟩,⟨(R u93 Z1493 93),(R Z6244 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2486 u128 128),Z7216,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R Z5128 u78 78),Z811,Z811⟩,⟨(R u93 Z1500 93),(R Z6258 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u49 Z2505 49),Z7225,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z167,Z3881,Z167,Z167⟩,⟨Z1003,Z5379,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6582,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2675 u120 120),(R Z7349 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z357,(R (R Z4718 u56 56) u120 120),Z357,Z357⟩,⟨Z1137,(R Z5548 u87 87),Z1137,Z1137⟩,⟨Z2020,Z6870,Z2020,Z2020⟩,⟨Z3021,Z7464,Z3021,Z3021⟩⟩,⟨⟨(R u43 Z531 43),Z4960,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1293 93),(R (R Z5811 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2238 107),(R Z6999 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3372,Z7728,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1545 u62 62),Z6332,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨Z2522,Z7263,Z2522,Z2522⟩⟩,⟨⟨Z192,(R (R (R Z4174 u56 56) u78 78) u120 120),Z192,Z192⟩,⟨Z1034,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1034,Z1034⟩,⟨(R u107 Z1819 107),(R Z6732 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2731 u125 125),(R Z7378 u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z384,Z4803,Z384,Z384⟩,⟨Z1155,(R Z5612 u90 90),Z1155,Z1155⟩,⟨Z2058,Z6913,Z2058,Z2058⟩,⟨Z3076,Z7533,Z3076,Z3076⟩⟩,⟨⟨(R Z588 u16 16),Z4993,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1322,Z5978,Z1322,Z1322⟩,⟨(R u107 Z2270 107),(R Z7059 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R (R Z5243 u56 56) u90 90) u120 120),Z932,Z932⟩,⟨(R u93 Z1599 93),Z6416,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2554 113),(R Z7304 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,(R (R Z4372 u87 87) u90 90),Z247,Z247⟩,⟨Z1095,Z5453,Z1095,Z1095⟩,⟨Z1862,Z6780,Z1862,Z1862⟩,⟨(R Z2810 u56 56),Z7414,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z400,Z4861,Z400,Z400⟩,⟨Z1201,(R Z5651 u90 90),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6935,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7593 u92 92),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z5046,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1400,(R Z6062 u92 92),Z1400,Z1400⟩,⟨(R u45 Z2309 45),Z7139,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R Z5303 u56 56) u120 120),Z986,Z986⟩,⟨(R u64 Z1632 64),(R Z6494 u92 92),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2616 113),(R Z7326 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,(R (R Z4500 u56 56) u120 120),Z321,Z321⟩,⟨Z1111,(R (R Z5499 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u102 Z1975 102),Z6821,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2949,Z7440,Z2949,Z2949⟩⟩,⟨⟨Z472,(R Z4915 u78 78),Z472,Z472⟩,⟨Z1238,Z5758,Z1238,Z1238⟩,⟨(R u43 Z2211 43),Z6967,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7648 u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5085 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1425,Z6174,Z1425,Z1425⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7189,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z821,(R Z5148 u78 78),Z821,Z821⟩,⟨(R (R u93 Z1514 93) u125 125),(R Z6286 u16 16),(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R u113 Z2509 113),Z7230,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,(R Z4052 u78 78),Z178,Z178⟩,⟨Z1007,(R (R Z5404 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1746,Z6592,Z1746,Z1746⟩,⟨(R Z2680 u120 120),(R (R Z7355 u16 16) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z365,Z4750,Z365,Z365⟩,⟨Z1142,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1142,Z1142⟩,⟨Z2032,Z6888,Z2032,Z2032⟩,⟨(R u107 Z3035 107),Z7492,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4965,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1310,(R (R Z5847 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2242,Z7004,Z2242,Z2242⟩,⟨Z3393,(R Z7737 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 Z1560 126),Z6344,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2526 49),Z7288,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4200 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1039 u92 92),(R Z5433 u90 90),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,Z6758,Z1833,Z1833⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7388 u16 16),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z388,Z4810,Z388,Z388⟩,⟨Z1159,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1159,Z1159⟩,⟨(R u102 Z2077 102),(R Z6919 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7568 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z592,Z5015,Z592,Z592⟩,⟨Z1326,Z5996,Z1326,Z1326⟩,⟨(R u107 Z2274 107),(R Z7065 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z5255,Z941,Z941⟩,⟨Z1605,Z6430,Z1605,Z1605⟩,⟨(R u113 Z2558 113),(R Z7309 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4420 u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1099,Z5472,Z1099,Z1099⟩,⟨Z1882,Z6789,Z1882,Z1882⟩,⟨Z2830,Z7421,Z2830,Z2830⟩⟩,⟨⟨Z404,(R (R Z4890 u56 56) u120 120),Z404,Z404⟩,⟨Z1206,Z5669,Z1206,Z1206⟩,⟨Z2155,Z6940,Z2155,Z2155⟩,⟨Z3222,Z7599,Z3222,Z3222⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5060 u78 78) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1410 u92 92),Z6074,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z7173 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3519⟩⟩,⟨⟨⟨Z146,Z3847,Z146,Z146⟩,⟨Z991,Z5311,Z991,Z991⟩,⟨(R u64 Z1640 64),Z6520,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2648,(R Z7332 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z335,(R (R Z4576 u56 56) u120 120),Z335,Z335⟩,⟨Z1115,(R (R Z5505 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u102 Z1982 102),(R Z6839 u92 92),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2972 u62 62),(R Z7446 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z500,Z4927,Z500,Z500⟩,⟨(R Z1248 u87 87),(R (R Z5775 u56 56) u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2223 43),Z6973,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3321,Z7653,Z3321,Z3321⟩⟩,⟨⟨Z752,(R Z5096 u78 78),Z752,Z752⟩,⟨Z1429,Z6198,Z1429,Z1429⟩,⟨Z2435,Z7193,Z2435,Z2435⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),(R Z5154 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R u93 Z1518 93) u125 125),Z6302,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u113 Z2513 113),(R Z7238 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z184,(R (R Z4108 u56 56) u120 120),Z184,Z184⟩,⟨Z1018,(R (R Z5412 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1756 u38 38),Z6694,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2693 49),(R Z7362 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4774,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1146,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1146,Z1146⟩,⟨Z2043,Z6902,Z2043,Z2043⟩,⟨(R u107 Z3044 107),Z7507,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4979 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1314,(R (R Z5859 u56 56) u120 120),Z1314,Z1314⟩,⟨(R u43 Z2246 43),Z7040,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3405,Z7770,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,Z5215,Z905,Z905⟩,⟨Z1579,Z6366,Z1579,Z1579⟩,⟨(R u49 Z2530 49),(R Z7296 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4240 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1063 u29 29),(R (R (R Z5439 u56 56) u90 90) u120 120),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1841,(R Z6767 u16 16),Z1841,Z1841⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7399,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z392,(R (R (R Z4822 u56 56) u87 87) u120 120),Z392,Z392⟩,⟨Z1163,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1163,Z1163⟩,⟨Z2084,(R Z6924 u16 16),Z2084,Z2084⟩,⟨(R (R Z3104 u92 92) u128 128),Z7573,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z606,Z5020,Z606,Z606⟩,⟨Z1360,Z6034,Z1360,Z1360⟩,⟨(R u107 Z2278 107),Z7095,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,(R (R Z5273 u56 56) u120 120),Z959,Z959⟩,⟨(R u93 Z1614 93),(R Z6454 u92 92),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2588 49),(R Z7315 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4454 u56 56) u90 90) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1103,Z5480,Z1103,Z1103⟩,⟨Z1887,Z6806,Z1887,Z1887⟩,⟨(R (R Z2837 u87 87) u120 120),Z7426,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4900 u56 56) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1213,Z5695,Z1213,Z1213⟩,⟨Z2178,Z6959,Z2178,Z2178⟩,⟨(R (R Z3260 u125 125) u128 128),Z7608,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z688,(R Z5066 u78 78),Z688,Z688⟩,⟨Z1416,Z6112,Z1416,Z1416⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z7177 u16 16),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,Z3540⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨Z995,(R (R (R Z5336 u56 56) u87 87) u120 120),Z995,Z995⟩,⟨Z1654,(R Z6536 u92 92),Z1654,Z1654⟩,⟨(R Z2653 u56 56),(R Z7336 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z348,Z4676,Z348,Z348⟩,⟨Z1126,(R (R (R (R Z5517 u56 56) u87 87) u90 90) u120 120),Z1126,Z1126⟩,⟨(R (R u102 Z1991 102) u110 110),Z6849,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u126 Z2983 126),(R Z7451 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4940,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5780,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2228 107),Z6978,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,Z7657,Z3326,Z3326⟩⟩,⟨⟨Z772,(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),Z772,Z772⟩,⟨Z1434,(R Z6234 u16 16),Z1434,Z1434⟩,⟨(R Z2483 u110 110),(R Z7205 u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1533,(R Z6310 u92 92),Z1533,Z1533⟩,⟨(R u113 Z2517 113),(R Z7249 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z188,(R Z4152 u78 78),Z188,Z188⟩,⟨Z1025,(R Z5419 u87 87),Z1025,Z1025⟩,⟨Z1781,Z6719,Z1781,Z1781⟩,⟨(R u113 Z2714 113),(R Z7366 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,(R (R Z4795 u56 56) u120 120),Z380,Z380⟩,⟨Z1151,(R Z5593 u90 90),Z1151,Z1151⟩,⟨Z2048,Z6906,Z2048,Z2048⟩,⟨(R u64 Z3063 64),(R Z7523 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z573,(R (R (R Z4987 u56 56) u90 90) u120 120),Z573,Z573⟩,⟨Z1318,(R (R Z5870 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u43 Z2250 43),(R Z7054 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3436,Z7779,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z5230 u87 87),Z922,Z922⟩,⟨Z1589,Z6404,Z1589,Z1589⟩,⟨(R u113 Z2550 113),(R Z7300 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4354 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1068 u29 29),Z5447,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1850,(R Z6773 u16 16),Z1850,Z1850⟩,⟨Z2803,Z7407,Z2803,Z2803⟩⟩,⟨⟨Z396,Z4844,Z396,Z396⟩,⟨Z1167,(R Z5644 u90 90),Z1167,Z1167⟩,⟨Z2093,(R Z6929 u16 16),Z2093,Z2093⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),Z7579,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z5038 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1383,Z6050,Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z7115,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,(R (R Z5294 u56 56) u120 120),Z982,Z982⟩,⟨Z1626,Z6466,Z1626,Z1626⟩,⟨(R u113 Z2605 113),(R Z7321 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z4476,Z308,Z308⟩,⟨Z1107,Z5493,Z1107,Z1107⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6812,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u49 Z2902 49),(R Z7434 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4908 u78 78) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1223 u56 56),Z5701,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2203 u110 110),Z6963,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u64 Z3270 64),(R Z7643 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5075 u78 78) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1420,Z6134,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3553⟩⟩,⟨⟨⟨Z163,Z3867,Z163,Z163⟩,⟨Z999,(R (R Z5359 u56 56) u120 120),Z999,Z999⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6562 u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2664,(R Z7341 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z352 u87 87),Z4692,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1132,(R Z5529 u87 87),Z1132,Z1132⟩,⟨Z1996,Z6857,Z1996,Z1996⟩,⟨Z2999,Z7456,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z516 43),(R Z4953 u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1276 u29 29),(R (R Z5798 u56 56) u120 120),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2233 107),Z6988,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3351,(R Z7693 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z776,(R (R Z5120 u78 78) u90 90),Z776,Z776⟩,⟨(R u93 Z1494 93),(R Z6246 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z7217 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z812,(R Z5132 u78 78),Z812,Z812⟩,⟨(R u93 Z1503 93),(R Z6266 u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2506 113),Z7227,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3887,Z172,Z172⟩,⟨Z1004,(R (R Z5386 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6584,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2676 u120 120),(R Z7351 u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z359,(R (R Z4720 u56 56) u120 120),Z359,Z359⟩,⟨Z1138,(R Z5550 u87 87),Z1138,Z1138⟩,⟨Z2021,Z6871,Z2021,Z2021⟩,⟨(R u107 Z3028 107),Z7477,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4961,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1304 u90 90),(R (R Z5813 u56 56) u120 120),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2239 107),Z7001,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3378,(R Z7733 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1547 93),Z6336,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u49 Z2523 49),Z7269,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z193,(R (R (R Z4176 u56 56) u78 78) u120 120),Z193,Z193⟩,⟨(R Z1036 u92 92),(R Z5428 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1827 107),Z6739,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2734,(R Z7379 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z385,Z4804,Z385,Z385⟩,⟨Z1156,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1156,Z1156⟩,⟨Z2067,Z6915,Z2067,Z2067⟩,⟨Z3080,Z7534,Z3080,Z3080⟩⟩,⟨⟨Z589,(R (R Z4998 u56 56) u120 120),Z589,Z589⟩,⟨Z1323,Z5984,Z1323,Z1323⟩,⟨(R u107 Z2271 107),(R Z7061 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u90 90),Z5248,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1601 93),Z6418,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2555 113),(R Z7305 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z249,(R Z4400 u87 87),Z249,Z249⟩,⟨Z1096,Z5468,Z1096,Z1096⟩,⟨Z1863,Z6782,Z1863,Z1863⟩,⟨(R Z2811 u56 56),Z7415,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z401,(R (R Z4864 u56 56) u120 120),Z401,Z401⟩,⟨Z1202,Z5666,Z1202,Z1202⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6936 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3211,(R Z7595 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z5047 u56 56) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1401,(R Z6064 u92 92),Z1401,Z1401⟩,⟨(R u45 Z2310 45),Z7140,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u87 87),Z5306,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1634 64),(R Z6496 u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2617 113),(R Z7327 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z4512,Z328,Z328⟩,⟨Z1112,Z5500,Z1112,Z1112⟩,⟨(R u102 Z1976 102),Z6823,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2962,Z7442,Z2962,Z2962⟩⟩,⟨⟨Z475,(R (R (R Z4917 u56 56) u78 78) u120 120),Z475,Z475⟩,⟨Z1239,(R (R Z5770 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u43 Z2212 43),Z6969,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3317,(R Z7649 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),(R Z5087 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1426,Z6182,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7190,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z822,(R Z5151 u78 78),Z822,Z822⟩,⟨(R (R u93 Z1515 93) u125 125),Z6296,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨(R u113 Z2510 113),Z7234,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z4056,Z179,Z179⟩,⟨Z1008,Z5405,Z1008,Z1008⟩,⟨(R Z1752 u38 38),Z6594,(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨Z2681,(R (R Z7357 u16 16) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z366,(R (R Z4754 u78 78) u87 87),Z366,Z366⟩,⟨Z1143,(R Z5578 u87 87),Z1143,Z1143⟩,⟨Z2035,Z6889,Z2035,Z2035⟩,⟨(R u107 Z3037 107),(R Z7502 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4966 u87 87) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1311,(R (R Z5849 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u43 Z2243 43),Z7005,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3394,(R Z7738 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R (R Z5189 u56 56) u78 78) u120 120),Z883,Z883⟩,⟨Z1572,Z6350,Z1572,Z1572⟩,⟨(R u49 Z2527 49),(R Z7293 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z205 1),Z4206,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1040 u92 92),(R Z5436 u90 90),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,(R Z6764 u16 16),Z1837,Z1837⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z7390 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z389,Z4812,Z389,Z389⟩,⟨Z1160,(R Z5622 u90 90),Z1160,Z1160⟩,⟨(R u102 Z2079 102),(R Z6920 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7569,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z593,Z5016,Z593,Z593⟩,⟨Z1327,Z6006,Z1327,Z1327⟩,⟨(R u107 Z2275 107),Z7071,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z5268,Z954,Z954⟩,⟨Z1608,Z6434,Z1608,Z1608⟩,⟨(R u49 Z2576 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4422 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1100,Z5474,Z1100,Z1100⟩,⟨Z1884,Z6797,Z1884,Z1884⟩,⟨(R Z2834 u120 120),Z7423,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z405,(R (R Z4894 u56 56) u120 120),Z405,Z405⟩,⟨Z1207,(R (R Z5676 u56 56) u120 120),Z1207,Z1207⟩,⟨Z2175,Z6942,Z2175,Z2175⟩,⟨Z3237,Z7600,Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5061 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1411 u92 92),Z6092,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7174 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3521⟩⟩,⟨⟨⟨Z152,Z3852,Z152,Z152⟩,⟨Z992,(R Z5314 u90 90),Z992,Z992⟩,⟨(R u64 Z1643 64),Z6526,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2650 u56 56),(R (R Z7333 u16 16) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z341,Z4588,Z341,Z341⟩,⟨Z1122,Z5507,Z1122,Z1122⟩,⟨(R u102 Z1985 102),(R Z6842 u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u126 Z2973 126),(R Z7447 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4933 u56 56) u120 120),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5776,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2225 43),Z6974,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3322,Z7654,Z3322,Z3322⟩⟩,⟨⟨Z758,(R (R (R Z5098 u56 56) u78 78) u120 120),Z758,Z758⟩,⟨Z1430,Z6202,Z1430,Z1430⟩,⟨(R Z2457 u16 16),Z7194,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),(R Z5156 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1519,Z6304,Z1519,Z1519⟩,⟨(R u113 Z2514 113),Z7244,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,(R (R Z4136 u78 78) u87 87),Z185,Z185⟩,⟨Z1019,(R (R Z5414 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u102 Z1768 102),(R Z6715 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2694 49),(R Z7363 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4779,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1147,(R Z5585 u87 87),Z1147,Z1147⟩,⟨Z2044,Z6903,Z2044,Z2044⟩,⟨(R u107 Z3045 107),Z7509,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4981 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1315,Z5861,Z1315,Z1315⟩,⟨(R u43 Z2247 43),Z7044,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3432,Z7773,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,Z5217,Z906,Z906⟩,⟨Z1580,Z6368,Z1580,Z1580⟩,⟨(R u49 Z2531 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4252,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1064 u29 29),(R Z5440 u90 90),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1844,(R (R Z6769 u16 16) u92 92),Z1844,Z1844⟩,⟨(R u126 Z2778 126),(R Z7401 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z393,(R Z4833 u90 90),Z393,Z393⟩,⟨Z1164,(R Z5640 u90 90),Z1164,Z1164⟩,⟨(R u102 Z2086 102),(R Z6925 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u45 Z3119 45),Z7574,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z609,Z5023,Z609,Z609⟩,⟨Z1361,(R Z6038 u16 16),Z1361,Z1361⟩,⟨(R u45 Z2297 45),Z7098,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,Z5274,Z960,Z960⟩,⟨Z1617,(R Z6456 u92 92),Z1617,Z1617⟩,⟨(R u113 Z2602 113),(R Z7316 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z4455 u56 56) u90 90) u120 120),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1104,Z5488,Z1104,Z1104⟩,⟨Z1888,(R Z6808 u92 92),Z1888,Z1888⟩,⟨(R (R Z2838 u87 87) u120 120),Z7429,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z429,Z4902,Z429,Z429⟩,⟨Z1215,Z5697,Z1215,Z1215⟩,⟨Z2179,Z6960,Z2179,Z2179⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7633 u92 92),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5067 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1417,Z6118,Z1417,Z1417⟩,⟨(R u45 Z2330 45),(R (R Z7178 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3545⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨Z996,(R Z5346 u90 90),Z996,Z996⟩,⟨Z1659,(R Z6552 u92 92),Z1659,Z1659⟩,⟨(R Z2654 u56 56),(R Z7337 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4678 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1127,(R (R Z5520 u87 87) u90 90),Z1127,Z1127⟩,⟨(R (R u102 Z1993 102) u110 110),Z6850,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u126 Z2984 126),Z7453,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4942,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1253 u120 120),(R (R Z5783 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2229 107),Z6980,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3327,Z7663,Z3327,Z3327⟩⟩,⟨⟨Z773,(R (R Z5114 u78 78) u87 87),Z773,Z773⟩,⟨Z1437,(R Z6236 u16 16),Z1437,Z1437⟩,⟨(R (R Z2484 u110 110) u128 128),Z7212,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5178 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1536,(R Z6312 u92 92),Z1536,Z1536⟩,⟨(R u113 Z2518 113),(R Z7253 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,(R Z4166 u78 78),Z189,Z189⟩,⟨Z1027,(R Z5421 u87 87),Z1027,Z1027⟩,⟨(R u43 Z1789 43),Z6722,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2719 113),(R Z7367 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z381,(R Z4799 u87 87),Z381,Z381⟩,⟨Z1152,(R (R (R Z5594 u56 56) u90 90) u120 120),Z1152,Z1152⟩,⟨Z2049,(R Z6907 u92 92),Z2049,Z2049⟩,⟨(R u64 Z3065 64),(R Z7526 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z579,(R Z4988 u90 90),Z579,Z579⟩,⟨Z1319,Z5960,Z1319,Z1319⟩,⟨(R u43 Z2251 43),(R Z7055 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3439,Z7782,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z925,(R (R (R Z5231 u56 56) u87 87) u120 120),Z925,Z925⟩,⟨Z1590,Z6406,Z1590,Z1590⟩,⟨(R u113 Z2551 113),(R Z7301 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4356 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5449,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,(R Z6774 u16 16),Z1853,Z1853⟩,⟨Z2806,Z7411,Z2806,Z2806⟩⟩,⟨⟨Z397,(R (R Z4845 u56 56) u120 120),Z397,Z397⟩,⟨Z1169,(R Z5646 u90 90),Z1169,Z1169⟩,⟨(R Z2100 u120 120),Z6932,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z7584,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z5042,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1384,Z6052,Z1384,Z1384⟩,⟨(R u45 Z2301 45),(R Z7128 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u87 87),Z5298,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1627,Z6476,Z1627,Z1627⟩,⟨(R u113 Z2612 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,(R (R Z4497 u56 56) u120 120),Z309,Z309⟩,⟨Z1108,Z5494,Z1108,Z1108⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6815,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2928 113),Z7435,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4909 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1224 u56 56),(R (R Z5702 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z2204 u110 110),Z6964,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 Z3271 64),(R Z7644 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z5078 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1422,Z6136,Z1422,Z1422⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3555⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1000,Z5360,Z1000,Z1000⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6564 u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2669,(R (R Z7343 u16 16) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z353,(R (R Z4694 u56 56) u120 120),Z353,Z353⟩,⟨Z1133,(R Z5544 u87 87),Z1133,Z1133⟩,⟨Z2006,Z6860,Z2006,Z2006⟩,⟨(R u43 Z3005 43),Z7457,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4954,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1278,(R (R Z5803 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u107 Z2234 107),Z6990,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3353,(R Z7695 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z808,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z808,Z808⟩,⟨(R u93 Z1495 93),(R Z6250 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2495 49),Z7218,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z813,(R (R (R Z5134 u56 56) u78 78) u120 120),Z813,Z813⟩,⟨(R u93 Z1506 93),(R Z6276 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2507 113),(R Z7228 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z4012,Z176,Z176⟩,⟨Z1005,Z5387,Z1005,Z1005⟩,⟨Z1731,Z6588,Z1731,Z1731⟩,⟨(R Z2677 u120 120),(R (R Z7353 u16 16) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z360,Z4736,Z360,Z360⟩,⟨Z1139,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1139,Z1139⟩,⟨Z2025,Z6872,Z2025,Z2025⟩,⟨(R u107 Z3031 107),Z7481,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4962 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1308,(R (R Z5839 u56 56) u120 120),Z1308,Z1308⟩,⟨(R u107 Z2240 107),Z7002,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3385,(R Z7735 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5184 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1549 93) 126),Z6340,(R u126 (R u93 Z1549 93) 126),(R u126 (R u93 Z1549 93) 126)⟩,⟨(R u49 Z2524 49),Z7278,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,(R Z4188 u78 78),Z194,Z194⟩,⟨(R Z1037 u92 92),(R Z5430 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1828 107),Z6742,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z7381 u16 16),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z386,Z4808,Z386,Z386⟩,⟨Z1157,(R Z5614 u90 90),Z1157,Z1157⟩,⟨(R (R Z2072 u38 38) u56 56),(R Z6917 u16 16),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨Z3092,Z7536,Z3092,Z3092⟩⟩,⟨⟨(R Z590 u16 16),Z4999,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1324,(R Z5992 u92 92),Z1324,Z1324⟩,⟨(R u107 Z2272 107),(R Z7062 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z934 u90 90),Z5253,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1602 93),Z6422,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2556 113),(R Z7307 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z258,(R (R (R Z4406 u56 56) u87 87) u120 120),Z258,Z258⟩,⟨Z1097,(R (R Z5469 u56 56) u120 120),Z1097,Z1097⟩,⟨Z1876,(R Z6783 u92 92),Z1876,Z1876⟩,⟨(R Z2812 u56 56),Z7417,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z402,(R (R Z4872 u56 56) u120 120),Z402,Z402⟩,⟨Z1203,Z5667,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6937,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3218 64),Z7597,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z5051 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1403,Z6066,Z1403,Z1403⟩,⟨(R u45 Z2311 45),Z7142,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3506⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨Z989,(R (R Z5307 u56 56) u120 120),Z989,Z989⟩,⟨Z1636,Z6498,Z1636,Z1636⟩,⟨Z2626,(R Z7328 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z331,Z4568,Z331,Z331⟩,⟨Z1113,Z5502,Z1113,Z1113⟩,⟨(R u102 Z1979 102),Z6826,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R Z2968 u62 62),(R Z7444 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z478,(R Z4918 u78 78),Z478,Z478⟩,⟨Z1241,Z5771,Z1241,Z1241⟩,⟨(R u43 Z2213 43),Z6971,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3318,(R Z7650 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5088 u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1427,Z6186,Z1427,Z1427⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7191,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,(R Z5152 u78 78),Z823,Z823⟩,⟨(R (R u93 Z1516 93) u125 125),Z6298,(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u113 Z2511 113),Z7235,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,(R Z4072 u90 90),Z181,Z181⟩,⟨Z1009,Z5407,Z1009,Z1009⟩,⟨(R Z1754 u38 38),Z6638,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2688 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z369,(R Z4758 u78 78),Z369,Z369⟩,⟨Z1144,(R Z5580 u87 87),Z1144,Z1144⟩,⟨Z2038,Z6892,Z2038,Z2038⟩,⟨(R u107 Z3041 107),Z7503,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1312,(R (R Z5853 u56 56) u120 120),Z1312,Z1312⟩,⟨(R u43 Z2244 43),Z7006,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3395,(R Z7739 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,(R Z5191 u78 78),Z894,Z894⟩,⟨Z1577,Z6356,Z1577,Z1577⟩,⟨(R u49 Z2528 49),(R Z7294 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4208,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1041 u92 92),(R Z5437 u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1838,(R Z6765 u16 16),Z1838,Z1838⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7393 u16 16),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z390,(R Z4816 u87 87),Z390,Z390⟩,⟨Z1161,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1161,Z1161⟩,⟨Z2080,(R (R Z6922 u16 16) u92 92),Z2080,Z2080⟩,⟨(R Z3102 u92 92),Z7570,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z596,(R (R Z5017 u56 56) u120 120),Z596,Z596⟩,⟨Z1330,Z6008,Z1330,Z1330⟩,⟨(R u107 Z2276 107),Z7073,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z957,Z5270,Z957,Z957⟩,⟨(R u93 Z1610 93),Z6438,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2579 49),(R Z7311 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4432 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1101,Z5476,Z1101,Z1101⟩,⟨Z1885,Z6800,Z1885,Z1885⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7424 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z406,Z4895,Z406,Z406⟩,⟨Z1209,(R (R Z5689 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2176,Z6944,Z2176,Z2176⟩,⟨Z3255,Z7601,Z3255,Z3255⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5063 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z6094,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R Z7175 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3525⟩⟩,⟨⟨⟨Z156,Z3854,Z156,Z156⟩,⟨Z993,(R (R Z5323 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1646 u16 16),Z6528,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2651 u56 56),(R Z7334 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z344,(R (R Z4608 u56 56) u120 120),Z344,Z344⟩,⟨Z1124,(R (R Z5515 u87 87) u90 90),Z1124,Z1124⟩,⟨(R u102 Z1988 102),(R Z6844 u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2975,(R Z7448 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z507 u78 78),Z4934,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5778,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2226 107),Z6975,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3324,Z7655,Z3324,Z3324⟩⟩,⟨⟨Z764,(R (R (R Z5102 u78 78) u87 87) u90 90),Z764,Z764⟩,⟨Z1431,Z6218,Z1431,Z1431⟩,⟨Z2479,Z7198,Z2479,Z2479⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1530,Z6306,Z1530,Z1530⟩,⟨(R u113 Z2515 113),Z7246,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z186,(R Z4142 u78 78),Z186,Z186⟩,⟨Z1021,Z5416,Z1021,Z1021⟩,⟨(R u102 Z1770 102),Z6716,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2708 113),(R Z7364 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4780 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1149,(R Z5588 u90 90),Z1149,Z1149⟩,⟨Z2046,Z6904,Z2046,Z2046⟩,⟨Z3052,(R Z7512 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z559,(R Z4982 u90 90),Z559,Z559⟩,⟨Z1316,(R (R Z5863 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2248 43),Z7045,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3433,Z7776,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R Z5218 u56 56) u120 120),Z907,Z907⟩,⟨Z1581,Z6386,Z1581,Z1581⟩,⟨(R u49 Z2532 49),(R Z7298 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4298 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,(R Z5442 u90 90),Z1065,Z1065⟩,⟨Z1847,(R Z6770 u16 16),Z1847,Z1847⟩,⟨(R u126 (R u102 Z2780 102) 126),Z7402,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z394,(R (R (R Z4834 u56 56) u90 90) u120 120),Z394,Z394⟩,⟨Z1165,(R Z5642 u90 90),Z1165,Z1165⟩,⟨(R u102 Z2088 102),(R Z6927 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R (R Z3127 u29 29) u62 62),Z7576,(R (R Z3127 u29 29) u62 62),(R (R Z3127 u29 29) u62 62)⟩⟩,⟨⟨(R Z612 u92 92),Z5024,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1362,Z6042,Z1362,Z1362⟩,⟨(R u45 Z2298 45),(R Z7108 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z5276,Z970,Z970⟩,⟨(R Z1623 u87 87),Z6458,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2603 113),(R Z7318 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4456 u56 56) u90 90) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,Z5489,Z1105,Z1105⟩,⟨Z1889,Z6809,Z1889,Z1889⟩,⟨(R Z2839 u87 87),Z7430,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4904 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1218,(R (R Z5698 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2201,(R Z6961 u92 92),Z2201,Z2201⟩,⟨(R Z3262 u128 128),Z7639,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1418,Z6122,Z1418,Z1418⟩,⟨(R u45 Z2333 45),(R Z7179 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z997,(R (R (R Z5348 u56 56) u90 90) u120 120),Z997,Z997⟩,⟨Z1665,(R Z6554 u92 92),Z1665,Z1665⟩,⟨Z2662,(R Z7338 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4680 u56 56) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1128,(R Z5527 u87 87),Z1128,Z1128⟩,⟨(R (R u102 Z1994 102) u110 110),Z6851,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u126 Z2989 126),Z7454,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4946,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1254,(R (R Z5785 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R Z6982 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R Z7688 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z774,(R (R Z5115 u78 78) u90 90),Z774,Z774⟩,⟨Z1439,(R Z6242 u16 16),Z1439,Z1439⟩,⟨(R (R Z2485 u110 110) u128 128),Z7215,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1540 u29 29),Z6314,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u113 Z2519 113),(R Z7255 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,(R Z4168 u78 78),Z190,Z190⟩,⟨Z1028,(R Z5425 u87 87),Z1028,Z1028⟩,⟨(R u107 Z1815 107),Z6725,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2720 113),(R Z7368 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,(R Z4800 u90 90),Z382,Z382⟩,⟨Z1153,(R Z5595 u90 90),Z1153,Z1153⟩,⟨Z2054,Z6908,Z2054,Z2054⟩,⟨Z3067,(R Z7527 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z586 u16 16),(R Z4990 u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1320,(R Z5966 u16 16),Z1320,Z1320⟩,⟨(R u43 Z2252 43),(R Z7056 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3451,Z7788,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u90 90),(R Z5232 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1591,(R Z6410 u92 92),Z1591,Z1591⟩,⟨(R u113 Z2552 113),(R Z7302 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4366,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1077 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R Z6775 u16 16),Z1856,Z1856⟩,⟨Z2807,Z7412,Z2807,Z2807⟩⟩,⟨⟨Z398,Z4846,Z398,Z398⟩,⟨Z1172,(R (R (R Z5647 u56 56) u90 90) u120 120),Z1172,Z1172⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6933,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),Z7586,(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z5043 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1385,Z6054,Z1385,Z1385⟩,⟨(R u45 Z2306 45),Z7137,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u87 87),(R (R Z5299 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1629 64),Z6480,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2613 113),(R Z7323 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,(R (R Z4498 u56 56) u120 120),Z310,Z310⟩,⟨Z1109,(R (R Z5495 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u102 Z1972 102),(R Z6819 u92 92),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2942 u125 125),Z7437,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z459,(R Z4911 u78 78),Z459,Z459⟩,⟨(R Z1226 u56 56),(R (R Z5704 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2205,Z6965,Z2205,Z2205⟩,⟨(R u64 Z3274 64),(R Z7646 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z724,(R Z5083 u78 78),Z724,Z724⟩,⟨Z1423,Z6152,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7185 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3557⟩⟩,⟨⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z1001,Z5375,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6570,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2670,(R Z7344 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z354,(R (R Z4696 u56 56) u120 120),Z354,Z354⟩,⟨Z1134,(R Z5546 u87 87),Z1134,Z1134⟩,⟨Z2017,Z6863,Z2017,Z2017⟩,⟨(R u43 Z3009 43),Z7458,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z521 43),Z4956,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1279 u29 29),Z5806,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2236 107),(R Z6992 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3357,Z7703,Z3357,Z3357⟩⟩,⟨⟨Z809,(R (R Z5124 u78 78) u90 90),Z809,Z809⟩,⟨(R u93 Z1497 93),(R (R Z6254 u16 16) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2496 49),Z7223,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30449 ok30449)
