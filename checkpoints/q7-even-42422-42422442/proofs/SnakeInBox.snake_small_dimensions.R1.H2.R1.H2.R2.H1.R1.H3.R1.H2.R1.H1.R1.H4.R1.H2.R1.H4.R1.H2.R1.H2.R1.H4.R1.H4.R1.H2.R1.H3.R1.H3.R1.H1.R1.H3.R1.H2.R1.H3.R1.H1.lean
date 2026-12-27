import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 1153024869840420902) (lf 57349)) (node (lf 10920940896786378440740) (lf 105557613084718) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13893165191) (lf 1134999473395974184) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 1071979319478042684) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152082650513412) (lf 3424553) (lf 855787287454646328) (lf 9740205152082650513412)) (node (lf 92487031301390908245950482) (lf 819749700382408728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 1144019866924613678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144652) (lf 855758700152291336) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155209) (lf 3473751) (lf 1153052359644790852) (lf 1155209)) (node (lf 1107989974220062870) (lf 13423181896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729159) (lf 1004379691844468744) (lf 729159) (lf 729159)) (node (lf 17248952553) (lf 1153052355886694412) (lf 17248952553) (lf 17248952553))) (node (node (lf 86871821664394) (lf 3539327) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356146207) (lf 139651399532616) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056347) (lf 1099000915631702052) (lf 2056347) (lf 2056347)) (node (lf 136905775554793) (lf 765702100364902436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1204363) (lf 1157563659344281792) (lf 6936777505910978658346) (lf 1204363)) (node (lf 129204227498123) (lf 918844288233209928) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595147973) (lf 9298023796645367906344) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 1044951125986181200) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 140750642249784) (lf 7379454317793297612932)) (node (lf 64325524299827) (lf 7379517368183718068248) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532684431) (lf 9150666023434607001652) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167084) (lf 1153025967338799112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83418980840614172431630340) (lf 3342691) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119913) (lf 16107044910) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827015) (lf 1044957718224109576) (lf 1827015) (lf 1827015)) (node (lf 68727329300565) (lf 7674701296663068655630) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 319523) (lf 1597612) (lf 319523) (lf 319523)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520221225040) (lf 950357389318963242) (lf 193520221225040) (lf 193520221225040)) (node (lf 8523833451) (lf 1044925280483213348) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 8560226092389193351210) (lf 4630814725)) (node (lf 15906349229) (lf 1135043458626453624) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769480) (lf 918833291573428276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 140753864745076) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 147335430619140) (lf 3309885) (lf 8707718990081450033212) (lf 147335430619140)) (node (lf 103915996995733) (lf 10603577374) (lf 103915996995733) (lf 103915996995733)) (node (lf 7583965257) (lf 900825483422728250) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735783) (lf 6567779557548658819084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 105565330604086) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973286937) (lf 950373879980359692) (lf 5973286937) (lf 5973286937)) (node (lf 139104664461525) (lf 6936777493816350752788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99517413499013) (lf 13691805772) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 1144008873956327454) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 122607492333618) (lf 1892547) (lf 1892547)) (node (lf 14020088509751603462204) (lf 8560226089090658467876) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 7010609522600271380530) (lf 4765048839)) (node (lf 12953428137) (lf 138548666662936) (lf 12953428137) (lf 12953428137)) (node (lf 51132458639373) (lf 1117004869317623884) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 6567788562548890320904) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593097067773902854) (lf 3408201) (lf 1153049060572987452) (lf 9961593097067773902854)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9371846814931498893376) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1062926485121597452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 3506553) (lf 3825410069) (lf 3825410069)) (node (lf 139101174472885) (lf 16912449594) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007643) (lf 1044951121959649300) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 1153025968144105492) (lf 17114800375) (lf 17114800375))) (node (node (lf 819747502366670982) (lf 900827138461597726) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111478853765) (lf 7527136360068471586846) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 127557509644344) (lf 7315693605) (lf 7315693605)) (node (lf 1720444884832141422) (lf 9002812839971183280166) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 155655) (lf 141304358969585) (lf 9002866883166711824422) (lf 155655)) (node (lf 128104447402149) (lf 878301994975412276) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 819747495050919976) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 936853181668393022) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 3244331) (lf 1062952873400696888) (lf 10268778631)) (node (lf 819754100241744018) (lf 918828892184739864) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1695823) (lf 7084369478396991160372) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 1062924286098341896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114358739894408) (lf 3539291) (lf 1153051260938453072) (lf 114358739894408)) (node (lf 31339772813337) (lf 16107536496) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 950350789967396872) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 1153014972625010702) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551816850382935736334) (lf 107213927677976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638576148511) (lf 136353133035596) (lf 34638576148511) (lf 34638576148511)) (node (lf 761933) (lf 122606687027238) (lf 761933) (lf 761933)) (node (lf 136905641238745) (lf 6936777502612443775012) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1044928579018096682) (lf 1597587)) (node (lf 1053936882281627786) (lf 1117002671837872200) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311039013061) (lf 9371873823335123632168) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807456308923179341512744) (lf 140752455336016) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 3522871) (lf 140751447654456) (lf 2885804043)) (node (lf 33538930286629) (lf 918817891968040984) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125265038) (lf 1135007169977466934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007367613317292) (lf 8707800026287440527368) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108257235091) (lf 3260777) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023577) (lf 100067638165556) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 140751649439752) (lf 1630359) (lf 1630359)) (node (lf 112434676557187076642734132) (lf 1153051256509267982) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 139650863194270) (lf 139654620758136) (lf 139650863194270) (lf 139650863194270)) (node (lf 876647) (lf 950363986388828202) (lf 876647) (lf 876647)) (node (lf 16980599019) (lf 140748494667812) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 1153051258388316202) (lf 13221568645)) (node (lf 34637770743847) (lf 11543969816) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 900819992575541302) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 7674485120582419595272) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1207006482449645572) (lf 3440961) (lf 7674728343549600366652) (lf 1207006482449645572)) (node (lf 134702322573461) (lf 105563719991326) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595529) (lf 1116998268757737530) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 8781388846397831544844) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 116560447045686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 1098994316951322636) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040563618513108) (lf 846758097833099284) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8412490009117514285188) (lf 14228676692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 900806791724908574) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1044951123972915250) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 9003056033251550101540) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 1153024870645727282) (lf 13355786375)) (node (lf 16174817453) (lf 9150296712871999160344) (lf 16174817453) (lf 16174817453)) (node (lf 114912724082885) (lf 100059450884142) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 7674593206973476683784) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 3391821) (lf 1153052359107919932) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 112161460944936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 9371873836529263165504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921232) (lf 8560136003903971360780) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551351550132) (lf 113262583201856) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810635) (lf 1004393987374891044) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 9003056024455457079316) (lf 16577880247) (lf 16577880247))) (node (node (lf 1035927981061849222) (lf 98967590559796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 9371810767442782191646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 134155384815672) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529086) (lf 936839987327336486) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138821) (lf 141304224751809) (lf 8781587019075087368230) (lf 1138821)) (node (lf 11342749833) (lf 900819991971561526) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874249) (lf 864783491727310888) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1099000917376532542) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 3457327) (lf 882809985133166648) (lf 10268778629)) (node (lf 1089971177395601554) (lf 819738698689396760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12322785372643846045710) (lf 7527136372163099492404) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 139104396091597) (lf 7010609499510527197192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 3440993) (lf 9003083092232709718120) (lf 10403094675)) (node (lf 66524816023607) (lf 12080021550) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 122604673761288) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 846754799298215950) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 1080971123154092056) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705567) (lf 131955220676686) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 950373881725190182) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410315284696) (lf 8560090981101837107236) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 140748897321002) (lf 1409359877)) (node (lf 11611234445) (lf 1080976073842098252) (lf 11611234445) (lf 11611234445)) (node (lf 119310502109321) (lf 11543199790) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 140753059340392) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3309881) (lf 1099008059235991608) (lf 13624254603)) (node (lf 64325255864357) (lf 7822284261949826400280) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 7600923349557583544374) (lf 5436465229) (lf 5436465229)) (node (lf 62129856897071) (lf 8781695088973470040072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (node (lf 94300641436780481776877592) (lf 112162266251316) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 729173) (lf 950350790235832332) (lf 729173) (lf 729173)) (node (lf 139104664576213) (lf 6936714443421567451156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10773132748219717271556) (lf 1597498) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4362592317) (lf 756691602709479454) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 1044951123436044330) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 8707709969688055742500) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 855781789896474674) (lf 11074183301)) (node (lf 61027123585067) (lf 10201022488) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893197963) (lf 136350985551930) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 6125057697579801018376) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3547567) (lf 8560226102284798001212) (lf 112711552835723)) (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 1135019264605519930) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374734) (lf 1153012773467504652) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10671546515) (lf 3228021) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 139650191573046) (lf 68723570860085) (lf 68723570860085)) (node (lf 761939) (lf 140752454795278) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 1044916484390191124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30239724216359) (lf 16644333688) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734143692805) (lf 819741997492781086) (lf 46734143692805) (lf 46734143692805)) (node (lf 8929278100447367282850) (lf 116011093688376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527037) (lf 1153052357497307172) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 9002947954557074407474) (lf 13356032135)) (node (lf 1974441) (lf 6715371531134182948888) (lf 1974441) (lf 1974441)) (node (lf 130306155323589) (lf 112155286781998) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 765686707202113544) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955783) (lf 3457359) (lf 8781587032269226901566) (lf 113810124955783)) (node (lf 105015642841255) (lf 136350717116456) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 8855355999663247949896) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363561) (lf 8560145011103226118156) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118757524684948) (lf 3506557) (lf 118757524684948) (lf 118757524684948)) (node (lf 1564735) (lf 138551351017536) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 116009483042852) (lf 1827019) (lf 1827019)) (node (lf 2039929) (lf 747687701855387684) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241189) (lf 112163273670732) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 9298113863140357341214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1004407183125233724) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953151) (lf 1098969576328593446) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1138823) (lf 9482770506747171700928) (lf 1153049059096592422) (lf 1138823)) (node (lf 1400875) (lf 1144021519950659638) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 7600923341861002149928) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 1044951125180874820) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342651529) (lf 3227955) (lf 140750239547448) (lf 11342651529)) (node (lf 31339638579221) (lf 7084360455804573614104) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405666967751) (lf 7600977391653600460852) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590573) (lf 8707709954294892953608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 1153055660864077932) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 13422362670) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777815) (lf 950367282642059272) (lf 1777815) (lf 1777815)) (node (lf 68727597867093) (lf 7674692289463813898254) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 532511) (lf 13087522846) (lf 532511) (lf 532511)) (node (lf 69823216607263) (lf 131955623329876) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 1071972720931880998) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 1153019372147982372) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 1153024870108856362) (lf 2483134469)) (node (lf 12684992677) (lf 1080980471888609364) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 131952938975278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 140753327874156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 3506491) (lf 140753863868472) (lf 11476885643)) (node (lf 64325524299797) (lf 7527172385566955733016) (lf 64325524299797) (lf 64325524299797)) (node (lf 7583965263) (lf 9298059833138968330294) (lf 7583965263) (lf 7583965263)) (node (lf 61029808201775) (lf 1153052355618258952) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 954862087250813074) (lf 3162479) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638710399019) (lf 136351522422836) (lf 34638710399019) (lf 34638710399019)) (node (lf 729161) (lf 950362884863918092) (lf 729161) (lf 729161)) (node (lf 139104933028021) (lf 9002749779680795328532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773348927598900822020) (lf 13087801408) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575613) (lf 9297915704756752678942) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 1098994318964588586) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 8560145024297365651492) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1062947375842525234) (lf 1105927)) (node (lf 61026049777679) (lf 113259898847256) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 1117002670294368328) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 7010501413119470108680) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3260741) (lf 1153035866433257532) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 139648580960286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1745107) (lf 7822320312737077985344) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 846753699786588172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 3408249) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696767540) (lf 13825065018) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 680011) (lf 950362885400789012) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 8707709960891962720276) (lf 8121147447) (lf 8121147447))) (node (node (lf 88859811084653856798556166) (lf 16913031292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 864777994169171998) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 107757710114872) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513899808129212) (lf 801731996895559718) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 9003074055346641010738) (lf 40134925950981)) (node (lf 32439284441139) (lf 7600815246673852039192) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 900825483422728238) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930661) (lf 7674647250169005228040) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14026924173) (lf 3490133) (lf 8560226106682844512324) (lf 14026924173)) (node (lf 855784546461073558) (lf 12081004596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406036) (lf 9150666041026793046100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952559) (lf 8781587004781436207116) (lf 17248952559) (lf 17248952559))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 1044951123033391140) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466033208) (lf 8560036937906308562980) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833158153) (lf 138551552737404) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 92362869424168) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1044951124644003900) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099734106334) (lf 8560136018197622521894) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 90117) (lf 141304359002361) (lf 7674701309857208188966) (lf 90117)) (node (lf 10920940896786378440712) (lf 109964249595950) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 1144006672784932904) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1098994320172548156) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605869319544422404) (lf 3522857) (lf 882808885621522488) (lf 79791760605869319544422404)) (node (lf 100617462112403) (lf 94568201011224) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132620) (lf 1080976068271767598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788191944845590604) (lf 882780298319167496) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14026907785) (lf 3490135) (lf 8707908152260916215888) (lf 14026907785)) (node (lf 9076653868811560468630) (lf 13691617356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 950340894362599432) (lf 974937) (lf 974937)) (node (lf 16175145169) (lf 1153055654421626892) (lf 16175145169) (lf 16175145169))) (node (node (lf 1302559) (lf 10939990040) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 113263388508236) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956932425629850) (lf 140751649669156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 9002776810074652622884) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1335435) (lf 3162371) (lf 9002812842170206535722) (lf 1335435)) (node (lf 94569476931722) (lf 927851487487967304) (lf 94569476931722) (lf 94569476931722)) (node (lf 110514274869385) (lf 9150485872852442087464) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1062965524495695952) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3408183) (lf 1044949469739221048) (lf 1138699)) (node (lf 29140480991253) (lf 7527091320773662916632) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 9298239976024551850036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 7674728314962298044424) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645083369476) (lf 3178857) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119897) (lf 16643981358) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023647) (lf 1062965519663857672) (lf 2023647) (lf 2023647)) (node (lf 68727329169461) (lf 1153029266276384782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 1335342) (lf 352291) (lf 352291)) (node (lf 105565935550622) (lf 138554572243056) (lf 105565935550622) (lf 105565935550622)) (node (lf 843877) (lf 116009885696042) (lf 843877) (lf 843877)) (node (lf 8523833403) (lf 1062939679261130788) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 8781587021274110623786) (lf 9463472261)) (node (lf 15906218125) (lf 1144052856904466556) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443753096) (lf 954862088592457780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 630578718380752904) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1207006482449645572) (lf 3350935) (lf 8781505966376422457404) (lf 1207006482449645572)) (node (lf 134702859460787) (lf 98966650126366) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858317001) (lf 918839882200645690) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 7231862344203410636812) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 3408241) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 109963377180726) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901657) (lf 1044951121422778380) (lf 8120901657) (lf 8120901657)) (node (lf 139104664461493) (lf 7674647256766074994708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 13825761358) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 819741997224280094) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 950362887414054962) (lf 1892515) (lf 1892515)) (node (lf 141304224768245) (lf 9002947946860493013028) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 8707709977384637136946) (lf 9597689991)) (node (lf 1417385) (lf 139648178307096) (lf 1417385) (lf 1417385)) (node (lf 59928551661581) (lf 1080977171810222158) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 747672308692598792) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3424585) (lf 8781713131959281877052) (lf 9961593105863866925062)) (node (lf 34638441930791) (lf 11274764328) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 8855355995265201438784) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 1098955282677432332) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759285257) (lf 3187075) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472877) (lf 17046683706) (lf 139101174472877) (lf 139101174472877)) (node (lf 12765696388744587329562) (lf 1062965520469164052) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 16712130791) (lf 9002947938064399990804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981128999074) (lf 1080953531370700830) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907571875973) (lf 7600923336363444011038) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 127558314950712) (lf 7852564549) (lf 7852564549)) (node (lf 1720444884832141374) (lf 846767993437749286) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 155659) (lf 141304358969537) (lf 1153025969352065062) (lf 155659)) (node (lf 11342766217) (lf 864790095440904244) (lf 11342766217) (lf 11342766217)) (node (lf 57729796874309) (lf 7084369471799921393704) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1044957721847988286) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520455) (lf 3309867) (lf 1071960072789655608) (lf 11342520455)) (node (lf 1089971177462849698) (lf 1080958478770372632) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 61028331806735) (lf 7527091336166825705524) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1071931485487300616) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3318163) (lf 1153052360450097232) (lf 1204243)) (node (lf 66524279136309) (lf 16644407416) (lf 66524279136309) (lf 66524279136309)) (node (lf 581655) (lf 950352988990685192) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 801718802756026382) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014031999119) (lf 107212584632344) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 138552156323916) (lf 69823216705591) (lf 69823216705591)) (node (lf 1024093) (lf 950362886608748582) (lf 1024093) (lf 1024093)) (node (lf 141303956185305) (lf 7010564478907416199204) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 1062942977796014122) (lf 7158066364012550996100)) (node (lf 128654337392778) (lf 1135017070347386952) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107132035269) (lf 9150539916047970631720) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 1062977069569114216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3178809) (lf 1062977062656868408) (lf 9597722763)) (node (lf 33538930286613) (lf 954846689523875864) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 1144014369366425654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3309929) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279021593) (lf 12080070708) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 140752454746120) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 1153052356020912142) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1400995) (lf 12214362166) (lf 1400995) (lf 1400995)) (node (lf 1144019871287656606) (lf 139654889193596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942183) (lf 1004407181917274154) (lf 942183) (lf 942183)) (node (lf 17114816755) (lf 7010609514903689986084) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 1153052357899960362) (lf 10000375941)) (node (lf 25841409253391) (lf 10200924184) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 918834391085056054) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 666607515399782408) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 147339658502148) (lf 3473729) (lf 8560172059089269456956) (lf 147339658502148)) (node (lf 103915996881045) (lf 109961766567966) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448521) (lf 1135012667535654970) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 9002749775282748817420) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 3506545) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 140751649472524) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513076) (lf 855765297222058004) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526037914533249156) (lf 16107462768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 927828389891784734) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1062965522482430002) (lf 1990851) (lf 1990851)) (node (lf 141304224719037) (lf 1153049058962374692) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 7674701316454277955634) (lf 11208351879)) (node (lf 1974445) (lf 9371657641756916432920) (lf 1974445) (lf 1974445)) (node (lf 130305886871749) (lf 864791188308672558) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 3359055) (lf 1153055657642852412) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 113260972589096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 9150666030031676768320) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 8707709956493916209164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (node (lf 138551351550124) (lf 116561118134336) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056413) (lf 950352990869733412) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 1153049057888632852) (lf 17114783975) (lf 17114783975))) (node (node (lf 1384489) (lf 109962706837576) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 8855337962174994251806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 17181597752) (lf 16443580645) (lf 16443580645)) (node (lf 141304358985967) (lf 1044926379994841126) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204357) (lf 141304224686273) (lf 1153035864956862502) (lf 1204357)) (node (lf 15637749925) (lf 900827140072210486) (lf 15637749925) (lf 15637749925)) (node (lf 99135754527527676485877828) (lf 900812289283145768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 140751649882174) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3506479) (lf 1044939574134423608) (lf 13490004101)) (node (lf 1482805) (lf 83566776401944) (lf 1482805) (lf 1482805)) (node (lf 12322920481182758551566) (lf 7600923348458071916596) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104396091565) (lf 7231970428395444469768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3473761) (lf 1153052362060709992) (lf 12013707411)) (node (lf 31339772715033) (lf 12214255662) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827033) (lf 950362884595482632) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 882783596854050830) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552427150) (lf 1135014318682636312) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638307647519) (lf 136353267253326) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 1044951123167608870) (lf 14832804045) (lf 14832804045)) (node (lf 1121531563521933528) (lf 8707664933691781955620) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7674692304856976687146) (lf 2483101701)) (node (lf 15906218155) (lf 1117004870861127756) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 109962706092078) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 140753059438696) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3359035) (lf 140753326932024) (lf 10403045515)) (node (lf 64325255864341) (lf 9150449835259330035736) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434573) (lf 9150449851752004452406) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 9003056017858387312648) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 3244397) (lf 117110136283269) (lf 117110136283269)) (node (lf 94300641405253634983526424) (lf 113261777895476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973385289) (lf 950352989259120652) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 7231862348601457147924) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348927599102173218) (lf 12885426211) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 4362592313) (lf 7084306415907579953182) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 1044957720505810986) (lf 1892581) (lf 1892581)) (node (lf 68727329366077) (lf 9002857874867945439268) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 882803388063350834) (lf 13221666949)) (node (lf 61026049810447) (lf 105563317338136) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 139649520484410) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 6567779555349635563528) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11610988677) (lf 3178821) (lf 8707800054874742849596) (lf 11610988677)) (node (lf 846776247694688404) (lf 131951999451166) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948553) (lf 1135023662652096570) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788341966) (lf 801717703244398604) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12282159251) (lf 3277173) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 12885426234) (lf 68723839311925) (lf 68723839311925)) (node (lf 761931) (lf 950349691261059092) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 1098959680723943444) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30239724199943) (lf 16643981379) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 7084369466302363254814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 122608163455032) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 1153055656032239652) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 1153035865762168882) (lf 7305658333200028598407)) (node (lf 1974465) (lf 756688304174596120) (lf 1974465) (lf 1974465)) (node (lf 114912724033677) (lf 113254932627502) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 7231889363602151653384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394254614662) (lf 3490127) (lf 9002947961154144174142) (lf 927828394254614662)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 9150503904843137646664) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 1153029266142167052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972861642219094152) (lf 3539325) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244535) (lf 139650862661696) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 122606552809508) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 6936723459416915230756) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174537) (lf 131952939393136) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9298275992726942973982) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 950367286131720252) (lf 15906676933) (lf 15906676933)) (node (lf 141304358887615) (lf 140748628885542) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204359) (lf 1157564759124410560) (lf 1153051258119880742) (lf 1204359)) (node (lf 10994736881380318601250) (lf 927847087293972544) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135754527527676485877768) (lf 7822284270745919422504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1062965523690389572) (lf 1908841) (lf 1908841))) (node (node (lf 13490135177) (lf 3391797) (lf 936856480001851448) (lf 13490135177)) (node (lf 64325255864371) (lf 7379508360984463310872) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967695) (lf 9150503893848021368884) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 1153024867827154952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 3162467) (lf 1153055660998295662) (lf 1220629)) (node (lf 35737953542169) (lf 13690830894) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728711) (lf 950373879711924232) (lf 1728711) (lf 1728711)) (node (lf 68727597867061) (lf 8560136005003482988558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 532505) (lf 11275624488) (lf 532505) (lf 532505)) (node (lf 106115691372703) (lf 136353669906516) (lf 106115691372703) (lf 106115691372703)) (node (lf 2089183) (lf 1098994318696153126) (lf 2089183) (lf 2089183)) (node (lf 8523849851) (lf 846766893926121508) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 7674701312056231444522) (lf 4630618117)) (node (lf 11611185293) (lf 1144030866671910996) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 136350985551918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 140753461993582) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3522875) (lf 7231979464182001549372) (lf 13624500363)) (node (lf 64324987297813) (lf 8855337958876459368472) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 9298077847537477845046) (lf 5436448841) (lf 5436448841)) (node (lf 69826438094895) (lf 6051198665889813790732) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230218758660702340) (lf 3211631) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064487979) (lf 138550545711156) (lf 33539064487979) (lf 33539064487979)) (node (lf 991321) (lf 950363984375562252) (lf 991321) (lf 991321)) (node (lf 136905641205973) (lf 1153011674492731412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99517413531813) (lf 13423108168) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744829) (lf 9371702681051725103134) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876131) (lf 140751649718314) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 9002866882067200196644) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 1071954575231483954) (lf 1006706695)) (node (lf 61027123585039) (lf 116558433779736) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162629) (lf 1144024268058640456) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3293509) (lf 8707908141265799938108) (lf 1171471)) (node (lf 1098981675319459988) (lf 11544100904) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728707) (lf 8855337980866691924032) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 882782497342423052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6715326495144419672198) (lf 3424633) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1423205656064114740) (lf 14227767354) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1007699) (lf 1004407180440879124) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 9002857866071852417044) (lf 8523800631) (lf 8523800631))) (node (node (lf 88859811120682653817520134) (lf 17046986878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 927828389891883038) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 116011630624824) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 6936777503711955402790) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 40134926082057) (lf 3260711) (lf 1153051258925187122) (lf 40134926082057)) (node (lf 63225878470707) (lf 7822176175558769311768) (lf 63225878470707) (lf 63225878470707)) (node (lf 130305886822541) (lf 918839882200645678) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722662989) (lf 8560090965708674318344) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1171593) (lf 3359063) (lf 1153035866970128452) (lf 1171593)) (node (lf 1107989974220161190) (lf 12215222326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9002984002601856041108) (lf 9298239993616737894484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177961) (lf 1153035863212032012) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959676955) (lf 3441023) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 131954818023496) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728667) (lf 1044957720103157796) (lf 1728667) (lf 1728667)) (node (lf 13872496543862660726840) (lf 8781397866791225835556) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 57728185999397) (lf 139649520787582) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 864783491727212584) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1062965523153518652) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099733975230) (lf 8707709970787567370278) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 155653) (lf 141304359002353) (lf 8560145025396877279270) (lf 155653)) (node (lf 11342766245) (lf 112163272884270) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 7084360464600666636328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 140751649865788) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152083657170950) (lf 3162411) (lf 936852081955274808) (lf 9740205152083657170950)) (node (lf 133602945179827) (lf 864785696656195608) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854107422429315212) (lf 1117004865827602478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 936823494652919816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1712269) (lf 3359067) (lf 8781695128555888640080) (lf 1712269)) (node (lf 35737953558581) (lf 13825835086) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 950349690455752712) (lf 729111) (lf 729111)) (node (lf 17248952529) (lf 6567779558648170446862) (lf 17248952529) (lf 17248952529))) (node (node (lf 2080563215) (lf 10201096216) (lf 2080563215) (lf 2080563215)) (node (lf 69823350956063) (lf 116561923440716) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 140752454975524) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1153014974101405732) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1153019372550635562) (lf 1597579)) (node (lf 128654404575394) (lf 954873085252239432) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107132035271) (lf 8855364989270316662824) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 1071972723750453328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 3424567) (lf 1062963868517138488) (lf 1006739467)) (node (lf 64324987412517) (lf 9150404799263056248856) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 864791188308705334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 8781532959386884407304) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645284720644) (lf 3211625) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35737953443865) (lf 16912449582) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 1071972718918615048) (lf 1826967) (lf 1826967)) (node (lf 112434676557187077582389300) (lf 1153035863346249742) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 417827) (lf 12080930868) (lf 417827) (lf 417827)) (node (lf 139650863194294) (lf 139654083887216) (lf 139650863194294) (lf 139650863194294)) (node (lf 876645) (lf 122606955462698) (lf 876645) (lf 876645)) (node (lf 17114833147) (lf 1071946878650089508) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 1153035865225297962) (lf 10000343173)) (node (lf 130303739076749) (lf 86871619387416) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1116991675178090548) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 7674476113383164837896) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1207006482449645572) (lf 3375425) (lf 9002866895261339729980) (lf 1207006482449645572)) (node (lf 99517816152213) (lf 100066161770526) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 927847081589604410) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 7674584201973245181964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691241495) (lf 3441009) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 112162400469046) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 1062965519932293132) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 9002812830075578630164) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641602578041397330052) (lf 13826023502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 86865311285278) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1004407182454145074) (lf 1990891) (lf 1990891)) (node (lf 141304224768189) (lf 1153035864822644772) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 8781496953679609561138) (lf 10134560903)) (node (lf 16174653609) (lf 6198817661073102192664) (lf 16174653609) (lf 16174653609)) (node (lf 59929625468941) (lf 1117024660526923888) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 6936723444023752441864) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480971) (lf 3457353) (lf 9003074060844199149628) (lf 10671480971)) (node (lf 34638307680295) (lf 105564391079976) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 7822347334334842257472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171728) (lf 140746884055052) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3825410057) (lf 3219847) (lf 3825410057) (lf 3825410057)) (node (lf 139100905971885) (lf 109964048269376) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827037) (lf 1071972719723921428) (lf 1827037) (lf 1827037)) (node (lf 16712130743) (lf 1153035863748902932) (lf 16712130743) (lf 16712130743))) (node (node (lf 1035920284480454790) (lf 864783498371137576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 8855301933377975222302) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 129756532932664) (lf 7852564517) (lf 7852564517)) (node (lf 1720444884832075838) (lf 855775192826708006) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358904001) (lf 1153029267886997542) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1080971125033140276) (lf 15637749927) (lf 15637749927)) (node (lf 44535120437257) (lf 7822239234749645635624) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1062972120357503038) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004103) (lf 3326251) (lf 1098981670956531768) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 1116987275789402136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 9150404814656219037748) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 1098953083654176776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 3375457) (lf 1153055658985029712) (lf 3422724115)) (node (lf 35737953558569) (lf 16912842876) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 950357387037261832) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 6936777490517815869454) (lf 16577880243) (lf 16577880243))) (node (node (lf 999886538786652302) (lf 819744752580083736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576082975) (lf 139651667968076) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 1004407181648838694) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302812360920) (lf 7231925407792333471780) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1071950177184972842) (lf 1089541)) (node (lf 11611234469) (lf 1144024269602144328) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 9372026945722454507560) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487591464) (lf 1062977070374420584) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 3211577) (lf 1099005860212703288) (lf 10403029131)) (node (lf 64325524332597) (lf 7379562404179991855128) (lf 64325524332597) (lf 64325524332597)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 9002947931467330224136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190661) (lf 3342697) (lf 99516071190661) (lf 99516071190661)) (node (lf 94298575369917379513745432) (lf 105565196386356) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9076798002143725928598) (lf 950340894631034892) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 6567779561946705330196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 756691601904173086) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 950367284923760682) (lf 942187) (lf 942187)) (node (lf 17114816747) (lf 7674692301558441803812) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 1153055656434892842) (lf 11074117765)) (node (lf 61026049810471) (lf 98966247473176) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 1116992774689718326) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 6936642379230459625480) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11610988683) (lf 3506497) (lf 8707746011679214305340) (lf 11610988683)) (node (lf 134702859460773) (lf 112160789856286) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948559) (lf 1144019866924613690) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374758) (lf 1153011673955860492) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268893319) (lf 3178869) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 136351656640566) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564270233) (lf 950352989393338382) (lf 14564270233) (lf 14564270233)) (node (lf 9298276040563618382004) (lf 882786895388934164) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1080950779504082974) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1098994319501459506) (lf 1990819) (lf 1990819)) (node (lf 141304224653501) (lf 9003074047650059616292) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 9002866889763781591090) (lf 13355835527)) (node (lf 1581225) (lf 756688303369289752) (lf 1581225) (lf 1581225)) (node (lf 112713566560397) (lf 918834384642424878) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8781397851398063046664) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892837519) (lf 3408207) (lf 8560226103384309628990) (lf 13892837519)) (node (lf 93696104730989123407757334) (lf 116559507521576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 9372026958916594040896) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 1153024868095590412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84122707067016) (lf 3441021) (lf 84122707067016) (lf 84122707067016)) (node (lf 138551150149804) (lf 131954281152576) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810587) (lf 950357388916310052) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 1153055654958497812) (lf 17114783927) (lf 17114783927))) (node (node (lf 31338833174565) (lf 109964250415176) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 8855355976573503766558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 17181696056) (lf 15638241477) (lf 15638241477)) (node (lf 141304358985919) (lf 1062940778772758566) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1335429) (lf 141303956250817) (lf 8781695105466144456742) (lf 1335429)) (node (lf 128104447385737) (lf 918841538581725238) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 1144006672785031208) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 140752455188542) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325701) (lf 3162419) (lf 1071961172301299768) (lf 92919001325701)) (node (lf 33538930286643) (lf 918817891967942680) (lf 33538930286643) (lf 33538930286643)) (node (lf 12322920481182758518798) (lf 9150449850652492824628) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507057627309) (lf 7674692286165279014920) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 3490145) (lf 1153055660595642472) (lf 12013723795)) (node (lf 66524279136297) (lf 475182) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777863) (lf 950363984107126792) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 1044913185855307790) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8191210140077751713934) (lf 1144021517937393688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672815) (lf 138552290541646) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 1044957720237375526) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315186392) (lf 8781451909986754379812) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8560136020396645777450) (lf 4630585349)) (node (lf 95119232770189) (lf 1144026468625399884) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 112161729380398) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 1099008065611399276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3391803) (lf 1099009158747635768) (lf 11476787339)) (node (lf 33538661720085) (lf 9298023787849274884120) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465225) (lf 9371810780636921724982) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 1153049057083326472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810731505810817156) (lf 3309933) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641436780481642561560) (lf 116560312827956) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901717) (lf 950357387305697292) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 7674584206371291693076) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773348921001831055364) (lf 12886237248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362575929) (lf 7600815249972386922526) (lf 4362575929) (lf 4362575929)) (node (lf 1925349) (lf 1062965521945559082) (lf 1925349) (lf 1925349)) (node (lf 68727329235005) (lf 1153024869706203172) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 936846584397103154) (lf 13221798021)) (node (lf 34637770711055) (lf 109961363914776) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634004080183119200394) (lf 918844286689706056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579047833768) (lf 738665109437841416) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13758472325) (lf 3195205) (lf 8781587031169715273788) (lf 13758472325)) (node (lf 1098981675319574692) (lf 136350046027806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360118984) (lf 7527172407557188288576) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144045712696983758) (lf 9002812825677532119052) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 3252619) (lf 10671546503) (lf 10671546503)) (node (lf 1423172670715281460) (lf 13422362682) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1007709) (lf 950350790772703252) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 140747420925972) (lf 2023543) (lf 2023543))) (node (node (lf 88858040197222780681601030) (lf 16644595832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 9150404802561591132190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 116011227922488) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131196) (lf 765703199876530214) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3162407) (lf 8781695112063214223410) (lf 1122313)) (node (lf 131954281644200) (lf 7084306412609045069848) (lf 131954281644200) (lf 131954281644200)) (node (lf 130306155323533) (lf 131948912001070) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 7674611221371986198536) (lf 1941613) (lf 1941613))) (node (node (lf 9597722761) (lf 3391829) (lf 9003056047545201262654) (lf 9597722761)) (node (lf 105015642742935) (lf 139649252048936) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 8855365006862502707272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 8560226075896518934540) (lf 16175194345) (lf 16175194345))) (node (node (lf 118757524684936) (lf 3359103) (lf 118757524684936) (lf 118757524684936)) (node (lf 35738356244527) (lf 112163608428616) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826971) (lf 1004407181514620964) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 7010510435711887654948) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728185999399) (lf 131954482970736) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 918828893258481704) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 950373883201585212) (lf 15906676901) (lf 15906676901)) (node (lf 140204578824383) (lf 7010609516003201613862) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335431) (lf 1157564759124345024) (lf 1153052357631524902) (lf 1335431)) (node (lf 10994736874783047434250) (lf 927847081589628992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485861384) (lf 8855301938875533361192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243881) (lf 1098994320709419076) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13490266249) (lf 3424565) (lf 1044942872669356088) (lf 13490266249)) (node (lf 33538661834789) (lf 9150395792063801491480) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 9298077846437966217268) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 7674701293364533772296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 3195235) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 13825065006) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023635) (lf 1004417075240370184) (lf 2023635) (lf 2023635)) (node (lf 66528306044981) (lf 8707709957593427836942) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 158333969612824) (lf 13087604776) (lf 158333969612824) (lf 158333969612824)) (node (lf 140200686117047) (lf 138552693194836) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826975) (lf 140751649685542) (lf 1826975) (lf 1826975)) (node (lf 8389615675) (lf 855774093315080228) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 1153025969620500522) (lf 2483200005)) (node (lf 15906218149) (lf 1117024662070427760) (lf 15906218149) (lf 15906218149)) (node (lf 8560226109437932765320) (lf 139649520484398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 140753462091886) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3178813) (lf 7674701321951836094524) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 92369580261406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 9150512902146787754038) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 7231790286609372577804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087049461892) (lf 3285391) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33539064487963) (lf 139650057355316) (lf 33539064487963) (lf 33539064487963)) (node (lf 729113) (lf 1004407179904008204) (lf 729113) (lf 729113)) (node (lf 136905641205941) (lf 6936723450620822208532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517145063557) (lf 13423370312) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559295) (lf 94568603566110) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 140752455024682) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 1153025969217847332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 1098976173398360114) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 131951596797976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 927853684967718988) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8781388844198808289288) (lf 7315742763) (lf 7315742763))) (node (node (lf 43433863536651) (lf 3342661) (lf 8781695117560772362300) (lf 43433863536651)) (node (lf 1499191) (lf 11274666024) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 9150485886046581620800) (lf 1990867) (lf 1990867)) (node (lf 62129856913489) (lf 936825693676175372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 1423205656265465908) (lf 16107044922) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1007691) (lf 950367283447365652) (lf 1007691) (lf 1007691)) (node (lf 7986798647) (lf 1153024868632461332) (lf 7986798647) (lf 7986798647))) (node (node (lf 100616656707719) (lf 17047249022) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 1080950779504181278) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 116012436029496) (lf 7852630117) (lf 7852630117)) (node (lf 9445872510601273245884) (lf 7010564480006927826982) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9740061028098481635332) (lf 3309863) (lf 9003083062545895768114) (lf 9740061028098481635332)) (node (lf 92484965266054652776169490) (lf 9150341748868272947224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854109071898132676) (lf 927847081589604398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 9002812823478508863496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026924169) (lf 3408215) (lf 1153049061109858372) (lf 14026924169)) (node (lf 1107989974220161174) (lf 1409082) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002017000365523092) (lf 9298276037806919712880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952557) (lf 1153049057351761932) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671579283) (lf 3473791) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 136352864600136) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 1071972720797663268) (lf 2056395) (lf 2056395)) (node (lf 13872496542763149099064) (lf 1153012775078117412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112224777) (lf 139651064365182) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 927833887449923624) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 1062972120223285308) (lf 1892455) (lf 1892455)) (node (lf 9445881521099197104318) (lf 8781496947082539794470) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90119) (lf 141304359002305) (lf 8781505954281794551846) (lf 90119)) (node (lf 92919941079177) (lf 116561319460910) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9150395800859894513704) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 140752455172156) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205152083657170948) (lf 3195179) (lf 1044938474622779448) (lf 9740205152083657170948)) (node (lf 133602810945683) (lf 900814493675225112) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898083468) (lf 819754092120686644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 1044909887320424456) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1712265) (lf 3391835) (lf 1153049061915164752) (lf 1712265)) (node (lf 31339772813353) (lf 14228488276) (lf 31339772813353) (lf 31339772813353)) (node (lf 680007) (lf 1004392885984198664) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 1153011674090078222) (lf 7852679219) (lf 7852679219))) (node (node (lf 4228112399) (lf 13087473688) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148527) (lf 131955086458956) (lf 34638576148527) (lf 34638576148527)) (node (lf 761941) (lf 950352991003951142) (lf 761941) (lf 761941)) (node (lf 141303956283609) (lf 801730897383931940) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1335443) (lf 3195139) (lf 846770192461004842) (lf 1335443)) (node (lf 1053936882281627786) (lf 1080973874818842696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 9298086847040151207976) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 140751650029648) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3506487) (lf 1098992666072973368) (lf 2885787659)) (node (lf 64324987412501) (lf 900803493190123544) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297806) (lf 918834384642457654) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 8560226073697495678984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 3228009) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023593) (lf 17046683694) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 1098994316682887176) (lf 2023623) (lf 2023623)) (node (lf 112434528969722038816768052) (lf 1153049057485979662) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656606) (lf 138555109113976) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 827459) (lf 950362886877184042) (lf 827459) (lf 827459)) (node (lf 16980599027) (lf 1098968476816965668) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 1153049059365027882) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 92369177608216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1144013272942362676) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 639585917635510280) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 147339658502154) (lf 3408193) (lf 1153025970828460092) (lf 147339658502154)) (node (lf 134702322573477) (lf 10603675678) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 954868679756480570) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 8560027917512914272268) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691175943) (lf 3457393) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 113261912113206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1071972719187050508) (lf 16711885013) (lf 16711885013)) (node (lf 134705544077493) (lf 1153019371074240532) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8412526040113757855906) (lf 14228414548) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 864777994169073694) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 950367285460631602) (lf 1925315) (lf 1925315)) (node (lf 139105067245805) (lf 8781695104366632828964) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208302727) (lf 3244321) (lf 9002857882564526833714) (lf 11208302727)) (node (lf 1581229) (lf 7526983234382605828120) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114947140) (lf 1144046258291196016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 7010510420318724866056) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3490121) (lf 1153051259596275772) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 109962437656616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 8855365002464456196160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138960) (lf 7674692288364302270476) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84628054252196339615170568) (lf 3375485) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565801316524) (lf 112163071557696) (lf 105565801316524) (lf 105565801316524)) (node (lf 1810643) (lf 140751649538068) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 8781695095570539806740) (lf 17114783987) (lf 17114783987))) (node (node (lf 8486322021408760414342) (lf 13087637550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 9150449838557864919070) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 134154579509304) (lf 6778560549) (lf 6778560549)) (node (lf 1720444884563640382) (lf 882796790993584166) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 8560226090190170095654) (lf 1106053)) (node (lf 128104447402121) (lf 1144021519816441908) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 9150404808059149271080) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1071979319612260414) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 3359023) (lf 140750105313336) (lf 110511187370119)) (node (lf 1089970077883973778) (lf 1144008873553674264) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12322920481182758551622) (lf 7379562419573154644020) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104396091621) (lf 140746615619592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3408225) (lf 1153051262549065832) (lf 10134659219)) (node (lf 35737953558553) (lf 17047060606) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104419557378146326) (lf 116007603994632) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16846315699) (lf 9002812826777043746830) (lf 16846315699) (lf 16846315699))) (node (node (lf 999903581552459926) (lf 954870333587488792) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705583) (lf 116562057658446) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369941) (lf 950367284655325222) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 7674647265562168016932) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1098971775351849002) (lf 872488965)) (node (lf 12684992683) (lf 927853686511222860) (lf 12684992683) (lf 12684992683)) (node (lf 128107668906181) (lf 9298275998224501112872) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 1099005866588143720) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3277113) (lf 140753058463800) (lf 11476770955)) (node (lf 31339638464533) (lf 7527136356769936703512) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 7527136373262611120182) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856929839) (lf 1153035862943596552) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108257235077) (lf 3178861) (lf 117108257235077) (lf 117108257235077)) (node (lf 94300641436780481776877608) (lf 109963242962996) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777753) (lf 950349690724188172) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 738671706507608084) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351717) (lf 1335354) (lf 1351717) (lf 1351717)) (node (lf 35738356260921) (lf 6715371534432717832222) (lf 35738356260921) (lf 35738356260921)) (node (lf 942147) (lf 950373881993625642) (lf 942147) (lf 942147)) (node (lf 1144052860663513322) (lf 8560136017098110894116) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 846774590507515954) (lf 13221601413)) (node (lf 34637770743823) (lf 100065759117336) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 1144014372453990454) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 7674512142180183867400) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13758472331) (lf 3522881) (lf 1153029269363392572) (lf 13758472331)) (node (lf 134702859460757) (lf 113260301500446) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 1135017065582231610) (lf 14027432137) (lf 14027432137)) (node (lf 1080995317913796814) (lf 747674507715854348) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282175639) (lf 3195253) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711884953) (lf 1004407180038225934) (lf 16711884953) (lf 16711884953)) (node (lf 9150688575524852891828) (lf 936830091722686484) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368103) (lf 16643981347) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1144001175226794014) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1099000916571226162) (lf 1597603) (lf 1597603)) (node (lf 141304224522429) (lf 1153051257985663012) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 1153025970157371442) (lf 11208417415)) (node (lf 16174817449) (lf 6641584554839210524696) (lf 16174817449) (lf 16174817449)) (node (lf 121510062301381) (lf 105557411708974) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 1153012773199069192) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3440975) (lf 8707800055974254477374) (lf 113810124955787)) (node (lf 93696104730988573316399126) (lf 131952670539816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 7600977402648716738632) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194349) (lf 7674701295563557027852) (lf 16175194349) (lf 16175194349))) (node (node (lf 972861642219094152) (lf 3473789) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1135012671898681516) (lf 136352327729216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827027) (lf 1004400584444756004) (lf 1827027) (lf 1827027)) (node (lf 16577781943) (lf 6567788577942053109796) (lf 16577781943) (lf 16577781943))) (node (node (lf 22542605918217) (lf 112161730093132) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9150539910550412492830) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 950363987596787772) (lf 15638241445) (lf 15638241445)) (node (lf 141304358953199) (lf 1071947978161717286) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1597573) (lf 1157564759124410608) (lf 9003056034351061729318) (lf 1597573)) (node (lf 15637749897) (lf 1135014320695902262) (lf 15637749897) (lf 15637749897)) (node (lf 99135754491495030974873608) (lf 7379562412976084877352) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15503777959) (lf 950373883738456132) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 3195187) (lf 1098982770468175928) (lf 110511187370117)) (node (lf 31339638579237) (lf 6715425574329711493144) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300615) (lf 9150485879449511854132) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590605) (lf 8560136001704948105224) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013756563) (lf 3514795) (lf 1153052362329145452) (lf 12013756563)) (node (lf 66524279136281) (lf 12885426222) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 1004407179635572744) (lf 2023641) (lf 2023641)) (node (lf 68727329415221) (lf 1098956382189060110) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 253977) (lf 10940039198) (lf 253977) (lf 253977)) (node (lf 69823216672799) (lf 139651802185806) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 1062965521677123622) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410180968664) (lf 9002812838871671652388) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 8707709972986590625834) (lf 1409392645)) (node (lf 130303739125925) (lf 1080980469741125716) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 113261241024558) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 140753327775852) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 3440955) (lf 140753461166136) (lf 13624270987)) (node (lf 64325524299813) (lf 9371810764144247308312) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843434569) (lf 7527172402059630149686) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 1153051256106614792) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954846693886673028) (lf 3342701) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399027) (lf 131953475846196) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 116007872430092) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028053) (lf 8560027921910960783380) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88255274414891845003001860) (lf 12885450816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 8855193846986918133790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 1071972721200316458) (lf 1990885) (lf 1990885)) (node (lf 68726792364093) (lf 7674701308757696561188) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 1044932977064607794) (lf 7231862348606289805445)) (node (lf 61027123585063) (lf 112160387203096) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 1080973873275338824) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 6936714436824497684488) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13758734477) (lf 3227973) (lf 9002947960054632546364) (lf 13758734477)) (node (lf 1098981675319574676) (lf 138549069316126) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 696403) (lf 7600959383852160712768) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 1153019370537369612) (lf 1974385) (lf 1974385))) (node (node (lf 12282224791) (lf 3375481) (lf 12282224791) (lf 12282224791)) (node (lf 11658900736126696767540) (lf 13690830906) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 761883) (lf 950352989795991572) (lf 761883) (lf 761883)) (node (lf 8523817079) (lf 8560136008302017871892) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120685952419553314) (lf 16912769148) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 9371765731446508404766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 122608297689144) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345000124) (lf 1153014974235623462) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134925950983) (lf 3211559) (lf 1153049059901898802) (lf 40134925950983)) (node (lf 1466419) (lf 7527028270378879615000) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 139646432919598) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 801715504221143048) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171597) (lf 3424597) (lf 1153052359242137662) (lf 1171597)) (node (lf 135802505322663) (lf 1409070) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 8855365009061525962828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 8707800028486463782924) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118757524668552) (lf 3383707) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738356244511) (lf 113263120072776) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 950373881590972452) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164280) (lf 7674593222366639472676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727112241161) (lf 136352529481848) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 1116987276863143976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1004417078730031164) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388927) (lf 7674692302657953431590) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1597575) (lf 1157564758855909568) (lf 801734195918815274) (lf 1597575)) (node (lf 10994736881380117200906) (lf 1080969471201927232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614661) (lf 9150449844055423057960) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 140751649931332) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261243017) (lf 3506485) (lf 1062957271447273528) (lf 110512261243017)) (node (lf 33538661834773) (lf 7084369463003828371480) (lf 33538661834773) (lf 33538661834773)) (node (lf 113813078204559) (lf 8855392017465150701620) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 8560145008904202862600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10182836929063844724740) (lf 3309923) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638497305) (lf 14227767342) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728663) (lf 1044951121154342920) (lf 1728663) (lf 1728663)) (node (lf 66528305913909) (lf 1153024868229808142) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 303139) (lf 1409187) (lf 303139) (lf 303139)) (node (lf 140200686117023) (lf 139652204838996) (lf 140200686117023) (lf 140200686117023)) (node (lf 761937) (lf 140752454991910) (lf 761937) (lf 761937)) (node (lf 8523833459) (lf 936838887815708708) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 1153029268155433002) (lf 4630683653)) (node (lf 12684992653) (lf 1135039060579942512) (lf 12684992653) (lf 12684992653)) (node (lf 8560262138234951729288) (lf 819754099771097140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 140753864646772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3244349) (lf 8560145037491505184828) (lf 1155085)) (node (lf 103915996995749) (lf 11544018974) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965261) (lf 9298276005921082507318) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735787) (lf 1153002877862707212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087250813060) (lf 3342703) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 67624059232307) (lf 12214288438) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 950367282910494732) (lf 8120901705) (lf 8120901705)) (node (lf 136905641074869) (lf 801722101290909716) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125906229469349) (lf 13691543628) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559293) (lf 94568603664414) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 116010422566962) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 1153029267752779812) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 140749434191922) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 136349643374616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 1080976072298594380) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 1153011673687425032) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863667727) (lf 3293511) (lf 9003056046445689634876) (lf 43433863667727)) (node (lf 34638441930803) (lf 98967321215016) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 9298059838636526469184) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1044912086343680012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677893641) (lf 3473785) (lf 1677893641) (lf 1677893641)) (node (lf 106115557138605) (lf 16643981370) (lf 106115557138605) (lf 106115557138605)) (node (lf 614427) (lf 950373880517230612) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 8781505944386189901844) (lf 16712130803) (lf 16712130803))) (node (node (lf 127005875314855) (lf 107212987285534) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 1144001175226892318) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 127550328823864) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 8560090982201348735014) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143286557491204) (lf 3326247) (lf 1153055656971763762) (lf 9740205143286557491204)) (node (lf 92487031319406406334308386) (lf 810742501127651352) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8117504253868195217548) (lf 1080969471201902638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788193594314408036) (lf 846751500763332616) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1712271) (lf 3424599) (lf 1153051260133146692) (lf 1712271)) (node (lf 1107986125593821334) (lf 12886310976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729171) (lf 950336496316022792) (lf 729171) (lf 729171)) (node (lf 16175177937) (lf 1153051256375050252) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671579275) (lf 3506559) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956087) (lf 138551887888456) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 1098994318561935396) (lf 1663131) (lf 1663131)) (node (lf 141303956300021) (lf 6567806592340562624548) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 57728185999369) (lf 107214597963822) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 1080956277062221864) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 1071972722408276028) (lf 7449944167) (lf 7449944167)) (node (lf 9445881518900173848766) (lf 9002857875967457067046) (lf 9445881518900173848766) (lf 9445881518900173848766)))))))
set_option maxRecDepth 524288 in
private def p38398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x318473a80a72306115c35185bd0cb219843278eab0ee20934394821d129a22164b1888498c3199c1144bf59c8a3a8c37d88499d5212042318b02890f06840df8e4f02163a14086870705c20a0444a882511a6253424391771d460f0c2f1803f09c61c9c1ea87710ee6101c7538eaf0e021952243ce8505c2068438381bf1c9e04341408895104a22ac0f582131d4e1dcc199c0b1066506fe0858e85034e01440df8ea90bea07240e681eb040a084c14982cb058a0b447348ea71d2a39e475681a10c060b842eb870718c21ec475786fd0d4219843338eab1cea093419d81d704fe21dc4b28896837f01440858e85034e06fc722884905260b2c16282d11d2a39e475687b3034a1c1c2ee8c61039216cc2da85ef1d4e1dcc392894d104a21d444a8bf51cd2322c13f833b090e39d2645c2dd03c52fd60d281f505c22fd2630c707034a31847424849837e3914028810b1d0a069c0e681c50b6e17e41028ead1cd2212473a8c8b053639e4089911f027a04d40a78c9b8a9205d2645c0f71c92092c58848498216069c89081bf1c8a121e0578226837f19d4028810b034e02fc0df81cd038a459c2db85ef0bf617e41028ea30902118c8b18ead1d0a3a9c3b98c9b1cd239e41708849191506fe2438e7500a2042c742829305960b141688e951cf23ab43d981a50e0e17740df917718c307ac10282131cd23a9c17087730e4a25344128875112a2fd62218009050106fe7568e79017e19d40858e85034e3a8c2408463037e072410282131cd23a9c170877318963184424c76505fe14643c941bf82163a140d385b30b6a17bc0df8ea717ea07d473481e50032089a243c0a7090e46141658e94890f02fc33a805102163a140d381cd0b6e17ec2fc8ea31d5a118c24091651881120624385690901042e0d3823d047208ec1168ea91d2a391473a865d014e45f48bf8ea30bf6461c0e581eb040a084c1308e691d0a3a9c30188491c9e042c09e85d5078e13842798ead0f660ab43b98729129e2544414882d124a24cc3158683080e115c1f6410b8346042c0898e7906760b8410f888912aa0a5444c827c90933a9c2ea8e85078e391474a811b006e0aac424845707da0fc42a284410a5245240588a4c9093029c32e81a30192210442488251062221449a821f0d060d3c5965187a2fe3a8c2fd823d1d5208e474a823b1c8a08b473a917d014e197414991851c9e461c73c82c71d5a177475687b31d0a393c01b80a70cba346c8c591938d064646064918f926a46364858848a3170f1c22b83ed07e2151427c859504ce46261da8b70a30f00dc1e380a703460cec086821f110a209442088530192048c22b84e107e14616149865d03460b141688e851cf23ab419d85dd0f661c1c10f88851112209441688bd129a22641ab8725062209fa8bfc23b1c8a08b473a80a7047a3aa432e81a304723a542ef8463007645fc8c18e790676087c4428825108203228c1c03b07860b141638e4f1d5a138c06483d72303211446bc95511ad45fe11d8e45007608f475484630bbe0f0c11c8e95045a39d48be80a70cba068c0d38263039616dc2fc8ead0f661a0c4978933104a20b444288d7043e0f5c19d84e31cf2458c727517d814e19740d181a7002600b402a81c100a23a8c72783c30bbe118c0648841108a2094416888511ae087c1eb833b09c639e48b68eaca2f70144727804d1c8a00b400883c3034e16d42e985f50bf23aa4756846309c60f5c46b882d108a089c73a9179814e03228bbc1a700aa17ec0e44c358152392405380f71c8927be61a89ef049a096473a8e49016a088a8bac93322e7255443651718bc200f40dc516f8ce202ec114516d8e160a3a8b3d1671c9e3a148b5c299056639e475691698bf21c2c14780130399459e02881cd0b6e17e47428ead22cb0a6c73c916382260a3a8b0ce491d5602d43368226a2bf0a2414580130b6e0732352c6a50b6a1aa28aec1a300be092c0ec485f92ee217a8adc5f30fa5456638582c70e9d455e1938311065229c288dc31506562a7a7abd11b22293cde7ab8f3705723eba7abc2b705763d5a62cc05d0c0607625fbcbf70c46316288dd1190db2446a8aac0bb0b053a9605a8667045539ce4ad895d119123964a488e48caf195c1268eab08163a9232bce75081639ca32ac6570b66195289ec599227910be21784210a5934f633686ce9a7734ec69e852ca2a71fdc3685151a25e06548a7c17f0055110e30181da887b110c28a843ca29b0f1c27985f707e1452e3f8881e8cd319ac3348582a29315340b951478a9a05d28a2c90f0c5f25ac47a462d8c5e168c316514382fe02f2479c96b121d20d641a88f2a28304c40b9513f8b320fe422484c3094944f61fc84a8a277112423e51398e1e0a3a369c66d04551b4636985bd0da144de3b683a8a26b153c0ba417790ca245c4bf416d82ee14640b6467f8cba19fa899c26d0392004411351318bfe197c35e512f82a205f40ca46898d121a5c2e8512d8d161a642e8512b860a0dcc894c27905d5449e13c834d057944961e184c1097e0f4a891c543062e1de25f3c6dd0db6436a534ca6917ce065c5594c8da246323465983091929448e5598aa5060a2a72646c31b061e3232534c19b033229a2058ce4f02c23a12056c0ad0162160a890c5c90b6a01440e6511f82260a3288ec19f0369) (ReplayFast.packedGroup 6 0x110e4b1887486b3069c02a85fb03950d562ee83c30076118c1eb87230d050cce30387850c9d0cc64168878857f16c4419892080db0f2403684a10c22101212bc6630cca160a0dfc6610d99048e0d385f90e160734009828c82171f2c3c2874a8163069c0858e85037e393c058829322d5048643b8965110d02c60df8e4f02163a140d38123040a45dc751825708860b7c73a80b11d3a04840e4800f03ca078430682dd05e23a9c73c85d9021a0afc19d8e95059a3ab427187730e0e0d5414042bf8216048c16f8e75040a02c474e81a70242072400781e50c263aac32f81e105e239e40268e45014e0b7422181bf1c9e22ac44c882d1112087a058c1230886081412b82bf016104860df8e4f0bf23ab40858123040a45dc2f7843d06663a1475387730ba616cc16f8e750886095c751803f0786069c0f181e500b201ac72480a906b2048474e82f11cf20434383800d0e4e0cc4411435985ba06fc72785f91d5a042c091820522ee17bc21e83331d0a3a9c3b985d30886095c0588e9d05e20d6216fc205034e0b7a221c2050216069c0d18e7505bf0b7c0e485b504490b7e007801103ca16f411342bf840a095c08581a7024239d411282230b6a00440e4412186720d140904257821645dc75181a7038e45ec0e240b18216048c10281a70162004400c81c90b660792090ce79057e3a52058c1bf1c9e042c091820522ee3a8c12b8ead09c6178c74281a7024201340e485ef0bea3a9c754877305be02c474a82bf06b339e438388ab06ab1c9c44a833192c62532058ce4f09c6178c74283af0f661ca44a78829115a02c419842df8b66048c10281a7191504860858123040a45dc0d3812105ba21242fa81c9001e0782090c1bf1c9e042c091820522ee3a8c12b8ead09c6178c7428121057e3a541d788490bea1aa41ac88bf105a254439487710ee63a9c30686fb0c9d04867278ead09c600fc73c810d1156225441288530241095e0918205037e393c0858e85034e17e40e382c7059a39e474a810d066e0b7c1d7827d112a209445e8354824706fc727810b1d0a069c73481a102463ab42fc84431d3a0b8c2438e95059a071c0e681eb042600440098ea70c06216c12b81d710ee20a444b88ab22da39e2455c10d04f9095e12482571ce9216e8b68e79068a22aa243c10b1cd2110c2438e75034e3a7457b825784ae09548b045af910a22f2221c1231d5a39a40d081bf1c9e042c742885b1d5222c474a84431cea16bc016804d00aa39147518481014e177c2318c412306032473c8841021a0b8419d8825112a09f22d7c1231d5a216c4588e951d52110c73a865d0bf239a40d081bf1c9e042c74281a7039a0b1c73c810d05c20cec13e8899105a222461a821e8887048c756885b0bf239a40d081bf1c9e042c74281a7125207240e681eb04260b1c7538e79021a0b8411180a3016a02bc7248e4500be00dc22188771052209c44b800d0b5e0a02494cea9034e00440268055044e391475184810cda118c4f78eaa91633aa42fc810b034e0b340e6804d00aa3914751848108c63102455c2231ce9216e0918ead0216216c74a82cd0fa20ee41b7485b8216069c2438e7510ab199c112448782463ab40df810b016205b453f82c71cf20cec54141239cd2121c0914831910a2102243c10b090e39e416e8e8505c63a744188e95037e3abc1de8e85016205b41da8a849063069c15f915e905f0f1c02a85fb07d9195e3f9881e866713842718ea304eb0f1c02a85fb07dd048e73481bf1c9e3a1413a81eb04263a9c2eb87730c06048c27084e31d460f1c02a85fb07de101c3158929105e22bc19941239cd209d41098ea70c06042c74287730bae07ac2438e790e2606840df8e4f034e346c32b8ea3078e01542fd81cd057e048c313862b080e0fbc1f6859309f2145428b854710620cbc45588ad104a20a443a885508860004004812090631b5c74a83c71cd23a9c3018e850ee6175c38981a11a3a0eb475783af1042207c74e87b10fda1fcc39487db1d5618644a6846b0d122094251828510ea32f435b81d6824706844918925104a20a443a885508860004091465784ea084c75386031d0a1dcc2eb81eb034206fc727803f0cae1b5c3138923124a2094414887510aa110c091c0090245195e0df8e4f007e0f341e1827504263a9c301810b1d0a1dcc2eb81eb034220c4412887503ae0ccc456882911aa253c1ea86570e510cce1998e848caf042c7428773090e39e438981bf1a361ec432b8ea90f663a5415f8c451886151c27d46578bea1a8433086670cad20c61e185d711a6248c4a683d70c4e1ca422b867d0f6220c213ac1bf1c9e042c74291771d460f0c2f1803f09c62fd475387730c0607d489087290f6209d443a882511a6248c1eb862708ae1b5c33e88318d4a3aa213ace8503ea180c0d08e4f0886002413a86d70c4e24944148855024302c409042759c9e3a1413a83ad065e02c445881211062216a890c1f50c06253c41488ad124a0cbc31383ad0dae09d2354ce450bea3a8c2f1810b034e1ec475786fd18c21aa473a8457014e460a5fac10b22ee3a8c2f184871cf2069c2f781c9038e00440268e4517ea212463091211cea1ec405386a908ae460a424ce4510923a8a890c10b22ee3a8c0df8e4f09c617bc2438e79034e071c0e4804d1c8a2fd400885e30342)) (q (ReplayFast.packedGroup 6 0x1304373520b834e482a95cc8cf076d4ade8d583b6a56b1ea43d385d0a56715b42c087daa563257447152af8296026c0b752ad8e661d0c8f052ab8ef6255c4bac97712ea1f8a44cc95511314aa68d6877aa54f1d94952c7390f214a8e3d1838b0eb61f8a950c7650f294a7e39c878ea53b137c296529b8b361b143fc87fd0eda0e8a8fcc59d07f2132c8fc5299862a4a5e3ac877aa447152491151998b3a0e848cc529583a23fa2949c59d0d8a03b43fc852724254a4606a802a89cf135c2734c578c42189462b528f87ea106a946c95b251725744a252098a8e4822944c803250f1d843c85285879e104a911c745244513e626c859509f14a0e0ff8e5ea50310ec93fc52902dd23e648b88f8a4fb0c9418c8a7ea4f73ac472e81f11cd923ae4bb88eaa4ef1d5c93b4c618356318293cc39524cd49de35a86e70fce47444a0527591422312904c4d9241147ce282850305d9467626c91f2929313648ce49479292251a939c5190a561e42938c5970d221f4a906c5830fa648343488454a0131d8c318878c9fbb3f7480482a51ee949be2cb87d2a4db18843bd44f587be13d2935c59b10061d843fd48ad89b216543a288aca4131cdc904522389b216549115269829616740c6817502e203940939240a4cf07441765265899244f2448c97d12922242931c4d9244525a63bc82fb85f625a2930d1c3118d497e9218778825704cc095802aa4bb16543ed525b8892160a92cc57f0909495e33a87daa4ab1cc42e842fb92d6256217cc2f90a560bea929c79d0e3649461a887bca49f48443ba524d8eda48aa925c14f249315240b8522b8b36201c915524789ae1c6427451d98ada15948ec52458136451a921c62f12b149060488089005548fe3ab91bea47b15340b8523b85d6228e1a388a3116b25ac45a523989ae0f3c27252378f36472a450c977114125364a688a0a46b47444ab48fb92ee23ec28752338ece1dac2e844f98a9213e2467c8d1119d48c64be88f1929223c2917c691245b1344241522b8f4a1fea914c7450b2a1f5a913c27702860baa912c71b0ef144a63ac830b2251488e09884f8a44314fc30f877aa43f0e648ee521d8a7213042d0521b81da44fa90cc60d0ca1485e056802aa42b1e9c3eb5213899a12a2908c5090835483e3b287908c7718ec2e8920d8d0a1ea43e9520b8bde071a904c59509f1481e04d8650a40b16043eb48a592ba229242ec95d10b9480e3b1875f0ba146ae8d58974a403166c1cf87fb0b02063a8ffc7ad0f5617428fec4dd0f561c428fdc5e90ca147e607684a4a3ef13642c984f8a3eb136427c51f387b213d28f8c4c7089211fa8f7c4d909e9245648b8914a3db1984375917ea3d7044c14451b58c7646d24a9c6070bd2254a8f4c72f0e7a17428f3c79d069e1ef28f2c80b073e0f028f1c27920c1478635f86c10ba1477e2a78170a3bb1ad43f251db86120baa8ecc157031d475e2a791b2a3ab05fc072818c9153234445451bb8a9619143ca48f5a37623d28e9c90d23a325dc4ba51cf8b2e1a443ec51cd8eb60dfc3f151cb8eb60e5c3f151c9870e41ba8e3c75b06fe46fa8e2c3f90881470e4b5896891ef23dc3de895d12d90af613c82bc91c3107447a896b11c1470613c8346a373153c8dc51bf8f36469c3f191bd92d246ee4b58978a373052c0b851b78c0e1fe2479c8f312d146d63b0859b0c6217443d686bf0ff146ce0a78170a363136439d86690ba146be39587350ba1219648b8864a35b245448b8960a35725dc46251a9829e1db417e51a78f361ef28d2c76123471cfc8d0c5470f21467e0bf818e836b01040da519d8b260f6427b48758102185e43a8963106d185630b86150a59466e33686cca3331db43fd49518352185c4a8428f8b8a172408b828ea32f17242de806703c94656294843aa317225443451878bee13cc3a951858bd2193a8c1c5eb0c9d45fe2f486a2800b067c13e8005037145f63e8836aa2f7152c3c848bf80720302436c8bf10d945ae2a5852ca2d3153c0b951678a5605ca8b2c54f0ec21e4a8b1c0af04453ab60d68eaca2c317dc3a5515f8cc2091a8a6c6070dea193a890c65f04a602a410e4291835a0a4273ac60d041a2092443c70b188506ce02f824b033e221c0ec85a30b5206cc73a8eaa910f067c43a887712c625944348887036616947554eaf81da1b42756c113059245b2755c0a904960872754c1ad05e2078a751c86d12aa21140604e9d8eca152c32587929cf3014c09e4e75910a21a246dc90b11b539a622188689c9f0fec2204e498226012c09a4e45815e199c1144d1d8cba1a0a114c231045132f61fe802a99170f0c27183d49887044c620c1ad051d30d636b869e97eb15142964a858bd619424f7c05309e604f24a9c6eb0ca1254603881e68f2f014c8a6478f8f1e145c3cb492792aa249a4a7c6610d41210e4b28842929b25dc4ab493791120cc48ae49298b8a1b32411c823001924860d082e104fd209e413800c917f255445f48d98cde160a1f8c3c708f60fc245ec3c30bc6138c1eb48b1834e014416581cc915b151427c489592c62252455c7f307491f762be84828fab1f542b587dc912f0f1c1f8487980e214b242dc7f30d99212630386509067181c327482d91b220a649e8952904b01ac0f24727834e45a2354c5b110ee259448e4663834e457a243c833126d) (q (ReplayFast.packedGroup 6 0x153c3238794a667161c29884bb079e4cca9cac0eb00554e4e1f785f3090540264079008a72301ac0f4538f8c4a4a629c6d35f0fb544ee262913aa717036c90f5389813205b29c3c8030f4a4e163b087f8a49f493c08d938380ea05b29c0c09902e949fe28a927ea6571d6c995537f8c821742927d2b11216493a9bec5fb112d4dee2958174a6f323c44895377829605d29bac4b125894dce3af828aa6e310ec9b7c3cd09cd4db61e6871323dd4dae29384aaa6d30e840c748e1879e163447084e6a6cf497c2745365809e0fb29b1c58f023a1c8c274536182ae1db41d082fca6bf15f4242535d8eda0e84400486391e2218a9add2b50b054d662868778a6af192c3c753558092010c2405353889617429a8c689089611f2142c769050a1c429a7c55d0fc120ae26b8441087a0fcc1e6882b0c5e13929a6c02102694d2e2df87488233054c08c53498cda089a9a3c3cd09014a5e18b9296a68b0fe42525343889a11fa9a0c6271206249299fc04907d5493e38c861f249d4cf62f886a0a24f056489352f1a33a0f64978533ba28a139299cc09d0a96192c97d5337914244a298fc5870e3e4c7a99ac49524621f92999c4e70c5e243c2d04835906a252a998c11103194cbe0a8802aa65b1d5c995c79b0fc54ca630d879282330a0c08c53278bee0fb2992d24309c91d4e22484a28e9b1d4c2db874ca647176c88e53218b0e1c6498fc5a1228a13a298ec15102314c6e06d8490867f0cfc48053198f461f8a98bc5ed07d94bae9758774a62b19f437052e392164b8c97283cd0e2613f2989c0550bf60732975c50908254b9630f877ca5c74ac4485861f082614243bd52cd8f4a1fe2963d2eb0ff14b16223848ea5370b1410482fea527014c1f6527981da487e22484a4a4271ad41ca87e6a36b1e6c90f51b18eca1e4a8b8c3f90871458e022804909ed45460ac914180d214b2899c3e523dd449e0a9802a8c7718c431d511b8e5a46c2755c54925c531662a792cc92ef162c962496ba5264a6a4b2c59d22a1258e133913292bb1534963495b8eb649e24aac809236924fe1829126927b0ae497249398b32484a0dac5e7036921560d48854926308c48b1492d83562152114c1ab0451247e0d08eaa923b0c9c88d491783ee3162468c19f22e10a062a4914083ab06840ea41a5834a0a0213fc1a504fd09f60d2827c83b306840ec41d78342075a10ec1a30439087e0d1821e8437068c10d43d387860f4a1eac3c307a90f5e1e183d68373067c0dc44e989ae13a2272c4d709c906de0cf81b68363067c0d848bb91a222ea441c8d11105237e48b88de91cf245c473400d92aa003242bc95510ad20ee4aa883a92072594481482792ca209a46ac96511a921ae4b2886a9237259449848fd92ba23f2440c95d1101242e4ae895a913b257444e48ff92d623fa474c96b11d1226e4b5889a920325dc48048b392ee22ca447c977111d230e461893e9213230c49648dd918623721fbc90b07ed21464858850907b242c41e48af927a22ba42cc93d10b116c64b185b09047258c411490792c624e2426c963109916c648d85b0920b247c2d84903923a16c22b1c9090ac52406482856291ff241c2b1450f9202143a47ec8ff0a1d237e481850e905723f428743f791be0fda006c82b00194c4630181db8342076a085c5eb02154c3e0108c40a33b15142c9919ca61b052c0c751238eb2448a27ac59509e946de2cd91b6a543153c95052af8a9a4aba8cfc59d233d47ae0d691ea917b00fc45e512183464482412c1a910493a960d58ea4a2b317e48ac516d835a45b2393c2c70e4d048e1638122a617184c69e5139835a44e2369c1ab0da507360d381cc8397069c0e543e9878e0fa21f7c3c707dd1c4626e87108233137c08c41c7834e071a0e4c1a7039107160d381c483cf06a40f341e9835207a2111c1ab044507960d481e483c706a40f141e18352078227ec4d909f913de26c84f689f7136427d4455879611521f5c3c707d50fb61e383ec894b1664252440587921012115c1ab045508960d58224844f06ac11344a78b32129a251c599094512a62cc84a88957166425548018b3620023fcc59b0ff11ff62cd87fc851b06b41464289835a0a22145c1ad0515447e0d6911ea613053c89a41938b3a064a0c6c59d0319063e2ce818e8ff7166c3fd47ff8b361ffa935c7a524d549361ce924ca3fb1d9c8fe4e458356391273ac1a91ce945be0d5916e85bf08b416f512f8b3a44ba983c14902dd40263c8878f20121d7c31d41958b3a0652982cfa9215e07c47f9530387f614b2980c4e302cd4bfe1e78414a5fb12fc33e9108a5f70fe42658440a5f3111c23352f78892120a97ad1d5005506462ce8190a5e748d43bc52f18f921202977c58b0f361d5c96252ed82860bb227ac4d90e8213d28dbc76b236d4bae3a0873123c11a163429232a5d314ac0b852e78b320fe429652e585660aec7cd52e382e205d40949240a3ab16748ea52e1879a10ea96fc4270a594b7604d92db8296451a96cc61b0f294a2e37388e3a516238a96bc8f912e14b562f78650a5a7053c0b952d183a24002967c5a123a61f92966c7610f221e5439791b4a5970394074802aa59310f421d85eb0c16193a963c4d3013605bc2948440a58b14ec4b487bca58725643ba52c18262492a95fc4b5251d4af673983b6a577) (ReplayFast.packedGroup 6 0x6c2700ce010b3a061c1d88267159152e62a78794977f0aac1578fb285d30e3c1cc8bbe85cf0ba428682e6a96f0b5427982d2a96b00ec1e99181a302030aa59c0332239511e038806b094945d62f094b122ea1a02376c5ff0bb6511ca58449b8cc2184c376849b0d9d52c601c911ca95f020446e883ea95b52b479f82b51f0d52b614f829d1e5d52ae40892a4a9531aec3f254a787ea12d42484f438d6e12e42494cf78e160a3267acf431e9e3e7c151905499e333d467884b519ed3d0ea538f43055e3e3aa53c29705323cd2677c4bf097213046774cf5896212ec67a54a58cc21a7a7b2cf651f8a0abc854547f80ca05a4a3f54a38a8e165439b91eea6b7165c9ad54a1886617b402483eea90f153c09891f7290e13eaa4fc539096a1682a4ec111016600aaa4dc5392933162c2d053d58f464f52a4bc1570736064aa4ac53f0c3e4e8aa49c4b90d66523c3f085030a121684a48d379091d523e4be897f11e22454247948d8a021682a45c549012204bc0b754898a7213044ba54878eca053c3c981731ef301242f6843307d908de33385f5046e1a8a11ac235009a0362735c9cd0c3e26f2626cc4d15a9396e7358fa11ef207cc72d4e6ba90e07b40fc8e6aa90f3a1c0f78feaa90b251c48954838b2a165c44b54819f16061c7824fdf8be617dc3ea4e7b96f618845734c6595de187c5734c57870e07448024bf795b6315c5fb8c649cc339ec0fe81f11cc139ee7ef81ef1cf551fe02280a0a8fb0b6c0898290a8f703dc08284a4a8f300440108136a8ef003c00d8136a8eb14ec25f93fea8e71bac8c25471804a005c06c546f8bea072275ec03d008200e475e53fda7fa289c25f8a20a7fb130425d8a3086c7201c1b183c0a2b716543a0915b23dd29fe9fe877a86c70d8c57e8a7f06c60d849268afb04f22be2a36cb3916be09e45a64c4d832e297a622c211038929fe40383630f4a1ff453f8c3f8cda089253fd24d06c2201ca2b83630f4a1ff49358a7f04da2b6c6228c4d060e414480f8c3f187548ae010813c94ff48ac3b5924d04da078c53f826d2456145c9268361100e515c1b1852b0f4a1ff4935817502e201140e2905f28da1bd4a37546d808a0714a36946f9f322b6c0fd81ed1fbd51b604d865494ff201c1b0924d28ae0d8c3d287fd28da409453f8c3f20a151b61b18af6987f09241278fd927223c2a53fca7f06460c5c61f4a7f94fe0c2c540546ba8d651b47cb82b31e5951b615882af1e8951ae82e8f3f05763e1a0e3c5f5038d51a6025813ca723184c9c8546780a600aa347c5950d1e1d043e953198eae4c62a32c5890b41518e1cf92ca8c03162425f85a087ef162425d85a0878b0f1430083f7125618a2a30c05100aa13daa2fc5c10b8e1b3aa2ec5b50d9d1a163ec86850fad15662ac848ea8b715742475453a3de514c8fa5459a25a1f62a2bc28b0e1e1c343fd5455a3ea47bc089945380a604d2a28c52902aa1294a27c451005525262a28948a89b012c02784f6a59750d496546858f4a1a1496352cba596453ea1a8193032205548a7544b8d7643daa24c79d0f79511e314890910e5511625c8974a8871e8c4ba54418afa11f2a1fc5190a5210faa1ec4cf087950ee20080eb094950e60cb8ac2a86f17143a7543582fa05440c7543385420baaa18d3c707a54c760be931c914705ec1a8879d114550be3bc82fb0f8150b62cb942b8d3a1f62a14c6290102509e41e892aa84b12c4a11c4470925508634987d8a65f15f43fe512982aa4cba451c2790712228c894541f8a2e146490053b7a76e1deaa0ec39f0ff5506e3ce867d0f7d44a60a2912888ab11542c1541984f20e241a89060a7c74f8c0c45129871244a2a0bc58b27e950563ac93f8a82745cc422489f913e0af29fac71b27e950462df874ea81f0144a06c5f90399502e30f9276a3a7014c44b44358fce474c2d04425886a109429654098c16182429653e58b0e13a2921d24309d14f7e2f593e490db21b41ae4167a7be059a4bac9750b41501e076818ca80b161c9b354039c721ecc7205401879e139a96bd2d7234d4bce3cd92f30fc54ffe3bc93fda35a16829fdc8a913014fe629a87190b1e4d9a44fc8f9113d4fde15f8872857b0d4415e5235a46a4a8a9fac96924a513261fc84c908814fce04f93f1829e451a9f7c885043925d64ba890c827f165c348847c827304fc0098138a7db4de424a53eb8e321de29f4c54b0c8a10e29f3c6b50fcd4f962f487d498b7130462d53e390c612529f0c3cb0b054f7e03a843ca7bb1b1425153db8e4649429ecc76510164f441ce87950ff61ffc39e860723fd4f5e2958194a7ab0e3c8ee46438c72190c2e853d38cc217429e8c80b250d49463ce9250a79f190c1ed8438a79b0cac310877ca797192c3ca53c983724f1e46e8872a78b1b2436385d0a78747d48f787d3025e4f062f983eca77f05fc077818ca77b101429653bb92ce1ee29dcc4e524861dd2480c79d12014ede46f896091fb051491b875b11fa25ea9dac5bf0e954ece2fb83e891770d1c45d8972a763113424253af8e121d2a9d6c30b0ef14eae03a8174a7530fe425153a7829e05d29d2d1d51d554bae2c991f709ee1c4c1e692eaa747242c95892eaa743052c9c0539f813605b2342c68f0d09459e28b9166a73b013c1f5539b8afe120a9ccc5f707dd4e5e1fa92c48c8f)))) (q (q (ReplayFast.packedGroup 6 0x30f61ce91a894771ce42a79288946b28d451683cf147508a60578228986f039c22884a4980320249c247c18a6216823ddc4f307dd15d631b937e87e31eec2aa87c0875714ec9904357816a4d2219fc543246a4a5a174c197149109be02785f307e1096e174826f04b60cfc6ca835701ee35421abc35704b615d42b885250b3a144c4d08abf133e065c524817102ea049c07d80bd24810cfe29285131bae353c07d8d1702ea378a137c3572a3a096c2cc859b15fe0eac1de826f186e30f413986d1067e30e2137c26f1c7a094c6de4bc18c1a08142f789638392003c0f2426f8b32166c368826f0dea2b6c5e08963049636940fa8db2978335a4a708d0692c7367c2cc859b0c262f021d5c25b2a3a2bfc1ab85990b3636ac1d58d7512c6094c1258e0f1b1a184c1028bc183ca1b54007952292c716642cd89628757096ca8e8aff0b32166c0d783ab12c730dc61e827329ae539c61c43ab84b6547457f85990b36094c1258e0f1b1a1b44309826f0dea1b5456d91971a0d0d5e12d892d06ae30041d583c085d3096c2cd859d05d22ef461e839118610ba612d859b0b3a258c1748bc092c7096c2cd8399071a314a1abc3ab04b61494289835702e2258ca798dd71ab60584524496398020eac12d95050446089400c85bd0acb09b40f2435798020eac12d85730a46166c29285650a260d5ca8282fd0446089416480190b7a1f6c0f2826f041a53e21abcc0104da0eac12d896315b653cc1ab496384b6258aa79c59b0b3a530657d8af707260e545e04e0b8a4a144c9c04c0184b6547457f49638446089400895228757547412d83ab077a2bfa1d5c96305be0eac12d8d8515b637b40fc8d2b232e08924b1c25b12c62ee605a822292c73654a6983ab04b6258c6c28d9f1bda07b456d49638aca096c2b985250a26258c3ec8e0b02e205d41689517180235446cf8ded1c6607d45dc4e0b8aca15cc3ec8e0b298237b46cf8c0103e617e4a898d2a92c706ac2fa866712c536562cd859d077a0ea21d5c59b0b3a365413683aa9bc705945244d9584da3652498c1ab126136562928513041605d4a8e94c729e5362633985d0922f068448b4d7b833629926b4cd891ad235ec0f68d949ad307d40fd8d689b1336246f181f11ae551be026946eaa4716d40e455218bde547e02681c8aa3b096c2ce8df183322afa1d5cdf10755546e30681e2aa3300e4a6e55178bde0854a89c0470391341e68395131ae55456438883d00f9544e68881fd1bc55446040950f907a21c2a86c5bd0d45542e2b985650fb6148c2cd8513103620743808792a9e3166c382881ca9d72d245ad838b173d539e3598e0ea9cb00e405294dd9d4606e2a63c19714a5383630681e69b8b1f5ca6387da9a77539c5f44ccd8cba087212dd4f103d6148c2cd85250b3a096c1af83a91a7633346eb823906ae35d46e283009a7716742cd825b06be0ea414985210a4614942898b1729ba08bc11c823f048236ac6ba8d3b1c1a029c32e8039043a22248b985e1037133362ce94dd2a16166c2ce8be9071a33328c5c19714b9382e2ce8a61032e2b5a6f8c5230a4a534c180425b84ce534c12d4d2184fa462c0dc425b9a42099ca7881eb0a46149412d830129aa375c6ba8dc583f607e470594031a2d348613394f10b3616741d5825b29aa0d5e0f58dd71aea07b40fd81f91a41096e133825b045a08ec11e94d51be2375c6d583b50a46144c29085251a76029c706865d1be20a4ca728dc506760d5c2d7821ea9cb15cc2b282c70fb62dc2a6ac59b0b3a5374a6a94e529d5230630981e286bb0d74060918d118154260938118a7df197c12693eeaa0b148c2928300aa0301ac0f054d5a9aa5376a6e9500a9ab166c2ce94eb17b238a61cc8ccc84b709ac12d8e2904ce16642cd86d10f62207471e94d50d761ad45c854d58b32166c5cb86b7174938a63d885990b361674133881d1aa2535407f8bcb179a12e471454d583322c5a12dc26729aa096c3d8859b04d6207470a4e018cb61a0212dc5990b36541412d950904d21b4470055098b3a54241c1950b871e0e645ec55098b361674a8494dd17d154262cc859b0702037c6745507870a0e5c6355505aa02099ca7555018b361674a808c77070a2f12a80c59b0b3a0ddc1bc8bcea263122c8984d21aa023632683cd0703fe07e46bd4d079a4207ec683550380ce0792a80c1e303c218340338d20a9ff019c0f0540380ce309e30681e49803500c7034bb98b3216746008c2701be2ee25fec6b50d662ff25ffcbff0d763092a7ec05b00f953c613394f0a9f7267492054f98f26205aa7bc7850e9153d620384d4a9e353c4a7a433f8d6638f219ec33d067d53d6292851315ca53cc0cb938114a553ce2ce8ac8a9e3098c2ce819915791c962f287070e4953be1c2837f06f22f42a76c39707162f62a75c59b0b3a31bc5e38391190153a602e94cea9cf0e2466654e5871a0e3c5f454e38416538603394df8c260792127c24f01520872a6ec59b0b3a0e0c1c0837517bd536e02e81daa9b3017c12c94cea9af16642cd86d10df23852a6ac26729a7166c2ce83a8a9a3059403e54cf8c0a0762a66c20b0601532e36b94a4a9931a342e854c78d26207a37bc6f70da1531605a86d2a90f1cfca4354c3921221faa60d4c10b3a2af2a60c197148d52fe0b08a46a97b184c41254bb8072) (q (ReplayFast.packedGroup 6 0x14fc485877d0a124882afdc3cd087957e608d923c952f0c4418e8329152d57de1909358995b30641908c92982f32b418a8c16abeb1dbc98155f38be60fa2af8c6eb0fa525ae402896aabdf1e9440283a30ff550be3ac942eabdb0fe42659554abd7053c04f9148abd30c9c1db55e78e861ccc2e855e5879e4282af1d1b70c9956e622288fea77314d49dc48b58eae05ec1c887a32b7254dc4bc897b116a242c3ba82ad05360d1aaf0c33110894d66310877699f7242c9ac4ca38c3e4a5a64fccfb193e328aaefc509258932f61e48cbc99130c8c18b8c88aba34ad4ae8536d908620e23bec90b25621df49b6841299a70f3c66955dd8eda1fe247bc11d11ed576e3ac83110ef15546223955090eb245c02e8874aa5f0b6c2f8952eabb31c643de408b811600aaaebc74123e957563a086990fb550863d288052841574e25980df2ad9022e89381dd011603ac200807290c712cc06f818910c655b2ae8c7d90fae1cc489655cf813a1102ac8c6c52b2117362e6874aab9b0134ac953b58b664ed2ae5d08d056a3e9aa56d4ad1f36413c1518f48ab9322ec92855c78aee12aa67dcc9f0e3e33eaad3c5b32b4d57162dc85c10c99570ea04864ca7d317041e485c707964fa2ae0d0ab1dbe118c84e55bf8b76170c32755bd8a6a4d9a3b4c30105f21da4620537d80aa4df2555c3cf155556ee7ef83e8ab731d5c3d18391255556de2da85bd0c9d56d602881caab67036c89e55b183760b6aa3ed47d05a956be3b78769225956b60f081e300de1852ad5c0bb045554cea99896ea62f10ac98b52478a6a491aad4c5f30cca1a7aad3c5bd0d3d56963d9910eab17146428b82ff2aae562aa82c79b2a09547e2fc823b2a3d568e11e86a4ab430be418081531881567e2fb93bb809e225a480c79d12024eeaa82d505265956762898582ab37555c9205599888e12c435d948f0fcd565e2589464ab2b039c9ca55938bf2072aac8c4cd094d563e2f88748ab1b16641fc8bf4ab1707740154167879a138c0b355898a76162438f933aab0f0584a89557baaf6259a49dc93b0d7956161c78974ab071c6499d531987224c62ac0c39f01da0642abfc79b12e955f61fc8c36a75b1d649d6533b89760f3c99d85a0aaf747449964c9f8e321c6c64f54378b6a50daabcc1a705a555de38f84e8aaeb186c22055738722510aab8d16302dd232e1ba86b7076e1b9c4a388ca99570df41bb8caaaa7f53bca9f8bdeaadf0d4c38d87bca4c30edc93083f0aadb1adca11502ba11240ac19d9058aad71d643ab8cb49cf70f2426d852c98cb39ec3128c64aad3162490e55678b3613642ca87a5015955960cc8998aac70334069802aa60f15240949306aac306644cb53258a6a4c92aafd1850bd25432aaed0a12166118c772555b8a22147c0b755598a22147c0b852e98a2e4ba2aabc1ad03520bfaa90c51d09ba310417f49f9829e27e40ba52358136548491a553f86ee54faaaac441087617b444b5073a08a41cc19d90d8aaa725e445a8346aaa3135c2c688feaa9f271c4e4802aaa9b26b44d4802a830b1d5c47581852a85021e0989388810b021400080868eef1ddc281877ca64b4c943be490182f624029c0c14f2701552e16d82d30e160a42aa4c14d011e05baaa3c4cb268906160c28490aa8b0de41b98b50aa87474447d855b8ab654daaa0c57f031950062c69400aa7f0dcc1bc8bd6a8371644a0d53cd8a864f3298fc53b263d238629988e098b3202462c52e58a724b9268bc6671a2d53b61bf94ecaa0f0e64a834cf199de33c2199c5eb0665484e3ad9212aa7b05440c64bbf85662efa94bc543252d54a62cd9528a1630d8485847c18b0e1f023ddc5f70f7554ee3cd91cca8e7181ca394235815e08d2622c04718894da60ab9368a6c714dc9b141b5833e06d242ac23310a924b6119892ca81f0b44a0744f58a8a13d2a9cc7a306f254daa2dc6b328b61f92a9bc7570fc5513e25484a70802513aa9ad21d0982244ca99c9470dd11d9e3b5876723fe47843fe4bf589b22fd292fc71924be1392a98c4b507ea123a4b4c75712d2469a034c06908461012a97c2db05a61c2c3a4552d829605d48ea9240aa57111ca53552989b60f242a795278ec214b2a49c7a3292554961a7941aaa47422476c8463210549ee1e383c90b8216e42a2927aa16320447e6c7390fa93e8e7e690b1055a0adc7d150b1a11243941588fb093f3145c17f49f193e227e27e6d0b11f9a0aa487255218b8216e432993210c9d547604c865091ef1c8c47b55138a62163c38c88f791ee13a24f8c9f10cfa27d2a82c97923861ee293dc439087602743274eb1a4f63ac40ff81fd1f4953e63b0880b297153ce2678daaa9cf0f1c2e585b90a9213dc8f781310e954f462a793d0a9c31e6c2c5853b0eae25d2a6bc757288551d6a358f53052e3ce29f4c6cd09554dfe10881c89f8f439c83d833b20913ac6758901503de3f1a9a4c58928e94c862698daaa46b0f1c1e4854d087d383e13389a09bc7065c4c34dbd89a204fa6d9c59b09b60f246adc76d1ab528be2568d95027e288e51784b10976288a517ca2f096a288209fc3c7079604fa6d5c3c70792026c2a6843a9b4b13341e583c927b9367e34983650fa936561e383c927d1363610995209ad3153c26d83c90eca356e0a7852c9aa3132c3284d4f82ae0c0268bc2330d45) (ReplayFast.packedGroup 6 0x14a4220843b0c7a51cc3cb805329061f4a63cc58918f2335c06f84b128464de42d05167a2ce06645b394c7015a55d40cc853f0b1212ec2d089112562026403a922316d60f3cb1b841ca5571e8c9555575a98e02b491181992aea05b2b35d38f15c955d608d8b6726662daa2adc31512b622842ad895707e655d494c56678c424a62ad9c149024e05ba8b3d4c7015a0664b3084d70a6a459c5b68b6716ca163425f809b0a9a51949d3890d121e24445a088eb0c5e242c0a2875911f60fccad99666acd31acc5b455b38a9a026c29a95b2accf066405694c7013615349d38b4116ce488c94c8ae5012a57b4b32cb692bdf574c58b55b38c36560c21f9389079a046c2735167815a0664a6396610a6a459c5b98b6716ca026c2a684d3162e4e9c5a081452b66255c48695ef28ca132630d84b109922da2ad9c3990eae217c8e887e72a6e1aac35d856116d256cc0c455efa53249428b3c0ad0332531c0c192232bde145c2938b650136134c220843b22ce18f48e955efabde053cb31d24516c959869118b6aacbf1e9440291cea55b1e9440285cd255a1fe29a8c015004e04d24b5c7a512d5190e2cb84cf013a46741ec8731087a18e49a886428ecf1d9c3fd44fd87ce13f2b2ec4492875596e26084bf19a959662f98896acaf595c53a83211531595e191832b1809595601985e1036d588e028813ca72b4e54252408bac46022ab29c0530f7559460ee8072a5c7130429f859525c531a61888329149d0df61be8c68ac9b2d24b23c3cf1689156e3ab88a7114a237c4bd855aa6f7145c9bd487f918621fab21c14f074d4aee30f92baa7e313dc99391f4a77323ac9ba41858a7e0fd40c253af86ee0e145b152ab8eae4aaa975c59701ae1a74b0e4aab80a20712344c2850d121f6a554caab15514b8618e8327065229ba92ed5ed01ce44fa927c311063a2ca202bc54d025e015a655c1ad03520c0a53cc385195529b6a4286e691cb1884b06486194da037c53c482b8c421b9a324c74524b9173640287a524e114364728912815b06640568b708757046c9c440eba502531a056c0eb298e02b429a858f033214345b685cd16ca130490e83ab249e24422e6c5350e32163c267809b0a9a4fc45a081450eb220ac30d9245277214a4970450d81d602b40cc85cd0a1a2d92204c53509ae1dd49dc895712c223ec48a84090b4114369758b5309a214d438c858f0c9221844ac890f0eea527c5b484490a194bae312925184e22b92286c50d24a21d5cac88b72a4a305ec06d8189071a2c5a324c79d0b1e18bc8e184e50f720f3433a96428b9b03ac26894c7033202b404d85cd25022d022e6c54d0a6a1c642c78648815b0664a638b6b0ee203ac05685cd0a9206645b6853b0b164944488890b25624ebc5a0875916ca187c260922125d60c2c0988b2c815b133c05653af8a924b049c08b2d15ca1c6cafb52518b42487425680ad16c9173692881991682173459688a316a517365a087590a76021cb238ae512ae0c544509267162d02b64a4812f02624674a1e80ad0bd61732928c14f291615249c092c101d613443b88199136a2cb4572858b0e3602b45b2961324a22562056c5490b2613644a483d901364ebc094843b0a4232f4056844d2c59560e5b6862115c94a060a7924481d706645b3819701d64a04b26819916d6560c5b6809b097e0eacb27c11b02d94a060758199298e593c5b3858b0a762dacac18b410e32134c04d854d0c9305143ac882b2502192418a8ae4ac9f531c075819916ce053c0cc92452b07162c29d8b6b2b062d92b26c19914a558c603581e681d703ac0cc853b0b162d9c596871b2c622db425f85a1121e49468e1925116a5592e983802a81d703ac0cb819914a62d9c5b6853b0b16021c96092a9897e2b945a085a10c421d6418a92a8a4cf05141c9926681d7065c0cc8a5316ce26d44dc853b0b16152496096471682255c4b091d1122a48dc2d08b73097612c45b28b6901364c1c07556498e364eb2b23c087258204c45728b4125324e3c30d895d16c959161fa80df0d6e20d29f1c4b707ea037c9f156438902590606b8afeac7f150c18b8759276d487e263921eac7b0e3464054c78332531ab1dc26315fd58e630f8625183958de3128ae4ac6b065c55752818a9a162c29d93f924be4ffc08d83cd095a4a02b19c90b0ee958c61358afeac270c84b09559b829e05b4974959a91eb4cb447a9246a7c70e3435b93e2ac5f0d6424248f78b1e23dab16c4cf07b211fab15c701104157eeafd84e6a7d714d49f5538f8a7e4e3ab14c61f14a9589e01981b699a72e745bf83cf1715333e6678cd319a14e4e9c9847e812b0254b12c12d02d9588e2638c36ac431c648f3561fa31e1a02634c38118d11d1e3a383e509f9587622484c70905586e2ed81b8ac3314a40ba5617949206ec523561588c6295a9cbc5e70371015e1f09163289a518402b44af895e4e5a923c58f248d584e3128776a87b0f6404d943cac2312dc373560f87b2151465e808d0875583695e8776ac1725b448595f6ac13163c8f353af8afa15ac8ce83d9275e17c423e549187ea12d4a4856078b164ffe29d93fe906b1b9c41a8494ac0b1264296516189ee45848fa56038b221efc2ae846681d7134c362913d07f2039c075843b07c200aab00c6f9104133ee2828cfaabff118c20955fd8c3e))) (q (ReplayFast.packedGroup 6 0xc8426090a3098e03f45b48f1501be2c5a09fc4070ee213443488639027e1204224844d1d560f942e18a0b13ca286c3298625064212d4851463d819e26e44da8eaa8c73165c917455180c20664b204409898e59720b5c08b099206640b585510c724aa420445518c7a10240b5808b099202b40308597298e06642a49307271204bc3cf89b9136a15442638449287600ac06786a88aa314fc5a08b6d165a2da40a287590c3e0c2c1fa877d276e24442a8921c8f3f13045b646a981ce042231ec40902d6022c26494c703324e049c485490c73046c5b68b2d16d6130498f440982d6022c2648061298e0664204816d023618e42a48175028215863b89639080e195429f8b410c7a2db459687590616258426090a31bbe237c26383f516d1156e5b5871f0f8246b4b094409a98e0664264816b01162b940a78c9b16da2cb45b584c106421c7c3e091ad25c905ae13880ad00c2134409f8691011613242038597298e06640c1816d02365904084848109060f341ac80530f7615dc2b8857d0afe1124226920d01e61c0400e814d00d63aac0b58c1b180a306425a931e82d7189408c84b50b3e324c6728cad0e3e4c9208ccea71f8207bc807408ba98e05ac04580ad00c213240cc81190132488c5a08b6b0c7a2b940a287590b0e255c31291d108122d4c38992a30b9a2dca0b5c55b0233022c05694c700c2488c264853f033226e45a08b6b136a2db40a2875909ae161c90e890d122223ec48583f307ea18f45b49389012a131c2248c37024e4e52045d4c7011602640488075015a018491184c90a7e101c2cb819916d62b942c3862502322db4260921d12224ac4947841b16d20fcc26387a082330664a6380ad244601845b58587136a26e40458091099214fc203859709a2158428a851702d64ab45b987570d524e4c2bf844d0232566a354c9b9019e03d4acd811916a615fcab984a5096a2da2321c61f2a69022ea63816d025a049c08d814f26f64e9c28a80ad00c2488c264853f0b2e06643b88b6b0b0e156c5b6861f09824874487862f09d21c4c0458643098e2da426086a8811726e4aab808b16d21aa6b228b168c872db426084070caa2b9488390a31d4e207c0fc87a51f8254d416592568ab7066405694c700c2488c5b5858702da046c264853f0b2e1a443548b730eae2d4c1c895730f4612d4a9b8b6912f244ec317936e8993190c2ad9243298e026c26481990f3d18e65968b6d16d6323c572455ba98e490c04d854d2b664e9c0568061099e53cc2ad84c9033259845b68b41136a161c0a28903023604b466b8e0b248a147c294814d08824f3c0158639089a033c9ad80b30211335e3ac853509ae2db45729583062a599c9db895907e624ee3179370920714d44da809b0a9a4e9c5a095b3099e53cc9c4954924fe2b9421d966707ba2584015891524ba1f0425c8b688f4311249c980f50949156e2648061298e1344921855b0a9a026c0b692450a52052421d83dd02791e7e5968b4116d61c7638f830b0eb214d42c3964f26cd1aa62e6965f059e05b22add4c72486153404d80ad00c2190c268813f033259845a089b50a6a051458b83930d522dcc2ad92508d534dec9564643a98e053c92292428ac34e9c8d980910112049c015844d019e4e4a264d4c700c2066405687710a921324921809b29e6133c8ce83d9259226d432144c9a98e152403084d12486026c1ec91952489061628f814d242d01860cc8b670d52061403081992b122daa0c2c19916ce1324a638549015a16540308199097616243548cd72ad614ec2d08911121624348e888a110be2dcc5a089b713660e5c8e5814506164eb43f382ed0ac215743d0879f2bfa1c743028189030a240c12c893a99af14ec2c480610976168435494c7033202b426489110f4a242c2a48595080e14ec5a0875906164eb4910871316da20149e146a98332459c596463dacd62d02264c19916ce16240cc94c700c202b42a4938122ce132431e8b730eae12ec354832115c91aa629d85a11222242cb1b877a8c7b066459644c98a92053c26c859b0eda36cc29683f30c7a2d9c29d84bb0b12168426489108c7b1e942a48595080e187c31289e5183a201496393c289934ac42a493ab083505de0bb818881d7502432740618c7a490c0cc8b67033203ac8b384c919ae07ac2c4956b0a762db425f85a1121a244445091d112162dcc5a08b2d136e26cc0a283970616484c8e593ad2a860bb43f387a10f3e1c7403094cf0c0a1aa266bd16701d6335c264d4c7013615340cc8b73165a13245a948b58b125662264c7570b1214ecab984c91169490e0cc8b648c7b0664a63863d01362d9231ec63d18f1323e29d85870e3e490cafb4c7983322d9a31ec63d18f2323c8b3819916da12fc954811b28e62daa954d389298d323e0cc94c722ce18f463c8c8f16ca531c2a485890a76459c0cc8b6d16822cb425f875906161684486891111d6242c3bd861b25f65992647d3f327024e246478cdb0a92046cb2d931f19b131e663c863d19af06642c4853b25522db263cc63d18f2459c0cc8b6d097e531c0b6811b0332335ca39d31f1659335e0cc8b6a98f3531c0a785490eda136431e819916ca4b9c2c4853b16da2da425f85a1121a23acaf7463d84e202b4402853b0f4a531c0cc877102da4dec3fc86ab0d8a31e42a684d3248a) (q (ReplayFast.packedGroup 6 0x5a761509400a7974f2c14d82b11f114f2e7cd82a5209d482e109920aa2730e743b691a922721fea690d4b90bd64f4244cc54f27950f5601885d7081e138c1ea813f0c5500160028889043e000c0058d20800b45cc44c8004988b08e4622569b8bc252c2b4cc8eb23a24b1428487e0ad2f1d5cab856958eca0bf2b49c14f05f95a468eb9309008a04f2b47c5b30c1a1d443c9568d841a309a479c8f328c955aeab58192aaa709e4aa992a29c27384cad6900aa3bb1e6c8ee568b8d76111ca4794a8ad134664b43c58126d15a1603881e4980325543d58c00a58f1d6496348bb8f3a22ec3de55c98f3a09e41a895c8ad074c248eb814f0a9e1d843d2880325124e14950872b0e6a3ab430385d105fe083c8cb568183a22314b3fc8a105cd59f6249890cacf70d4c18283b6acf31f5c3c787910c124ad2b3bc14d011e451ab3ad1ab25454f5e9eb88008e7b1cf4b39c5e90f1d59c63cd87e0a5570e3c9554937926e247ab37c7610ffd59b63f986d0acd71834412445388a619cc2c080bc9b13136c26e85770af23622394c5e30e5159962f683ee99171974127482d88b610341e9472989c6322c4168728a77717b49dd5661814e596e32e821ea30b18344a850678d2a12024a8c95103ce01bc2964fb3857623427a2c6fb23090a9e15390672cb60adc14e8f44854f5984b328fb3054e3e22b32c29f05723e5ab30cf2d1e620a8479c565ba0ce3d041528f5aa0cf0aec15a82a320cd593e2f081b910d2221432e891eac8b1b6c70056418e0e0692ac1c0352b060202b1cc0a92242038c428888aac6f176c0db557585c255d2b19c1ed036d584e0ab936f2bef16040ca5231a46252a21b1c39f06c557be8e893d4abbf052c0ba952d01fa56d60be818ca6870534074818c80af026c2a6859307b225242678057087604a465e80cf26853d1e7a382af0546417a7a3cf55052e3d1a08fc10d023d56aead595b51e760a7c7cc55b5856a0a747a355ab9f6a3d741519068ab533a6c20790ceab37113c255559982220602ac4c5870b122e12ac1d50f036929fe29d8a7eaafb02d411555798e36581aabbc06703d155d6221889529b616ac0d2557383a2402aab8c53b0c3e48748d68774aadb25c448a87c0a403052c4058761240155ae2a7806382ea05c4031804529395526023953f8bde072aa9ec4df09b204f2a92d38103c94e960a593a4aa0b15240979570a9f71c2c145418982f605141c48188a4ab1e9440291988d1f165434792550fa5533e16895b4a8e7016ca28c02f0101505e2ea860308221b7c31454058bb2245c1e988d510ed498e2a49262a80350047cb906705524172a00d4011f660a5c8465401852a0a747d353e784f20c1c7ec53e5860e074413c8fd8892723ac8e88492a7c30e6c1e053dd83a2097a9e7c6c50f4a300260dd1d111d61aec60d87e09e67153c3c84ec3806e030275ec0a50189081e033820701413aee75e8f331d7600fc7614f33806e00ec7994f2f9e5e0a9c7d353c38c2a4ef254bc3ad152e3232112c66f044945c62619170a76f1d6c4ba53ab8b2a1e943e94f6d9eda42e41578fd2a747044409a539589b213743a8537187064f9a933c759062a499a9b7c76d1001124e24a84930a124d3a9b5c5290319401e1ca81d1200d4d9e01785d508c64d6620783d2a64b0a24145801b0b7e07a2972cf491ea60adc79752c9a542483c756821728060bfa934d26902fa54b2963c53b282d4aa60cc8afea537019c10581e4a4bb162c29d8757265a25d4a82897b0dbe58ca92dc15905f9495e0a787652aad44ce31f863523fd1cee39d8547226512ce259956c94f329e4a9f52538a624f92235c46b2b511bc6299940086671bc4199525182fa54f2338c6712b55490e4cd94faa45f16549e1463b901e18ea912c15128a1485e29a9404a41b14fc9d151f78b2254928cad36b0ffd459e2258672a2771cdc8ce500f8e161d42753d4a100920fbc2fb87929c1718d41fd84389bbf151421f4ce58c4654d266bc6350f2932b61e583c7090932963dc82ad0f7d326e26f84dd0519324e207953499130ffc252495b8626256a60ccbfb01be3062482c54723ed1c863b282d50f1e1e442f785190a960bfc94d92188e2b1c5439089048ab714ec2ad4c1b8962577a602cc8915320c2c54f4a1b899655f2505c38d194927962c592529207113405e48fb89b64f8246fc32726b11eee30886ce8f43187c370479f835a55e23bec4c70d531124253463d8d3a1f6a2b0c71f2759156e2c395768aa3137c26e829089930c74912446d8b32496a0b5d0d90f6644220b4d4af07a504fe46a89248207112426193a8815b1db41ce87fe811713349ee40618aa2040ca63816b0132022c2648407015a01840cc813f16da1304596855b15c904fe048859709a21a4431c84810afa0fbc2fb87db04d60d9a081d4c702d6026404584c9015a01842cb81990d52040c2368169027e2d040a2856088db0664a638061015a165c264808b02d61aa404c81030a9202440b891f709ee05040a4959319ee0f1c2b084d10c721124226877c8207040c0b4863c8207024404c80d7038a03d408180cf0a9205c48fb84f70a52052467b83c708da12943bed2411416286c25a8cf48d53531c0b580990116132405680610332053c31e813f165a066426494c702d60264b1c84070ee219540308ae516da) (ReplayFast.packedGroup 6 0x203c2a791d7261218c4b7d90088a0b203c1388adb161e167457d85050a9e2bdc1ca81d110ce384a282caf915f6141452442ef82ae052c57d8a4905de141657e849187161412177c99f13422be41778b0b0922204cb834491862e14f43ad84910e261de44ab91d125462bf2248c6910faa0d84b8342ef8a5614642cb880f0e7249c43c687a70c75050658681411342267c5858b09161e2c0c407849115f25b2439c8a490a7a0bbc58280ed099a306c8ed85190a5214ac49c84a50f1a15a42be95f0a3b706340c9856d0b021f5c1b083a498371ce44078157269e06343c7856d0c75124658784911492052c2a78c1b15f61d949c091d7261218c4b7d879098372c3c2488a490296060c16e8afd033a2c14076819310cf09cc1d244918a7a0bbc582849115f630c42488afb15fa14163ad91db25451246b50970685df565c4868af715fa1e8c60d419d8b1209e4951897f122a25f4478897b114a0e2c3ad84b1088e565ca4785050a0244ac17582ef0922067418394d90662219a0a0c14115f62c3c581853b02ae1d5c2c48af715fa1e8c1c7968b12ea2c1425d80ed16025ca60c6857f23f105065848b0f15fa2c0c2c4853b0eb24a8c3d1838b12f625d445284b109762c1458080ed23f209c42bf8af715b6063418a81d102820bb2b93c1391ea94d3e399934eae4b1264368540b8706502a9fdc57f08f9476e9fd814304f2476a27dc13109f5485e38f87590616485ab91c053262d518609896cea85f052c1d2818ea81b14d438c942e9cd339a4a5953c3a8c2503243cc87927855c863b2852cadf7540cb7d420f841e500ab7dcead05fd18c63b186310f294e8e9d381e2a6a3050c4ad45238b2a1364a51873724121e3c8d083c70bda014c9a885230ec61d7c9d185d1256a5bea618c395071630c2b8fc0a50181319e2df876f18820bf262dcc5b18cd519e04d92452cee05b40a49466ae3b0d8c9b1571ba70e1cac9e25359806a4d62b8cc26d15b54d8e1748abe82b7007c014815b1cf5227e391811d26c60c2444f57178a8e1e52b8ac7610a9644cc3ca5713a792399279ec2dd03a20c1c13c8f3d1fb15c461398afeae1f09e41839054ae1b133c2414c018ec23004a5c4fff8b02063a79ec59b118256b42bc93848cc709e41a88fdb051647ac331870b1e7a3dcc15d8ffeae17066c524570980a60faa9e0c47127815c1e0cd8afeadfb5bf457c570583c623043b592ccae07078ca8081e10b82003c8a75701914a0b9a47dc0250052060447d56ff8b7e194a8f1c37323c51a162ca87a50d095bf608e8b06adf7095c3e946eb8bd21bac350564185365902b7cc6610dde1a8ab7bc83b00f95bd62399316ade717b49b2462d8dbe1dcc20881ff0c595ad630181f500be092cb5a56f182c600c404154c38c0607dc31494c322b95bbe2a491eeaddb1c1441056eb888624ac41f94db0c560c5c0415575821a55d2b74c05d0c0607dc0ed5219841a4862b73c40708e64d92b72c59b103d45fe37d917ea6ff011c9bf56e380924f02b70c5270f19509e315942701055b7e04c9134adbb025401553c7a78e06d2b6dce750f1d4cd61fa9334adb34da42c0935cadaf44a429656d58eca153c9508a850f215b4e3b68300a66b1aec99a56d18f461f92b3ed67d0f8154de95c8918a94f14ec25a96d1294e23ac478890d12fa16842aa9536ada314ec3ab855d0aa625d2979c7190eae4bca9a7c7a705094cbea4f86bb121a23ac8e8934f2a6146569979194ad9f1cfc48256cd825647d2b65c5950b055b262a79268ad8f05b4974843729715b1639f9262ad87153ca9656c182964cc40b856bfa812194245ac38311695af62a58794a5cf152c973568b8b1212c4b45560f8292477a9c6cc150afe15b426789492c5a015c08893a3019e583c0954c158afe15b426783dd01aa11fa5ddc38f0d761e8c3f44bb18b2e1a749c6439987320e341c78bba87332ec41cc8c1481d717bc07554cf8bf2533ab5dc2c523d55ae6296842702e90be60d681a905f14d662ec9358ad6f002c00382e1034a410e2d581daa023001c00194d08b53110c442915d0b52247a7bbd0430496404208cd6b71eee07dc08c56b7835e07f408c56b583b2530c31356b38bd21a7ab58c59307b211f2b57d0e920720934800523f8b1e1c6491f500f8eca153c95087910bd6403aadec09f228d097e35b825ea7eb052409391dea66f1c7c19195bca47709e4184828b209d41e614b907899f7197405380c9106208725f9c4dd18812fc60a5818c916f1e7438d8353063a09e43ac88b70aae55bc9fa89670a0a4cda45bc759068e48ec67d88b697df0ae41db4bd197a22fcc3918bee97a31c6c38f8bf097870df4b578bd106ea2f0ab57c37306f62f12b56c40f2969356e2cd8d5aac4f05348a0437d86ee0df2a6ec0a519f133f623194b499f31784a6e4ca18bca589a64fcc9f19fa32843918cf8ad5731bc5e3838918d51eee29686690f755aa60a7814b074506160a4818498c71ad435d8c62844b089461f87f8ad4f1824a04842f07de151c32a516b8ca2193c3b2916a97cf5a9c5f390d10db2434ab53d0d521ba1b7c87156a581ee0632b51c5470b2a59e2b50c0ed292d572e8478fb503da4002998c14b02ea54b407d9330ab4b05fc0c65115ab4a44529e4c1f903e63dca972c04127920f4a49ed2e5127a572ab4fc2b71f0d))))) (q (q (q (ReplayFast.packedGroup 6 0x256c3ad8bbb12fe24541c787a3078e0f2429e89df293e25d44ce89bd095a152c3258438902b50043f1969f27951f8ea0082ad2795191e40a86468b9f202cb3744ff833a26e427f85cb84e6273227fc9c50b96243425c84ff0f821f8a27fc5cf0b96243436b89c5033a26e425c85a1243a1f0427f8993013653cc96d8e1313ba27044cc93d1088e19f438989009327264c51645cf8b9624344e284b90f821f8c90e94930b9e111c4f3814f248a26f24f3ca1329e628523f1c58b1c25173e95184b90f821acc2e7921d291e111c4e489c100ae26f22e5c9c50fc6172a4efc58b14311f8e8e8854f25461f8c9ea839113fe30cc4ef45cb8dae06744dc85cb29e627744c9c5c10b7253e413686508b971b5c0ce89b90a9e136c01483c91326172c4ee880b27a2356c8d28cf70b72171c34f802504ce08ac1b689f11f8d26560bd89988b9727140ce89b90972172c40589dc8b9716e42e386d7033a26e44c9869f0b9600a4012899504ce089c4f88e39209244246b484d50522026c8a396c720f649cc19d82cf21cd265600b85cb0b721d444f3927323bd264e1e380170b8e17042dc94a31022099c35190b113ce4e24974816d240e52e24c7c30d076d06760ce95648eab0de43f1419d833636540cd89c5131e261c3ce859d0a9e052c73d819d121a47443aa92a313b906762c5949f033a1f042568e4c833b162ca4f859d1ad2060c2c5834f078e005c0148025003e27744e4954d137a471c38984fb233a269c0ce89c0931f16740cd898f1486264c6b48a17254625fc48a89951433161c7094995938a527c5158995095a36aa4cac7c11c25263e0cd89c5078e528c7d38995131e1e8c1bc8a190f8224348e894a9131528664e284b9143226427d3c9c50b3a35a400b8029004a007caa683c72946005c0148025003e553c1b985310b0e27743d193b7095a12d4726cdab137936564c38a2f829654a250cc9c5096a12b45178d9514551f8e3d186b30fc91d563aa876514320de43f14e13878e005c0148025003e553ca5189d898b70e849354c5784f20dcc8284c538a6e0d4c47b4c518a8e1d9473d4c47a386582261dc73f09f7152427d42a3a8d651d414c82a31f4d30e610a95488acb170400f876502ae0e6c2b2830098671d942ce81571cf530c62bc85730a592a3e29c92be951b16548f74a87848245f2461c8c311192a0e3b2876d103d071602882cb038927f61588ca093f7104404249f5845a4dfa4f9c58b2ada4f6a4f6c131249127ae13682670c75279e014813c9027204c7a481651c99204e0b0815f1cfd18ee57b899f0c762b6c16e81d110265c0c4f38fe5070e2bf24f3c1d106260c5454689e7102a20444058a8b161a2a3c2c586b50f361d6c1ca9489200e2a1c36880ed23f215fc0c849e7a0160e1c541481395b618ec1b8839f13ce204c1898a4893cf2a0c629814312b622944bd932b0281204e1cf8b0f15b607443ad8371254625ec45282ed0c76050c524463b84e6204c3d8814b23aa088c56d863b248a19545fb89e7187230ec619858b09821d6418a8a7e93cf2b6c16e81d113d63fac4f3831518a127ae0d497032a0223041cf8817208e444c1298f2693cf074462b83bd203118ee40987b1029647542ce854f0c7616cc2df85c10b861d8c93496c31d56137c3a894090f2518ee0a5854f248a477c4f3863b0ca1279e0a582dd0a9e05d4a7f881315b627cc0a592452402153c4fd8c3113d649a42e389f513ce27b436686b503a2188c80a49eb8eb627aa4fdc9fb13fa49a24f9c14b248a48048ef854f05ba47ac4f989fb13fa314c62d8c472bbe5c3a4f9c14b248a1d6c618879b13e627d470989ec93e7052c922875b266227ae3cd89f313d6384e2c5948890272c341b181408c7716e42dd93308a0b052cb6f44958b2e11b2204d49f07ea4fb20a0cb0f02822c342828aff08122bdc1c78afc88132bdc57e86b527aa25f44bf88f1122a102457d94972d42036c58284b91e8612542a9948c88134f544bf891512f6242c3ad88131492052c31d8af90812477c9578b0b16020c2c9104409a7aa25fc48a88131492052c31d8af923aa25e4317899f1342046c204801329165b0c583855b161510264098a490eb64f544bf891512fa23c43d186b5133e26848948409248a2c02204c99f13421304a4495690f82154c5818b072a6204a458284090055306e26087c090274f544bd88a50286256cb8c45058a0a1de61c18af68a0b0504586850502ae2bdc57e93d512fe260448a88cf0336292431d8af9069a0edc18e831916162b6c2a793808c77488c58392450b0e18c690e8b008a0b5c2c1d6814b133e268457b83a50d6a064c96580db01da522c5828b07097259f2177c4b90d6659f20a0c141161a2c241778a4904e65c1a177cb0f05de47544cf89a10a0a3aac58345058c622be42828b0b161e5c4438f87570a760c743bc895723a254e457e4631961e1414585875705de1344318881315fe066c5249223160e2bdc2c3899f134249a4922851516024cbc93c8b048c631d5c29d82ef0d22165c31887d30fb21c4c3a28361160e2bfc57e858706f254e43d18975033625e44bd8a490c5e242c92284e50eea102c5804505961e0bbc2cb880f0a0a1ce493886318afa1604b5286388a0b203c1388adb133e268457c85050c62292418f8a490a465bf4b9346318eca) (ReplayFast.packedGroup 6 0x179c0ebcdb1294236b20eac293052e326c6d041a59b520b8c0f681a503ae536c12a8d0b01f635320d2d0431b4e36a4171851d0a3e073c18081ed0af615e42bb85670b5649c46d081a5124200240ea838f06ea0e3493c83bf0ff628ac5eb52798af6147c0c78bd2a4e3147428f81cf06021542821cda905c6147428f81cf060207b426e84df05520a446d0833704fa09fc004904290331be43f98818a4bf35640b18d12a4bb1444ace524983de00cc15781632a2a58ca43fc59309050a060a782808d7b1814a6c887f0d7948e6aba8836a1f7122ca6c887d10a2038a83cc2b120f13d6e2318e16975f0c9c1888bae9e7317c49ca4c07864a301a77fc5b30b6a1b32779c45f1c3514ce29992389dbb3b7477990fb08be43fa77dc5990a36127c2c14ee18aee128a76ecedd2212117477f4edd88b6118c77d4edb9dba3b6c7704bbf874657741d4493d927a3ce45df8f3105623d6a91acba70e462e6a40ac815279650028cdc14f05fd3b6e22d8eda902b5a7440a515f8d9a466c8af4f39927a2efc15482ad1e7148be01981b12a1e020a903c4870d0516962d2821ea26f44dc1d141218cbe0934a7481210439477640f881d0f0a1f6a8edc113026d46062058a4290db21b40dc432f865e0b741484729807e1ca28bec2532c7143e65e196aa99f300e467c50f18072537285bc035280942563cd925ca0f736f49564f5f8b1e3d7a521c0411485419e01794fca02b053cb69482d8bbe20b2392c2a50e4934863b08d20a0130c2c96350078bc2347227fc58909fd393626f8e4c87af179c1eb49fd83f227f2375c6610dd5234615a88d0840f011c1034fc7a7d206726c6c23b1b193e9e122946e8e77164c39d4da59b4a0672344c5970d11059e29b816691cb0c9c4724f778eae550a7afc53524bd3cbe2a4922e9c9b147ca9045618a6a15826f1d2e12cad36ae2c9962c85970b2c028813487af01041eb4d958dce52143e046378b6616fc3b186372e2e1d42628c14b29164b2a623c16301052eee05391809487179ca1881b49483153c4104a3f947a504cb4d4a3d8072117c0624a39858628d608b916c851f0a3c3344a339f4207dc7b84a318db642da516c80d1016193a515c59d0b06147c0c74a2982be3d4a513c75b291128962f094b2944705fc1114a21909a21023b4c1570ed128660b0832c941f2b7c0e88b28941b101c2024a09a98e2b240cd8a44940f0e0c8ee47fd8f4a20143fe4a058a9e4dda4ffc13d0056053475549f78d760e0c3f349c58962162428185090b424de496247e18b12111ca4796990fc2243428185a0833b06744d8493f8c464a3a0cece0f033923ee2cd836311f5226e3ab853b0f465612365c39f261907a644d9620833b07a44dc86cb0339240638c89008d974c84365419d93ee07a44dc819d138a005c0148025003e273425c893f2a9a27fc4c3854d270248d24ffc19b137124fe36583110eb20f1c1e4854d013653cc21f89c10c36162453f489b85f64faa27dc54d1ab507a60ce89d5137227fc27d81e90b2a0f1c5018549244613dc8f7811b0e2614ec44d8e6b2bb61ddc3ba831d0eae283c4c98a089137005c0148025003e255c4ac91d1113654e44ee89a7132624fcaa64a0393721b2e0cd898683d327fc50693fd09aa27dc29d819d2b8a0f1c0f48a27147228c42c383cf267643e43b9909a83d327fc50693fd09aa26e44fb819d2b8a271436581e90d6e26f41e3861f21f228141e78a0683d306749fe84d52b8a07a430f945f220927863009379095d07a69fe84d5144a28843e0890d11d62714a1185c7004a170400f822b14061b3c1ba95d31eee43c44f083a103d11b2e9fe84d5138a0f1c2e385c10d96207c88590fb0d6628d2506c9c9137a27fc27d89f70b0e27342cb83c70796187c5068a17890a041423e4a0d8cea54d24fbc19d13a913ee0ce89d509f627624c8c26306d513ee4e2819d137227fc41084fb132212e429d80170052009400f858b0b42243c8e191e70e32553a4c8ca27147a28fc51c84b50f821c64623890e89f706744e283c713ee289c51e8a3f096a1e742c5949b121e470c8f3956f0e26283427d819b132127de0ce89c5142e28a452084b929361e741a7858b121e470c8fb87bf146619d44fb859301ae32b250bc19d2b8a285c2c98e6b144613548834a1783360674a738986942b050cb1f4a1386f248fa4ffc9bd13fe27144dc819d13aa559429c9597121a4744a9c89dd11d612bc355952b01b6244448580170052009400f89892a9a4e3c138899c93ff0f1c4e089a109a2035c83349f18b26539a4f3ce73271d264e26d83c90a92356a47dc7a511f5262e0bd93e293130e84b0949018f7a470c96146d58742172e0ab81928acb0e848cc81572bed13fe298933a833b15944ee819d09fe261c2e5895a82b7202c00b802902b6469409a45cb9016171c2e0839f2cde09cc367415b8ec2202c2cd83c70a8e13dc2b587fb283a0e740ad42a3854651ac14d82a51e5d06760ce89b88acb06744dc85cb1202005c0148025003e26642b2954c8b971b541c5875b0a7a1e8c4e289df288a172a36ac6d509fe262a480c4ff1bc51b5627f86d504ce262236ac7df0b82171c36a89c509fe24044adc1971331240635d838f12b624040a189ac92b7167400b802902ae0e6c6289095026e05847af4901935a1d6c5dd897b114a)) (q (ReplayFast.packedGroup 6 0x2eca137cc2918061adc1378c2c8aa336ec0008d87041a36c40f581250416342c019963710e6242443485ff0bb602ac355806b1b4e067c2bd85790aee147428f85670a220cb40ba83b502ca0ca41de8801145629aa194c5ff0d5615e426e84df0a3a0ca440085a718fa28045e386ad0b620e8463582910aa231ba2d3c6ab0a3a15e440084dd09be1abc35b8a1d17c616c41d08cb1052233142a8c27b1b410cb60928d0b006658dc43989090bb601ac0d784d90a3e144431386290ee6101c208840f1b7236bc6d6870527324eccb29804f08e2355c0b9824702c62a2a194c5ff190233a435b8ced0c521c142088dae84d3059419640ab8d5615dc28d8161015636ec0358da70002361c1348db103f617fc2a885a70d660ca410583b517f50ca60fd85db00d604940d784d90a3e144468580332c6e21cc48486270c521dcc2038411081e36e46d78dad0e0a4e649d99653065231fa2d3c06b1b4e0ed463e455184d236c42ff81fb0bb601ac09280011b0e06bc26c851f0a221aec35a85510416342c019963710e6242431386290ee6101c208840f1b7236bc6d6870527324eccb298ce70653013c23881730652091c545455183f63094137c26b15b509a60008d870c1a083438095031a1607e45fe8bfe815702ac6d483bd1b7502ae355857b0a3e0dc46dd818f01560e3c1378bcb0d662f341348bbc84df15dc28d8161895603fc25140ab8d5615dc28d8bc50d761ad45ed8bdd0e0a128a035c06b0156012c26c84df026e147c288810102e902ae035857b0a3e355caac81610202342c0fc80ab03ab5a9450440ab8af6147c1dc818f0aee146c07b947b04da35344308a6480d7049469980390156342c0fc806b1b6258dc438883d1b62342c1378d4d02ca27ec07f8dae80d702ac68581f91a6600e403581250002361c73a8d4d00b602940ea826f82ca419a0eac19f106e20e443581b71942169c6dc882305860b3c6d0810d1aad02ae0008d8700ce082c05580011b0e01ac1058067035215ec2bb84db09be07541678045005609bc73a80bc84df36e428e85111b621e4c3b98af083ab355caac94be834b103c611406b834a355c0b081a52ab200046c3806b1a16019c092820b14de02ae0fd8c271b6101ae0d28d57024a00046c3851f0a2201d40fc816302e629bc035820d1b7214742888db10f261dcc54e406b824a14440d2851f00ea05cc6ab816303f200f40008d87001236d4b2a8871107a0754699806b29fa3532035c0750352136c26f851b0a2201ac055802b009e36b473a8db1087e103c54d41d5824a07e40048db52caa21c441e81a51aae058c05f90671a9a07542fb93950f9636ea0eacdad0bce0494699803903f206dc43888db0002361c6da93671cea36c20d2c4d90272147c28884df027a01140ba412589ba0a4c15782971aae310c6d040098fa23ce2000c1cf00020a4c72681d4800307b426c85ab10e220f400085e70bc217942ed8dad1b6a36e46d8826f294234cc685803900ba020403e840702c6594c6ab4001800234cc2d581a51b5a0104438883d03da0404685805d020a02042068dae800316ac0d28dad008221c48c6886f115e21644348895088600040f681af10b600240928da10aa20b7426c83b510f60cb46ab815d008a476a2a8c1af03da00042d5886908862254438918d034a36b4020885b10de216400481250aa2368243dc3b51431049617081cf0a3a147c13b82ff024a355c02296b709b2137c0648ae1169204dc04f83cf168504961a584df0236552c59440099b4e00246dc887b1b4204946ab8161023d049602282cf2a7900266d381cf0a3a147c0928d57129e0bfc6d082e12c8200240ed86051b6e36ec1dd88aa929f137426f82c1188104960b084e3024921ee26e84df0586310242dc5ab034a36b40208871107a07b464d8d0a834b21cc4848871107a07b40d784d909be21ec6998039129e216c8218d0b00ba492403e81a51aad410e26e84d9294236c430190431b5e2f5c20386290c561b7c3b887731b7636d46dc87c92b1d2f5e2bb84d90ace2f5a821cda70af213642b3842d07d64e642388db91b6a091c490c7db0f662c3242dc871107a21ec699894f10e6242400081ed09b224848218d0b294210b499f8db127320fbc23886031b7216cc2da8db50ee6189c6dd86d70db2216c6db5043807207b464dc05d29a1248643d8d33007207b4490894f8092014c6858d5700ba4922490cdaf10e62424438883d0aee13642b389211b62180c4a7840717af4e4c1f5494f8c5218ac36b86df0dba1dcc6dd8db51b6e36e43e585f10482253a490c4d929425994685840700ba020243dc873121221c441e81ed09b2013c4908daf10f636c4a5096651a16101c019805d02ca020a490c04f09b25bd42398db12b3e0fac3018db9080e1dcc315487b89b209bc6da804f0c061b7c3148627080e1dcc9cc8db88b5716acb1980330072342c0808d328b5707b426c887a800307b40e784d90a3a147c18081d5000221dc43585ab10f7179c2f08dad1b6a09bca5d8d328b57000443d88af10ee21ac28e851f039e0c040ea8da905c607b426c84df2c6600b401e8d5707660cb40d2c15d026d000628e851f039e0c040ea8da905c607b426c81a5112a21a4000931103b636c42d19633008200cc6d694a11a1500060f684d900020174b1996371a16) (q (ReplayFast.packedGroup 6 0x20a612582531ff91c9612c824d1e1a55f481045518f4a18ac1d683690f562d84392828b169e0c142a847d191662312392d6870f4a066456b46b98f561eb42bc859b029e153c9509715180215d4a0496d48d5b07f47b9462b869a2d82314c34f165517f626f8bf28b6319f4a9991f68b5721e418045a7860a0d3c2a8c279209d136e6a981ef1aa906860d08f5b1c450f566ce8d8303de34a21ccc51d0a3e0bf21aec4dd09b253da19ad61f01950cbe6b18e3509c6386a0edc7b31c5d075e2bb84d90ace4df413a842b09050716aac8206835f00e401b8d52834b136428d85112cb257cc02484408343117477941618bca06e209fc857023d04ee0f9812082471ecc6894083827e18a2033c175065900c628f851102e900360ba813a800300c413180011ad600c411e8db50472369c2bc85671b46019c6dc87db0f66003413383b5184100360008d6b006208e46d3823d1b6a019c6dc87b31b460ab40068d0b047634cc01781a70aee147428881f303fe361c6d88e750c1a17bc6a681611b12029490c864f0f22020c6d483af06b9020e3f995470da1019e6d1800d1a1600046b58031047634cc01782391b4e147c28894cf1aae05cc1558163149a585c16381f303fe36846c38db1023e39d442c8d4d108e06ba018c00d1a1600046b5851f0a22020ca078d570062368c0b9816300ce291a018c00d1a1600046b58083281e355c01881eb040a084c6c38da31b62017430181a11b5a103c62388370886076c16e82e1024636820d0c05d000235aca078d570062136413a9313080e0a4c1638c4724723682041c00d000235ac2bc84d90a3614742b385111b7206840d281eb040a084c6c38da31b621e4c2eb877301064df413a85fb088222c42388da7124236d2041cdb10c06342c02e80011ad6146c2888dad087e00d4207862b124624ac221883d03b6020c18482e1192e0b146d041a5800235ac0288db91a16146c28e851122ee07246d68da30bde36c43c9843f0ee607fc0d241a19b4600346858d57006200046b584d90a3e14440b18173034207ac10282131b0e36c402e86030bae1dcc1ea8dad04ea101ca1341a1801a342c0b180011ad613648bb8dad09c629ec033c1f303fe361c5e08db0801b03ec6d180011ad608442bc851d0ace144400694cf1b72019c9bf9517038a16cc2fa8db10f26369c3ed8db50ee61ecc61781f52a06361a033c0011ad6084400694cf1b72368c02381a70af615e42bb84db09b2137c2b3823b047208f405e8da70fb636d401582ad0f66019c1978d871b6a34cc6d180011ad615dc28e851f0ace36b42428463193a0b1417f8da105c232ea006cd4d1b4600046b580470422069c2bd857709b6136426f851d0a3e355c19a823b047208f469980bd1b6a029401b802b00b2019c6c381a103ae564c16382ff1b420b840868ae1135600340fa88451b620324a5084631b59075e6da8da70af213642b38db90fb61ecc5798b9d03ea138c0eb43359aae368c0008d6b008e084426c851d0a224dfca8b91770bf236c46d68db90f26138c3b98c2b03ea04946c3432fa6fa09d42168482865b136426f813684d30124b2c41af814a3b0a0b0c6fb0dea3622035c60700d500060008da2824b136c26f81a900ce00ac2bd8577020203ec05e40ab881e42da035c4dd09b617a49e94001824a00046c381a909ba136c0558db70c26538c685803303f206bc1d6806b0cc217442e985e90be206dc6d88db910de1dcc4578165066901ae0d783ad0002361c0558db729c6342c0fc8033024a06c443788af00d60834134951a80d701ac0008d87015636dca718d0b006607e40d78da7024a06c4438918d107a15444378829115e36d41d6816109ba137c6d8832d1b5a0e646dc87730f661c941978da08aa334cc80880c087331364288959f009e11cc8e29398865b00046c380ab1b6e538c6858033024a07e40d8887111b636d42079367105a34cc6d780f91a9a016cac141af80d6369c1da80011b0e02ac6db94e31a16184c0d484dd09b6146c28e8511035e19842e885e90be217cc6d88db90f2636b421f8773081e33720d7c16100d606bc2bb851b15fe51ec123416182c236ea194c6ef04df198436741618002361c0558db729c6342c0fc861300d6369c0d786f90da21b3c3f986611b520ebc0b0426985ba09a20b0c16104da067e1338ada82c315ec28f8aff04c6091c5fd8c112d4a0e345d940ab8002361c6dd819f015639d44128db10bfa07ec07f8daf0dba03ec19640ab833e058405586ab00d6369c0008d870aee146c6a684ab065236c430695031a1607e413743298a3615dc35584ab1a9a067c0b080ab00d6369c0fd826f876a30620cfcdbb024a00046c381eb041608346858db1006617fcb1b832d10e21b7441e8daf01fe353402d94d082c336ec05586ab0002361c2bc851d077a36a440081871a9a39d46d881fb04da060c1cc8c0307222fe2055c51b0aee1aac0b080ab0aa236ec1378d0b03f2067c6148c030d721adc616832d0e0236c20cfc26f1a1607e42a88dbb0d5600046c385790a3a20041de819f1b621c04a8d935d175a2ed435b8bb6833f09bc68581f9006602ac6dd806b1b4e04940cf85db0bfe0cb4b1b886910e624241da832884df02ac2a88dbb0d5601ac6d380011b0e15e428e950329fe18346d881fb04de20049ae83bd076a) (ReplayFast.packedGroup 6 0xbf413b85a70a92153428a80ad101a1fac430858126d228ac17283510f4a15f45698b99193e2dec0bd858b13e622ec25684b5071a128c58e40ad90f602b231bd299129a499a2d3c7ab073a216a172c74b057b056c51582e50b022d4c5968a530b4e2dbc31b87ed0e9a2d0445182bc8e9b0b9431b874d0fda056c8d48a528e9b0b942d38b6f0f56160414593690d730184564463785ca2cb451585a716de1c6c5a9835102b6294c3d283690f5615ac31b8c43115e1ae231bc7a505ca28ac1b4815b14a62cb45a983510b4e18dc5968b6f0e36152435cc74d21d518de172815b14a62cb45a987a5145618dc13c8b410af2356c0a7876d0b360bfc30a80712a4918de5968b5306a20da483445a785ca056c52989b9136a169c31b87610f561e942cd828b201e27ec35c46378b4e0b945968a2b16a60d440ad8a530f4a0da453287f5235218da532c5a705ca056c5298b2d14562d4c1a889b9136a1e941b486b90c6f2d0413c90688b4f0b940ad8a53165a28ac5a987a506d216043f685a70f56218414545a7a3522d04a0c82bda61a2b220adc63714560b940ad8b5306a21e941b4815d0f561604504936924762d020adc2bd10161e940ad8197158e0e7c2d3415b82b60af41ce880b0f7b1e942d3415b8f7a18dc51582bd0f560a2c0ad839f113e0c2413c8a6504e62c82532c38720a1227e1398b4a82b7056c44f81971589056e532880b0ec205743d588ab02b6151c0cb8ad312aa1e523dec2bd101618dc2c081970f7a00740d68023002a009c4d1899726d255341cf8a7a8f7b0af431b880b14561e641a8853d11ee065c545854702ba056c2c58a6f0e261ef44b88915243a168430084b915262b2c5678acd22660f648b84a9390161d842cd839f13f659ba545c7ab0b022c7c5689369073e0a2c5a48a7b84f24722537c80b0ec24682535d6a70ca129960cb89969157065c5684637a87205742cd89a5057a0b94596880b0ec2269c455839f2cde27ec09c87ab0f5a1e942c093691622269c4d28b2b05162ca4189838715be3d84837857502c60b843c78ea1201618dcabb48ab857a0b94596880b032e2b0c1cf9099032e2b0c5958b11070e5a1c594489d823a2daa15ec15d14560b942c082bd16de2d4c596900916824da450442bd857a1d2e1338af8857b22ac29e815d14561eac3d285810afa15ac15e8323032e2274535839f14ca063ca1a874b0bee17ac2f8851922c204d4a269163090a50fc139871b14de2cfc5ae8b570eb24d22537d00913ca2d2c5a28b4312da12fcafe4a6b958a4024563489d94561c6c2c587ad0f4a16042be9369158e27944b8896d122a242c2d08777095a09cc569861f0c022b2c4238acc857b05742c082bd06122d349b48c4c857b29ac5158b5f06a222ac2c587ab0f4a16043cc856b169a065c56a839f14de1c4c0c7851922c2046c15e889d12da1ef2537c15d14cb16042b5818f286a1464a2948ab82ba28ac3d587a502721d34455828b14de29945a6946d246a0c2482e4a658e360c8c532905d169209e45ad4a6f8f560a2c3d2874d14561e645958b39166a2ca43ac83170e3225dc85c905d0fda0cdc84b48ab8b0222ac0cb9369158522ae515858114de065c4554a6f8a7a16043cc835111ee065c9b48ad094d716040cb936915a92996191811d0e3e3d4a515c7a505ca28765b88a1984ce2c32500c5ed0bd647ba4fdc5810ad6151c8d087950c0e446a490c7eb0b4d21ee80a91392352044ca71816c908f36acb58919d01ae4cf22d3c3c104ce0db2172c7a505ca2cec1728b110f4a0eb41b482e50c52169c490884713f61eb42c08551029621ec3f6818d2afa5abca80826315f121ee4fd82e510f615424fdc2e51357066c526492186ea0dec64345a78b024da4172855183322b0a172c2e50aa20d4c3d283ad06d2169c18e89fb2101169e3d283ad06d2154449089ab0f5616049b4828b16be169c5a649fb8fda423a4d5c9210aa20d4c3d283ad06d226ac3f6819915aa0c7484749ab92420b942a887a5075a0da41a9819915aa0c7484049218aa20d4c3d283ad06d21eac490894f141226ac430828b23c6066456249abaaca55841d68a090fda1fd435c83a2929f066456349218aa20d4c3d283ad06d216042bc859b26d2248459f819b14a24c342a785050fda2b8cad692d1162924863d5858126d20a2c172855106a61e941d683690336211c49091e3261a293a490c58126d21eb42bc859b0fda41a413c8b13149e153c0a5850523aa56b411596ae8d5b1ab47fc4377a48205ba172c58105ca4da41bb88b1875a28221bbc19905ca0ddc2c088aba6d22b1a1bbc58105ca4da42a883530f4a0eb41b487ab0ad60ddc4558c4323ae22bc3a68bd107664232457c54922c122ae172837123510df61ac91ee85cb0dc417283750f4a0eb41b4855106a61eac14591e316250b962a88353167e0c1445788b106fa0dec3d5828b06e21e941d683690b0215f42b5818f032214ac0a5894f124241a417288aa929f50d4a2983ad06d245848c3874b026a17c402580ff08fa548c6384921901203fc076908518ea12e4639437d86fa2b1a458c37d158e2cfc1b88581031e052c5ad837b0aa21e646298a92915f0dc42c08519031e2f0a455c7ff2722400243dc581261921be028953e90c31eac2a7885b829e46a442ccc4302e1211e3fa87eb218d)))) (q (q (ReplayFast.packedGroup 6 0x181c13682670c9e28b437594ab0ff60ee4ad589e8823306bc7528001014e115c00a83dd00d618e402e8119035e029c6af84db1ac223ce20880c526da514208cc15f14ba295406184c1108a0464b7b46399aaa36446c983d582be0b8e2088a5481e7115c3a980f31b3235540af88ba81e701740d780a7018a2114420883b110a0f8c6be8d6503de057c03e402d8162001c29680ff01ee03ec3768015005a014c0b782e309b24df407d80ff11e6000405380f3034a39d403583d5018223e4422884122e620ec442863902be34941f18d088c7313649be8d031aa618e46aa48f9897e2972079c0fb01fe03ca479c0fb01fe3a94079c8f311f2057c07d80ff0af603cc504818f01da297445d84bf1c4a59b471348f99ac6117c6af48f39a36117c69148bb94ba21d652586b714b103ce1368267161212fc07942e38a5a03dc05880ff01f61bb4029816f000e0b8c41fcb67105b066c52b46ed89b255545eb463980ba07bc040911d080e174c1f4446180ba07bc04043e38cbe093410e43d59a3635dc71286fd1b210b8e133826d01fe03ec26c937d01e6317c1ea84c11a5218e41718e7508810f56133826d09b24df407f80fb0aee317c56d84b90982317462a84a32bda110430394bd07c6014c32783d523be136c3c283bf15120b6cb7e40f39a3635dc56d81f91bb902c600380f701f603fc29685770ace10ec23f80f30162385c68d846104da099c3768e21081e20b40d08c54905b201c4128d9103ee2b6a403c5b32a191d260fb824d10e91bb613380ff01f6346c07b85770ace11fc21d86ed034217a43a496f91c491bb607f8e751b2209b407d880688c303ec07f852d0162346c70b800701e603dc2bb856708fe10ec2308b75081e388407d80ff1a3639d46c88e17007603dc2bb856708fe10ec3768e250e92388c40381eb04261a946bb48079a3605d46ee816503e629da3a4ce751b223a9400086fd1aee08f442385bd22fd1bf605381ef02411bb630388471aee07bc3528e230bd25be413186508d4b5a6c343c871231a032a230c0fb01fe14b40588e17000e03cc21d84d90d0e118423180fb01fe346c64986a516ca066456546a581fe15ec0c780ed1c4e59b47128b770d6e2c62343cb99079e2dea058c52d000e03dc07f85770ace11fc07d843b0d0e02c425d80f701fe15dc2b3847f0982338c0cc8cf101da2fb2343c52d000e03cc07b80ff0aee159c23f80fb08761a1c68c81751bb6059452a8a57097a2972343c0fb08ba0a9c31c840b1a3e39d469482e39a120ef468a83011a1e0b8c5a2463984ce3152079c0f701fe15dc2b3847f01f610ec6a08cff1a7e1034058826701e6351422d8c5481e735042bb86a519e2128c6a596f9100e3bfa058cb7519e212fc0768cdb03322faa003c52d0ace03fc07b80fb0aee03cc21d847f0162001c6a08cff1a8a34fc22d82a6800f14b407980fb01fe10ec05880f70aee159c23f81a104e6001c38086391c2e346c710840f16e918e631c8d191c3210445ba4639854e347c2058b74854f10345ba40078342387c6948e271c6e00ec416840d11ba3354425883f033601fc00380c2816303dc07f85770ace11fc138826b0dae03ec37e86ef0df60a9c2fa81c900a205bc6a580b11c3e34a46b3845d081a057c55c40b19c2e02c46af8e2102be103c52a42a79a96387c6c18d291c4e38ec718840d03fa1bb2079c27104d609cc296856701fe03dc07d857b0aee137426c8e7b22ee22ec31c84830dfa1bbc37d85f30d0e1d4c22083ef001e004400a805301e617440c7861903c20bc43ca836b2a5e1d241538e3f1bd638c43b98b38917709ac138917704e603fc07d8aff15b622ec2208e750e020f5245dc4d92e1205bcb8548b98b36166436848af8e561c42451c597090521d60178874913f151c1f74287850e1c4243dc765074921862a3852c90b7164c97b48478bde084c328480d8bde084c32747bd8a9610ea3d5c1ef2b051e66a2981388e9b24f462188148e97431c834834520711b2e06b84828d5b131c2514647a8260312172cfa905323e6215ec4bf11e6506a0efc6ad1cc9056e0ef830081bf00449a640ad82964d0c97a408b81160af41338afc81170af451587ab0b0215f417280ad0516056c365874b0116191c44f83510afa1e6413c900915aa2e840bd8389068e22e4432818901b656445c980df1645191e3b0854f10161d344d489cb0c8e268c79e899a81170f240ce808b13991d36405854f29f21eac3d6857512aa2c845778f3d16951d2e2c082bd02b61b2c05682e514561eb43d2857d0e961d349e8880b0b9e1c4c1b883510b1651244b88915243a1ef4ae489a9135a5c545a147bd82f626544cb971515951d363a6900904ce2c2a3a6c58b0dae2d343a6853b13ca25c49c4891511f2046c90e86010b42491c5a18b45095a211c5a4474d969a2b8438d960b13c91d2e3f587f50f7a0af20adc7ab015a0a2c51582e506a20af40ad8a4f04f2402452f880b20d2169c3fa8a7b1495169e1dc85ce815b0af40ad80ad0b4e09cc52e45a782b602b415e839d05ca28ac3d2857d1242162c2e78a5f0a7627944b889150b42487425684b914aa4ea452c40ad857a0e741728a2b0afa02b42d388610fd61454297854d0a921d2c2c5874d13e616845cd890f238627923a6c4ad098212e42518b768e970af41ce876d029e) (q (ReplayFast.packedGroup 6 0x2dac6408b9b0a76336eb338aed04c62c1a640c9c713925b242828b3515da0d344c74a05973e33545a48cb1198a296c5028c811735281658f8b49138e27248dc8a052d92141459a91eb15da53fc9f24cd5998a296c6588b9f192a2e6466a8b6b06f22c7c9ea8981119e336c5cd8ce325ba2de2671c4c12815336e64b8505166a2bb41a681ae99ab32c40ab8b9f0f4632545cc89c713920e6ca4b96a12596063c58f80db171e30541c784b9266a2de2662c19b195532c65688199195732945b54c81992a2e64951897b121614ec6404ca584ce2c1a64fcb6b193b066c52d4c9584d62c1a3e8c7d1068d2fb61d0814b0eda32ac64a8bed0325325e2ce92571ad25b2264ac3a125964da40488581261220848cc4c8782960e8434e9369032615fc06b80ff114500b61d0876d005931c62b5857d08fd288e04d951c8ecf153c92b8db318e11cceb2f83650b9a1ccc3a187a50b3636f4348859720f61d9c8f0851d246644dc22591671446160a640d66718ff09b45764c7d83322b42639c14b233e5b72016d30d0b0200b2638c39d0a9e202c9ec87fa981b0c641828c0c98d717bc2fc8792892712e42494c5f8ec2200262ec0cf2521315e0cd8b6a97ff486c5c7493f83e2398a452c79b0eb605141cb91cb12f225ec8e188a50f721efc65294328a83150403d893e87af4f1c1eb4b3b935e275c1a789b494eb18a4596462b86a618aa314c6291675227644e8a5290cf3a6c7da81fd21c11b0e53a80ed099a24e43618867001e09c4139826b0dea1be40f28bfe989b46bc3ea4bff97fe010c6264c53a04e092c7884a7d94fa2a72626caff15b649f4615cff3215e07dc7474bff8212011c57f8adb24fa4c12433c0ed185614a45ff857f02ae24e43628867032130ae26680ed182230ac49c86c5031a15fc5ff8527032609cc6264a7581da3044266814b127206340c9857f17fe29d461582730afe2ffc29386c5189b555c1d24a758122522c084946924fd29c653a831b060a29c253acc0b061229d2623c45f1db529f66f1831b063229f2617c6c5127130b60cd8982927303b426684a7127215fc9b54c2b81da00ac9128c07aa8250ea54ecde3153a301c64a4c298eb229fa31cc63920be3e64158907e984b16dcb7f46398c723ea415290b898470174301942898230f2c6084c218ad215b405e44a387920f2c251819c95531454b70458d98321742299c58d0a652a9e5548aa6983316543d387310fad30461e48bff0339300e00a8027026e1e7a600c4d92d9522ae4558a5a97ff13342524bfd8036003c09e4bfb85f25a840ce92ca97f32f6cacc4bf3817206325f6c0ed03392fae29d85a097c7165498993c315190b967a382e51e752f6e008922a97a30a6c6b64bcd808a04d25e5cf6d17960ac41598f3a97973d5415d8fa89787425c7a582bb1f3926564ca8bbd8a9e483a5dbc5b326952ed640587fb06be0f02552c60d2a062a925d6c39d20292aee3b096bc954b053c98491470ca92a6e3b6815715270c04545d6d9297a064a544c13102d929ee2c0856d285524a62df89288c7b165c31e4a778afe15b411d962e94df078c0f2876d24b502c68b68013016129960288c430b6e072a516d43502ae064c3b48c6710491fee3b0808b0ff51fd62be87f5095528ae2c9854723dd282e267869d090127ee0a5956b2619067e0cf8abc93d32b6c1338ae4833f067c3f4c19915c905de25184a50d56036c0bb87e8932b0a2ca7d870d1e6525562bf856d01aa131c076847f009204224a6c4bf262924863d288030fb121e643c82fe8ddb2ce41a68b5e8c8f0c1462b4639852e0a6c7e946178272476c16a44db978643e426d838707262f6226dca0b17a50fc6570832716990f560339157064a0c34552432d8d2e1212171c5952bad06be18c83b6834b19f41f840f38a9e4a92058c2c72b2501f636c8e0080d7177c01d83d280cf019c53a915714f9019e0338c0b062e307a033c30f22ae303a016c8010df21fea004c5f5047a4dfc23880f2800f14b42bb84d90ace03fc07d80f7000e02c4004802d1a5e4df40798482805b03dc07d8cff01fe15dc26c84df0ace00b40358bd70dda019c20384410906090473a8d391a6204dc02e81ef1a5a057c15a922e80d703dc07d8cff01fe00540298d2d02be01f40358d45034a33fc6a084411a861b7c2088aba834b178473a8d3100ba492469b406b80d6069203ec0f701f633fc0298d2d02be159c00a80ff1a8215dc24183dd00d60b8c6a1406b9d4a00040198e7500d634c46a3805d03de093403e861729d1019e07b80fb19fe0cb4696815f149100b607d8174801302c4003852d01f600b4004805300cd002626c80ff01f603dc2bb8567090603cc618816f001103ce11e827522ee084c22040098ace03dc07f857709063a9400080a708ae03ec0d780f31cea110400483d51aa618e46b043d5835e029c26d83d50c73191c08c43d587aa35da26dce2102be29742608a548233176c0fe911c801306bc0538d051a06347c062884522e6586c14982b50576344c0048d2681e706bc2b380f701fe15dc2418ea50002029c22b80fb01e6341468480c5108a21048b9888507c6349408c8d1f0bb607c488e411980d6181c4c18329032e03b44cb40f38ace03dc07f857709063a9400085f301f603cc330811917ae110430383290d9a03b4504806b035a) (ReplayFast.packedGroup 6 0x30c42288411076213407180e10332065c83381eb0caa45fc133908f03f207cc7da8bc1200145fe0f58e051c0e2abc2a793092b5a4b4465751718822103487096f3219d45a622f845d21ce5b8c86751678df643828b1c831018145860fd908ea2af22248b98a25227307e484751378422084c858513385f655ba898cea51e3d446eb348b72a1f343e4aa28b6306fe2cfa87ccb5316e60e2c5a0507fa1f241fc58a8373162543e65a98b17070e2d02807d00f216f42dc1ba838316c542de58a8379164d42c6ad490e0a0ff0dd41bd8b3ea043408435986b5163941ee0308b6ea0c758a452f504395a62b5430f8acaa04f0f3c5aa5021974a2c9c35b8b96a02b538c8005011a75e2d4c1c88b72a01f2c5c5a9838f16e5402e5b7871919553ff610690009fa7292c35a8a6291b319c446c4f9da11e3ed4ae581f929c63a6a480c7570f3624027b6cbb3062a2f4a7b0c569287656540159563045e3082665ccc719921c646654257890211fc2bf82569eb73ec414b906297c7044ca3449959022153c39b8be3132a18e20a9d45528a6054cb4a4f5384c62bc27a5d4d318cd3d1e60c828b20d127eea1a916c85f30e6c17c859d13f53cf691884b282b71dbc0ad4f3ba24e563279cc75906221dea786c11b24fd30460ce80ed18223f1a779c31d256e54e2755c12705064c72750d48b2c953a7638c8e4c9cf7164c93141d383a20b9a0a3c1d3028d124e35984929ce70a243234147828e0bb227ec1330b2613f2551d4bd06012a8655083cf15453996b338e73131d393618892bd2bb538fe47892c49c6b4d1c2094e318c3e42ba3f0c4b10fc107a62c781e89c5f495cb414dbb8f4636ea712c4a3289d29f61d68a7c8c5318ac314407d8baa01f254dc3a115350cb62cb832c9417035c50543d5875a0f5251fc0a5147d388e2c796209b731b746dc4e218a6a4bca70fc1f7282d25ae139896a9c2f0b048f54a65858a299208cc033023101ae231806a915f1d7c457435d8bd60d72690c80b1a411b1602796f48d831b0435f86c5033a1742705d3870d7e1b049e7819d235d38062a696b89bd716fcb474ddd8b665a9a6eac7372d4537162c7940c9b7b0f1ca3341858a4a06126ddc38b2aa528f60528a3c93c314e44f04db984a644c247bc02f018114de29b88f69b6f047499b48b786e622da4a4c949059e4672077c02b01de25926dac14b13d92806500864c8303101400c81809b674c741bbc14b23aa0dda342c8050d0936c61b2912d0c9136be845902704a63c42699c37b1a6654ea6d6c2631aad36ae84b8f9d054a41426cec42f14d530ee2a7873f0262518461d816d25d236726d0c73f1b4136a635b96109b4349cc6d04da787f21ef26d1c5470e7e5b326d0c73f026230eca3091691ef21e3a6cecf790f2516ae3b2854709b23a742d54d99986e1b0a45ac6bb138a22d26c9d2571ad23aaa64cc4b919313646252819c981b19f46064d878a8e1cdc9444d838eca468a6bec4cf1c15095e12b86a09aef56d43614d6d8ada16046e249398d5624e26b5c4bb2509353630a830081e3052c2ce93bf01e235340154d678af606526b2c3831ac921e60a5859d0a9e54b443c817d280d35969098305256d357e3b296929aaf185417f4d53829a02240ba4d4f8b2e47c26a6cce32c4d352e68a848109060f6c9a946158a5a1854b424d47a6521ba264bd675131d21e60a5854f0eca325c8eb969125ba137c08988789a8717b43284a858f222a143ca4d33a35606ba697d2d709d134a62f492189a4b052c0c6856d0fae09043e94d1f829e1db4aab83a119da064c54580ed033a025268dc6c524c9345634d94c89a175c148004d09844e00440e44d05841a33b63b683a11a9d33a63e68820976b1db41d087ff8ffe2ed44004bf38da653145f94ce7803605249de42d9826e0b62658c5bf196131d61b9837b18e9338e2bd818c99b72a9417f4cd5820e1202662c30d03a23754ad68fe48fa30c143e84cb18b8a1b3a64fc69d24dd1df6076877c992b03b490f4c878c461b9a640c0ed0325150625b8540984710446114c7f8d6e54c262bc4bf0dcd303625f86e481e34efc078802a97ff1d5c9b84095a70214549c48099029e475404a81272596562c01582f100e703a40394bb58f4a208250ac5092bfd15663ac83170c3e12dc91083f512ae285447585589447188493b473d8a9e204485894ab04ce4a7c403873d14464dea452c67d114927ee6b489fa96d70244b124a05a37a4c62455c5c30b921b3a34bc3610b2e1ce485886972cf1167e0a7854f26121d948eb881125910d8e5c28b5b192a2e646438b4906c632945b5837311562e6c29d83110eb206645688b1f13922e745028bb50b3e2c1c9758263171e2bb435b9667251a20aa3e8c373069a09e43e883b6976b48745ff85a0940b24444858cda939314ec2c5879d069e0edc46388c9119a470c48589150f7e1dec36f85a0915731f45a48373138e2724b64850519022c7c59a8aed181a231413c81d12cfd0d8e52d88ab18ae321c5a48a05192a2e644e389c906c62e742c58bb517360c5c3ac946318fe29fc26084b916f22e3c60a958098ff188463f4bb5873e2ed45834c87994a2dac63e8c9f194a281464a8bed190e2c1a64fcca5193d2ffe25c8bff16f1281664a8b99173e32c46628a5b19aa2d24a7592a312f6260448588cf140a))) (q (ReplayFast.packedGroup 6 0x572c56d423180fa3ed410e8ea51e3e43a474d803304623bb4b8f8845066208dc0f78855200108de56d94d91ff908c603e8ea51e3e016c057847508f6163486c90cf200210343d5421d80fa43a40578457048608cc77690392262197c3028845108245cc442821d22425abc78f8e75046d0766394900080fb43a487380af08ae0764870807d125e2214118865b1d361af4800874920720f8c05385e28e9308441168adb0e5307d484746bd85be40e4890868781f63c7a32dc23121d202bc22b807d126a463449988d7125e110c9ac90cf0cb640040fb891729b25abc78f822d1771196e0578457040a0b7c8bb903904763bb4053802f019108c687480af08ae01f449a918d125e22147da82312072448478f860501ee3bb2302c03922f108c6057845700fa24cc8b98fb502323a6c36c865b046240040f8969b0bc7040477642319f6a046474d80af08ae082c8cb82291dda45848ba41d9a1ce43a4057845703b236342f782131dda08c474d89f52072029ca01900107c6222c8c680c68463363477690e9015e115c017823104260b7c116900122fe2b6a118d039014e032442088852242333478f8e752d5d07667da80af21ce076474d81011dda00e422b820f01f63c7c05280c9108a45ccae5969a83b33ed42f081d91dda178c11890008bc700cc057845703de1a1ca5942319f6a00cc73a919e83b3178487482312072178c80096af00ba07bc3028e6903b1178e73a8f1f22ae4482118c5e10462163480081ef296621a422194d917723c7a2c6c231041a44e456d4461a302433a19ad4d9054f57840614215886e08520e3c02f014a51cc06cd36d018502be19a80af2392036486c81c7080e3ed419a80af02023bb401c9131018221148b98907219e3de411bd0e10bb64584a5841c7866a02bc0808eed2dc645a48678b750982102c8b38b8681b3041c057c3351d3602bc2fa823d2df243a406c8eed038e436425182a7080e178c867937d22ee151410982050882438480083fb0e9216343339038838f0cd405780d91dda17d411e96f921d23a6c37f95a3046e201c81c823521c2071c2038749200208144b141c7815e0cd42fa823d0dfe568c403823521c21a8c33282372072036477696f921d23a6c7028e07105e1354ad480ff0e9212ac80085150a4e08144a881c718ca4a9c5be42358f62084c423920b101a07248bb840705261dc439c8051219e43ac3948f5c81b317d411e96f921d208d47d38d8d020a40e407b81eb040a438486c865f1e3e400441486dd0d7902be74d83351f6a02bc776882d21c2118406c49078bce46f2416ce9b015e3bb419a913110663ed206cc6fb0bd2486468b900120721bf487491ed04c6254a057c82d21b23a6c7da8033066a090c07b8f1f00b624242038a2121c2219c21e8081009e17cc41b80d92df2241c05790e91b7240e2510cf1f21b20cd437d91ed21d244f42458b83097e2e42484c335105a436474d917116ea12fc5bd86fb04e2219c573482d866a04142308335020a3bb48988e9b1f6a00cc07f8f1f00b620b4870883380664712416c3350dfe03fc78f84d50912041477691310bd2486468b90012072092c0718a2101810a9e41790cf08ba0a9a379c19915a516362fa81a70b1a1a9a1abcb0309622c1219ac33521ce24247768bc121b2117c581826b04ce2e1c41f84c101362dd219ad0e712123bb45e090d908be3a6c19a86f306ae438421e86df170e09c4135917686af3a6c19a86f3080e2f0486c89091dda439c22f85ef04260d5c867937d22ee0d641358267170e2d9c36d90e910663684416435788be0d5a19ad0e712123bb45e090d908be0cd45ba84c1170d2f060838e9b243e2f048d1d1f121c12f064848eed01fe3c7c05290e71782101c21590cf19fb177c67e4bc18e0603fc78f91a312123bb4873882f09aa433c24484631781487e4848eed01fe3c7c05291a31d3600bc873921f21c23154867882f080e51cc915c83910865c7a90fc9091dda439c1098ae908c6433c907c42b105d47c60ff908ea34724247768e9b005e439c7da80ff233f3c7cb8f884522e644e4b4d46f392123bb48738407233e468c86742158de60852484d0e7020a03dc08090d91e3e3a6c48482350476363481c90e10baa1b7c20894c3200208148bb90cf087a116c5ba46bd89161af28f0c83b00fd290ea42860092133ed474d8a43219e44e474d8033144a21c4439883d121247842f685f721c243ac316908ea3c33a6c9b284070102016c8e5c0f71e3d290e7da8e9b081a116c89c8a4288c33a6c2038eed22623ed401780c1108a45cc41d811921c2472c78f8e7508c240028e5cfb51dda44e4a39519f9f6a3a6c017919f21b210ac870811910e24634b8f80ff1e3d467e7da85e11d3600bc22f919f019643a442291731f3a44728e4c5f5047a4dfa1abc06b11b624d42ef94b52c8a029c05290e920723c7c11683568bc708f489883cd080e436421e91bd0df6084c90585e32b46557c39c90eaa38b3a8c08c51bd88ba52d28d1cfb51d3600ec231806b1486237443381ef10964004b8f8e751e3d0856303821525a9467e065918f2c89461e2ec94b498ab175423196ac866b117c19a826b18a945fe0f9908e866b117c36b802f0822103487090cf0dea20bc8748fb50cb6178419a5131814e029489890389783029474d805b005e) (q (ReplayFast.packedGroup 6 0x4df2377c5470a9609d2375c56b0fb91af62b5935e8d4b05b450446878c0e34f2335c56d2735197e037916a8cb717bc424460f9b1637441708dc28beb497c6e845e383da42222ecc6070da21b3477f866b268a21222eacff72066093486a458d849640da261c2b121ad08de11b97131fc508de11b81ef27923e6a11bce5703da39fa0e6c5fb00aa072c13281cc846708cc11b908703da3eba24dc49b21961044749449b8816103474b447b98a63f8a23ac3d31f120a6479843d3852e0abc7a04237846e08ca1cbc3971f5e395c0ff8f9a872f0e5c0fc81fb1d2d0f0e6f18a7d063e2aca1cbd08703fa39fa153d0dd206a094c78d423783ea07c47cd41df83be08dc0f881f71cad08de7d78e9703de3fe211ac4d910c108ce7fc8f7303f63f8a118caf3164a07445a7422996e208760cd8a60842b180c31341d98cda34f450d822a82d3006400880a0819720bc42d82748193181c3078794818f0e2c1cb8bdc815f1674b6b40ab809a01542424003818e000c06540a381164e12041ce031be6138c6ac407d880e0fb201ac07d01061bbc33080a3239208f42fa8e9b0d4202ac870803503d607dc0e49001001e537a01ac07d01061bbc051823d0bea198435080ab21c2472474d80af08ae00d47769131005e08a4800805d019211c447990d8819302bc22b807d0106028c11e91c90dde17d433086a10156438401a83c28157181c11a4035a3923a6c22b847b1b1a3e9c86790e1040a44dc2ec803526b2400484788d311b6237402e86032dd5028e03e8f9d1f6a020c03e80af08ae028c74d80ab2072040477680390c0a21148b9911d036a176c86790e1042e10cc4a940a39f6a020c057845700ea00cc0519001019243640ec903902d23bb430288451076326c847416980ba00cc22b847b219e179c206816883b3020c03e80af1c0a381c0d582331d4a3914630916f1e3e3bb401280b9046217a4303935b0dd503267da8083015e115c2388475219e3bb42f380ab20721814a0994b2815724b404140a39f6a01d403e8083015e184c19484490146511c0f2820d21c221541e990388147020c03e861306521bbc05784750936130c7768f1f1a5208c2041c07d0106438405181d90146020c8d140a3814602bc03e90e70106438405580c91d36538c8008603020e12042fd89f52072197449b8686838f197449b40c9815e01f4873808321c202ac77685d5005e032480081c721b21b7c61141c78106438406490010c0602bc03e90e701563bb401780a308ae03fc78f80a501862114198915d207208b461f40c9815e01f4873808321c202ac776802f0146175422b8205297a230416f8f1f207202a4b8f865d18aa071c42590cf080e121c1ac82750d02360c30f8af08147020c870807d1f6a028c43381f12029028e057807d21ce020c87080ab1dda00e422b969b10e2463430280c92072028c36940ab815647c40ecce9b29c60762055c21d042a3ed411d84570452400405590d9046e423a055c20b2072115c23990cf0156092c8e5423780ba180c70f841112462494495844311aa20f4a6d93592de20b848678f5d20d20b14989422980ea184c10281e522ee016486795a926b200d4a574215841640e432e82151d36538c80081f129c64004301820b2072197449b91ca842b175422b811910e221cc46d848726b21a0486786df08e64362041c07d015e1bd43038083200208a411b82a7108e45fc10a42a7846e3e7403e4237815e01f4041900104523bb430386f5046e3ed42f78213108e0cd481c82a7042b3a6c10a843309010a9e057845700ba00bc153884522f10cd6116866d1a110a9e203883b28a108de057807d010640041148eed21ce115c01c86a48453439c6c68f9d1b1a3ed410590390c0e1bd407b8f1f0b5221a451281b51d36433c10b84331a85082e3368228810701f430386f5015e3814703820d11820794038806f22d616d43678449098e511a03ec0af08ae43a403e820b23923a6c11b90e10b1a40040fb80831dda44c401783351e3e3a94b5782a729d10cd60178334810717fc74d845708ea11ec86c90cf2b521b742ec808326b1163611b90e100fa082c8e4823d015e115c1028fa722ee0f0e77690cf2b5244c48c3423780fa082c8e48e9b0bea08f487480af08ae36341098eed039245dc898802f00a2433c7ae82372072163480096af00ba0f0c43b917f29d10f0e0d183c311aa209c45e810d21d61c9c834458d841601f411e85f5042607240288f5d23923a6c6c68eed005e44c437d80af08ae39d490c8f1f080e016c84780c302c647844224237841601f411e85f5042607240088c608463438405784571d36219c0e384112b5211c486c421d82023a6a105cfb500fa02bc22b823121c2176c11b9039041640040f8821d1dda118630294132961087622b847508f6118486c420b80fa0f4c74d821d0416458456d43d3815e115c08c8871231a236c302935907a508de7da8231043a08dc03e43d3a19e11ec77642379f6a43842ed80af08ae39146308eed014600e4064884522e6458488e42319f6a087403e80af046240e411b95cb00fa17a437d90e9015e115c73a92191e3e101c89088891116235c8c686051dda11ec86780410bce0f4a11bd03921d22b6c10b820d1d364004b5786fd29d23bb443b847b10d606d486742319f6a0874118820f042e) (ReplayFast.packedGroup 6 0x2b04662819e8b770e7c45882be89fb066c52e439f859a13f42dd8761029628bc2a791df059e1e4c282839e8b771d8440491b9059e3cca27ec2bf075a13f41b545a791f2295a27ec2bf05f60afc10e8ce1057e066c525834b149e13f452e83ad18a513f61ba858b04c6291c18681d1131e231446388cd1142470c48a91f323ee168490e874714ad0bee0cd8a50859b0afc17d8ba716160b3447f858b0696347c96e8b7d082a24644678b4d16be2c8c1ba898f1ea5105690e826b17410b3615f82fb0336297a15fc2cd04e60afc1668c1527a20b3c69094f927124e7c42485a6859b0b3415f872f1b4a26d462c42cd857e0b340a7876d0e5e153c8eb93810582336c16682bf0a9e053c3b68793059e477a166cb71082a26d44dc836b0e5e264415f93f518761d842a7859b05260e8c26d84fd0f260b3c166816d23be5564a7f96272482026c75385292ac63aec1178241020e03ec2408c3719e2400c8778fb72076593c79044fd89b60e8c0cf834b0c36546c5a08b6d16a632ac58b853103a2284c15e8b6916ce08fc11c8241098e587427e93551ec113f67f28f7503f2399a20ac2bf0e5e28bc0a587610a9e477c1678793073e141415f439fad924b742dd85c30ca10afe15f8273057e0d7c9b182bf09fa0e7c2e78761101650743d68581283e1e543038962857f282415f88a715350c4e26c85470c290afe5048b5314a60dac4f3872f0ec2229c1a5853d16e2162c15f880923761c1c5a08cab15ca2d940a1831300f630bc5b484b5293e0fd4487891123864ac442e944926021052383c73f09cf151c3c642bf8a7a1d841a5858b18e62d045b68cab15ca0c4c15e8b67162e41fc0e8888316ca152c55d8793059a0afc2d082ed8972486c5b442bf8a7a0af45b38313028626dc4d9879d0b1624344878911114218bc8e1885d05ce0bb4a2487bf0e0e1d742ee86770e2a0afc06b84cf231a21cc0b3800309ce2ad47d987f31d8a3b1c36e8ec8910701ec90e86230406220c48c4c738e7e151c3c949e793ce294a509c4b90d6e36524f3c36b114e0a4c5a08ae506262c5c0e8951b045e08fc11c82411faa3b3c7b88a131fd925ce39f854723611cbe17d8b6e850b1cbc1424963ab021b3a453c26d13210bee1a582fb161a229c5b08b2506ea06640cd8ad714c2347c96e8b4f16fe098c4f38af2914f1dc417d8c1516e10bee3b88c1506960bec4538a0900c22b0455f8ac70f3a0dd44b18ac525822b44711951312e6046c46793892bd22af24b1cac1158e25dc1358ad2914f0bec29d8771182a066c453879d06d6258c639834b1a3e41fc6da8b491922544c4b9811b119e4e24af48ae098e70c443ac81e91b6a2c7c3ac831103d225dc1358b9892c71dc460a853b05f6066c453836b149631cc4b18a4e98e7066c4bb826b14b925de188875906ea2722453c34b14a236d468f8b5b167e41fc74e42fb8ee2305435c8771182a2d4c4da89b9114e0bec5a083a119da3aac54d81dd18e50bee3ac879d069636d4655951305f6046c18a938915c9229e3b88c1515fe229c5a0896399be5a22453ca5316a61e7458b853b06961d641c3831705f625dc65587132c762b940e88963114e228448a8957271e599c5b28b6d233a30bc41f959716d133861d0815719da098c5454cdf84d6208247fc19915a9163e26b858f11fd279e4f395e8982b0d2c1af84fd161a2c2c57e8c150f3a336429d858b057a2c0c65a944912e205b448a921d01362c0265ac7130e3232d266cc11b0262544c6524cb59cf6329227ec35f161a2c2c52484fd182b09cc58444fd86be162c29e8afd1342267c1a582bd1606065c55f946309fa51244b8896d122a242c90e912316022bec60a936889fb1c4c38c84fd19491d1e25c8a552436296212bc1330b2603543a383e704ad25a64b48acc8e8f164c3a34caf8b66504264dc71f19550fc61f8830d06222bc2648cb3f1c462d22187c30f149a0c145274c8d83e239ba187c30f06362ca2630c765233531560bd8b5298a709ac1b542fb8e32163c9f582fb289129e653c8a20987f188c5234c23a2362db25eecbdd16dd30165a8923f16912f765b9879b195624244b391d1201e4cb25ebc61f16852f4e30f8b6485fb1d948d9814f05f92f1e6488309195d2f0662e8480977330146464bb3983e01845d945418c464a2c2a04ab787220e3c5e34ab59de21b7c7774a21944234ec65a4a21aa0e2882558cae516ca4fcc5a04aaf94363cea556caaf12922ab2510d4ed17a5284e0538cf892d3252456549638eb24bb217ec2c105f9254e47491c32c0525462de85bf0f5d24de9d38ac4925f251437444c98f361d5c89984c89257296c5098a508a6b14d438c858f1a5d019e48e806692472adc55a923f1561245e29484a89213163caec490796462ea435d8b9291e733646708cdd19be23762c787190a6a25a208cc4112a220462469c6070651126e24d88d291b706ac1d2914e91ab045414448d3a1a23a5420790c88e234ad4388912c91870f241e58d90917b10cc024865117ae51fc6ee48678be259ca430c5ef0cbf546c3068c2700e2197a42dc1ff2111215627d8a08905b07ec8444829918636e2413c58301721b4a403c7a52859019603291408fbb011cac947ab8ada4fea3a4c05d28a11ca62de822a844b1d8413382248e4f07cc84446fd8d7a1f6237dc3590e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8411482c306d60bb492a880506ca488c96e896b07762bec583899f16022c1418887590b0e1ccc25a8a7f1606189499983ab15b50eee06382c305da28ec1b28b0a86d7031c1768a3b24460d9496e8d1f16162bec5838b0916020c443ac835f8b0e0bf630f84c114fd0bb606383650f620502167c8050f4a2efc3fe42c3818e0d94b858228857f1124263961d28763172114c0c706c20d9457f40c7818e09ac114836a84af0de455b422984e6031a0bdc56d24b1031e114817b018e2b5c0cc8b7084530afc0638bab018e2e8c0638b6102f6031c114825716e22e9ca9c897f122a36d496e8b9d18362dfa12bc54f13ae27649344229818e08a40bdc0c706be2c32063c2ed0586095c0bd80c7059e2e845ae858f16d90bb6161825702f61e6c063834b25820b3c65285cf16ba2b4c5d08a0512110b0e12b82c3059b29740cd8b6c8587095c5ae82bf04ae031c3a396a10da20d7c590839b02f60e3c1df8c6321ed095e0638257059e0b34063825705860b3e2a782bf23ae0bf41678bbd07762072161c0c704ae1d940bd82bf06960b0c1d6881d03360bb49ea8a4a85db162c4bc897f238624548d3921d0e2645ec52a42c3858628241af93628587031c12b876502ae0bb41cd81932d2a0c0416183bf2db50bb606382570eca05ec2c582bf0696207458b93d512f225fc8e18915234e4874389917b16c9095e0bd80c70696095c166814f05da4b045af841507060ecc46e8b1e85db031c0bd8257059a053c3cd858b06964b041768ca50a622d7c66c8719120205b48d992e92d2e4254310854d06e2533460942eda582053c2c58cc919965a5c9228cc0859b0bec2dd8b5284af05ec063858b0696095c1d6819906f20dac166814f258210541768ad4882b162c3cd8757247e52249228b7885db0bb420a890d2bde2c8a166c34b0f360de40cd858b14be1d5c29d9489057a0b3212bc17b0f36031c2c5834b04ae170c1af92c1194a173c5858cd90e3246ccb4b90950a9a0e441c78bc88b9f0e6c5b58bfa8b87095c0bd80c7057e4b045b7900b201e425212bc5c306be29241af817b0696095c6528b0b0f36561c46e425786be4d8c063834b0a7a0af41af81570736064c2ce84d916062fec07f82568b87294c15f817b0f36162c1a5853d057a2f745b78b670eae25245b2900f291105ee15f8ba5018e0afc0bd83ad103a2d8c2e1819b14c62ef416791d68b87162c1a58ba90a760af45c6819b14c6053c2e191e712e2245490e92451701170e38987191cf62e7a0bdc2bf0b9e2dca063c0c702f618ec2e18b4b0f3647344c088cf06fe0d2c0cd89cb139a29743d68ba103325b2456945c38e5e2cfc3cd834b033647341bf898110e6233c4c785c314a11cbe1d6872f29de21cc5a68061158921ce3cd834b239a2604467898f03322af41318abe8e5f1cbc59f879b0b160d2c3ad91cd06fe52244c088cf05da1eb618883b68e5f1e6c397875d8336293a397c34b033647341bf8a5f13020c4495c463b857e05ec5b1448d8336298a0bdc2bf018e05ec246819909fa2b4c4e589cd0b1e5b245d0458f83322b4c1bc834b247e36d45cc448d818e0afc0bd83ad103a066c15f848d03320eb41b5858f158a26a44d696c9149d163e1a5879d06f2162c0cc875b238e325c2c794890e26067c9ab8aca8b1f0de41a5819b192e163c2e1c54f27ea4ddc0a5850523aa490a2c7c263148d123624683790b1606643ce834b158a2b543ad853b247e522415e896918f912361bc834b091a2d34602819b1b6a293a246c3790b161e740cd875b254652244bc91c323ee0b34176831113910bb696e8b7c859b0eb41a58a5f14aa20fc4a4892a82f705ec16689db13ba066cb648a6282f705ec5d242cd83322b620bdcba916a225dc59340c7818e16ec5a980c7859a1e7417685c30c761cbc5a580c70eb64a8c4bc897f122a21943a38c3b194a135c29887c1095a2b4c0bd8145031223f42c7848d07e611140bb8b908e8f462c569472f8c760d7c1a593631876329457d8531057a1e742c5875b25460e2ca44897512fe12b425c8865157e2c0c5808b0503120fe49c5463b8c760d7c584463b86be18ec4cf89a12d9118ee1af8afb0f3a162c3ad92a3071652244bf89151602292429e85a1097218ec99c8b048b870d7c15f8b0e85db0b3415f881d05da28845b98a0916822db43ce858b06961d6c951948912f2470c8d3871324e6598a176c2bf16da0d2c5b9879d0b1643e45a0932b0eb625e44bf9489238624545b2941b16ce252465582ed0f810b3616685bb0b850b3616682bf0b860d7c2e78b0b16120d7c57d853b25460e2c4bd909512161c64b338ca526c61c1e0438ada8b9f0d7c58745c3859a0cfe35c8b6e859b0b3419f85bb86be2bf219fcb53059b0b3415f833f16962d041af8c4f06962d3429d82bd06be162c5408c4b25ba32d4b4b8c48867f0cfc1af826d0c750cfe5b68991059a1e7415f858b06962dcc1c5875b254652244bc91c328360cfc96e8cdd182e36d4479433f857e0d2c5598aad12450b3615f82cd067e2d041af8afa873f0cac936433f867e0d7c31d433f96da2dcc5b78ae50c420cfa166c26304da2bfa160c37306ea2a4215fc39f057e37c415f85bb073e0b342a787610b86053c9c091d726120b3c16080890f26309c17f45c38a9e0eb42cd8199158a2b1c1b983a304c6) (ReplayFast.packedGroup 6 0x1db4111924b025200acab3859b0f4a1654228858301720b8c3ed83672446310c6d642e38e821cc43e484530ba1088e13084d90a92356c20087a5072216544c984a1093e3beca4e80b309f20b8c9f887310f924bac2e882230ce501b65da83a100da25922d5d16d09f10a3e26c85491ab60e44202859b0eda45449d3418193260e4416787a5249a165426c85491ab61db42cd9199259a16ac33486c7051e1cbc0c0428f8f4a16543b692cd132613642a48d5b07224934167915b0b56166c318828f029e4fcc6ab468f80d205b22d5c6cf07f216aa318c5950fb230649e945ab8a92456c2e88c190e620d9c64f8f2e83bb264c1c8876d029e555c167924d16da1e940ee935d0de507764c983910eda053caab82cf04c2488c2ca84d90a92356c2cd85ab15a60e849b08ced0b1e18540ee86cf094225922d5c99307221db40a79557059e49342cfc19916d90b3e3d2924d24aa201416786850d7e0d9c349868e8a6f1654aea439d9d6a07bc80c43918a924e04077924b2446053c26c854902520e421cdc5950f921a741f696ee872316fc621876f1e96355a1c6c0cf089a228a17ccd851c6607f469542c995ca0d3457142618b2a053ca82413386320c7457840ef84da0984099924d01de099c0a04261826649341338adb161e2bf455f839126c6167c585928104e62c045848cd715ed04ce50c80ef84e603bc1338afd05922be409988ff157e0ba413388ff157e0e7465287b125021d9c61e8bad04da1954585826115ee2fdc38c838d21e904ce13380ef1612329458781332d42525c55d8b04859303bc1338afd1612329429b89f3149213049408b0084c32edc164950302d9054e38c8723167103be139826d02a603bc54d87b104c1054e133815326c50a0e5978b3725762ce20a9c0ef09b2099c2a492812582229c2c58b0915f22c2c5878b010e365a5a077c27305060e6c0ab969501de27ec1cd82f923b2054a141c0ef0ff604ce1338abf04ce2c245ee858b04ce2bdc58791b512fe2454940863081df151c3b284d90e7e25cc53b8cdb0b3a0e6c0ab8c332d2a0c04296828300e225d410485ab05b604cc0774cdba90e2f761339362871f0e3c5ee8b3e99b348743008b7499af1304511472d81ae164c3964ccb8a720af2664c53d293133168dc81292d85289e5948a27166d32d639f8a2a992f132c93d46ad88921ab2648d4fb242a0a2a1e9d4ad07a60aac14a8f2c98fb39dc14e8e5498e71654ae84c678af215cca0492b498c74ad4a2c4c5996224f54595437d8a920df22a1c5871b6d0e7e2a1839e98a71ad46064c4f9fe639bc0fc8f7c91b323641154c4b902a47ac49e4c49aaf62792130c15704c1203662481f303f240644068f7c989339bc75a81ed101a397a1b5c54b06d531163b1854b19ad306e0f68e5e982f3f2c85781f91d690d961ca86b506c929b653696be86fb2ad41be4c158a2a5862609c58927fd301613c835120d114de3ce83510a6d300e3ac82fc96a341bc19d903c871f2f74589838f16a12fee5a78b3f06a22ca25eecbdd070e0e545b14bdd962a0e2c5934bc9958a07445604bbf897e2b325dccbfd02dd0a363ab93f883c7078c0f085bf00360a325d7c3952ae51ee62c887b892eb1d944ba47fb873a1fea55bc4c12bf9229e2cd814f175a1db49c0861482a7151c0a9472d87b2467445384cf0e5a352a096c12d156e05b255dc0db05dd2ade023804505b511b62a7846c956b533c3ee816c8d2f188418a90ae88db1a5c2364a9790061e9454b89fe956712c49ff4aad8b82171c36684a2954b207c885436586ca484a54bc54f1c164a1a3b4c76906ed2a461b48821006924064808bb4951715fc253479f829647547558c1102da1e7c9204a8189b21cdca51842f0f2529de0d681a705a929b63c192de944300ac65e8072940b4874260862314d927fe0a596df0ec2153c96e8795236e2a124f3c1931d5e43da4c8c0ed2e511cf60a591d50b3a1cf46b487329293521495d48258f82451492947ad801e006c3d648178b3a540467195ac8ed3052c2ce817d263a063414580ed0b7e1c3439743c18ce2160a1b5c763260509861cd8193286a205c1b583c118ce1da41b682611049173e1cd85cf129125d618983008ff7202c3fd4969899a25a429481511b3125a607691d51aed258e2658da6929309b4516492b8bda3672491c56d2409242609b82da92031aac95d48ff84da2a6a430cbaf1ed908261048860878707ac1e1428f818e0a3a47ec0c728f923ce461922491bb2a5c5dc4225901608921e9c2a907a522c6017971e82b30564b2848af818e56c2453c54b1af922460638c0286c30e841b04883818e52da324c0c70c9121e606392288217031c08542d7818e0b5a16dc0c705b50b5606382d485a7031c169436d818e0db21b7c0c706dd0d9e063836686d3031c1b448738f4e22ba3fec0c718891e7e063879e84b7031c12d47ad93fe04d234bc8110d2d198e14986628d13031c344474786f2325a39ec14f1b251cce92b88788e5f137c6734721954a546a31dc7631bd5170e06387208b770d4c699458f8bfa0a3a236c2730e790026004937c882b08f453b43bb869a478a0e9c31503a50dae06393e086cb22449ee436182ae2a2a176c449098e50ec236817f02fa255401542c38a6214f452d4229829e555a063c0c706ca08a40cc8abf018e)) (q (ReplayFast.packedGroup 6 0x128c37c8edc802f091c60880170052009400f954f0b0e091c136c1c913aa14ec0ce83cb079232540768da523f212ac4e68cd9137a1aac4a442479c1e0d9a0e4c36f06da099c1c0947104e6171c2dc86a3002e09b40e4824705c649aa1c0c36d04e606742e385c1098e128c36683810b2e23ea1c0c36d033a131c13985c71186099c1e385b90d4203dc240436d937206741b683c9192a55921b6c36d07960f240ce947b0f6209cc1e389cd1382384c25f87c11226251c1b7876110064b343558c570dca19d404a8edd04c6132c4ce862313790dbe1398aad04e603fc7e3436d93be09cc0ce83c70b8e16e434f836d103a27344e089d90cfa4bf487f84cb020e26f46498eb686db280c5178367aaca26e2139c35704e626e21abcda518225592174c53907ed0b8e13383b90449091e2e385b906da1a9c1124229995a11fc26286a0844b171c01282270429088e6638cc1079e330a10ac247012907a60f48bc518ee0e1463741e983d20e0471441e997be0e0c5ec41dd869a1c7c72641818a76535a0a0d23f076a388204ac09503022bfa04ac095042a2afa04ac2e9012a05040c08aff03ba03bca6041dd8b9e0e3a0c0c141161e1de404a414182822afc9548141157e02540778afb07262bda0a0c09515fa2bdc1c3837515f623fc57f40959342267c04a81811612088c0778afb0282202c57e81dd24024f4469082e329f22bdc55f8b01028a262c582971b0982186c4058b0d29362434489822504da486442f89470dce2b6c0c481d104a63f5a0eec223012a050452481dd06da065c8f28abe83bb0254b8e8141812a088c1148b0103ba2c340a08811157e0b8c17441dd812a03bc57d8b0f0eb60774524853d032e07a455f41dd8b160774583822916022c3c04a80ef15f6088c0c08b091342267c6628c3b00ae2afc57c88a51605077611182291602152c04a80ef15f62c3c3ad85870a6207a455f81971492026c922816d0a52046c1718811161a48dc0ee8979095a24ea171c0950446026c9bd816d248a152c6a980ef15f62264622927315b6079ca078c4f03a22bda114c09501de2bec587875b0446060458489a1133e14e426081e903ba2afc5868197149211b457c8995160e161c21a86b515ed088e5858223157e02540778afb0a760604584822915b6188431b8af6845309b404a4223812a085607789eb15f507a60c08b0904522c3c0ee8140830309cc04acaff0446025458583671be206041148b091342267c0cd89692d9229220c0cb05096a12e45808b090c8a152c57e89a1133e066c0cc8a49157e5b24282809b12ba1cf40a5881715f22b6c55591eb15f60d3413c8e611f11025657e822315fe26844cf8367012a2bec0cc83110eb22afc1148b09042a066c0f48a49160e06046288c2f074908560cc8abf04522c2458682e3042902561118aff2e0e292404a8df085c725acb2f8356812b26844cf82e3063a0c9c57c809515b50b8e1148b0905c62c3492a821485c70d3c1db88c5118e47448e1932d13ca2c3c68f8af8845312e425f84c1160a2c0c90d8b0084472bfc0cd82e3161a2bfc1118b0f04522be45248199157e2bf41b3834d06de2c2c29d831d07362bec1d0908087370d3413c83b7068f231446688b3122a16842ab8555068d074eaf4927503a50dbe57b814b0a9e316c282880315f62b6c40b92d085c72bfc1118b0f04522be4524859b1342267c3d8836f03322afc0a58af715fa27cc5838c5107422bec8048b0b0ec214141898adb03a2198a114ca49045237c2167c7130f66351a114c0c71342267cb648d1f25ba2c2c57e8afb16021d641888229161a488c583858705fa2c24402965f2b76579458142298b1607a453f8b070c4a1c1a111caff1342267c3ef822325522afc0cd8a4902825b24a708b0a84472bfc57b822315f637c4114875716161cf4b854229845207740cd853b14921cf458542298fbe0502111caf90fbe1d6c0cd83051492066455f81410b7655e456d8505161508560a08df083bb162cabf4181960a267c25a835700ae2c0205bc759244101b60fa821480d301a43b6822880d30e442ca84d90a92356c3b6814f00da56340ee83a1016e01a4acc868f09ed02ce1648ade80d313642a48d5b00da16544c98391030202dc05c81dd0fe602ccab382e32dde107c3b6814f2b1a01a408440b7830207743f9876d029e01b4ac6854913260e443d282610b2a13646ad859b180219c41118cbd2ace02dc17196ef00d24e9a147c4b9097e2e0a111c3910b2a053c2a4812909ee01a40b941dd8eda01b40a7958d13260e4416787a526de0e4491185950b361b3c2c791a880db0604401854913260e440ee82cf0f4a493413092230b2a13646ad859b029e2804147840100da088c3f98499093a160c8d4839b022e16aa1cdc59b09b21e942ca85831006488c09495992ace45b462196ef0b6e4a4c911859509060f943e6839b15fe128431884c1160118c68688b010c3e2c2a250c6ed08a6130430f83b121d9114e5aa834d165d088e0c0828f132613642a48d5b04c20e4420082230f4a16542cd924b025200ac712956708a2160c05c82e32dde4f042ca89930722060414784d90a92356c13084010446492c094802b2ace166c3d284510b0602e417196ef1c4a114c2db84c72525114e926826109b215246ad828f0802264c1c88181029e) (q (ReplayFast.packedGroup 6 0x282c04a499da2be02524cccbb101292656a1080948d9b1b3404a46bf8d7e02524c9cd9f0129173e2e780948d1b1a3404a468b8d160252122c245012908f611e80948383070404a42418482025211cc239012908ee11d8094847f08fc04a424384860252116c22d012908be11780948443088404a40d181a202520ddc1bb0129099613280948d2b1a5404a469b8d36025234cc6990129070e0e18094819b033404a40d381a6025231ec63d01291a7634e8094931b055cafa48fb91f6025206bc0d70129261e012859f8b3e204613185d1804a2db2131c811174a2b4c13183ad14820eb45d1814b17da2d2c5908c7516ba0da41a785d1166e22dc182827917425b7c57781afad0206ba2e8cb211696052c4e5872125ba4e845d08aef0caa319440b81d11ff1098e04a898d1696200c4c38b3718ea272c96e92231732161c2e8851504c62dec5908ba116961d641888aef0caa31940e88a7f21263fac25684b50fe654042548b90931b261c68f8b36930f1e94149898713174d741d0814b286a064c0768cb1188246a24c3c803174214ec4e58b4b18ea2d740ee887b173125d6131809490231f7c1d689cb15a6207c2a7881092cb569401545758aea25763d6879292b72e645cd861f16f1035606a869e87770eec7bf8f8305363e024a4d435145a0a2249dc1f329d119b633685c8802f005c63348ff802e31ca47dc01718c51cb600b872c91b7005c6d940ad802e02b2463c01714411da600b876885db005c17642bf802e0afa461c017155d1c4600b8710914f005c46d40af802e02ba452c0171d41226600b8db086ef005c1bb487b802e4e92078c01701e1217e00b8d149023005cb60480b802e368a399c0170e651fee00b8c5c8fd3005c62647ad802e480a3bcc01718a11a1600b86848ecf005caca472f802e4e32392c0172bcd1c8e00b91288e43005cb644185802e0612383c0171c5d1bfe00b8dd48d9f005c9984063802e018a344c0170d111b3600b95ae8d7f005cab146a7802e449a2bac0170ae91a8e00b952c8d43005c9ad469f802e4b2a349c017229d1a3e00b93c48ce7005c95a4669802e47a2331c0172481191600b91ae8257005c0954637802e48ca318c01723fd174600b92688b9f005c89645c9802e1742015c0170055171e0768b468b83059484445bb83d60e4c39085b9982e16e40fd81fd1d1d16e69418fa88b57040466a458f83d631945d0862316f915ae00b8bc089871fcc77f4135826a04e40298a8c84d70c1c1908cb2844f0854135822685530aa42618fac85530aa41568fc2899b29c41838319063e2a7a264c4070ca113161498c4a8947095cb1e8be88943066c52344999bc629f460f43f787ee37b223ac47515ca0c1c5a0447586320c14570446d8fd22af221ac41f1ae2379c1528dbe883f107c5e88d7e883f0a5c1588dcc87ef36141588e4087cb2e442588b8687a7053c50443cb8a9e1e4a1e4c3c91dc60a9476943c9852e0ac476a43c7a3423ccc09c43bb877640bc14b902287770ac4152901e873708ec8bb4393989e0e4c0f98c1a87273a3c0f78fa88717083432f43879f1e3f0c14d8f9e86d7005c1b591ae870b1d8443d43818d26025200ec025003a26d21a3c02506d10c0e2c5853b099100761b689af068e275cab08347004a17240138015004606a40d6801d069e26941c0830306d2553460283bb04f21fcc8328fdb0e4a268a1c0c025134a0d1c0d6881d07020da460243818336260cab089a5070a009c00a8023003a276caa68c4907010e161b9837913b60c0c4d44347868e55821c0d25713a10d1e4d789a507020d1c0128c2d13b60d344e89257135236ec0bc942e87030d1c4ed836f86f20b8a1a3c9cb135e0e042ca836f134a55841a6831d0a760c0c4d4837304f2066c4c1814b0a920edc4648347156e12e44dd899113850e064d7836f0a760e0459b8a370332278c1818b4b06e607721c0c9a5069a558418183850702271a1c2c027002a008c00e83732a990e0638f8303063a14ec0cd83b71c9a5834463898d0c3e18bc0a58a112bf2156a1b7c9d11006361c4d281a7004e00540d6813d05c90db6135809486071db40d481ad0742055c181436794f602521abc6ff04290b8e1a68ef284e70f4c23a426d8b6651720e4cb370ee214ec13689ab15be0c9c31081c9167a1d5c3bd895723a22ffc58841c9a5ba072454d865503c2091c7f5426d95860eb403042678ad651020e4c01d011207240b64247941e2c42114cead18861c3c3ed42259cda3fbc0fc8f7a8393005c00c87ac833b14549d0401f96522cac59787a30716289a00bc017003e16540ce88fb06dd06760e48273048e06741e489b9133226c464a8267138226f41748589121a4744a9c826d13b907260308246803f007c1ab81c8803f007c4dc41c98b72072413382250b8e1a7c00f89cd13b2270433e88210451099e00b81c9192e0672114c247039217042dc864d1cd6443a112c01f0392005c4f88a02803f276407782470a76099c00b83c70b8e0f242dc89ad05c608a435389c1003e2734300891112165924b3389a7133a031c1128367130e4a5c30d8e6b0422377a1b3c087002d007e0ce84cd003d08a600b819d078e0f2c2e385b904510b8e00b81c9033a0f24a3889f1192a256c4c342298b2608a2123c1c913a900a65218c0c804b099c04a401f878e) (ReplayFast.packedGroup 6 0x1fcc403823d009a01cc1d080ad0ac901ce11c81a701ae08b411e81bd03820f5401a804d08061c8c4ba859d118201cc07f80ad09021fdc0c58a65058e05b40eb80ce80e7069c06b822d047a06f40e083d5009a1a7c3fb807283af075c8598ff3137242e2201c0e513810f5608380fb0cd627042ba418b809a1fdc4ba88c1037a070411e80d7034e167403980e901ca03fc0c5802b0902137c98e812b024e09d4067842f1856075e48e8377234a1bbc13a879503ae10ba1bbc3d516dd01ce0d381bd038208b44e0872312ea23041b6823d24a2063401588c70ada15fc039865b142e145420182750f2a21ec067858f101a42ba0dec04d047225d411e80d706da0d6420a8481098e03fc658936903220a2c3f98807006a29d41b4862917f62dc46028b5282ab069c34f40fda31e1a0a06ec30f14a62cb41848b40819f128457240ad81d2069c34f943500aa03fc2b5404d86da04b402686ab0efa4082026c37706da04b40268025015a2dcc2c580cf089247e45c08a0512ea2bd2067c12d164e115c3688b970972442c267810501fe041c5c08f011e563ae450280dd005e066c06c9066815b0ddc1b6812d009a00940d386cb015a03f43688b690972033c8858539099e2d9207ec4c701da1aa406b81bc819f162c3cd84b90f8e1682056c37706da013401280ad034e115c07e80cf0a5205540a88c950ff61b44780836921d20d3c0018841110a08b411e904b2cc2445a07ec79b201e1f944bf891506d215fc096858b243a066c07e880b0e5e295207ec035069e4b745aa40cf825a162c249890d243a1a849a1818d23aa036c07686d109d2033c1338b79221603f445240cf899e015c067910a8d4304b4249890d0336162c90e8a55099e264436886a114b1124e3cd91d10fca281c1b8819501b603b42498b1c8d97164c2c285690f3604b4365880b14a61f1c2c28569243a33245b284b923f22da2405c2c31016066c90e949914aa12e48fc8a5890171e6c3e3c90d23a2403c3f246cb8b2616142b6879b025a052c986818d06e2036c07687e50da225fc48a921d09d22de45c784cf0d4312e488544e985de4b745bb437786da04b401280ad17562dc41bb856d0b262e740cd8a610296063406d80ed05de2e521bbc0d7009a02b41b68025025a069c0de8bab16e22c941c186b521ee3c0422b823d045a08e400189752c3a445c82590e910962bcc5ca848709720dac8858a232202133c5d383a50c52360c13a41bd8da224a464a961d07fe217a056c04d015a08e40de436b8bbe3472056c0c7015906f634e80d7134a1af407cc97506b102b634e80d7134a1f542be85970f8e1d14242970d04e9013601280f906da2074056805509d201346a780510026165c0d3881f06ee06f43e68481090a12b4222812d06d61b2c4d686a113611b2e3e08c9c8d43243447595310d6612321b5ccab16d22d9461194910f8106f61b6881d015a04b407c805509d201346a78267037a32ac5b98b6916ca1f041fa890d11d64744807945a837b1a841b6881d015a01540268d4f09d203e4028812d06d6069c009881f06ee06f40cd8c3f14a90dde2a78376871b2cbc3118ade837b01540268d4f06da04b428281bd193a099c1c687c1121e18bc48688eb0b2e1b9433a84850d7a11143ed871324a61b2c52a811d165d1b2ea9889ac8d430db440e80ad00aa01346a784e901f20144096836b04ce004c0d3881d0b2e04b440f8d4f0dd21b9c33a8c230d7a1f6c3c38377071b123435989ac86d7099c4a58915128223ac3e08b9f171e2de4359921d0aa654c2133c4c109722dda07cc36d103a02b402a899e819f12e45c740ad86da2074056881f099e165c0d3859d0d3a035c365838d0dd615dc225872306d608e431e40ad815a0db40d38597103e1a7406b80cf0d7a08e43ed89752b25033e2cb80c70e721f6c95982670d7a03e406785758e460632274d4a3103d02b61b681a70b3a09d440e881f0e6e1bbc48285750042033c072817f120602b409a84e9114d15d61b68275103e20740d387230aea202c37787370b261a7406b86a10dd619241ac480b8e6e1bbc2c985fb034e11c43508359018e192434480170f251a8600d81bb0a0a514a2bac1a704ea0db440e881f0e6e2414377859309b217ec2ce880b0056072c0be811310e615d42de844b0d4112465a08b7314a62cb42488b529383033c4dec17f120526e63d982309363066c52a49ad833629624c3c19b149525ce0728c208e7731e456646f3863e3072344c75f0ec619cc2e787da8a6f153c1e591b126e504b6012812c85c7261c5de412d96da2e944e5853705c61bcc09644e98e761cfc2a384d902ae25cc00b94090d1104b65ae8ba50a6e0b8c5d0953912f2470c0cd8a5d025a2e8c7118199173236d4569412d974a14dc1718b5d1742207c0cd8a5d2a7225ec48589790c5e14ec4e592231732161c0cc8ad3025a1c4caed84e91696046c3cf412d818e248ca179509025a02b2379c19b14ba1c84379453787062c82171cb370a6e2e845d282e316b914de5d2819b03322974569854f130e052c282873d15de2d2c5908817074a2eba04ac53701291b2e365809491ff23fc04a472d8e5a0252388c7110129201e4038094935335b404a48af915e025244cc8990129269e692809490bf217c04a49a5a85a025220ac415012926869758094933f)))) (q (q (ReplayFast.packedGroup 6 0x48720cac6d70dce0a0cb6f838c803f2c440ca8b29242625fc48a81c1003e2cca064c803270e4a2406486c70c8907060a589910de62cba00fc6b316562ca4951897f122a1e8c36b801d09721f843e08b31166a015c00f8b2f0aa607020cac195166e1c440ab801d03160eb41988b3d16560de43d1869f23b2063c0c98b110afe036c07686b516661b440698f3d21862cc407f8a750d3a120a198c08b032a262c4d54195875a065459e870d100a2024198419593561b0c3ef819516661c440ab801d075a1de439e8b2b162242dc59a869f031e50d459c881b0f465a2c2c3800f03022cc43fd84ad0d2219aa361c7df032a2ccc38886c3162242dca2546c38e22055c7ff86ab032a2ccc388818b0d86431c0c583ad165629d43d191cf0fc22cc2361c383162106560ab871101da0654897817f0d851c463888b2f03364b74526471187422cf459587a316220dc40ab871116661aeca54897d12fe23c448a95310aa6527a388cb3d0de624348e88c5912d204b2379d3bf003a0ba459880ed098e11240c692512876255401546818a7235aa0ebc7a503ad19fe26a895c8cdb0a4c3a6462d804a50ba313c02517d90ef61de881887870c741e145ff9a3e1e7a2d6c02500c11506020939686ab06ac1aa45359122007226aca77003912660d6870b0b91107e25b854087c71a6438843cb804a26a21d7d02102590dde8138b5a844f57cc9be939d07d216d4113428d91ea14d41d7828c80cf019c1bb43c983e2399a1c3cd971b361ecc6c541db8af215dc1c381db1bf109fe193832514bd07260e48a9c84fb1a74240400b910a225413e827f001616b410f43c3860a2d321ddccff1a02160a1c3ce2d1c56160a1aac6070cd90cc6b4496012db10c1e0a787650a9e3532171c7650795098e18e824f86162d02126c31d0636297a0e4c29307861262036c7e300da08fc1e4406d860e3e5c3f182411f2622fc1dd824d1f2201b47ca86d90bfe0db40e4877304823e4c32e81a30bba00943138925123619fc38b8f992682098c50f41c9804a0b8a036c06d0df218e2036c3071f2e09347c887730fc609047c988bf077619742ee81c9049e3c1407f838708be1a0449989270c5a01b472994e31edd093e1208f932d6a3dbca718e5303fe009412790671072246c463424f804a057418d89750de50726183824d1f2222fc1dd80a70fc609047c982a30dbe0e1c7cc833108ae118c07f8f8d1e0a0724444888b10762144127810709aa4a4c72984890986016ca4080e0849f101c2168e5303fe51ca0e4c05301fe3c1432e8025123e093c7b78f8b29c61fcc26186572e4a0fb444b838503910cc63f18307048222fc1dd824d1f223e4c36f8387066219747cb85dd004a26048bc4331805e041c729424d8fc6090445f83bb060e3e4c7cb82a3083e229c48e86d7137209347ca898d1381093636b80a70cba177401283e31f322224446833111ae121c34183550f623e34b7685ed08561e2c90c8f6f049a24ec729821728fe29b24e0c0a713823e3401d80c4938317b42158975109126e648e86d7060e1f8c1208f93114e22fc1dd80a7017e0a8c4c680c5005e00ec7298f8d042e22f62f688bc931b0c1c3f182411f26229c45f83bb0cba3e5c2ee80251303212c24383690d05247618387e304823e4c7cb85dd117e0eec32e88a70d02095c49a48a78546115c23188a687c744841f18f051cea3dba45fc22f0fc5229e22f8f8d2e460e1a131c1990636098c52e43078fc60ac414b88a7060e22fc1179022917f0f243f1824120f20a5c15888bf1cfa03ec787810720e228fc36d81ed20fa538c7f048bf814e090483c81f9144a21c48c688be918f19fc1b4c7b106d10c1e012836d12ea2bbc171c31f06320c1c1908a5d16960b8c67548a7847e1f8a3cdc79b05620a5c6e7479b9b020a6c6b743c987921e6a439cde9054a35ca434c0a72321217e4ba80c7156a00941b487cb101a53ec01283a309b642640c58fbd052e41ba406c975004a0da439587370f964a843b280c723ae310c5fe8c27233505cea6787dd02e5202e0ab88d48fcb0bc499241e385e2078a3e3c40701411e6e760829b1d9518c631888008e8f21a4a5844a38b3a263212bd18d000507a60f484a304ae0dd40cc8bce8e67535470a472f9d464472386c08b23311bce3798a5c8d9717f421a46a18e1a310a2d0c5992c09163e0638117051115ae2b58f351f860acc7cf456b8ad63d8c1588f4e8ad70abc15d90a689d343cc7db82a520d5124e0cc907a882b0c1418e8bd488074094152904c835f062c182834b035d0f56094802a84bf074412f43c18c464062123c9151991062e0c580c7004a2cb20e4c5470f2613cc21f418b875a062c1b441c18eaa1acc4be88f12a61062e0e480c71672062c0e08b3d165626ac063834b0e7a1414594874715bd07060c581830392031c59c8d87038107261b680c712ea07220ebd2551315062e0cc818a8383062c0638025165a070439989aa8383031c0e08b3d03ae031c4d541d7875a0da49c386ab018e2c444018b2916560dcc1a5850515be5c14123898f118a08e411f8241111e3df4768901b21e24f720e0c0c716522cac1b9834b03364a8c5268981119e14144c78ade837b162c3ab91bf07664bba0c5c0c71585055628093b91281033e3f683c0815b00cc0d84073809a08e40de81c102aa) (q (ReplayFast.packedGroup 6 0x379426c800904ea386c2bb8567090a0cec01283b50445002e2bb856709b2002413a823b090a069c2bd85790ade137c28d851d0a3e1444006820505be000411c800b299e1f6c01f80a7027e04741038007017a198a09fc65d1be6371c6ed874d06760a5410f813b8b5e0d6a08ec205299e0b7c000803b08c60a646898b8b1c06002438c8e05023a18343808846823b147428887931bf2103c679403f89b2002413a81da80170b7c0008205047215dc2b384d9001209d4242811d0276002c01f8d3e827700240e2400b89b2002413a955b001637cc2fa96148017002c091c0250cba177c01d846322f22d9c5ab884b069e481a08ec20505be000411c813f0bf2159c2bd80250af2136400482750ade137428d851d0a3e144414987dd272a1d3c0b987d912421e140e184cd07320ea4003818c801b136426f851f0a22047402881630246031c006412382c604742bb856709b2002413a823b090a15e4116800102761f6c09181db9a7e34e469a87110676333a09dc05109b2137c28f851105a20032091c579045a000428e851f05fe15dc2b384d9001209d424287db024604ec6f9881b1bb504ee28e851f05fe00ec23182990c1e32ea091c579045a136400482750002159c3ed8809014e1e7c1c38123005e1d3414c81db027637420edc02f0ace15ec11680010012103c206829903b637d46ff82130e06196a0b1c11d0aee159c26c800904ea08ec24285790ffa0844a6787db0ffa084412294cf09b2002413a8025045a000440483d1079e058c14c8d350e220cec66841638a3a147c17f81628533029c8bc884110962214243965b06d60cec3d98dcc848b533c03a811b0a3a147c17f84d9001209d469f8df31b8e38746c78ddb0de61ecc170861b171632e422f88e0823b15dc2b384d9001209d411d8485023a1ff4108813f0bf21f744fa82930002091469f8df3001735746e38ddb006e002a122c0250a3a147c17f803f08c609140b1c1631ba1091628e851f05fe058c1228dbe82c72ba45b3830d168900fe69b8d391a5a00fc69a411d8aee159c26c800904ea08ec242857b0af2556c11682390002047469f8d371a7234b469a83bb0676058c553411d847615dc2b384d9001209d42428239027e08b4000955b0a3a147c17f811d0532357468c81631bb50a661168001004a1364004827508c61f8c14c81bb0426070c1878bc685332ba45b38b4500f60c34687411d8ace0094aad857709b2002413a8485023a1acc0dd96151be6371c68c8d8f1bb60cec0f98a728387376c6878de1081e1f8208ec5f90ace556c28e851f05fe15dc26c800904ea12142bc84dd05264e543a787d90f0a295c08e84631bb5047608e83090532070c69a429985320b846aa41c389b2002413a8dc71a1a3724231840f1571047626c800904ea070c23e811d05322a846e3447d89b2002413a8d5d1ac2340c231840f196d070e26c800904ea34fc696811d154104fe2b384d9001209d42bc8577090a1f6c1168001027e070c3cf87171c063734122c33b16ad070e26c8dfb1b960cbc19d8b5a827f13640048275173a334c5b080830676371a004c1c3027e13649be85770a36159c288800907365c320e1c13f09b24df4109851b0a22133cae741238246349a09fc47d038606ec09f82c505a201440638245080e069c2bc851d0a3e159c11d822d047a00043ed877310320bfc4048dfb1bca372c6a28d9706760b846538c09034207cc21b8d229033136426f85110c1a3624a71951b274e04da404c8091be61f8c69c48098a3a147c17f87e110121ecc40d87e31a6a2064698481b9b8e363c40cc33b05c232a2404ce1d0fc635223f0cd370fc6376a3b9c51b0a2210e4083843e8de7147428f82ff0a221e4c70e8ddb1b8e363c70c87b305c21dcc65f46c3831a138e0128a08827f1b0c8e4813e80170cec005413f8de6101c23e80c709c617e40dd87e1058e547c1498407027e34d469b8d2d1a7e00fe19d803f00170094005413f804a0a4c05388091aba386c6ed8dc7006e197419d821f16a62b8c4448325027d2026012829300761f8c6b18de51b960cec005cb5315c60c94186811f0016214a3f1c03b08c62eec03547e19be637ec11d89f50bbe34e40008463014e52d2271c4e30a3614446c68101087d138e36191c909c51c5e26c879f0f66020c5c244e388fa091406385790ace1f6c26c84e3170a2e743cf87171a891e7e38884630e9b38743d98df28e2334e43d98d4889c7101c197871109c615e42b3847d018e1f6c1228083065e101c38887b317161c5e08381a08e2338746a4803b00d6118c5dd86f3845a0002271cd2d09c634fa23ec4d909be588c23e86c38af60094288851b0876147caad8a0901fe063223ec51b0a2230e40838438848b133c2bb856708fa091423f46b3803e2a62348cf871ade01b2025d08903ea3fea021c043009605b22a8c01f16590eb6353929d00550e3625892f88663200c403401f8aa2007c0e0c36d166d065600e887a803f26ac00f84bf098212e45988b2f24362cca00fc01f167a022c0a591d5003a0cc459981c101da26444878913031a4944597862f128e15b42bd857f0cc6065417686ab166212ac93f8401023622943788b348663052c58892dd06610de629885870f82284c487861b0c5e57ea198c6b7165e0654141c941129623ac48a8c7f0aa6) (ReplayFast.packedGroup 6 0x2b2203dc18b05421384063936102263924a2a82cb179a07dc2768b650c3e3e8484e8e872b8201ec1eb41e7868e20145b680a103160a8406382dd04f247ac82b862102e725d4572413d8cae1b6482d410b847e08bc02285eb03ce031c085860d041a460c329968d2a061c0c0b9801b07fa27bc21d410b83160284012834703ce01143d88241021604f4184813306422dba09ecfa9216640c477285e1014e197413990a10f2e594c219845707261182085c24103d602840f38045004a042c7d490b320623b942f0846108ae1e5caae410b842e3ab40c5824f13f20a82022c34703ce0904050818b018e18e41fb91eb02261a8462185b70b7e1c3c3e98595027204f40a7804502150c260c5813315c90b461118ae485373154564410b8bfa380408582650c990a6685c8fa920623b94aae85e508c10a2e4ba846c83d304bc1ea41e783ce02845e5818a83cf009406385eb03ce1c2ca7d916d0e9e0454925836d12ea028406391830392195430586091bda2fd20f3c0a105ca062a09ac1ef1d15042e8a3816d184a310a050c1e701421c2c08540a1826a0094b1581e7018e07a48f581e703d2031c09a8239004a028414585bf053225d4327429983162014127907f074a2f0a0f4c97503d107de0b9879883d308e41878025026a0284380881f2dca193c32a865f19da182c42a41e783d2062c11c87cb086a1f3c09a802501421c0440f81e703ee25d43278655017a182c27d41e78316079c1518a0912ea031c32a829b02e60b820fbc1e90f960094380818b0472079c21a80a103ee0e2c14c41f7826a1c040f4818b04721f2c15181e7014207dc0a589750537031c327865502e60c2a0fbc02503d21f2c11c818b048a136c6d541e9804a04d4b1541738a9a151409c41358e0225d43c58785047200940c580c7068e1f3c401829b026a149408782e10f32053c184828902e629e40fb806d052e3eea09ac2390f0a0c3c14d83470f061e2c050818b018e07a40f38135061629b48a3865083d30c5411c8785061e0a6c1a388030f8a1f3c01282410142031c168818b075207a46ba8dd705623842168cc430b7e19442e287830f1629b4540842f084a2f6c5fc8be305a10c5611c8785061e0a6c050878b0f060d1c063859d026a0c2c7008650861f062c06386ca8617062c06385bf2812310c21a4135826a04e400984df29462a04535429b8142009411c87850f161e0c1a38803025a062c06382a30bfa0a6c185859d28121944973842f084a15ac4cf828e8617009411c87850536477c504429b83160a8c063829a8613052cb2142e182a2052c3cc42d189021ef429083f908a90a861268b6f0646294a14dc8d510160f4a127c3c3049e2dba14cc14f15060bfa139c03b0bbe118c8c941e78f36079a135c0c7103e20840348cab0332075c568420796822dbc6018b6483cf21cc6e041c389262af20b9c3a714f236aa050c975018e079c2f580a10bda00940b9962b0f9e5bbc38085ef0b6e007432a854d043e046c36781c283cf17ac05085ed004a05ccb1587cf2dde031c380881f04d616cc541808b26de053c180820d2536537c32a8bfd229105ce13580a10bda17ac2f785b70b66031c3c58641068e200c0f3814f02e6357a0f3c347151a00940c580c705160a8c5fe81e703160a8c063801d0d9e07a41038fdc84d70094050826b029e1c0454185b7018e09cc14c8217041a0bfc621816c8533053c922865484e70d1c01280a104d609cc40183a884e71c0401283a10e7a207a135c0a1004a0d1c122826b10060e92135c70112ea4b7432a4245804a0e8a103c46d040e088e5a081d1162d081e0cc8bc8814317ac2f785b7018e028410f82070271087e0c580c705160a8a050c21f018e138c2ce8701004a17ac2f785b70b66062c541815707420d1c40f823f040e1f3c3e2878b0c8218fc09c82a3188217f400d8013022e14b42c180a1080a125c24f8108843f031c271820702721c0401285eb0bde16dc0c580c705460a2c6208a832b4239d489742078e0217b41a384f5294625d432a41ff94d201846bd8bb283ef0ac414d869083eb29748c5819b17c9076e05c915483ab1d0439883910b9107160c58b4116de485c65541c38926062c5688ad5242e2b120ded63517c106864d2869d0d7901c632891fb034101be038806f2e4256b20d0c5b50456085209fc13f1f760a847c5413f856e0a748364123827e048a0b9cc4323bd058e3e187ae828318dc3fc413f827e40140f78e9e827f07f41e441239f723dd40fb8e58823b0c545a040bd817a0c6418e8305181d02f61358c1f0616302a041cfcb1efa07dc72f403f83ea07fc728403184e652b2006c35116a5002e0a08719076206f2000c4d90002329400681010062002c006c57b0a3e144428d851d0ade002426c8275047a00042bb8567090a2e140068007031a041c0188a08801b068469f8d4508b63502005c57b0a3e0752000c23d09b2137c005800d007e002c26c800904ea15e42bb8567017a047416387db010608ec2428025045a000409187b319a646246ed41239a92048c70e411d8bfa002a05ec00b018e17f201fc00b09b2002413a84df007e0cbc163916c807f136426f800d80a20b1409e400b8472002c6e58de509b2002413a8e1b0aee159c11d84850a3a147c006800105be0bfc6cb82e12c8e2d0a006cdfb1b96))) (q (ReplayFast.packedGroup 6 0x1cba0ffc241004a01b42198437084e120476e852d02ae02ba0fdc6c10d1e4c2a0fbd4fb179503be063811101de07dc1a340ef83f6031c088813900da03bc06e8f5481df25d407741fb8222062c44e819b12ea044424680ef149e292c0c5834b1aca0db409641f780da148a006c00d16e1078e2df85b70ce618f208cc0330231071ea0981b8838b081c5b641c397ae2d2a08ec11d15c904ce40287d4808b25d4022806d04721e3c1dc80c7070a1e442a5813303860f1c10f41c381de0112099c5b70b7e1942022c06d031608e431c8239048201141dc806d068e4eac06381e3003a01b40c58bcb1c2e044c09c8bdb0e1a198c1c981c2808b031c00e83b900da062c0968241047e08bc11c8045179618e40898c41068e0ea42db87a7125249bc3e98f570b2a25cc0ff813923a6198c09985bb053103be01281bd01de01b411c87650222062c063859d02ae0bfc189813905c903be03682390222062c06380ef02ae1c344a4834705e20db4291812d02722f2c51c818d01f603b407f83931eca12e457540ef81de06f60888a08835f180c0e34111837a031c0d781110296153c3858858822304440d780c7003a01b40458347037a382c4ff41118a9e031c00e81c5037a18b435181112639071640681ae837b217c0d7c97500da2ef4063818b1e661e3c3af92e910de447c31c417383de405a09ecedb08ba311c84f40af837a06640cd8a66807f396c0fd803e81433bdc77a86d91df101ee3f988c1200901b61a380a103160d2c3e583bf038a02bc036880f10062dcc5a9807b05c62d046dd81790c5901ee5a9812d16e6294c29e897515ca2c5c9ea86b512fe24543008b6713422da425c841f0f822d9489d8caa80db0efc0b981c500da055c3e2876d07424d740c98975154501b605783bf00da294c5b787cb0316031c5a0875916a601ec248406d92ea0efc0e280af027a2d040c58b5304f22dbc036818304721f2c05080c715ca06bc40288110c423e848569057057647ac7a841af96a62dcc87c92a312f6088cb80413d877e04f40b9c36d103d04f60e280c703ad01b605781c5030608e41df87cb0142062c0368b6f04c60c8c1908a5315ca099440f881100d2062c0ff821702360abcaf58bd31f9101b605781c504720efc3e580a10316031c5a9806d14a60c7c0b9406d8b3a0b8c29b8b4104f201b2057c1c5077e1f2c050818b015e04f40d782e30a0a11d20d7c18b027a25d4099413d838a02bc0a5823f04720efc3e687cb0142062c1b6859f027a207c80782e3074a18b40c9858f01fe03b4274866b051d04f605781c512ea08e41df87cb0316031c0eb813d20fe25246d540af8f960714057819b14a20d2c06384e1027207dc0cd823903160a8c4ba836d04ee291c52e8a4b06ea06bc1db8bc3149e23141d091d127aa12320fbc18b06360c644ba8a46815f07142ce83bf0f9602840c580c7015e0374126831b02ae1d948d88a5b0a2a08d2057c3bf0696066c1b68a51015e29748078fd3091a0edc8d596d0838b0efc50481f703322b1c1df818b0696093c401880515aa167c0e2897504d611b4560871f06ea2392127c1f703322b1c3e580a103162b641b78ad5101e0b8c127812c83ef0efc3e580a103160d2c14d82e1100607dc17182cb16a50b861df833e85972dcc6dd8b4080f701ec2a18caa849f06640c5834b15b22b046b28ac4838b200c1df81c4842f2dbc0c58cab263e485c64784c1156102be4028803077e1f3c0578a5a83ff062c64d8b6e83ef0efc504413d877e200c402813c838b062c0cc8ac5038a2b52030c061159507d653481f50c4207fa0f3c759060a0a4c00e922105fa255c2c285570aaa154c2c48587116623ac0f38b1516ae2d6c63f84d905da2d620f3c34d238107163ac830503ce20140cc8ad3038a2b2c91082fd12ae154c2c488eb159a2b0463f89a1159d07160f3880503322b4c29d87590ee20a4c0458305003a026c2a68ac106f607dc568859500ae07145df8acd0b1218049a48c29121e1c4c30d88e9151a1f6c97d83cd0cea0e3456741f781361c720f3c1e70b5a2b5a0f3c8b7129d06563898e4c827b065409e819506e20cfc0e2c8210f9e207c03485490142062c1a58199082a167c56a853b038a2b2ca1e8acd2a6e18020e2c34b156e23241db419586e220843e580a103160d2c0ca81c50332167c56a8ad1063a14ec38f88e5157a079c7268ac483cf4fcc82190ac838b2dbc35c8195903e062c0c1814b074220441278195195607142c3811b247a081a0cac81f07420dc40ca80c728da2d3459181af12ea2bc20cac18b103e0e840c1881106e20d2c0ca8b490e3e23944ba8ae0832b0dc429d81831022062c1a58e6512ea393438f8aec827b031c0ca40af90421f143e5881f2dca33a426c80a10316031c1508a5d14a606645228a5103ce47d4546945328aa037c1708053022202bc52782790c8e416409e905683cf0284529881f14ba062c1508a5f14a2151483181f703ce292a0fbca550982418c1a5818b063a066452280a10742292c52788cb214630a452c84c70b1220fa057c583018e00743b6935d015e12743dd41e786ea424a03dc347100a1f3c26c80c70116062c150801d16da01ec8fa854516ca4b8c0cb88ef12222b24174921d107e154c1768b6918fe2c5a03dc347100a2db43e787cd0142079c5a0807b032e) (q (ReplayFast.packedGroup 6 0x11400d8fb11bfa37ec1b6838b1ff607bc0198eeb00ba3c74424840721ce51cc199883921ca3e8c4358ca0803701141b68dfb1bfa006c10480d88037011406380bd00663bac0568e99005e017478e805b01863d640288043034e436c070804b1ff60814a6f801b021643349158081080e0374065846f057d042e01780a5081e51cc41c88430181038602280c70216017478e80ad1d32016c02180331dd602941b685fb1dfe43342079473106e213409080e08217122405e80c7808a031c06cc04b1ff5031e02290e30086017478e820505be40dc1298adc817b01140618f5900a20db413686d100963fec102861303960b140858a6e809725d402540ad808a02b405e8ffa815f017c12c90fa815b011408390d30422017478e82df015a538c81b90db015e438a061c04500860db40618205015a031c08394e301b1031e06182050086011474c811b02be05b452340c3808a017478e80c321a6041c74c80331dd6010c0af90671072210c45840c3808a3fec019805d095a042405ec21100970114021805d1e3a2b74116858c8087011402e8f1d00663bac052836d00863a6408390d3045a40dc0258f59006e03044208885109a448487194e31ff6017c12580e309722c82025c045004a08b481b80431d32041c86981eb00663bac02e8f1d06da37f40258c39015a22f41628ffb219a16ac844824b08ba31ec192830d064e2a546368c611909012e022822d206e010c74c810721a6017478e90db015e438ca71804a8087011402190db03d602b43938ffa815b01142f7836d1bf637f432f4043808a216a019c23b008a009402e8f1d02023a6402d810521a60db47d88033211207e4a68883910d627f487280ad018e0a4c7ad82af003a030c3858f590086305488f811302b24fcc01587fb21ce02f461b8cee818f0114056908902023a647d8803300ba3c7402d81f929a220e44358837088658dc0db90db0b4608347fd94d922ba438c1059036818701140808e992112059401286b3008a42247d88f5b055e39247ac40ad808a3ec40808e99211200cc08290d300ba3c7402d81f929a220e443589fd21ca00941b680c71336033408c81b5015a436c866829301861e146de81c88243061c08590c0822317ac24c410b8fe6439a077c025017b2db4042c1990336204452e405d808a439c0228975010a3ec407f90d301f63a641b680bd21b607f408c805d1ff652f406ccbe715dd02f60228975010a3ec407d8e9901ee3bac017836d2cd63fec02e81ef004a030c2038749106e20e4221886b036244742d185e529b6439416e8785017a4222061c0450caa1e1484490e529a2543c4fe4085845a011407b8eeb206e029c10a80ff21a603ec74c836d1bf637f404284070822436c10482130cb63fec87187270241021602280f71dd640dc053821501f63a6401780ff21a60db46fd8dfd01de0214866843d08ba08247fd80c300ba036403f4085808a03ec74c80f7042a030c02a80ff034e434c1b6808526fa042c27193070ece0a3c1f2410b81d2039439188a50b4d030e02285c0810b011401280ff01ee03bc7759037014e085407d8e99005e0db422b80c3108a20ec04284e302160b32042c0451d320574b3b854d010a01fc0f5805d1ff64e9c0f0410b808a439c0128055034e03fc6fd8dfd009a01cc07287230d3e2f9c3f8842e81df011410a90d306da03bc86680cb04ce2dea077c0451dd6434c1e6845d09022dd206ec045080e103c1f690cc818f0114873400d94ea18a4006406d8a9251340c2406b9d6605cc7e4403f807e396c035893f1ca901ae0fe8a32808b08e406e811b00d60094036818b018e0114077870d03ee0b9206ec06b004a01b40638045022203bc386834701ba06ba022c1f502160094022806d04720db44ba85bb061107d6012818b0542042e022822f00da3a3c818823f04723b940858fa9014e20cc85741bd814e00bc8b19660835f361cb93406b804a06f411c810b00d50316257937905d101ae012804500da16e41454045847e1ff4022806d1dca062c0638ecd05620abc14b8f031d7e221c76b4059a2da0b92022c06d008a01ac0628241020e25d407d91091e5206bc88b848b22fa016402f8c27203506be120806d008a1ff405f836d12ea38dc71c8025018a062c30381af23061e240888781150a42cc0ff84cc835f01b47e7818b22320ac485940c580d601143fe806d0482041c7e7910f01f644242ed8f29015e445ca71901b03e216a43a340af90524482035c22f00da011482487fd004a3e140c58a87209a0ac481840458ffa08bc03680fb020e01147c28f09208a178451f845f147a212c24396452096538c7eb81ed2061011602280490ffa01b41b6810701f625d4012806b08ae117c7bc8fc5220e389c79280af202653fca8185b30ede0fb444b85450136128c3ca81f4815f07c40d7406b8cba1ff403680fb004a000c420884b110a121c0358369200d01ae7839121123e3f44a718f7c808b1ff411780bf0cea041c07d806d0b563b7410b803b008a3af406280a71e1101162ef822f00da0db44ba80250316031c422884b11ae121c0358407043e3e14822840b2c8a411c82586551092176408885eb015e0114201856528ad087e425848706d20daa10bc06d0ffa08bc81f8fbf1e46197401c8ebd10822214890891f2202538c80642078072) (ReplayFast.packedGroup 6 0x73c5c087a51376079c133841f0b2e325428d82ec83cf10940e78b810dae079c52a92231a3e2de45a1858706221d6453f897518c9073e212819b03c629545658425039e2df44dd87df0a9e1cf4351817d0c5907eeb6f80b283cf066c21241e3833210920e9c2190429073e012819913621dc43ef8acb039e052c36b91d5103e2d540e98b7f069e021a0e9c59d0a761f7ca9c897f122a18045ba8597009a030c1f283670af223620e7c36d16f5056e13880b2817b2d540128b7716f6079c48681e317020e844898947121e223c16c815703a62dfc62d8b7d176a1aac41580b302b62c641ba80bd045d056e35587a507421db44dd815716ee114c9a781bb163209b4180815b06ea073c0fd889904ba030c5bc8343068255445ba41e785b21f045bc89bb033621ec52a41e3a3a21d545aa41d3830600b45be873d1361021e0128a90805b2b2c4d8802d010e2d0c5c08303003e4b042ff8b7902360a32043c02d170226ec188837f1c4221ec5bc402d937600b45bc854903c62d0c5aa834f20120dcc58c801f0262021c46d80b304ee074a0f1c9bb07421de2016cb550e3214ec711897112da245448594992bb60b640168b42833f066c0cc8a5f25ba2b52059c02508da009456e89e901662bd44cd819b148e067c39e872115c22b7c1b68aef059235920cfcaf1033e0db4577419f833e25f44a389e90336291c0a58add01662bd435a92bb248a2b9a0cfc9e901662bd43ab8add07062ffc4fb87e715de24e457540b395ba0094059846c82f31d843f986c70d92078a059c9e9033e2b841bd81e706da2bbc4cd8ae3086a291c0598af30f3a1c8456f967b0fa223140bc855f11d62fc406d80ed1e862baa059c02503ce10d45238803147602cc01a419f83ce27a42cd819f0742316c571842f06ea083418384a083cf009423689e915e20db45778435148e2a6c57083f10eb20dec571897715e61e941af8adf03ce4b74573435f86da2bbc91192dd15da0d7c5734435833627a214bc40708ae0f3c1858296885f00945718ae5069e2bca213c025162d10960128b64823f19a43c74037806e047a0dfc02516cd042e08581bf0d51107e25f84c116e90b661338b7b096a2e420d6c0251ce61542013c0250d4900563d281ad002a009c0d3801d13a228ec39c887905b110560128b6e882319cc165440da13642942318eda83c719a47994045808a078a205c0450935101602286fc86af01141ab4403808a43821fbc0451f99077e02281de80e3011403841a1808a0682198c0450661089e022822686cf01141b343e5808a26921ebc04521610f56022868887a701144cc43d1808a18f21e5c04513290e5e02283968453011411442a9808a0aa204ac04501290f260228c90878f011433643c3808a23fa1dfc04511f508de02282368777011426243b9808a3d1a1d1c0450ba90e660228922870f011423d436f808a36ba153c045054d0dae022880686d30114959435b808a0f2a1a8c0451a150d2e02287e8868f011430b433f808a2482197c04513390cae0228814864b01143a54323808a477218fc04510250c6e0228684862b011437f4313808a2f9a0b5c04502d50c3e022965e80630114018430b808a56ea184c04520550c16022907285ff0114a8542e5808a3f7a171c04527bd0b860228f3685bf011477442cd808a37e2165c0450fad0afe02290be8577011486242b1808a3fd2157c04521050a6602290ba852f0114867428b808a432a13fc0450fb509ae02287d484c7011478c4255808a37fa129c04521a9093e02290dc849b01148744241808a422a11fc0451f5508560228214847301146fb4233808a37d2117c0452179087e0228f48842f0114827420f808a4182106c0451bdd082e0228e04840f01146e941ff808a3a420fcc04521a107de0228e9683eb011486f41f1808a421a0f0c045211907660228ff6836f011477341b5808a3eb20d8c0451fb506be0228fe2831701148424187808a3c6a0c2c045206505ce022903482cb01147884159808a3b62099c0451cfd04860229080823b011486c4119808a4002089c045211d042e2248c8881c705240154035808a00d2070c0451279037613f8b6f0656294a06cc6f92cd9032e4128caa818f1b6c74440c3808a1a7406b8214817b03fc0c940af886652847bc96cf0ca902b61f8811d16dd02060228fb503e2438202fc04504650176022813280970114033908e808705240b84033880e594a00dc0450066006c02e8f1d1dd6012c02190db1f62176c05282068097011402190db003620b47d84043808a010c2d9804b1ff60834019801b042a16d40f280190455012e022805f1d32010c2f590e500363ec4025886b13fa4222025c04500ba3c740198eeb00363ec402f8e9903de20e4025405f808a006c7d8805d1e3a00cc77580a5020e083c8698ffb00be0204871405f808a017478e820f1ff6017c08390d3008617b42d590cd0ba600cc775801b1f6200e41b6826d091202b412a90c10986439a056c45d014a320c071884f11ae4492040c5e3015d010e4ba80451bfa37ec1b6838b1ff6006c7d885e3008a010c74c810721a637f46fd836d07163fec019801b042a017478e8eeb014a02bc871860703b22122021c04500ba3c746fe8dfb06da0e2c7fd801b1f6200cc77581ef0086438ca6c887d107a012e2e090668087))))) (q (q (q (ReplayFast.packedGroup 6 0x294a0ebc079134206fc016896103872454174419d82962fc40c9857f0fe60674255407b804a01e4213808520fe01c44018b6f168200b429f836d0ba2187c05982d10caa4a6403d895f12c2251c48a8da903a61df417481be810b00941b6807110062ed403c8b6f005a174430f808505b2074c1fa86ab0742055c0c980d581b620d2042c3a102ae320203cc07900e601c4401836d0f4a03541d087f3010a00b40eb89111216070a0ebc4c105d21f045c28b1f0efa080c5c741c3805a130430f853f1e722d243e08911256200b44ba8b490b0e130430f853f01660fc446f82fd0e2614241e8964d08250356012807900e601c4401836d005a070c260819b01aa1f0448889131216251c480861f0a7e3ce4527814b1626064c10185c681ab066c260861f138e296c0a581d716920c44614958901aa1a74986819301fe19aa03cc02d00e6028c0e181e7046201e41b9822680f3009401680a306da01cc03c81c303ce08c4260859509b201c440187a50b3609741ba827125761ba43558675176a200413f86490a2e14ac3a0924f2b8607c2138c4c1128a066c1d995fd0a92292a12ec02d06da01cc03c81c303ce08c40388803057e19542ca8d0504b908c62ca8371074208c412ec25d18d2488c927425d89820edc0cd88c9149e1524afe423186224af405b4227862204820f3c1c300e61e94051802d069a007c91187450c920f4433a8025107e162432141c380e20db4042407980e601c41b6802d0c3e0212038c02506da1e94051802d233201c46c3859510f201e42a883c9038601cc1a6840303ce0ee20e1c025168217445b782790c3e41da038c0710f4a46641b6802d0ee2089c118861f0386256c188836b061657945c342318ee201e4016853f06d60c2c87e964d1e72258448a82e9170e562490e422786da1dc403c87a5005a174430f83e5005a0c2c0df90fd02a70f3c65540798f4a0b8caf14071804a1e941b687b100f22dbc00a93850d560cc411386c70d920d2c11e80250f4a1ec403c8b6f270a0db43558331044e1b1c00a86c9069603b43b0864507c60e648cc80710da6004401089a712120a22038c0ed02a601c4069857480e300941b685d10f4a4664016897501665c1416880710781089e0e985d1005a27840df41e784f2070a0f1c8050f4a21e400e831a814703bc039802d01462d844d781e30296075c8ea8b15167e0c440f38b5904062d74402830f06362d5c11383772141080e30f82831b51079e0eb8b3f0eb21e944d7896b01da2d745f882fd0ada15ec2c482ed16ad078e17d80ee83a700945b44183804a294a077c02516a502f601f80b28147009401685390b160db45a98b5d00e6487430f87711222244c48589471e72240459f407386da03bc05e8079005a0b640f18b5d172214e42c59499069e1e74486890f116623ac8e187bf0cea2c8403984fd1396060c3908811014501ce012837507ea1aaca9893750abe2e1c1a480d700e6074a0f1c0bd01de0b6403c802d03c62c741fa8025162a0d3c2c5879d0a72526448791c30f7e51243898911256209c44d182310db2104c1e68a2b163e27cc4c387210aa1078e05e80ef05b201e401681e704060d3c0f18b58840714e4a4c8919119e08c435b8b5906ea066cb6c88bb168e14144c780b283cf01e4016858b0d56079a077c025017a01e401680ed185e080c077825d0efa262483f858b243a2464467827b16ae2d141a7898f03b909ee2c5921d121e470c8fb867d19ca066c059850514a109c658a8b1b069e332a12ec2030fe630bc355825d01de09c429c858b09822814014822f0166066c263850514ad09c601280ed0b9641fa101cc2f04061aac12e803484cf1414059425d869e2d74118c9750b16083650280b2840703b48ca93850b024dac3fa4201869e13045ae415381da03342289142817b00b403c8b23017a14e40cd8a5f16be0dd40a984c1096a2e846178b9282a72d7c2c589d12932243c48c91c3119e51241db887b1736054c68f897507e102f61a78b5e80f30094016819b00f208044eb8a610a9e052c1b685050e42189c5b087690462205c00f800d017a2d3a100c19b100600549c386ab1b0e00b454b8a5b06da161c52e81e7940a077203cc9d1174e297c59180791726078c5d08805061e0c6c5c48b9b09fe0a5c38989930dd9075e68f81d683c7073c0eec9750165073e35b84b5190e28144a0855311d631fa03ccb5f16460dd40a587a513a6273c4e8896b01da2e845f88193098215b42bd83a105da2d345c4858905d2243448889191226228444088cf128e25d405983f10c46263c0e88c8719ca0b9c1018201069a1abc358867b04f601e49fb81b883631aac60a84aa805b0db40168b7a81e719f400d40618cea0852016c061005a2df436b842516fe2d541a781cf170226ec0cd819914aa2b2c28287210296189c2a780b3102e007c58c8b430ed2074405ec27923d606c2030c425039e2e040168b7d0ec2200c0f18acb18b62c645a1819b14aa03cc2828453016607441a8402d804a018458c802d0a7610940f3801f13761b5c10680e501d203b405e8b4306f6066c52a8b5508a607747268b790e2607a427c420d839e2e0436a8425005a079c00f831d16862d54229925104f20a2410b402d804a060c3b881cf084a2e0436b8b7f005a03b4410856516322d544bb8b4283cf) (ReplayFast.packedGroup 6 0xad40e044258a8a5154195828286f31cdc33f4211847a20bc9be8545009217eca418f7904221bec135827f0f521e9433f830386da0bb215dc32305da18d433942a588e6225a144c1670f25099e18186b7159d08fe28f8d668217069c0d580c280e3305427140579c7e143a026cb2506da2e8c0268b8b097e162450e819915ae066c5308b6106ea0a245d1814b17560c0435a889b13ce067439e82d0809b0db450e819915ae066c530814b13ae015c5ca80710efa03b4263965d009a2fcc928810b0d7e085202bca1d06da2c945d1819915ae066c5308057005a080c0e782670339015e1b68ba309722874592819915ae066c53089d701364abc02b84cf02360de45ce421da5ba00b2038ca1d00e226440a5821c841f4c240ce413f827e0aec11f82a5041d07060e084bf1931107e2a6802c882b4c1c27144138d7e098e92884e284b30da42ba84e284a7187c0ce41d984c6094c12c81d8881b26b40e9440ba74e0eea1fcc30100690e6e21f802c872b1e9413f436b906223da1b0cc5f06010c1e0a5810286072b040cc842684af02cc18181010e0a1c0412b4303860602cc080810504af095c1cd8396860702cc1818101060e1e2c6c6823709c64c246a98e0c860f0404181861b025a02cc12195bf2b6e067432a85ad060e138c17680870f4a0d8413f8713066617ac31b839506e2239416443618b5a16142cb8bbf05920c9c6148936860f15342714303820236341b580b304860c0c28c82ed010e08dc3068361230658c41b4818c860702cc18383f90a560c0c11b43f9860e0dac2ce82432812460cb528369010d0dae059878b0f0604046c6823706060c1e28f857b2d490c0e2ce918502ae185212bc43d081600b20dbc4d30059040e9288964800f109c05985d101ae001c016840d0c461aac35b84c10a72074c4d086ad143a0fcc2c5949b19ca244433a92b11c69001e21385d1000e1aac35b810303a5001e06b84270166174400389a106d6074a003c0d70826109c05985d105960c0c1838a1d000e074c25c81b71956015c8ce872d03061c4c0ce93cd235a3322003c59b059644fc1fc80fb01da0b242d6819d0ec2152c4b1800707ba1d9c0a484e2836f14c422b84b914261f0430e890f122618bc4a386e50cea19dc24083cd09ca1ecc38a8257036d0dae198836b25e2067465586211425104e2c58587143a32ac978836a881b174401681cf140a074c2c589a11439102625c81d282c30adc0b043518a9e0d442964403847a12021f8c22b04290f261fc802c855b56f4016401f86a6007a155c4ad097a0212096c5d109fa0aac569828902590aae0cc85d0852b0db42e8424f849e0ab414a82ab222241d47568f668497092c666413d827a10321e2c1010429009601294d281bb009406e404b804a012a056c02501590a6e012829a8447009411142a1804a0a821e0c0250e75019e0128066839300940e443b9804a1cca1d9c0252dd90e1601283848753009443043a7804a23721d2c02520fd0e7e0129010872b00943ff4391804a2ed21c6c02516750e0e012889c86ff009441f4323804a0c8a1bbc0252dc90d7e012962a86a30094b544349804a53c217fc02505fd0c6e012914a862f0094410430b804a2d02183c025136d0c0e01289b28603009440e42ed804a207a16cc02507510b4601283a484eb00941d3416b82d644320f1c74504d50716279875082cf152c44f415b835256b43538614801313640048274828f45b40184143804a294c18b875905ba14ec3b8891112161dec0a1802d038a18940ad4143804a294c18b87590a762444485877b2246175c48691d11142050c2038167052e109c1ca93512426051c7bb87e70d760f120b3c02514a60c5c3ac853b1222242c3bd861b22461c4c42e890f11d2050c16885d1185e134c0f1805d0b9a074c6558675037e059c1c642d1804a294c3ac891112160e7c0ee42cb804a26d2164c0251591055635b802902aa3032159d24500590a5e0128b72851b026c0164289a5ba01c2006c02500190a0e012855084f710f40164279804a403a138c6450595097604f802c84631bc429982b317dd06760ce8b93082a2c8c4e8819903362b5452f80ed02962fc44c8819316be15b42bd8581005a01c41b882ed17522e24174890d23a24f54b6889391741089e01280690722207c1e141e79a3601c20cec415033206720cfc4b5081106760ce8ad50912241c0cf807083af00943688aa4833b2b540ce819f833e10520cec415164600b403884b50a722ea41c1819d2a6215742a992ce833b23ac478890d12fa527c2aa94a881471124042d3a9005901c61b6807080f700943ae8b4080e70094634808480e3009403880a3005a01ec0398771104206741a78b3b1746075cb448b4e83af187c26083111852161c0cd8b9d10f629820cec07100f601cc3b8808681ab1434547407b80f6109a042cb41062e294a03dc071143a00b44ba85d1098214e4a4c8913128e162c0598ce5190e073c33e86ab03a61df40df407981da074a038c02500f2109c038880316de0214016836d0ba2187c03d82d903a60fd435b80d5004a00b42e88b6f0c3e06744af89471b510676012802d0ba22dbc5a086b70ab2294c5f887590a7e187c3ba871306d219d414187a080f7009403d8071100601e45b78085168200b41b685d10c3e03b40eb9297033a)) (q (ReplayFast.packedGroup 6 0xa3498444358992182c3038752886322f405741278676002a021c12700850f2e03287c6876b0d3c00543ad87921094217437d882610ea1b3c43100ce00b21adc76d0b360eb2077c44906a1002e077800a85f7035c13e400b80162942097c3c9084a12a2077c19b01dd002e09780ef00162cfc984897506b6067409780ef00162cfc0a780b3064e05d420f8625215e0db40cc82fb05d90d6e09780ef00162cfc0a7897502ea107c187c36d08650bee54d8ac685731db40a783a1152504be07780890122002c59f814f025d0ace06b8380840303b4081412f935e066456380fb020504a6072810281e317dc1f74063873a14b202ec3f325fe0f22005c9af05ba04a45ad812f009a066c528805d16c6002c0cc819d158e18b42a7814b00c605d40488089020501760cd8a51025e01340948b5b0b0e0174078819d03320c443ac8719158e50549f596070296046c4b0816f122a0804a4f8c2f16b103c60cd8a5100ba04bc006894f135e0db409687610a9e052cb6f817527ea02cc048828d01e22c540e78b58825f0bec097812916b601740cc8ac702960acc5ab816f266613fc174871305722444595890b115e477c059938f033905be20f828d02dd0ace0cc8ac700ba0ed4097812916b6161c16e85970d3a035c1ad871306ce0c3c198812d033a2c543ac93ff056612e497b8b5886cf1a740a5862d0cd60d9c26891df05d904be0948b5b0a620b7408d819b14a204bc34e80d703322b1c1ad871324a618bc4ac890f2bb61f040ce84ad066219ac316435b8d3a03d41b4862c825f253c0948b5b16ae046c999821c825301744d782dd025e16540cd8199076a294456385492446052c5959505027e067429d875903ce1c4caed8961122a05c409489ef06b62d5c609959705d212b45ac828d079210ba1adc69d01ae4ec4242802b0afe4d0a159c4c70852080c5ac41e78b2a052ca8292230a92136427c96ef23d6079c3d280f523fa025403e843501bd079e1ad862c827f16540a592230e6e5b7c1be83ba825f0174006819b033229446da8ac680bb0db4096843f00ba067429d8311010e00d417683b71c9a2334389891501ea18045ab405d85f6253c02e843f025a26bc2a4814b0b3a1364b6f80b3131e231446691d1122a04fc026858b2a7648745b1828d0ec205bc296812f073a0c1c07281e8827f30ec595814b2dbe0b742ca8d8724121cdc1be91eb05a204fa02ec94f00ba0b740cd8a510296153cb6f8b15102e02cc0e8830d035d01765ad843f0a620b740ce819b14a201745b1800b009a18b40ca835a80bb2d6c188819b14a2052c3ac858700ba04b417e82b280bb2d6c21f8311033629443ac858703ce03b45ac83cb009a0174187871315662d5a1e5cb5b0a623a720f3c75903ce2fc45ac856d0796013438c8f5f1b8a581c1e68675095a12c43d58b56887f0b741d2443d879210c221dc395086110e618a83c9005910de1d383d909ed10d61ca809c86a30f242524025804a0d421bcc54706f1101e63e8132880b165c20241638e12058a152c04f05490ee601283b887031a74451405d870201721f4c40707d10fbe20383ee87d7101c1f54433880e1952016c441005910c621c802c885f10ec01643e187c200b2215c42b005910b6216802c87b30f6401643dd87ba00b2214c4cf00591096265802c8127024c0164423884600b2210c42100590f7e1ef802c87b70f6c01644138c6a00b21fec63f00590fee219802c87db10a401643c5886200b2046c08d0059023e047802c812f025c01643a78a8a00b21cec3fd00590e561fd802c862b152c01642d5803a1722067c59b019d0aee8b985408107020c1ce81fd19190a8e20d8075182909a628d95c684c71ec434142598da20c0412642258c9600b20f6c7f3060104d611281351cba07cc7d2413583da04d2037c06f03c9084625b910483c716b40ce4169848a49aa07ac5970d3a0e5206fc6730b9e09fa04fd37d105e151402a85fb2906069c11e809f06da0c5439b8d8707aa0aec3c9409f847a4df4417854500aa17eca4181a700ce25d437d826b04fe1e94339809f0c660aea04fce4f0e0a0bb204ec59b0ed614b204dc3771801019e0248067013617ec9be882f2906488c04f837c8137019c024809d01364c9a04ec06700920274911809b07d50276033809b00920fb42db83c70505019e0248211013a019c44b83eb0b6e17dc06f8139261e0a8c14140df803a023401580fb04c5019e04e801d00ce012406f80cd01ea05a4993808d082505a600e804904b1037e1088067078a25d42ca809d1ef20db407d812d038209ac13f85730f521e9411580df05da152c0b441c181661e5c39b819d039218847a890ab03e23b7c78a8fa10257178415a94e481bf165426c836923ea037c46c409d80ce084404e897500920fb42da816904560f1204ec2110092027444b874305aa476c16d409d884610c412d806704223de426c84f503c619243a287a90f4a1e9c26a888306f223f433995f50ede0bcc30c86f905d9019e13496e303821d1412d8423085a3de426a80670d9a2fd40ab84e280cf151434c868b06f206743a284d5115a0e0404e808d025a02cc033812b0c42286c14790a283835b8c21680490d32520c1348211084a1f243cb873703820e9c0898fa91eaa0ad414141c1803a1b3404e88c30392044c8548fa91eaa) (q (ReplayFast.packedGroup 6 0xf40998877108623da099c0a7067219d410c80bf042a00f40999097027625d409e8f172242092c85a8ff10c263aa209ec36d007a03fc8538a2902da169c1c0804c82770b1453296bb0fca084c16e8ff12dd242b2099c0a706820d0c19c865d04e619d410c80bf042a00f401785dd02661a0c063846508b209dc33a8219017e0854053803d027a37648488563115225d407f8a651e263d340b6824b02be3f9c17382f1149d04ce0538935231a23da07ec5dd018f0134054c65d013e115c4348262814b1c140964041908a21048b988850b4a06e200ec01d077d00f60548e4b0082390c01e8e71026608b44968e551d1200e42f080a5108a45cc0b081b91d1a3ab420340a58082390c01e8e71045a395401c892d1d12030400180a5018d02a60208e43007a39c4099822d125a02a472a8e8910e20ad42f0918d29ca000c063ce4708be03fc74240a9807a39c4099822d125a39544688e88808300f44988e70807b01044ba80a91d0e031c0548e8703423a244ba836d008208640998e8d0bba1ecc07e8e55042a06cc01e82b701ee21b402685d9076209ac3f98e8081fb04cc74687b30c0e19746c685ef1c86132405382731d06015421580fd29060132054c1a11d1219741b6812d12ea086409986df1d0a03fc0828e471c86085405481cb299e3a343d982731d060d6414982c51cee0cec09d965a83970684744836d025a1b7c74280ff1c8e02a40828e431d1e25d40208e4b01663b0c3118841084a221406c8c8b1d0106864ba804102661984121823d1c8639540538039018221148b981611d1a17c40638e872646586c01f86130399031e1998e8e80833a2c0638e8506da04b436d86dd1d123a1c11e8040818f3a2c10c836d01fe04140968e470342390c054888b231a030400180390076115c72a8e83047a483c74486d91d0d010601e82191a22343c1b680c71c86085405385e901820e2c42093ef1cc500f672a8041007a00e47418e4b1c861b1406b8e8527761e5c27880fd1d16031e1b68243018e04b20d9c0ff1c8e395437a86071a22343c73881cb020a08542f486610716398c0e681b303d635420e6ce5502660a4c15b840705aa1c2c74641cb8c0e0ca40e2c105042903f67468e85038a3a242ee81330f66072c72a85ef0426363419a8e431ce2117c32e80fd0005072e7428e8d038a3a2474781330f66072c721845f0072000ca098160839725d437a80f70bb21fac13f804c838b04cc4968e71048608f47218e55014e179415b95188343391c73891211d15058e2d682c8822b07fc207829880cb0c94032800a81570d8418b406596a20ce419b9024806325d40184045a16628c4854403181ae12041ac8283008a0384022803102c61d8c059801701ae12041ac85bf0b6600749ca875109d6164c1f383d9090615c4226815b007e01941e5960f0055011606b84810b7e16cc00b81c501ae120402981630b66059c01885bd0cfd00c60b1828301ae12041ac85b3003a104c01880ab00a600cc0b383ef2a7a164c241857128121a9c1dd40318c16058c3b1828301ae12041ac85bf0b66005c08a84830ae21134070875107ce08d40228030822b16fc2d980170b2604520b1c01706da0c5c059804d05064ed40ce871b064242e208ac75101c102ae2408021089a21fc73c409b883e05d200bc01705f60acc4ba83590135005e055822d002e045405585970d3a10a406b80330ce2121200bc283002e00c208bc41f0a920fba08ac283002e0cac11680ab92ea165c34e80c3022a116c05541158852030c00b85970d3a25d4a6795cd06b212140d08705050602cc224812d0c46045c1988785075e1bdc1278114822f04b405986230506533c0ce8433064204567a89057053e07c2088c0f505da09aa055c0ab03960d6411d832c813719c40614045803a04543538cf6802f10a40228a35008a1a7404d87a90f4a058c0fa809b050601148b6811500260084a7d87a90f4a058c2b98579022e00742fb83ef002e1cdc0ea819d05420444718812c8223165c0e682cc813701141f2811108d208a4382809a845301142fb83c707dd026e39b809a8223045c022859702223ab427b4111808a3ab411481110bfa011439a82e512ea072c1e3c01322d90b9634e859701ae12142b893b1059b23640614111850604b41f280450e160ddc0ce9437195e456430f811101864c3c1e38d61059a0ad46bc42298e0a0f9208bc0450e1612b42cb851104520b943e184050e9e152423a811724ba125422284d105060a840ce8713025a187c3bb895711d6103409683f5091e22ec35b819b084d11d68b68044880b011428985110e1617e4061930f146a0f1e2cb88d885cb08a4385869d078e0b942fc84051262030a1e3c69d0e9e13ac0fa42298d3a1e1c39b873522da004c1f781f581ae1012022c69d003a011407a826b1882004c141822903ea1c14176816707a608ec1e342298852165c34e822923ea00740228c41002607d41f7847483eb00840fa85fb08eb035c1e9446d8c46118e1b6812c83eb0f443d4822b0185025e17081f51ed20ad47e4408f812e023a1c0c45b0701106e25284a707e61aac20d88e30dc1023e047802a88c30534044913488bb4fd45b5802a88b715a42be827e80c705340314455a05a0cec82d44538c222832221c47100f9110630384c8887f0acc2be83e48877) (ReplayFast.packedGroup 6 0xde26481e5007d0086011800900d60a0c0108037014a00ce31181dc804301645e540198046002400c8011004202bc1b6812d019a08544ba810701fe02ec05c80b30c4600cc01a80772d1a0e4a03bcefd1e4e3dac887812b1f9500ce01b8377062e0bb401987a518020faa01bc06b050600dc2f693170f0a24141f7406b80ee0b6a01bc293028e025a019c31705da021c07a40238182134406f80c70012014c05780c108e6085400580b5017208842348023003200cc2638975020e02cc01b85ed2d1a0fbc26484d90c0e01ac02680b10b36076c045926301a21fb411b81350d260d3c45d8197059102c618089510772160a035c0f5075e04d201bc053015e11cc10a801901be00cc03585b307de00dc13580f506f20bb201bc4d9016602d4011803701621d8c0ed84e712a21fb4045869324c6138a035c12d0166188c69e81e51d6201ac0ef83af01ea02fc02640c181be031c011801900a602bc019800907d601f498b84d909da16cc1b694f5019a166422880e7042a25d408381db0166079406087a51dfe09e425581230a52080416c40e583ca020a06fc05308de13c41f540c1825a01344ba8107016600dc31180c081a304b405986230066014c01a91150bda10cc1f787ad2341031e0828053015e00cc004821512ea041c1b681ab045602cc09685b50b7a171431183ef0992037c26c84ed006e013405880c180de077c03580bf8f661ed467240b186920be2057c5f3088502a61cf82c8810f17dc078807d0e8a005a03bc73f01e1016e30f9495125d015688a811f04a5002600480f8807b1e3c8b28300801301542fd800926fa01f401e828d151101161b68316807b002402281830a7a06fc04f804d0bf6015403e8295084e00a40aa86ab03a600f409740458012027c026837f06da04b433e823d076a006a017c1d1130e088a004c02f09c608b406b8055034e0024391817f01ca240a004c23d01ae01540d3807f0012041c07d866b0ae9002612d81bb06da00bc06b823d008a02a411680b300160024002836907a2063407f86ea800b0db409682c70e72067406e862106120014814400984b606ec1b6802f01ae08f402280a9034e015403f812d016617ec0048087299e0b1c03b802b01d215d402d83ef2d9e13ac0ce83171aae1a5c03d408784b6021c054c055001224aa043c0550bf60a2401bc12d062e00dc043404586da04b4059825b0a5602a407f80ed0cd6063c1c2831b22a6037402240a9834e01542958517025a02cc0048693070a0c6c0ce80dd01d61884857407f803204a203bd4cf058e4c72021c793084214b2017c23b005e01fc03b842d0086113411e8482811f105c280841c80ff01dc2fd805507de06ec08b813128c2488c017800b01ae46cc0218db5089a01fc0578695245901fe059819d0c4a01342d682c907520d3c0f8402f811e01fc0d380a9029a05243fd8429005d02a62fd8055022e05d2047c08f01a2010a047c07f00ee17ec02a81170012023c00c8042811f096c0d395b3005611342c1805b8852016a03fc36d025a17ec02a800b03760fbc911828128c20c5c0438433016601340ce8697069e0c2a03bc36d00ed0196168806480ef165c02685fb00aa164c1f781bb016611dc23c846f0ada045c005812d00860a3411680771206039407393a7081254041d28245069e07fc15881f3024101de026800b037608b403b89030602039400393a7069e0e94122822e80ef05ac163822d0609010e2fd8055022e010c2fd8055022e069c015814d02ea023c4f683ee80b708f4335403d81da138a01bc0b3009a06743109114805f08f43754005805e00dc00281271da50016017803712ea197401e8105047602cc02d90551f3e0cec0f781fd0bc20a740028fe921460b74a8d405b805e00dc099836d005e00dc4ba810501ee016c09686df0db60864005833b08aa415c3f985d880b7049c82f403782b225d412b8112805f19d410c81a3007a02fc01780a7042a02a402d807f042e25d406094cf108a210410f8857021a05b418f80b3006e2614149882306b201dc67e82ae80ff19d410c80bf00fe085202dc0a90cea086405f821500b601fe16389750161016e054803d00b60cec0de405b8cea086405f821512ea0db4a67812d00b606f4063905480b7029c01780c110822214422883b1e7e086433a80bf06da04b44ba8dc1042a000407f8f0b02be02cc02d824b00fe3f64311820920ad031e36d86df20be11541999056815300f407e80c7015104ce005833b06724142063c675043202fc10a80a7005e19740de833b20ba17743d98273018e414a054c0fd0cea086405f82150002029c01e802f0cba081c0f085dd026604f40b288b112ea0db4422884111ae2214666836f070e230410482f505ee07c46ab9367055e044c05486ef077904f601e802f01820db407f884b025a062c243845f0db6098c09e81128267085c0908345001503f601e81bd0cea086405f8215007a03f409987b3069e25d45328a2902da060a099c0fd0cea086405f8215014e00f408988f7108222146668133024205841b783870c26081475441618f620db407f812d03161b6c09ec1ed048104ce33a8219017e085409d8165049209440d78241040a52f207ec675043202fc10a80a7007a00bc32e82730266078407e82ae8277322c41888b08267029c01e836b014e)))) (q (q (ReplayFast.packedGroup 6 0x63427180d7089200fc23f80fb0d521aac1b68585025a006404c820c807f0db4096801901ae00fc07d86a90d5625d4059804b25ee1614502404b80320db4096803f12ea02cc311844901f61aa425283f30d5601d41e686750dc6252c4738539083100fe004801f889250ec00f80d7021203b40388752803f25d405994df007d006606b836d12ea02cc021801901f60a3404980ef003e538c45586d100ee001c025805f087e021a02fc36d1156024c14680fb00bd012e025805f81b21a4c271404b8102046200fc01901f603bc049828d011a035c021897501660db4096804b003e09f42408c7100d6013433a868d0d3624b4a81805f000e1d8462f8371076a020c0518283063249843898a2b00f9028e2e48669050a0a1c12289bd0055020e4d189c30972076202fc0d7003e09f4026801901f603bc021836d025a115c1d780491fa2442c12691010bce4b941a98408803f012c18a801901f603bc049828d011a035c021836d025a25d41fd83d90846007c1d780491fa23c04885824d1e5610fc88985db081218aca72401f8086001c19880830d1a24b400f87610b3606a4a7f9503024a18ec1ad852d28f20bcc169401f866201343b080b30c3214d403e805f0cd2007a041c331009a04b41da83128097006407d80ef01260a3406b804312ea02cc1b6812d033a188402583fb07b6108c1e280830b36028c18b82b3002e042c34e845b0aee113422586370e4a056c30c40a3816603748574083875e0bb4889404b825a035c13e848118e2013418b868d0d36012c1d781d71fa23c0412c8f2b220210242f3835329c9012e0a095dd071a012a021c009080500664ba80b3003209ec00485b9003209ec004897501660db4024859b00861a7418b83150ec200b4294851b0c2a00fa021c36d12ea0124003801904f6010c09683130106021e1da804c8107035c02d404986020bb415980170d3a1ce422d40198086028c4ba80b306da035c00c808700120f6c1ee842100921bac02c80830602520c19140838086035c1b68975010e00241ed80b300320f7421080490b36001c052804d010604d41da82550cbd029606b8009042a19c41594083816604b402683b5003608dc36d82330cbd01664ba80b306da10fc01a80590099012605180b30d3a0134024803500b301641d78e3d1c76197c0414059876a001a024c69d0d1a0c5c18087850f06016420984d500fa00940244087814602cc13e848118e2021c11e80af0c121834209835f014902be11e804d014602cc7a28315085e14a429385210c2a02941808007076a08da052c7f9075e020e7e8901d03de3ae200cc4d90b260e9c21b83d923de120421794cf0a52149c290860b0c2a00647a2404386da035c02183a707b2120413d83ad0c0e09ba021c0a512ea02cc1b680d7008601dc13d8009021252f404181df07620364091407784da32c4303835504de01dc2404043814a0db445c8975016603bc22480e7297a0acc02680af062e0c043f7831508721e1436383ad0bda135400483dd00b208dc021807c815f0ed401a40a592ea02cc1b6812d084e001c368829701de03b406d82c906ca16b4271820f0615025e20f828d085d021e2b3857708fd01f61a3802080ef002410a406f8f5a1824327406b862a0df202dc2b30d3a0024338821480b313741ae841309aa1722027c5ed08620fec7bc80310991010e0b3804f07de018c0718042809f164cb6280170019012631b8630806f0d3c079402f884e1adc0e940138cc2566a007c00f002610b4215800912ea02f2011c02f00f5003e4ba80b3002606dc215842d07da0024007802309b216e468395ad23624e9c1768a9b09c5008e0078975002610a421683ed0012008402991d3068e16cc9d1400f92ea004c21481b7085610b400485f70046225c152800f002200dc05985b90f9207943948214806f07942de95a707e1008e00984290f2e25d405981b7025a10ac21683ed001213641f084ef004600dcad385b91a0e01bc1d9403789b202cc2dc8d07020a0ecc18082150e7e1dfc04581db02b5008e05992090e8a05b40ce81c9050618841cb8f51056a3e82010c0e10041004e1b68013033a008c004812d0c3e00dc024807d262e17dc0274049806e004c0118009015e0674096861f095a012429f83cd0e26021c906804d1222526201bc013033a04b430f8023095a00241e6803708e20f9c0248713241a24443e084c7171e080c58f404982220ecc5e58020806f004c0ce812d0c3e008c2568009006e25d407f84330092013e04b8020809310cc0ce812d0c3e14fc1e687130bee48341f489110092526402640498092013c3a2816d038100de4968013033a008c2568009079a00dc027821506ae19d4096805b0c3e1c4c4ba843305c2008616d8282802700240098037009e0d5c0104037815e0712010c02300260084004804f009208542f9847129ea0fa407f8547241247d4a52846b0ada12ac294927f0d85008600485f72dce08541ab8471015e0fa4007804912ea482405995a7006d00663c283928027006401180210026137c02c822b0da616d4337807d07de11bcb679209001a041c01a83f9082a02ac0be80ce80b300840098019045616d4268807c804300640048021001e012402c8703045616f4382826501ca02ca02cc0210092003c00c800912ea02cc11585b50b7a) (q (ReplayFast.packedGroup 6 0xe9406d812902960d8c08787c1033e2434488828d111e242c04d811503f6067200ec121007204a40cd80a5029603d4022804d17e2002c2b6857b0afe1604028807f121a24448e8890b2546037404483070122034c04d8109033a003c2a7876110064e1400185a108a60072044c089013606742a78a3b1771026e18880b70135014609080390252066c052800b06e603d4022804d24460a0c1a6813f033a079c29d8194807304840cd80a5029603d4022804d0016048c1ba804b01ba02e44bf891500a22fc42bf858100fe0254130803902060224984407f86c6043c3e080b5095a04c2028c0f50022052c06d80e901da0234028810503d20d8a025c97505710116022815d01c90116022804b01490046008814b00fd012e2a7812126ee024407d804a808b029c3d8804500ee067409489750a7606640598123022e0c9c058968900164aac06e40a780ee0b740ce83110eb20e94078800a8027004c43380a682730674055809d0b222fac489894703ba02c403741378156254a042c425010904ce0268133069e060c4b8809d048d04d6a2481338f3a0d3c03b80ab0f7104c61a8811e825b2c7c0578b9e803b0074035c06b07fa104c208401d803a0e6a002c5f3000a02f4042401d95520e5439c87350e56007201fc03f08c500de01b8462805f00bc231405580aa118a01ec03d08c504ae20d8462807700ec231400180020d9a04fc001013d019e0008066825300045a241278556118a092c26708c5048e0008b1a824300041e0411f88c6000414740398072118a019c03308c504662318001177d02de05b846281430284231411780022b3208ac25f08c500a601484628227321c2314111859e118a087c0012b110436629846282172814231410585de118a07fcce508c503f617e846281f3284c23140f5800226fa018c03108c503ce62b846281e3272423140238046118a077c1a508c503ae43a8462803f007c23140e7929a118a072c00106fd006600c846281c716c423140e1857a118a06fcca308c503760008b8c81b3502c23140178002005c23140d78c02118a06ad57108c50346b338462819f57f423140c790c6118a002c00508c5030e25984628183524c23140bfa3ee118a05ec4630002532a05dd41b08c502e69ea8462816b487423140b18c42118a057c6b508c502ae33e8462814f000461a8462814b000452b40a3897a118a04ec4bf08c502360008b82810f1b8423140838dca118a040c61f08c501f6260846280f71adc2314077800206fa038c6e708c501be374846280d70b8c3958413077d019629d8075051a026417484bb0166244419386252562484453f405f88760672027c8f3180e013a02dc57f28750166146937680a3475c0b794a70339013e4798102809700044df837f07820224183404982c60672021c1970305010652588b514c500fe36b806e807b1b5c01e403b8dae0eba01cc6d7044d00ce36b838a80631b5c2ec40238dae0e4200fc6d711f1006636b832e802f1b5cb5940058dae11aa001c59b2a4d0006000800309a204b42638429095a006400b869d0b2e035c007817b090a4ec41e9844b0e261ce40ce80ff020e25d4059801f11be257c4a3882b0b5a099c1158bf100160014061402183a60354a4d40198002000c268812d098e10a400c86d1075e0c040199112803325d400c8001000602cc0108107072d00860018429098e134409680b3010e007a00cc04d0002000c268812d098e10a422b89750166188c06b801f076a003c16f828b01fe041c11e822d0076061c0fb801b02e633ec09d8019054d007e0e981cf084d00661eb87f3022a0afa003c46108b9000600184d10852000434e804d0cea186c09684ad003d0006001800f01ae131c26884290d7a25d421980b300020f9401a804d000e09b42204007825a4e141d791170f6e2812000c9750166000c26884290866041c003800f01ae1af43c2878b0f060bfc0b683d1004231ac180800109920824a0485bf004e2a6c0a8802300f6002c14893e705ae0a0a003c003001e035c35e8007003201442f78003001e13442148975000208b4219886f299e11042648cb5058a18243058031060202ac3c5809d004a043c09b403180161fe42e180648033000c2688429020e25d421980b3003200c42f58785099218341c94031850625d400184d1085210cc083800f145604e42a7840a8033035c4ba80b3000613442148433098e08543438107000e0134007812d196a0064b468237026a0ed4017401988c251da003c003001e035c268842907a6005c39c89750865000e00c836d025a13041b6812d00061a7402680070c3619d400c801f8dd2252c48a949a800f007c1b68019006225d4003403186da04b400c84c100060db400c80d712ea1a74026812d08ae02cc021892d0c463f048208ef503f200e430280a706a60d3c020400381ae120402d801906da007c01880d712ea001c09680b30c46010c22b804d0982440c77a81f91f8219e400183530072071a003c12d0166188c003802f03a61b44108403192ea035c24085ed06da0064264803104b6013c1b680190992183406b8043088210cc059801f00b201240038331010e08da00fc01f06da006406b804b090217b401f404b803e0db400c85e9007f25d421a401f81ae00fc021801e807f035c224803f08fe15b407d84a50a52) (ReplayFast.packedGroup 6 0x3418a84e3051a3054022400d80221ec40048139000a138c01e871301de070c4b84009876a000a002c00300221ec4005834f006e02fc070896712de066c29785010a7223ac4a3805900124dd40738a590c361094002843c80131aac07580ed025d001e30d8044800700440018007059200240e9802f018a138c2d6805e8013001c164800300720a5c00481970306078c008814f0b124e1c02680ab2dbe10ec07f80b28013001c00186ab001a004c004814f09c5004e0038026801b001c0244009800e0b2401c829700061db42cd82351956002402687070085002600885310051001e008800300720a5c00583a12db2055c0c980570d56036ca128078800700440038039052e166c04e80210006002402681390ec2004c00687c1199232ac0c1814b0469004e008800303a600bc062400d8022243c4898947238600e414b81390ec2162418a800d0f261c4c09a800a801b004430d802f01cd00260088021013a1624185800d0026067429d875917d6244448580d10166009401687130eea035430d8008805b0044003802502960c2c010800d0026067429d809d0b122fac488890b01a202cc01c82970f4a09fc2ca8cab0ac20a0c457811b26660ab2012c0110616001c010800d0026067404e858902862faa009c011013a00e414b87611006361c935833f07ee09ac2b382830e2600941c180ca801b004400181d300720a5c16586990d1618dc006819d270e200c01788d3018a0c543ca400d802219d4001809d0b122fac4898947005e020a001c011013a162403686ab000606745f58913128e003433a8082801b0044165830b00720a5c03686c70d92000c0ce853b0272013404e858917d624444858013001a014400383690321004e3898725275a0a0a006c011013a1624001819d17d62444485890d114200e414b8139009a1e94185875900da1b24363805105960dc43fb87f3001a32ac2b082830e4a0e64135806307c6060c0399226801b02541e1400380720a5c03686c90d8e0144010800705961d84009814b0a9e30c40018567047e1fcc0bc820b04e20032009c01100720a5c03686ab00a200840c1853d002649ac0164013802202740c1853d28ca244c4a38039052e1d8436486c70d560b2c00587f300260c54038804d25b2039a038c64506961e3433a861b010d004e008809d030614f4a328913128e243c3178039052e0b2c08980b3002619146c38cab0de2046c1c18055915e0a0a009c011013a51944898947121e470c2c4804d01ce038409a80130c360034389805480db0044028800700720a5c010809d0b12002c2558269088a15f42bf93d700da1d849c38025009a060c055853d199203844878913026623a44a3846702220c542a3815280db004401080510956001c2bf809d0b120c2c0ce813917d601340a1806397e2001a029c011013a16240ce813917d601344898001128e186c038405181da001a010c00700a603b40088589000e014c1e480b512224ac4485890f0c5e14e401c8297080214a41ff809d06160b2c0c9818d020615b42c080630306037c0ce80210d8e1fcc138805080c700441e485292a0a32ac02e86f100ea3c32029c0110016015c1f9809d03a6014c223931a80af004404e858900720a5c47688eb238624343e08beb01ae32ac0ce853d1b0e060c0268c3b001a02ea029c01103a60fcc294809d059606342b6802f258a0314475839d121a040c3e080d7195614f4a82818280a30044355802d80520132010c0111226251c48791c30a4e14540059387009a04d408880ba800f001c185802103a6009e1e480110b1202d448892b10a7202741f985290592138c2d6819d2dbe02cc23682a28043004404e83f30a520b240a28039052e122427185ad033a5b7c05980211b0e4e1c65586ab09ae14c44e280568043004404e804d182a01d4146846d0041001e003800a8013107c12e8044800f0b240f18011059202740cb81830b1200e414b8007016a14e448892b1001201d404c80b308da023c1e78cab1b0e30ec026800d01c100261648197030600e414b8169002214e402680e1004e003408d8c3b266632aa003c01105920c2c1c4829b028a001c0e980c7084d001e21280110616014444982c9013a0e240cb81830a9e00e414b82cb051a00b411280b3000e0d4404280db0d564f742134007851a153c1d680090ec2166c2bb84510006018c003814911aa00ac141805319e901460088039052e1d84164809d032e060c2cd82cb122a21943e081891956036c61d8235084a0a341a88109011615a4036403980221f7c01c800b0f46060c2c4809d00ee074c03f83c900a20b24054829b03021094146819d26120c2c13a875b2546051470489792b7205da028c011001601dc0e9807f0792166404e858900a20b2c01c81830fbe052c044830b071e1d6c0c09443033a14c465585950e6e528c11a83df07a9022601c81830296109c008800b00ee074c03f83c90b3202742c480b9113625fc0ce89150eca08d43e08caa80ff00440058589016a24348e880b9084d01de0088589088e0302028c427009a0044057810d0052250428191d12ce10116016800f073500e6008809d0a7a519448691d1084e007605c800a802301dc09080f5033602940a58011003a03a401c854903d205c201cc121003a048c076808d00f6047c0cd80a50072))) (q (ReplayFast.packedGroup 5 0x41c05981b102150026002804f1222242c01489750166042c355803b270e5b640ce80ad016e2c4c03d8b46800f000c0038acf024a00fa003c0050006013c4888001001e001c568859524461524a51828300120672003c04f12224ac403e802d005e046c00380b308da4e0c0474007875600ba001c0050042047c00c821d008228ec0ce800524462b443e08911121600a4146841f274e2b14001800d185214a40034019883e0164002828d0506009401a804b060600640348ac5260e0914029404b800a0a0c01280350042200c10e804195b201dc5674021884a000200cc28d006a107c0ce8303004200a45f5890f122218bc485801915a2156c2b0811b25a62b1200cc02100522fac48c88cf0032012c1d280148007026c0014011800601040084005800a0132029c1ad0005014600182310021013e174801080930b0400140479e72000a022c0f30021007e00f801080872714008403f818a004201ec0d9000500e69ba8010806f13fc008403381860042018d465002100be9998010805b0f3c008402b888e0042014c5890021009e0cd8002804b0d34001401ba256000a00cc31d0005005e1bd8002802b0edc001400d8622000a004c0110006028c18e80ce800300140018011009a004c4ba80b3000203b407b8ac102321624004846d02160ba429c80ff0d5602bc488867515b24ac49c3819d061e0c9c07e8a1501410026001800101da004c08c84e31582265c07b80fb12ea02cc2cc83c9012e107c0228e750bda00340048085089e00fc296814f158a0c3494a400d8bda181c006914c800300440018975016600040848075002a1624271819b1306013c023809308da042c29c86ab122e00440518599031a15b42bd857f0b02129c095882700c100560008109000a000c008828d01460134033807512ea02cc2c4806502160ba429c819d0d562444a51938709524ac402e812c800300444ba80b30202034c00a85890002042c00b86ab15162fc2000c97507920004097841f0d56014a00bc0110026265c2c4846d02160ba435589110952389495883f3260e1a0456840158006034c06684e3033649444c1802b00b615d2009c19900050036002804d013e1dc400c8803002a0322000c005009a0f2418a80010ee204bc1a880310ad2200c00a806a8013146c77040058006004405587b10272002400d800d000a186c00b86590cce004c010811d01c601bc0c2818b0f0a08f410d8943055206d444482bb026d004e00880ab0012006c3d88005002e199433385e9017a00340098233047200cc1d14021813a0042009c127023d00360088003000a186c25680e3001500160088139000a) (q (ReplayFast.packedGroup 3 0x24003819c8013001400080030042296407580431496004400f83150016200c6c387610586296c01880f9121a186c45088eb0f1a00e439c850b00360a0a003c017008600ac0148beb00e6243448c88a111d6233c01c80150a16141c175833d0015000e0008a4b0002013c486800314c6474400e4003800a000c0ce8001009e244c4a38919119e243c317801f002629140058c5b270e361c02486ab14b6044c017803700a202cc08d871300a9000e000804f1226251c488890b0a72004c52287710102011c527800314c6008c35580448007000400f803d14950006009800b0006001c00480ed17e215fc000802912ea) (ReplayFast.packedGroup 1 0x27000a00040098a45003e00a4001802114b2292c008800718b606745f5890d11d600cc06d86d4800f0004001802101d62964525801f149e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38398 : (runProg 6 (evenMask 217) (s38398,get4 s38398 0) p38398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h64 h72 h78 h87 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R Z7538 u64 64),(R u1 Z3 1)⟩,⟨(R Z1011 u24 24),(R Z4383 u87 87),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u107 Z1828 107),(R Z5338 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2578 49),Z6592,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3510,(R Z7733 u92 92),(R Z164 u8 8)⟩,⟨Z1278,(R Z4954 u22 22),Z1278,Z1278⟩,⟨Z1992,(R Z5550 u87 87),Z1992,Z1992⟩,⟨(R Z2757 u22 22),(R Z6840 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3721,(R Z7831 u64 64),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1411 u92 92),(R (R (R Z5093 u14 14) u22 22) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2212 43),Z5956,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2884 88),(R Z7035 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3886,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1580,(R (R Z5164 u14 14) u78 78),Z1580,Z1580⟩,⟨(R u109 Z2327 109),Z6344,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3080,(R Z7413 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3316 u112 112),Z7579,(R u65 Z28 65)⟩,⟨Z1078,Z4592,Z1078,Z1078⟩,⟨Z1866,Z5380,Z1866,Z1866⟩,⟨Z2646,Z6654,Z2646,Z2646⟩⟩,⟨⟨Z191,Z3572,(R (R Z7753 u64 64) u92 92),Z191⟩,⟨Z1314,Z4993,Z1314,Z1314⟩,⟨Z2041,Z5647,Z2041,Z2041⟩,⟨Z2782,(R Z6862 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z483,Z3774,Z483,Z483⟩,⟨Z1428,(R (R (R Z5111 u14 14) u78 78) u87 87),Z1428,Z1428⟩,⟨(R u107 Z2235 107),Z6012,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2963,Z7146,Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,(R (R Z5187 u14 14) u78 78),Z1617,Z1617⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),Z6406,(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨(R u45 Z3119 45),(R Z7448 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,Z7618,(R u1 Z45 1)⟩,⟨(R u88 Z1136 88),Z4724,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1888,(R Z5435 u22 22),Z1888,Z1888⟩,⟨Z2669,(R Z6712 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3603,Z7772,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1339,(R (R (R Z5059 u14 14) u78 78) u87 87),Z1339,Z1339⟩,⟨(R u48 Z2066 48),(R Z5708 u93 93),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2818,Z6935,Z2818,Z2818⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨Z1474,(R (R Z5128 u14 14) u78 78),Z1474,Z1474⟩,⟨(R u43 Z2251 43),Z6078,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2989,Z7239,Z2989,Z2989⟩⟩,⟨⟨Z926,(R (R Z4160 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1674 u80 80) u92 92),(R Z5221 u22 22),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),(R Z6496 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3184 u64 64),Z7474,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z7697,(R u1 Z104 1)⟩,⟨(R u88 Z1238 88),(R (R Z4919 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1961,(R Z5485 u22 22),Z1961,Z1961⟩,⟨(R u113 Z2708 113),Z6795,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3653,(R Z7790 u64 64),(R Z322 u8 8)⟩,⟨Z1362,(R (R Z5076 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2155,Z5760,Z2155,Z2155⟩,⟨(R Z2861 u64 64),(R Z6997 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z3863,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1558,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1558,Z1558⟩,⟨(R u45 Z2311 45),Z6214,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R Z7271 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4220,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1772,Z5269,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z6550 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7520,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3295,Z7544,(R u1 Z9 1)⟩,⟨Z1019,Z4424,Z1019,Z1019⟩,⟨Z1838,(R Z5352 u93 93),Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6605,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3521,(R Z7737 u92 92),(R u72 Z172 72)⟩,⟨(R Z1301 u93 93),(R Z4958 u22 22),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z1996,Z5588,Z1996,Z1996⟩,⟨Z2768,(R Z6844 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3741,(R Z7839 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1416,(R (R (R Z5098 u14 14) u22 22) u78 78),Z1416,Z1416⟩,⟨(R u43 Z2222 43),Z5974,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z7106 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4064 u22 22),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1584,(R (R Z5169 u14 14) u78 78),Z1584,Z1584⟩,⟨(R u48 (R u45 Z2331 45) 48),(R Z6364 u92 92),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3092,Z7435,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,(R Z7592 u92 92),(R u65 Z32 65)⟩,⟨(R Z1093 u93 93),Z4612,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1874,Z5402,Z1874,Z1874⟩,⟨Z2651,(R Z6672 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z206 1),Z3579,(R (R Z7758 u64 64) u92 92),(R u1 Z206 1)⟩,⟨Z1318,(R Z5004 u93 93),Z1318,Z1318⟩,⟨Z2047,(R Z5661 u93 93),Z2047,Z2047⟩,⟨Z2786,Z6870,Z2786,Z2786⟩⟩,⟨⟨Z489,Z3797,Z489,Z489⟩,⟨Z1432,(R (R Z5115 u14 14) u78 78),Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R Z6026 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2972,(R Z7169 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4142 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5191 u14 14) u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2495 49),Z6418,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3139 109),(R (R Z7452 u64 64) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R Z7629 u64 64),(R u65 Z65 65)⟩,⟨Z1159,(R (R (R Z4906 u14 14) u22 22) u78 78),Z1159,Z1159⟩,⟨(R u109 Z1918 109),(R Z5445 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z6742,Z2673,Z2673⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3616,Z7776,(R (R Z272 u14 14) u22 22)⟩,⟨Z1343,(R (R Z5063 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2081,(R Z5714 u93 93),Z2081,Z2081⟩,⟨Z2830,Z6943,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z542 107),Z3830,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1490,(R (R Z5132 u14 14) u78 78),Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z6094,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2993,(R Z7248 u92 92),Z2993,Z2993⟩⟩,⟨⟨Z932,(R (R Z4168 u14 14) u78 78),Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5226 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6514,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,Z7481,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R Z7704 u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1242 88),Z4934,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1970,(R (R Z5521 u87 87) u93 93),Z1970,Z1970⟩,⟨(R u113 Z2718 113),Z6800,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3672,(R Z7795 u64 64),(R u72 Z331 72)⟩,⟨Z1382,(R (R Z5080 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2178,Z5773,Z2178,Z2178⟩,⟨(R (R Z2866 u24 24) u64 64),Z7004,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z593,Z3874,Z593,Z593⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5150 u14 14) u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2315 109),Z6296,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),Z7285,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4318 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,Z5276,Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z6564 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3237 u47 47),(R Z7525 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3303,Z7554,(R u65 Z20 65)⟩,⟨(R u88 Z1027 88),Z4478,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1856,(R Z5363 u93 93),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6624,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3540,(R Z7741 u92 92),(R u72 Z178 72)⟩,⟨(R Z1306 u93 93),(R Z4967 u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2018 u47 47),Z5609,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2774,Z6848,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z437 65),Z3760,Z7846,(R u65 Z437 65)⟩,⟨Z1420,(R (R (R Z5102 u14 14) u78 78) u87 87),Z1420,Z1420⟩,⟨(R u107 Z2226 107),(R Z5992 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7128 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4108,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1588,(R (R Z5174 u14 14) u78 78),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z6378,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3101 u92 92),Z7439,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R (R Z7596 u64 64) u92 92),(R u1 Z37 1)⟩,⟨(R u88 Z1124 88),Z4636,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1878,(R (R (R Z5420 u22 22) u87 87) u93 93),Z1878,Z1878⟩,⟨Z2659,(R Z6686 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3586,(R Z7764 u92 92),(R u65 Z227 65)⟩,⟨Z1322,Z5015,Z1322,Z1322⟩,⟨(R u48 Z2051 48),Z5665,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2794,Z6875,Z2794,Z2794⟩⟩,⟨⟨Z501,Z3811,Z501,Z501⟩,⟨Z1436,(R (R Z5119 u14 14) u78 78),Z1436,Z1436⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6046,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z2978,Z7193,Z2978,Z2978⟩⟩,⟨⟨(R Z904 u22 22),(R (R (R Z4148 u14 14) u78 78) u93 93),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u16 Z1628 16),(R Z5197 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),Z6430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,Z7457,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R Z7689 u92 92),(R u65 Z69 65)⟩,⟨Z1163,(R (R (R Z4910 u14 14) u78 78) u93 93),Z1163,Z1163⟩,⟨(R u109 Z1931 109),(R (R Z5461 u22 22) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,Z6779,Z2677,Z2677⟩⟩,⟨⟨Z283,Z3620,Z7782,Z283⟩,⟨Z1353,(R (R Z5067 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u72 Z2091 72),(R Z5730 u93 93),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2837 u87 87),(R Z6958 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3845,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1526,(R (R Z5137 u14 14) u78 78),Z1526,Z1526⟩,⟨(R u45 Z2298 45),(R Z6168 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,(R Z7252 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z941,(R (R Z4178 u14 14) u78 78),Z941,Z941⟩,⟨Z1746,(R Z5247 u93 93),Z1746,Z1746⟩,⟨(R u113 Z2521 113),(R Z6534 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3202,(R Z7487 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7721,(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4940,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1981,(R (R Z5534 u87 87) u93 93),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z6808 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z344,Z3684,Z7805,Z344⟩,⟨Z1397,(R (R Z5085 u14 14) u78 78),Z1397,Z1397⟩,⟨Z2199,Z5792,Z2199,Z2199⟩,⟨Z2871,Z7011,Z2871,Z2871⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3878,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1572,(R (R Z5155 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z6310 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3052,(R Z7401 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z993,(R Z4340 u22 22),Z993,Z993⟩,⟨Z1782,Z5301,Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z6572,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3244,(R Z7529 u92 92),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3312,(R Z7560 u64 64),(R u65 Z24 65)⟩,⟨Z1042,Z4512,Z1042,Z1042⟩,⟨Z1861,Z5375,Z1861,Z1861⟩,⟨Z2626,Z6634,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z184 72),Z3557,(R (R Z7747 u64 64) u92 92),(R u72 Z184 72)⟩,⟨Z1310,Z4981,Z1310,Z1310⟩,⟨Z2028,Z5625,Z2028,Z2028⟩,⟨Z2778,Z6852,Z2778,Z2778⟩⟩,⟨⟨Z455,Z3764,(R Z7851 u64 64),Z455⟩,⟨Z1424,(R (R (R Z5106 u14 14) u78 78) u87 87),Z1424,Z1424⟩,⟨(R u107 Z2230 107),Z6002,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2958,Z7139,Z2958,Z2958⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (R Z4124 u14 14) u78 78),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1592,(R (R Z5179 u14 14) u78 78),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6390,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,(R Z7443 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R Z7604 u64 64),(R u1 Z41 1)⟩,⟨(R u88 Z1132 88),Z4680,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1884,(R (R Z5427 u22 22) u87 87),Z1884,Z1884⟩,⟨Z2664,(R Z6700 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R (R Z7768 u64 64) u92 92),(R u65 Z237 65)⟩,⟨Z1326,Z5021,Z1326,Z1326⟩,⟨(R u48 Z2057 48),Z5678,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2806,(R Z6882 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z508 u78 78),Z3818,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1468,(R (R Z5124 u14 14) u78 78),Z1468,Z1468⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6066,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z2985,Z7200,Z2985,Z2985⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4152 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u88 Z1653 88),Z5206,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2509 113),Z6442,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),Z7463,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7693 u92 92),Z88⟩,⟨Z1167,(R (R Z4914 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1953,(R Z5478 u22 22),Z1953,Z1953⟩,⟨Z2681,Z6785,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u78 78),Z3637,(R Z7786 u64 64),(R Z298 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z5072 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5755,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R Z6992 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z558 107),Z3859,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1542 u14 14),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),Z7261,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z959,(R (R Z4184 u14 14) u78 78),Z959,Z959⟩,⟨Z1768,(R Z5258 u93 93),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z6541 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3208,(R Z7512 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z157,Z3501,Z7728,Z157⟩,⟨Z1255,Z4945,Z1255,Z1255⟩,⟨Z1987,(R Z5542 u87 87),Z1987,Z1987⟩,⟨Z2745,Z6833,Z2745,Z2745⟩⟩,⟨⟨(R u72 Z383 72),Z3713,Z7818,(R u72 Z383 72)⟩,⟨(R Z1407 u92 92),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2204,Z5857,Z2204,Z2204⟩,⟨(R u88 Z2875 88),Z7024,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨Z1576,(R (R Z5159 u14 14) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z6330,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3075 u64 64),Z7406,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1003,(R Z4364 u22 22),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R (R Z5329 u87 87) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3258,Z7534,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3291,Z7540,(R u1 Z4 1)⟩,⟨(R Z1014 u24 24),(R Z4388 u87 87),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u107 Z1830 107),(R Z5339 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6594,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z165,Z3515,(R Z7734 u92 92),Z165⟩,⟨Z1283,(R (R Z4955 u22 22) u93 93),Z1283,Z1283⟩,⟨Z1993,(R Z5562 u87 87),Z1993,Z1993⟩,⟨(R Z2759 u22 22),(R Z6841 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u72 Z392 72),Z3722,Z7833,(R u72 Z392 72)⟩,⟨Z1412,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z5962,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2885 88),(R Z7036 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z724,(R (R Z4050 u14 14) u78 78),Z724,Z724⟩,⟨Z1581,(R (R Z5165 u14 14) u78 78),Z1581,Z1581⟩,⟨(R u109 Z2328 109),(R Z6346 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,Z7421,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z7586,(R u65 Z29 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4596,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1867,Z5387,Z1867,Z1867⟩,⟨Z2647,Z6658,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3574,(R Z7754 u92 92),Z194⟩,⟨Z1315,Z4994,Z1315,Z1315⟩,⟨Z2043,Z5648,Z2043,Z2043⟩,⟨Z2783,Z6863,Z2783,Z2783⟩⟩,⟨⟨(R Z484 u14 14),Z3793,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1429,(R (R (R Z5112 u14 14) u78 78) u87 87),Z1429,Z1429⟩,⟨(R u107 Z2236 107),Z6014,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2965,(R Z7157 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4134 u14 14) u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5188 u14 14) u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2490 49),(R Z6410 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3121 45),(R Z7449 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z7620,(R u65 Z62 65)⟩,⟨(R u88 Z1137 88),Z4732,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1889,(R Z5437 u22 22),Z1889,Z1889⟩,⟨Z2670,(R Z6721 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3613,Z7773,(R (R Z269 u8 8) u14 14)⟩,⟨Z1340,(R (R Z5060 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2076,(R Z5709 u93 93),Z2076,Z2076⟩,⟨Z2819,Z6939,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z3827,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1475,(R (R Z5129 u14 14) u78 78),Z1475,Z1475⟩,⟨(R u43 Z2252 43),Z6082,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2990,Z7242,Z2990,Z2990⟩⟩,⟨⟨Z927,(R (R Z4162 u14 14) u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5223 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6498,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3185,Z7477,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z7701,(R u65 Z115 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z4920 u14 14) u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1962,(R Z5490 u22 22),Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z6796 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3654,Z7791,(R Z323 u8 8)⟩,⟨Z1365,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1365,Z1365⟩,⟨Z2175,Z5764,Z2175,Z2175⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6999 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,⟨Z1560,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1560,Z1560⟩,⟨(R (R u45 Z2312 45) u47 47),Z6218,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u107 Z3033 107),Z7281,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z984 u87 87),Z4238,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1773,Z5270,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R Z6552 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7522 u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3297,(R Z7545 u64 64),(R u1 Z12 1)⟩,⟨(R u88 Z1021 88),Z4430,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1849,Z5353,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3524,(R Z7738 u92 92),(R u72 Z173 72)⟩,⟨(R Z1302 u93 93),(R Z4962 u22 22),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2006,Z5590,Z2006,Z2006⟩,⟨Z2769,(R Z6845 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z406,Z3756,(R Z7841 u64 64),Z406⟩,⟨Z1417,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1417,Z1417⟩,⟨(R u43 Z2223 43),Z5978,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7118 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z767,(R Z4068 u87 87),Z767,Z767⟩,⟨Z1585,(R (R Z5170 u14 14) u78 78),Z1585,Z1585⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6366,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3095,Z7436,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R Z7593 u92 92),(R u65 Z34 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4616,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1875,Z5405,Z1875,Z1875⟩,⟨Z2652,Z6674,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R Z7759 u92 92),(R u65 Z221 65)⟩,⟨Z1319,(R Z5006 u93 93),Z1319,Z1319⟩,⟨Z2048,(R Z5662 u93 93),Z2048,Z2048⟩,⟨Z2787,Z6871,Z2787,Z2787⟩⟩,⟨⟨Z495,Z3799,Z495,Z495⟩,⟨Z1433,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1433,Z1433⟩,⟨(R u107 Z2240 107),(R Z6028 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R Z7171 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4143 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1623 u87 87),(R (R Z5192 u14 14) u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2496 49),Z6420,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3143 109),Z7453,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R Z7631 u64 64),(R u65 Z66 65)⟩,⟨Z1160,(R (R (R Z4907 u14 14) u78 78) u87 87),Z1160,Z1160⟩,⟨(R u109 Z1924 109),(R Z5446 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z6754 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3617,Z7777,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1350,(R (R Z5064 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u72 Z2082 72),(R Z5715 u93 93),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2834,Z6944,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z545 107),Z3831,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1519,(R (R Z5134 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u107 Z2276 107),(R Z6098 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2994,(R Z7249 u92 92),Z2994,Z2994⟩⟩,⟨⟨Z933,(R (R Z4174 u14 14) u78 78),Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5228 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3197,(R Z7482 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7706,(R u65 Z126 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4936,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1975,(R Z5522 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6801,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3680,(R Z7796 u64 64),(R u72 Z333 72)⟩,⟨Z1383,(R (R Z5081 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2195,Z5783,Z2195,Z2195⟩,⟨Z2867,Z7005,Z2867,Z2867⟩⟩,⟨⟨Z606,Z3875,Z606,Z606⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5151 u14 14) u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2316 109),Z6298,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7286 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z989,(R Z4334 u22 22),Z989,Z989⟩,⟨Z1779,Z5281,Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R (R Z6566 u64 64) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3239,(R Z7526 u92 92),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3305,(R Z7556 u64 64),(R u65 Z21 65)⟩,⟨(R u88 Z1028 88),Z4480,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1858,(R Z5364 u93 93),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z6626 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3542,(R Z7743 u92 92),(R u72 Z180 72)⟩,⟨Z1307,(R (R Z4968 u87 87) u93 93),Z1307,Z1307⟩,⟨(R Z2020 u47 47),Z5610,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2775,Z6849,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R Z7847 u64 64),(R u65 Z440 65)⟩,⟨Z1421,(R (R (R Z5103 u14 14) u78 78) u87 87),Z1421,Z1421⟩,⟨(R u107 Z2227 107),Z5994,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z7130 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z775 u80 80),Z4116,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1589,(R (R Z5175 u14 14) u78 78),Z1589,Z1589⟩,⟨(R u109 Z2360 109),Z6382,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3102 u92 92),Z7440,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7599,(R u1 Z38 1)⟩,⟨(R u88 Z1125 88),Z4640,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1879,(R (R Z5422 u22 22) u87 87),Z1879,Z1879⟩,⟨Z2660,(R Z6688 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3589,(R (R Z7765 u64 64) u92 92),(R u65 Z231 65)⟩,⟨Z1323,Z5018,Z1323,Z1323⟩,⟨Z2052,Z5669,Z2052,Z2052⟩,⟨Z2795,Z6876,Z2795,Z2795⟩⟩,⟨⟨Z505,Z3813,Z505,Z505⟩,⟨Z1437,(R (R Z5120 u14 14) u78 78),Z1437,Z1437⟩,⟨(R u43 Z2244 43),Z6050,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2979,Z7195,Z2979,Z2979⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4149 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u16 Z1631 16),Z5198,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3176,Z7459,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R Z7690 u92 92),(R u65 Z70 65)⟩,⟨Z1164,(R (R Z4911 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u109 Z1936 109),(R (R Z5463 u22 22) u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2678,Z6782,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z285 72),Z3632,Z7783,(R u72 Z285 72)⟩,⟨(R Z1354 u92 92),(R (R Z5069 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u72 Z2094 72),(R Z5741 u93 93),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2838 u87 87),(R Z6982 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z554 107),Z3847,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1532,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1532,Z1532⟩,⟨(R u45 Z2299 45),Z6174,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,(R Z7255 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z953,(R (R Z4179 u14 14) u78 78),Z953,Z953⟩,⟨Z1754,Z5248,Z1754,Z1754⟩,⟨Z2522,(R Z6536 u92 92),Z2522,Z2522⟩,⟨Z3205,(R Z7488 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z139,Z3496,(R Z7722 u64 64),Z139⟩,⟨(R u88 (R u72 Z1247 72) 88),(R Z4941 u93 93),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1982,(R (R Z5535 u87 87) u93 93),Z1982,Z1982⟩,⟨Z2731,Z6811,Z2731,Z2731⟩⟩,⟨⟨(R Z352 u87 87),Z3686,Z7806,(R Z352 u87 87)⟩,⟨Z1400,(R (R Z5086 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2201,Z5793,Z2201,Z2201⟩,⟨Z2872,(R Z7021 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z615 u92 92),Z3879,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1573,(R (R Z5156 u14 14) u78 78),Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z6312 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7402,Z3067,Z3067⟩⟩,⟨⟨Z997,(R Z4354 u22 22),Z997,Z997⟩,⟨Z1784,Z5310,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6574,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3246,(R (R Z7530 u64 64) u92 92),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3313 u112 112),(R Z7563 u64 64),(R u65 Z25 65)⟩,⟨(R Z1064 u22 22),Z4562,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1862,Z5376,Z1862,Z1862⟩,⟨Z2628,Z6638,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z185 72),Z3564,(R Z7748 u92 92),(R u72 Z185 72)⟩,⟨Z1311,Z4982,Z1311,Z1311⟩,⟨Z2032,Z5629,Z2032,Z2032⟩,⟨Z2779,(R Z6855 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z459,Z3765,(R Z7852 u64 64),Z459⟩,⟨Z1425,(R (R (R Z5107 u14 14) u78 78) u87 87),Z1425,Z1425⟩,⟨(R u107 Z2232 107),Z6006,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2959,Z7140,Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R Z4126 u14 14) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1604,(R (R Z5180 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6394,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7444 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z7606,(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),Z4692,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1885,(R (R Z5428 u22 22) u87 87),Z1885,Z1885⟩,⟨Z2665,(R Z6706 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3596,Z7769,(R u65 Z239 65)⟩,⟨Z1327,Z5025,Z1327,Z1327⟩,⟨(R u48 Z2060 48),Z5685,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2807,Z6902,Z2807,Z2807⟩⟩,⟨⟨Z509,Z3820,Z509,Z509⟩,⟨Z1471,(R (R Z5125 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6070,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z2986,(R Z7201 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z920,(R (R Z4154 u14 14) u78 78),Z920,Z920⟩,⟨Z1655,Z5207,Z1655,Z1655⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),Z7466,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R Z7694 u92 92),(R u1 Z89 1)⟩,⟨Z1168,(R (R Z4915 u14 14) u78 78),Z1168,Z1168⟩,⟨Z1955,(R Z5480 u22 22),Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6788,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3639,Z7787,Z300⟩,⟨(R Z1359 u92 92),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5757,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R Z6994 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z559,Z3860,Z559,Z559⟩,⟨(R (R Z1544 u14 14) u22 22),(R (R (R Z5142 u14 14) u78 78) u93 93),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u45 Z2307 45),Z6204,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z7263,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z960,(R (R Z4186 u14 14) u78 78),Z960,Z960⟩,⟨Z1769,(R Z5261 u93 93),Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R Z6542 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,Z7513,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z161,Z3503,(R Z7729 u64 64),Z161⟩,⟨Z1267,Z4946,Z1267,Z1267⟩,⟨Z1988,(R Z5543 u87 87),Z1988,Z1988⟩,⟨Z2746,Z6834,Z2746,Z2746⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3716,(R Z7822 u64 64),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1408 u92 92),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2205,Z5858,Z2205,Z2205⟩,⟨(R u88 Z2879 88),(R Z7026 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u45 Z634 45),Z3883,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,(R (R Z5161 u14 14) u78 78),Z1577,Z1577⟩,⟨(R u109 Z2324 109),Z6332,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3077 u64 64),Z7408,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1004,(R Z4366 u22 22),Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R Z5330 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z6586,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3260,Z7535,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3292,Z7541,(R u1 Z5 1)⟩,⟨(R u88 Z1016 88),(R Z4392 u87 87),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1833,Z5342,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6598 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3517,(R Z7735 u92 92),(R Z166 u8 8)⟩,⟨Z1284,(R Z4956 u22 22),Z1284,Z1284⟩,⟨Z1994,(R Z5563 u87 87),Z1994,Z1994⟩,⟨Z2762,(R Z6842 u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3733,Z7834,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1414,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1414,Z1414⟩,⟨(R u43 Z2214 43),Z5970,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2886 88),Z7071,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4051 u14 14) u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1582,(R (R Z5166 u14 14) u78 78),Z1582,Z1582⟩,⟨Z2329,(R Z6348 u64 64),Z2329,Z2329⟩,⟨Z3089,(R Z7422 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,(R Z7587 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4600,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1869,Z5399,Z1869,Z1869⟩,⟨Z2648,Z6662,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R Z7755 u92 92),(R u1 Z195 1)⟩,⟨Z1316,Z4999,Z1316,Z1316⟩,⟨Z2044,(R Z5653 u93 93),Z2044,Z2044⟩,⟨Z2784,Z6866,Z2784,Z2784⟩⟩,⟨⟨(R Z485 u14 14),Z3794,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1430,(R (R (R Z5113 u14 14) u78 78) u87 87),Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z6018,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2968,(R Z7162 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4138 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5189 u14 14) u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2491 49),(R Z6412 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3134 109),(R Z7450 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R Z7622 u64 64),(R u65 Z63 65)⟩,⟨Z1140,(R (R Z4904 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1890,(R Z5440 u22 22),Z1890,Z1890⟩,⟨Z2671,Z6725,Z2671,Z2671⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3614,Z7774,(R (R Z270 u8 8) u22 22)⟩,⟨Z1341,(R (R Z5061 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2078,(R Z5710 u93 93),Z2078,Z2078⟩,⟨Z2821,Z6940,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z531 43),Z3828,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,(R (R Z5130 u14 14) u78 78),Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z6086,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2991,Z7246,Z2991,Z2991⟩⟩,⟨⟨Z930,(R (R Z4164 u14 14) u78 78),Z930,Z930⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5224 u87 87) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3188,(R Z7478 u64 64),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7702,(R u65 Z116 65)⟩,⟨(R u88 Z1240 88),Z4921,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1963,(R Z5503 u22 22),Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6797,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3656,Z7792,(R u72 Z328 72)⟩,⟨Z1371,(R (R Z5078 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2176,Z5768,Z2176,Z2176⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7000 u64 64) u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z3868,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1563,(R (R Z5148 u14 14) u78 78),Z1563,Z1563⟩,⟨(R u109 Z2313 109),Z6222,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3035 107),(R Z7282 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4274,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1774,Z5273,Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R Z6554 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7523 u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3299,(R Z7551 u64 64),(R u1 Z18 1)⟩,⟨(R u88 Z1022 88),Z4456,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1850,Z5357,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3525,(R Z7739 u92 92),(R u72 Z174 72)⟩,⟨Z1304,(R Z4963 u22 22),Z1304,Z1304⟩,⟨Z2009,Z5595,Z2009,Z2009⟩,⟨Z2770,(R Z6846 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z3758,(R Z7842 u64 64),(R u1 Z414 1)⟩,⟨Z1418,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1418,Z1418⟩,⟨(R u43 Z2224 43),Z5986,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z7119,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4074,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1586,(R (R Z5171 u14 14) u78 78),Z1586,Z1586⟩,⟨(R u45 Z2334 45),Z6372,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3099,Z7437,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z35,Z3322,(R Z7594 u92 92),Z35⟩,⟨(R u88 Z1122 88),Z4620,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,Z5414,Z1876,Z1876⟩,⟨Z2653,Z6676,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z3582,(R Z7761 u92 92),(R u65 Z225 65)⟩,⟨Z1320,Z5012,Z1320,Z1320⟩,⟨Z2049,Z5663,Z2049,Z2049⟩,⟨Z2790,Z6872,Z2790,Z2790⟩⟩,⟨⟨Z499,Z3800,Z499,Z499⟩,⟨Z1434,(R (R Z5117 u14 14) u78 78),Z1434,Z1434⟩,⟨(R u107 Z2241 107),Z6034,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,Z7191,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4144 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,(R Z5194 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z6422,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3145 109),Z7455,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R Z7632 u64 64),(R u65 Z67 65)⟩,⟨Z1161,(R (R Z4908 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z1925 109),(R Z5451 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,Z6755,Z2675,Z2675⟩⟩,⟨⟨(R u72 Z276 72),Z3618,Z7778,(R u72 Z276 72)⟩,⟨Z1351,(R (R Z5065 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u72 Z2085 72),(R Z5716 u93 93),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2835 u87 87),(R Z6945 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),Z3842,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1520,(R (R Z5135 u14 14) u78 78),Z1520,Z1520⟩,⟨(R u107 Z2277 107),Z6118,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2995,(R Z7250 u92 92),Z2995,Z2995⟩⟩,⟨⟨Z934,(R (R Z4176 u14 14) u78 78),Z934,Z934⟩,⟨Z1731,(R Z5231 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6526,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3199,Z7484,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7710,(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4938 u87 87),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1976,(R Z5524 u87 87),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3682,Z7803,(R u72 Z335 72)⟩,⟨Z1385,(R (R Z5082 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2196,Z5785,Z2196,Z2196⟩,⟨Z2869,(R Z7008 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3876,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5153 u14 14) u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2317 109),Z6306,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R Z7292 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z991,(R Z4336 u22 22),Z991,Z991⟩,⟨Z1780,Z5288,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3241,(R Z7527 u92 92),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3308,Z7558,(R u65 Z22 65)⟩,⟨Z1031,Z4484,Z1031,Z1031⟩,⟨Z1859,(R Z5372 u93 93),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z6628 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z181,Z3553,(R Z7745 u92 92),Z181⟩,⟨Z1308,(R Z4971 u87 87),Z1308,Z1308⟩,⟨(R Z2021 u47 47),Z5614,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2776,Z6850,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R Z7848 u64 64),(R u65 Z446 65)⟩,⟨Z1422,(R (R (R (R Z5104 u14 14) u78 78) u87 87) u93 93),Z1422,Z1422⟩,⟨(R u107 Z2228 107),Z5998,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,(R Z7132 u92 92),Z2952,Z2952⟩⟩,⟨⟨Z776,Z4120,Z776,Z776⟩,⟨Z1590,(R (R Z5176 u14 14) u78 78),Z1590,Z1590⟩,⟨(R u109 Z2361 109),Z6384,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3103 u92 92),Z7441,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7600,(R u1 Z39 1)⟩,⟨Z1127,Z4648,Z1127,Z1127⟩,⟨Z1880,(R (R Z5423 u22 22) u87 87),Z1880,Z1880⟩,⟨Z2662,Z6694,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3591,(R Z7766 u92 92),(R u65 Z232 65)⟩,⟨Z1324,Z5019,Z1324,Z1324⟩,⟨(R u48 Z2054 48),Z5671,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2796,(R Z6877 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R Z506 u78 78),Z3816,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1439,(R (R Z5121 u14 14) u78 78),Z1439,Z1439⟩,⟨(R u43 Z2245 43),Z6058,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,Z7196,Z2983,Z2983⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4150 u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u16 Z1637 16),Z5201,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3177,(R Z7460 u64 64),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R Z7691 u92 92),(R u65 Z71 65)⟩,⟨Z1165,(R (R Z4912 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1939,(R Z5473 u22 22),Z1939,Z1939⟩,⟨Z2679,(R Z6783 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z286 72),Z3633,Z7784,(R u72 Z286 72)⟩,⟨(R Z1355 u92 92),(R (R Z5070 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2096 u112 112),Z5753,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2839 u87 87),Z6990,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z3854,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R (R Z5139 u14 14) u78 78) u93 93),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u45 Z2300 45),Z6178,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R (R Z7256 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z957,(R (R Z4180 u14 14) u78 78),Z957,Z957⟩,⟨Z1755,Z5255,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z6538 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3206,(R Z7491 u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z7724,Z141⟩,⟨(R u88 (R Z1249 u87 87) 88),Z4942,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z1985,(R (R Z5538 u87 87) u93 93),Z1985,Z1985⟩,⟨Z2734,Z6812,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z380 72),Z3708,Z7810,(R u72 Z380 72)⟩,⟨Z1403,(R (R Z5087 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2202,Z5798,Z2202,Z2202⟩,⟨(R u88 Z2873 88),Z7022,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3880,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1574,(R (R Z5157 u14 14) u78 78),Z1574,Z1574⟩,⟨(R u109 Z2321 109),Z6320,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),Z7403,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z998,(R Z4356 u22 22),Z998,Z998⟩,⟨(R u43 Z1789 43),(R Z5319 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3252,Z7531,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3314 u112 112),(R Z7565 u64 64),(R u65 Z26 65)⟩,⟨(R Z1065 u22 22),Z4563,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1863,Z5378,Z1863,Z1863⟩,⟨Z2635,Z6646,Z2635,Z2635⟩⟩,⟨⟨(R u72 Z186 72),Z3566,(R Z7749 u92 92),(R u72 Z186 72)⟩,⟨Z1312,Z4988,Z1312,Z1312⟩,⟨Z2034,Z5630,Z2034,Z2034⟩,⟨Z2780,Z6857,Z2780,Z2780⟩⟩,⟨⟨Z475,Z3767,Z475,Z475⟩,⟨Z1426,(R (R (R Z5108 u14 14) u78 78) u87 87),Z1426,Z1426⟩,⟨(R u107 Z2233 107),Z6008,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2961,Z7141,Z2961,Z2961⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z4128 u14 14) u78 78),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1605,(R (R Z5181 u14 14) u78 78),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6398 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7445 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R Z7611 u64 64),(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),Z4712,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1886,(R (R Z5430 u22 22) u87 87),Z1886,Z1886⟩,⟨Z2666,(R Z6708 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z244,Z3598,Z7770,Z244⟩,⟨Z1330,(R (R Z5057 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2061,Z5690,Z2061,Z2061⟩,⟨Z2810,Z6910,Z2810,Z2810⟩⟩,⟨⟨(R Z510 u78 78),Z3823,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1472,(R (R Z5126 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6072,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z2987,Z7206,Z2987,Z2987⟩⟩,⟨⟨Z923,(R (R Z4156 u14 14) u78 78),Z923,Z923⟩,⟨(R u88 Z1660 88),(R (R Z5208 u22 22) u87 87),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z7467 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R Z7695 u92 92),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),(R (R Z4917 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,(R Z5481 u22 22),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z6790,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z316,Z3641,Z7788,Z316⟩,⟨Z1360,(R (R (R Z5074 u14 14) u78 78) u87 87),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2846,(R Z6995 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R (R Z5144 u14 14) u78 78) u93 93),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u45 Z2309 45),Z6206,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3019 43),(R Z7264 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z970,(R (R Z4188 u14 14) u78 78),Z970,Z970⟩,⟨Z1770,(R Z5264 u93 93),Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R Z6546 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3210,Z7514,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3505,Z7730,(R Z162 u8 8)⟩,⟨Z1275,Z4949,Z1275,Z1275⟩,⟨Z1990,(R Z5544 u87 87),Z1990,Z1990⟩,⟨Z2748,Z6837,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z386 72),Z3718,(R Z7826 u64 64),(R u72 Z386 72)⟩,⟨(R Z1409 u92 92),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2206,Z5869,Z2206,Z2206⟩,⟨(R u88 Z2881 88),(R Z7030 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 Z657 109),Z3884,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R (R Z5162 u14 14) u78 78),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6338,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3078 u64 64),(R Z7410 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1005,(R Z4368 u22 22),Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R Z5333 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩,⟨Z3261,Z7536,Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3294,Z7543,(R u1 Z8 1)⟩,⟨Z1018,(R Z4400 u87 87),Z1018,Z1018⟩,⟨Z1837,Z5349,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6600 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3519,(R Z7736 u92 92),(R Z167 u8 8)⟩,⟨Z1290,(R Z4957 u22 22),Z1290,Z1290⟩,⟨Z1995,(R Z5587 u93 93),Z1995,Z1995⟩,⟨Z2763,(R Z6843 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3735,(R Z7836 u64 64),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1415,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2216 43),Z5972,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z7081 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4052 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1583,(R (R Z5168 u14 14) u78 78),Z1583,Z1583⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6350,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3090,(R Z7434 u92 92),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R Z7588 u92 92),(R u65 Z31 65)⟩,⟨(R Z1091 u87 87),Z4608,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,Z5401,Z1873,Z1873⟩,⟨Z2650,(R Z6670 u64 64),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R Z7757 u92 92),(R u1 Z200 1)⟩,⟨Z1317,(R Z5003 u93 93),Z1317,Z1317⟩,⟨Z2046,(R Z5655 u93 93),Z2046,Z2046⟩,⟨Z2785,Z6869,Z2785,Z2785⟩⟩,⟨⟨Z488,Z3795,Z488,Z488⟩,⟨Z1431,(R (R (R Z5114 u14 14) u78 78) u87 87),Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z6022,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2970,(R Z7166 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4140 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1621 u93 93),(R (R Z5190 u14 14) u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2493 49),Z6414,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 Z3137 109),(R Z7451 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,(R Z7626 u64 64),(R u65 Z64 65)⟩,⟨Z1146,(R (R Z4905 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u45 Z1892 45),(R Z5442 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,(R Z6738 u92 92),Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3615,(R Z7775 u64 64),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1342,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1342,Z1342⟩,⟨(R u72 Z2079 72),(R Z5711 u93 93),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2827,Z6941,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z532 43),Z3829,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1489,(R (R Z5131 u14 14) u78 78),Z1489,Z1489⟩,⟨(R u107 Z2271 107),Z6090,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2992,(R Z7247 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z931,(R (R Z4166 u14 14) u78 78),Z931,Z931⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5225 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6506,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3189,Z7480,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3471,Z7703,(R u65 Z117 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4929,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1964,(R Z5505 u22 22),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6798,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3658,(R Z7793 u64 64),(R u72 Z330 72)⟩,⟨Z1381,(R (R Z5079 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2177,Z5770,Z2177,Z2177⟩,⟨(R (R Z2865 u24 24) u64 64),Z7003,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z589,Z3873,Z589,Z589⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5149 u14 14) u78 78),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),(R Z6230 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),Z7284,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z986,(R (R Z4316 u22 22) u87 87),Z986,Z986⟩,⟨Z1775,Z5274,Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R Z6562 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z7524 u92 92),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3301,Z7552,(R u65 Z19 65)⟩,⟨Z1025,Z4468,Z1025,Z1025⟩,⟨Z1853,Z5360,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6620,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z3536,(R (R Z7740 u64 64) u92 92),Z176⟩,⟨(R Z1305 u93 93),(R Z4965 u22 22),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2017 u47 47),Z5608,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2771,(R (R Z6847 u64 64) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7845 u64 64),(R u65 Z434 65)⟩,⟨Z1419,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1419,Z1419⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5990 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2937 113),Z7126,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4100,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1587,(R (R Z5172 u14 14) u78 78),Z1587,Z1587⟩,⟨(R u45 Z2335 45),Z6374,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u92 92),Z7438,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,(R Z7595 u92 92),(R u1 Z36 1)⟩,⟨(R u88 Z1123 88),Z4624,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1877,Z5415,Z1877,Z1877⟩,⟨Z2654,Z6682,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3585,(R (R Z7762 u64 64) u92 92),(R u65 Z226 65)⟩,⟨Z1321,Z5013,Z1321,Z1321⟩,⟨Z2050,Z5664,Z2050,Z2050⟩,⟨Z2791,(R Z6873 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z500,Z3810,Z500,Z500⟩,⟨Z1435,(R (R Z5118 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨Z2976,(R Z7192 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z883,(R (R (R Z4146 u14 14) u78 78) u93 93),Z883,Z883⟩,⟨Z1626,Z5196,Z1626,Z1626⟩,⟨(R u49 Z2502 49),Z6426,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3153 u93 93),Z7456,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R Z7688 u92 92),(R u65 Z68 65)⟩,⟨Z1162,(R (R Z4909 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u109 Z1930 109),(R Z5453 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,Z6758,Z2676,Z2676⟩⟩,⟨⟨(R u72 Z277 72),Z3619,(R Z7781 u64 64),(R u72 Z277 72)⟩,⟨Z1352,(R (R Z5066 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u72 Z2088 72),(R Z5723 u93 93),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2836 u87 87),(R Z6949 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),Z3843,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1523,(R (R Z5136 u14 14) u78 78),Z1523,Z1523⟩,⟨(R u107 Z2278 107),Z6140,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2996,(R Z7251 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z936,(R (R Z4177 u14 14) u78 78),Z936,Z936⟩,⟨Z1742,(R Z5234 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z6528,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3200,(R Z7485 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R Z7711 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1245 88),Z4939,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1980,(R (R Z5532 u87 87) u93 93),Z1980,Z1980⟩,⟨(R u113 Z2725 113),(R Z6805 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3683,Z7804,Z341⟩,⟨Z1386,(R (R Z5084 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2198,Z5789,Z2198,Z2198⟩,⟨(R u88 Z2870 88),Z7010,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z613 u80 80),Z3877,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1571 u78 78),(R (R Z5154 u14 14) u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2318 109),Z6308,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u107 Z3045 107),Z7400,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z992,(R Z4338 u22 22),Z992,Z992⟩,⟨Z1781,Z5300,Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6570,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3242,(R Z7528 u92 92),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3311 u112 112),Z7559,(R u65 Z23 65)⟩,⟨(R u88 Z1034 88),Z4508,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1860,Z5373,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z182,Z3555,(R Z7746 u92 92),Z182⟩,⟨Z1309,Z4979,Z1309,Z1309⟩,⟨Z2023,Z5622,Z2023,Z2023⟩,⟨Z2777,Z6851,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z449 65),Z3763,(R Z7850 u64 64),(R u65 Z449 65)⟩,⟨Z1423,(R (R (R Z5105 u14 14) u78 78) u87 87),Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z6000,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2953,(R Z7135 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (R Z4122 u14 14) u78 78),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1591,(R (R Z5177 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u109 Z2363 109),Z6386,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3104 u92 92),Z7442,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z7601,(R u1 Z40 1)⟩,⟨Z1128,Z4678,Z1128,Z1128⟩,⟨Z1882,(R (R Z5424 u22 22) u87 87),Z1882,Z1882⟩,⟨Z2663,(R Z6698 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z233 65),Z3593,(R (R Z7767 u64 64) u92 92),(R u65 Z233 65)⟩,⟨Z1325,Z5020,Z1325,Z1325⟩,⟨Z2055,Z5672,Z2055,Z2055⟩,⟨Z2797,(R Z6880 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R Z507 u78 78),Z3817,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1467,(R (R Z5123 u14 14) u78 78),Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R Z6062 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2984,Z7197,Z2984,Z2984⟩⟩,⟨⟨Z907,(R (R Z4151 u14 14) u78 78),Z907,Z907⟩,⟨(R (R Z1647 u24 24) u64 64),Z5204,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3178,Z7462,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z87,Z3415,(R Z7692 u92 92),Z87⟩,⟨Z1166,(R (R Z4913 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1943,(R Z5477 u22 22),Z1943,Z1943⟩,⟨Z2680,Z6784,Z2680,Z2680⟩⟩,⟨⟨(R u72 Z289 72),Z3635,Z7785,(R u72 Z289 72)⟩,⟨(R Z1356 u92 92),(R (R Z5071 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5754,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z6991 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z557 107),Z3858,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1541 u22 22),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u45 Z2301 45),Z6182,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3005 43),Z7260,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z958,(R (R Z4182 u14 14) u78 78),Z958,Z958⟩,⟨Z1756,Z5257,Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R Z6540 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3207,(R Z7500 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z151,Z3500,(R Z7726 u64 64),Z151⟩,⟨Z1254,Z4944,Z1254,Z1254⟩,⟨Z1986,(R (R Z5541 u87 87) u93 93),Z1986,Z1986⟩,⟨Z2736,(R Z6829 u92 92),Z2736,Z2736⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3710,(R Z7816 u64 64),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1404,(R (R (R (R Z5088 u14 14) u22 22) u78 78) u87 87),Z1404,Z1404⟩,⟨Z2203,Z5819,Z2203,Z2203⟩,⟨Z2874,Z7023,Z2874,Z2874⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3881,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1575,(R (R Z5158 u14 14) u78 78),Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z6326,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3074 u64 64),Z7405,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z999,(R Z4360 u22 22),Z999,Z999⟩,⟨Z1807,(R Z5324 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z6580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3255,Z7533,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3315 u112 112),(R Z7578 u92 92),(R u65 Z27 65)⟩,⟨(R Z1067 u22 22),Z4575,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1864,Z5379,Z1864,Z1864⟩,⟨Z2645,(R Z6650 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z187,Z3569,(R Z7750 u92 92),Z187⟩,⟨Z1313,Z4992,Z1313,Z1313⟩,⟨Z2035,Z5639,Z2035,Z2035⟩,⟨Z2781,Z6858,Z2781,Z2781⟩⟩,⟨⟨(R Z480 u14 14),Z3773,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1427,(R (R (R Z5109 u14 14) u78 78) u87 87),Z1427,Z1427⟩,⟨(R u107 Z2234 107),Z6010,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,(R Z7144 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1608,(R (R Z5182 u14 14) u78 78),Z1608,Z1608⟩,⟨(R u48 (R u16 Z2450 16) 48),(R Z6400 u64 64),(R u48 (R u16 Z2450 16) 48),(R u48 (R u16 Z2450 16) 48)⟩,⟨(R u45 Z3117 45),(R Z7447 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R Z7617 u64 64),(R u1 Z44 1)⟩,⟨(R u88 Z1135 88),Z4716,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1887,(R Z5431 u22 22),Z1887,Z1887⟩,⟨Z2668,(R Z6710 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z247,Z3601,Z7771,Z247⟩,⟨Z1338,(R (R (R Z5058 u14 14) u22 22) u78 78),Z1338,Z1338⟩,⟨(R u48 Z2063 48),Z5705,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2815,(R Z6916 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z511 u78 78),Z3825,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1473,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1473,Z1473⟩,⟨(R u43 Z2250 43),Z6074,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2988,(R Z7238 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z924,(R (R Z4158 u14 14) u78 78),Z924,Z924⟩,⟨(R u88 Z1666 88),(R (R Z5211 u22 22) u93 93),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2512 113),(R Z6494 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R Z7473 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R (R Z7696 u64 64) u92 92),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R (R Z4918 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1959,(R Z5484 u22 22),Z1959,Z1959⟩,⟨(R u49 Z2694 49),(R Z6792 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z320,Z3649,Z7789,Z320⟩,⟨Z1361,(R (R Z5075 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5759,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R Z6996 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z576 16),Z3862,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1556,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1556,Z1556⟩,⟨(R u45 Z2310 45),Z6210,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),Z7269,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z971,(R Z4200 u87 87),Z971,Z971⟩,⟨Z1771,(R Z5267 u93 93),Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z6549 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,Z7517,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3506,(R Z7732 u64 64),(R Z163 u8 8)⟩,⟨Z1276,(R Z4953 u22 22),Z1276,Z1276⟩,⟨Z1991,(R Z5547 u87 87),Z1991,Z1991⟩,⟨(R Z2756 u22 22),(R Z6839 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3719,(R Z7829 u64 64),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1410 u92 92),(R (R (R Z5092 u14 14) u22 22) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2210 43),Z5954,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u88 Z2882 88),(R Z7033 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u109 Z659 109),Z3885,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1579,(R (R Z5163 u14 14) u78 78),Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z6342,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3079,Z7412,Z3079,Z3079⟩⟩,⟨⟨Z1009,(R Z4376 u87 87),Z1009,Z1009⟩,⟨(R u107 Z1827 107),(R Z5336 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3262,Z7537,Z3262,Z3262⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38398 ok38398)
