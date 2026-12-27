import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s34970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 8560118003799113007142) (lf 57349)) (node (lf 31338833158153) (lf 136352529055820) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 139649520484428) (lf 13490512007) (lf 13490512007)) (node (lf 131957302001836) (lf 1153049057083326472) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 40134926082057) (lf 3252619) (lf 8707709980683172020280) (lf 40134926082057)) (node (lf 1071961176731369638) (lf 102264782553112) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 139650191573088) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 6936741461720796839950) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 12214140963) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 102265185206302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 1080969471202066496) (lf 1007691) (lf 1007691)) (node (lf 141303956185305) (lf 1044925284241702948) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894357) (lf 12215148640) (lf 12684894357) (lf 12684894357)) (node (lf 12819325087) (lf 105558753935400) (lf 12819325087) (lf 12819325087)) (node (lf 7449927719) (lf 6493920521460625080328) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 1071964474192019524) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3424597) (lf 7674638261661448142890) (lf 1597575)) (node (lf 129205167038635) (lf 131954482577520) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 136350985584760) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090831) (lf 855771899526365196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9597722763) (lf 3383707) (lf 1153055657374416952) (lf 9597722763)) (node (lf 1466419) (lf 9371846792941266337816) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 109963645648968) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8707800029585975410702) (lf 2007157) (lf 2007157))) (node (node (lf 1253525) (lf 136352529055784) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 900806793335734302) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 1144024264971386952) (lf 876647) (lf 876647)) (node (lf 1711436586065756268) (lf 140748629737510) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 104464343359638) (lf 139651064447102) (lf 104464343359638) (lf 104464343359638)) (node (lf 1441187618913452080) (lf 6443139112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 66527500509225) (lf 6125057697579801018376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 140753864228980) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3228003) (lf 6936777509209513541680) (lf 9463472261)) (node (lf 103915728511117) (lf 100065759002648) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 105565330767936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946257) (lf 7674692288364302270476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301854223) (lf 102264782479384) (lf 1153051259596275772) (lf 5301854223)) (node (lf 12685041829) (lf 100066161655838) (lf 12685041829) (lf 12685041829)) (node (lf 729159) (lf 113262180696142) (lf 729159) (lf 729159)) (node (lf 8121147507) (lf 6936714443421567451156) (lf 8121147507) (lf 8121147507))) (node (node (lf 6715326495144419672198) (lf 113262785298510) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466155454634) (lf 9372026940224896368670) (lf 104466155454634) (lf 104466155454634)) (node (lf 1990851) (lf 136347764326476) (lf 1990851) (lf 1990851)) (node (lf 140754603065534) (lf 936845490254381104) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1351717) (lf 131953878499395) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 136351657066616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425608) (lf 1153012773199069192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244331) (lf 1153018272636338212) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3211631) (lf 1153029268558086192) (lf 9597689991)) (node (lf 11879637135) (lf 1080958478770372632) (lf 11879637135) (lf 11879637135)) (node (lf 12249124497688531386380) (lf 12214599756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192107185) (lf 7231790287708884205582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436219407) (lf 102265184870430) (lf 8707908152260916215888) (lf 5436219407)) (node (lf 1098981675520901284) (lf 94568603975710) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6510288981) (lf 136351925108856) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 8707745989688981749780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349909) (lf 139649520484387) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548461) (lf 136351656640552) (lf 1548461) (lf 1548461)) (node (lf 16443580645) (lf 1117024657305698416) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 1098979474886524984) (lf 3227907) (lf 3227907))) (node (node (lf 15503515783) (lf 1080971125838446656) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 105564659679296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478797) (lf 7674692286165279014920) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195197) (lf 8707800041680603316260) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 90119) (lf 3408201) (lf 1153024869840420902) (lf 90119)) (node (lf 57728186064937) (lf 131954482479188) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 113261241401422) (lf 1646665) (lf 1646665)) (node (lf 69826572574823) (lf 6493893502061884063756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 900803497552822404) (lf 3449251) (lf 7674728341350577111096) (lf 900803497552822404)) (node (lf 1071961176328683662) (lf 1080966175351767064) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436465229) (lf 136351656673400) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 7231916388498450808846) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46730922074131) (lf 12482797608) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 1080966175754420254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1144019866924875840) (lf 794719) (lf 794719)) (node (lf 9445854497302812360920) (lf 140748495519780) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684796045) (lf 131953610481776) (lf 12684796045) (lf 12684796045)) (node (lf 17114325175) (lf 105561438289960) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 765699906710355976) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 1062963872007028816) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 8707709972986590625834) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 1144050657881211000) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013061) (lf 109963646517320) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114734831) (lf 1098966279404814348) (lf 17114734831) (lf 17114734831))) (node (node (lf 1155085) (lf 3506559) (lf 8707746011679214305340) (lf 1155085)) (node (lf 1378164161560985618) (lf 83571205832728) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 132505178595529) (lf 1080973874214862920) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727597867109) (lf 738678309751390228) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910023) (lf 12215222339) (lf 1677910023) (lf 1677910023)) (node (lf 12953526425) (lf 1080950779504328734) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 9372062992111659581512) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 846770199171924010) (lf 2089087) (lf 2089087))) (node (node (lf 10805829785) (lf 109963645616195) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744825) (lf 8322285608) (lf 141300197744825) (lf 141300197744825)) (node (lf 108807751456828358694338600) (lf 7010501413119470108680) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 6936723459416915230756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 8560118009296671146032) (lf 10000375941)) (node (lf 130304812884133) (lf 83568521183256) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 105565331095616) (lf 7181279307) (lf 7181279307)) (node (lf 62129856716849) (lf 7674728317161321299980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113810124955787) (lf 107212585041944) (lf 1153029269497610302) (lf 113810124955787)) (node (lf 16443138213) (lf 927828389891735582) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 12483035220) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 1153011674492731412) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759285257) (lf 13087637588) (lf 31337759285257) (lf 31337759285257)) (node (lf 173731159212093) (lf 105564659515432) (lf 173731159212093) (lf 173731159212093)) (node (lf 1876069) (lf 113258019946574) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 1098975076840013872) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10773348921001831055364) (lf 12483264547) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 109963646435400) (lf 1597507) (lf 1597507)) (node (lf 7449976939) (lf 6936768480020026228744) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 7231970443788607258660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 9002947953457562779696) (lf 10134610055)) (node (lf 16040468623) (lf 102266796441624) (lf 16040468623) (lf 16040468623)) (node (lf 61028331806735) (lf 139650191573068) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363537) (lf 792721504877281294) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5436219401) (lf 864777994370547742) (lf 1153051260938453072) (lf 5436219401)) (node (lf 101717107957927) (lf 102266796490782) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 7600959383852160712768) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543862660726840) (lf 1153035863748902932) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 119309428072601) (lf 13087752374) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405495) (lf 109963645616168) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676933) (lf 5239505895649074839560) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 936852087324147772) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 1144021520621748288) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 105564660006976) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630988) (lf 7674701293364533772296) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326269) (lf 8781695104366632828964) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 8707800042780114944038) (lf 1106053)) (node (lf 163834346430498) (lf 131954482479200) (lf 163834346430498) (lf 163834346430498)) (node (lf 44535120437257) (lf 11543740500) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 1152999579327774732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 109961364447364) (lf 3219847) (lf 9002947957855609290808) (lf 109961364447364)) (node (lf 7583703081) (lf 7379562404179991855128) (lf 7583703081) (lf 7583703081)) (node (lf 6510223439) (lf 105565599137856) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 6936804512115580141582) (lf 7986913395) (lf 7986913395))) (node (node (lf 1243039678253408274) (lf 109964249595944) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 66524816023593) (lf 864777994974527518) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585320401457315920) (lf 1116998269026631744) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854497302006923448) (lf 828753601639153702) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696870927) (lf 136351656640579) (lf 34636696870927) (lf 34636696870927)) (node (lf 1581121) (lf 1144024264971190312) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 855771899257929736) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 1062977066146562152) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 8707800044979138199594) (lf 2483101701)) (node (lf 103915460059301) (lf 819742003800817688) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 12483739744) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943823) (lf 1153011673955860492) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988683) (lf 107212584583192) (lf 8707800054874742849596) (lf 11610988683)) (node (lf 12550824083) (lf 83571205898264) (lf 12550824083) (lf 12550824083)) (node (lf 131955422773448) (lf 113262180548684) (lf 131955422773448) (lf 131955422773448)) (node (lf 13724936103172250681444) (lf 828750302298963988) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671562903) (lf 12483657795) (lf 10671562903) (lf 10671562903)) (node (lf 1116998273120780440) (lf 1080950779504394270) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876131) (lf 1117005965339246668) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 1062942981286101034) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 13087752268) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 12483739820) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789404873) (lf 1153011673687425032) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326245) (lf 8781397866791225835556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 7674692308155511570480) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1143997876691861528) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 109963377279048) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454063665) (lf 8781587004781436207116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706439) (lf 107212585271320) (lf 8707800059272789360708) (lf 13892706439)) (node (lf 16443220153) (lf 86869740421150) (lf 16443220153) (lf 16443220153)) (node (lf 1777863) (lf 139650460008532) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 8707628896098669903892) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 13087637600) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557187757) (lf 12483739688) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258149) (lf 139646433230932) (lf 7047258149) (lf 7047258149)) (node (lf 1157564758855909568) (lf 140749435043890) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1026915284114751620) (lf 139650460008515) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 12483657824) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 8707655911099364409352) (lf 7181262891) (lf 7181262891)) (node (lf 3227955) (lf 9002857874867945439268) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1153049059767681072) (lf 13356032135)) (node (lf 12819193999) (lf 100065759363096) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 12214599764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057856721) (lf 882793497424855054) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023082331226120) (lf 107212987596830) (lf 1153051262549065832) (lf 1225023082331226120)) (node (lf 135802505339063) (lf 100066162016286) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 927847081589702720) (lf 5973286937) (lf 5973286937)) (node (lf 141303956299961) (lf 747687708834709540) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7969822190145161576596) (lf 109964250497096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691372703) (lf 12483035176) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 7674476113383164837896) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 1098981673909780540) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663433) (lf 109964249792584) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 109962706518088) (lf 5302198343) (lf 5302198343)) (node (lf 13429788193594314358860) (lf 1153029265873731592) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375425) (lf 1153055656032239652) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 8781695105466144456742) (lf 1597573)) (node (lf 12550774955) (lf 139648916504672) (lf 12550774955) (lf 12550774955)) (node (lf 99135164195684672269221896) (lf 11543740512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13503584177088541573198) (lf 747685508469276684) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 2885787659) (lf 3441021) (lf 8781713129760258621496) (lf 2885787659)) (node (lf 16174686381) (lf 9150449835259330035736) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 1080969476168351808) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1153025967741452302) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 6442999848) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058732695592) (lf 8855301933377975222302) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 843877) (lf 1117002666804412488) (lf 843877) (lf 843877)) (node (lf 8389615723) (lf 1044926383753330726) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960982613777367054) (lf 12214829123) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222010417) (lf 8322121768) (lf 35738222010417) (lf 35738222010417)) (node (lf 66528037642341) (lf 1062937482117349384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 1071986464424575084) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 9003074050948594499626) (lf 4630618117)) (node (lf 130304812884139) (lf 711652310450946072) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668906121) (lf 139650460467326) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718415) (lf 6936768482219049484300) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080497675) (lf 107213927677976) (lf 8781695117560772362300) (lf 2080497675)) (node (lf 12685090995) (lf 1143997876692320280) (lf 12685090995) (lf 12685090995)) (node (lf 64327135043605) (lf 136351925076044) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 1044923084413141012) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159251) (lf 105564659540032) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221098) (lf 86869740879902) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892515) (lf 136347495694412) (lf 1892515) (lf 1892515)) (node (lf 141304358953151) (lf 828759099197292592) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351843) (lf 12483035171) (lf 1351843) (lf 1351843)) (node (lf 141300197695649) (lf 113261912883278) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 7010510420318724866056) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260711) (lf 6789194542823244169252) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 7674701315354766327856) (lf 1006706695)) (node (lf 12819243179) (lf 900814493675225112) (lf 12819243179) (lf 12819243179)) (node (lf 59928820162573) (lf 109963377606728) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312604388730732592) (lf 1153052355886694412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288457229) (lf 100066161614878) (lf 9003074065242245660740) (lf 3288457229)) (node (lf 12684927125) (lf 864785697058848798) (lf 12684927125) (lf 12684927125)) (node (lf 1630359) (lf 139650460008544) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 7231970434992514236436) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929289) (lf 136352529481848) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107373) (lf 113261912113192) (lf 12685107373) (lf 12685107373)) (node (lf 7852564549) (lf 139646433460308) (lf 7852564549) (lf 7852564549)) (node (lf 141303889133760) (lf 936849888300892216) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10847144904496058220550) (lf 107215269232704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734143692805) (lf 139650460385406) (lf 46734143692805) (lf 46734143692805)) (node (lf 130857723322538) (lf 6936804508817045258248) (lf 130857723322538) (lf 130857723322538)) (node (lf 3211577) (lf 7674728330355460833316) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1677795333) (lf 3506547) (lf 1153055656837546032) (lf 1677795333)) (node (lf 16040583335) (lf 100065759690776) (lf 16040583335) (lf 16040583335)) (node (lf 114363102445710) (lf 139650191573076) (lf 114363102445710) (lf 114363102445710)) (node (lf 132507057660081) (lf 1098966279539032078) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 1116999920575774750) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 100066162343966) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711884953) (lf 927847082797678656) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283577) (lf 828752502127525924) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2080595987) (lf 13087719500) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 139650460008488) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274567) (lf 6936615357632695353352) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 140750240350270) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181895) (lf 11543511116) (lf 5302181895) (lf 5302181895)) (node (lf 1080994218402152620) (lf 9002947931467330224136) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3547567) (lf 7674638259462424887334) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7231970444888118886438) (lf 90117)) (node (lf 57728185999397) (lf 13087244364) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 113261241073742) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1153051256106614792) (lf 1957999) (lf 1957999))) (node (node (lf 110511187370119) (lf 3375481) (lf 1153024871048380472) (lf 110511187370119)) (node (lf 1071953479747289230) (lf 927843788020891672) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 1117024661198012528) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464107210014928) (lf 7674611224670521081870) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 12214362152) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 927843788423544862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 1080969471202164800) (lf 614427) (lf 614427)) (node (lf 141303956185273) (lf 1062939682751217700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319061) (lf 12214599747) (lf 1319061) (lf 1319061)) (node (lf 17114325179) (lf 105559559241768) (lf 17114325179) (lf 17114325179)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 1098986071956291652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3473749) (lf 1153018273038991402) (lf 1335435)) (node (lf 129204227498123) (lf 1144046255204073539) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035271) (lf 1144050656337707128) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194347) (lf 936836692819181580) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3408255) (lf 8707718990081450033212) (lf 11476770955)) (node (lf 168228701880338) (lf 927825091357147160) (lf 168228701880338) (lf 168228701880338)) (node (lf 6510223433) (lf 927851486883987528) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867123) (lf 8781587005880947834894) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220741) (lf 10939760680) (lf 1220741) (lf 1220741)) (node (lf 106115288719513) (lf 9150485867354883948574) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 1080973870054113352) (lf 942183) (lf 942183)) (node (lf 1711436586065756220) (lf 792727003643379754) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 104464343359630) (lf 105565599850560) (lf 104464343359630) (lf 104464343359630)) (node (lf 106115691421881) (lf 139646433132584) (lf 106115691421881) (lf 106115691421881)) (node (lf 108807751488355205487820872) (lf 6493992579054663139336) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 6272640672762163413028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 1153019372953288752) (lf 10000343173)) (node (lf 130304812916909) (lf 102264782258200) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769480) (lf 105565330866240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856946225) (lf 8707709956493916209164) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 43432789794827) (lf 107214867202072) (lf 1153052359107919932) (lf 43432789794827)) (node (lf 12685041813) (lf 102265184911390) (lf 12685041813) (lf 12685041813)) (node (lf 974937) (lf 1080977172749746254) (lf 974937) (lf 974937)) (node (lf 8523817079) (lf 7231862348601457147924) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 11543412771) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1144001175227432990) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 139646433460300) (lf 1990819) (lf 1990819)) (node (lf 1153061708850118846) (lf 1044931881311469616) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1315073083908046852) (lf 131954483085424) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 9445602264933595480224) (lf 12215222396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117024664621465800) (lf 7674611221371986198536) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3260715) (lf 6936804524210208047140) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3244399) (lf 8560226095687728234544) (lf 10134560903)) (node (lf 16040468647) (lf 1116987275789402136) (lf 16040468647) (lf 16040468647)) (node (lf 12249124496039062568972) (lf 131953610063948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363561) (lf 8707529813608332689422) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288440841) (lf 102265185132574) (lf 8781695128555888640080) (lf 3288440841)) (node (lf 1098981675520901268) (lf 1116987276192055326) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5973385289) (lf 1144050657277231224) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 8781532965983954173972) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101715094446217) (lf 139649520484419) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 12214829096) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1144050653250683000) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 140749837697080) (lf 3252619) (lf 3252619))) (node (node (lf 127005875298439) (lf 1116999922857476160) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 105564659777600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930661) (lf 8560136001704948105224) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244349) (lf 8781587017975575740452) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 8560145025396877279270) (lf 155655)) (node (lf 57727649128457) (lf 136352529055828) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 11543511124) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856897103) (lf 6936615359831718608908) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 109960357789828) (lf 3473785) (lf 1153029269094957112) (lf 109960357789828)) (node (lf 1450033) (lf 1116994972370796568) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1144050657008795768) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464106941382832) (lf 7674638246268285353998) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46730922074117) (lf 13087752232) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 1116994972773449758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 9150666030031676768320) (lf 778319) (lf 778319)) (node (lf 9445854497302812360888) (lf 765703206855852070) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220749) (lf 131953610063939) (lf 1220749) (lf 1220749)) (node (lf 140200551833759) (lf 109956263641128) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911047) (lf 792721504474628104) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1071971071261786192) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3391835) (lf 1153024870108856362) (lf 1089541)) (node (lf 97318390292645) (lf 139651063988348) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 12483739724) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194319) (lf 140748226920460) (lf 16175194319) (lf 16175194319))) (node (node (lf 5167489035) (lf 3539327) (lf 8781532987974186729532) (lf 5167489035)) (node (lf 12550856883) (lf 1143997876692156440) (lf 12550856883) (lf 12550856883)) (node (lf 131955422773448) (lf 1117002671233892424) (lf 131955422773448) (lf 131955422773448)) (node (lf 68727597867093) (lf 747685509006147604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080563219) (lf 13087719596) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 86869740716062) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 1144024264971616328) (lf 1925349) (lf 1925349)) (node (lf 69827243663423) (lf 882798996190953514) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12953329823) (lf 109964250529864) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744801) (lf 139646433230888) (lf 141300197744801) (lf 141300197744801)) (node (lf 108807751488355205487591464) (lf 7674584199774221926408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 7010510435711887654948) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 8707691961886615994416) (lf 11074117765)) (node (lf 130303739076749) (lf 83569326489624) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1144019870683217984) (lf 5167996939) (lf 5167996939)) (node (lf 62129722695761) (lf 1153029266142167052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 1080971123154092056) (lf 1153035866567475262) (lf 13892706443)) (node (lf 16443138197) (lf 86867056066590) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 131953878499412) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 7231871355800711905300) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 11543511075) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 21207416893) (lf 11543347240) (lf 21207416893) (lf 21207416893)) (node (lf 7315726437) (lf 131948912312404) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904001) (lf 140749300826160) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1315106069256880132) (lf 12483264579) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 565315) (lf 12483657804) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 7231916385199915925512) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 7674692301558441803812) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 1153035865627951152) (lf 11208351879)) (node (lf 12819194023) (lf 864791194214334488) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 113261912260686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363505) (lf 801728704132038670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1225005487863463944) (lf 878307491057238046) (lf 1153052360450097232) (lf 1225005487863463944)) (node (lf 101717107957911) (lf 864791194616987678) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 900825484228100160) (lf 8120967257) (lf 8120967257)) (node (lf 13872496542763149099064) (lf 8781713109969049321492) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 119309428007049) (lf 107215270101056) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575611) (lf 12482871336) (lf 12953575611) (lf 12953575611)) (node (lf 15906676901) (lf 720652915320127496) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 1044938478381236284) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 109956263641123) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026930679425286276) (lf 1144019870012129344) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314408036) (lf 8560145008904202862600) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211583) (lf 1153049058962374692) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 8781587019075087368230) (lf 1138821)) (node (lf 1342130965958639626) (lf 136350381572192) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57729259970569) (lf 139649520484436) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567834702) (lf 6051198665889813790732) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1138699) (lf 3375485) (lf 1153035866164822072) (lf 1138699)) (node (lf 7583834161) (lf 864774696439644184) (lf 7583834161) (lf 7583834161)) (node (lf 7583965263) (lf 927847088837476416) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 7674692289463813898254) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 13086851112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 7600923336363444011038) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585320401457315920) (lf 109957605851208) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854496202495295672) (lf 846768000148668454) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10551960965571011592206) (lf 136352529563768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 113254932774952) (lf 35738356260921) (lf 35738356260921)) (node (lf 9076870068535266164902) (lf 882793497022201864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 1071984265401319528) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 8781587021274110623786) (lf 4630585349)) (node (lf 95119232770189) (lf 837756402310299672) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 131953879072880) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773452495) (lf 7674593209172499939340) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11610988677) (lf 94568200822808) (lf 8781587031169715273788) (lf 11610988677)) (node (lf 16308986035) (lf 1143997876692221976) (lf 16308986035) (lf 16308986035)) (node (lf 16107839688) (lf 12482936908) (lf 16107839688) (lf 16107839688)) (node (lf 13724918087124272316500) (lf 846764700808478740) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 13087752364) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559979) (lf 86869740781598) (lf 105016045559979) (lf 105016045559979)) (node (lf 1925351) (lf 6443139148) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 1098971778305130538) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319523) (lf 113262785413198) (lf 319523) (lf 319523)) (node (lf 141300197728417) (lf 105565331488832) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835915977) (lf 6494001586253917896712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 1153012775078117412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 8560136023695180660784) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 100067102097432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 109963377377352) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 1153035863212032012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892837519) (lf 1144021517937393688) (lf 1153035866970128452) (lf 13892837519)) (node (lf 12416491669) (lf 1144001175226744862) (lf 12416491669) (lf 12416491669)) (node (lf 2023641) (lf 131953878499424) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 7231916391796985692180) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 131954482970736) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559227) (lf 105565330604072) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 1117024657037197396) (lf 7852630117) (lf 7852630117)) (node (lf 141304291852480) (lf 846777895753318456) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 1368103) (lf 139651064479870) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 131953878990960) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 9002803816279254106120) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 1153024869706203172) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 8781713125362212110384) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 100065759461400) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644899552838074382) (lf 131953610063956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057856689) (lf 936836692953399310) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023082331209736) (lf 89620801650718) (lf 1153055660864077932) (lf 1225023082331209736)) (node (lf 101717107859607) (lf 100066162114590) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 105559559340096) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 765702107344224292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7969822186296669536392) (lf 12214435875) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117047) (lf 131953878499368) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 1152998479547695112) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 140750106132540) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128487) (lf 1080973874818842696) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912811079) (lf 1144024268058640456) (lf 6912811079) (lf 6912811079)) (node (lf 132507057873069) (lf 8560226073697495678984) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440961) (lf 1153014974235623462) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1153049059096592422) (lf 1138823)) (node (lf 11611234443) (lf 139651063988320) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877768) (lf 139649520484448) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503584177088541540430) (lf 792721504743063564) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 5033271307) (lf 3473789) (lf 9003074058645175894072) (lf 5033271307)) (node (lf 16174817457) (lf 864774699660869656) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 1116998273187381312) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 8707745986390446866446) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 13087014952) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058262794264) (lf 9150449838557864919070) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 876645) (lf 1144024264971288648) (lf 876645) (lf 876645)) (node (lf 8523833459) (lf 1062940782262845478) (lf 8523833459) (lf 8523833459))) (node (node (lf 88521357582479) (lf 13087719548) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047702584) (lf 139646433067048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66528037642313) (lf 1071944681372106760) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 1099008062188847212) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 1153051258388316202) (lf 2483200005)) (node (lf 130303739125901) (lf 8855148807692109463576) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 900825490804768832) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9372026984762366017742) (lf 7674638245168773726220) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301723147) (lf 107214598766616) (lf 1153049060572987452) (lf 5301723147)) (node (lf 12416606373) (lf 1080947481775046680) (lf 12416606373) (lf 12416606373)) (node (lf 12544308436063486623812) (lf 12483264588) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712114405) (lf 1062937482922655764) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 109962706837576) (lf 10671546503) (lf 10671546503)) (node (lf 104466222637234) (lf 1144001175227203614) (lf 104466222637234) (lf 104466222637234)) (node (lf 1990891) (lf 8322285644) (lf 1990891) (lf 1990891)) (node (lf 141304358887615) (lf 846773497706807344) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368227) (lf 12483584096) (lf 1368227) (lf 1368227)) (node (lf 141300197630113) (lf 12215222356) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803273) (lf 7674593206973476683784) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326247) (lf 6936768495413189017636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 1153025970023153712) (lf 2617319431)) (node (lf 11879669903) (lf 927836091439497240) (lf 11879669903) (lf 11879669903)) (node (lf 59928551661581) (lf 1144024268729729096) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 1153055654421626892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435940877) (lf 100066498166814) (lf 1153051260133146692) (lf 5435940877)) (node (lf 16443220133) (lf 900814494077878302) (lf 16443220133) (lf 16443220133)) (node (lf 2023575) (lf 1117024661466447984) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 8707709960891962720276) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349911) (lf 11543740451) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559213) (lf 12214501416) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 136347764326496) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1044936279357980728) (lf 3162371) (lf 3162371))) (node (node (lf 1324114368157466630) (lf 107215269298240) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 55531042086981) (lf 900825490133680192) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 7674674271766769500168) (lf 1941613) (lf 1941613)) (node (lf 3227961) (lf 8707745998485074772004) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2751668233) (lf 3178869) (lf 1153024870645727282) (lf 2751668233)) (node (lf 16040386703) (lf 1144014371111813144) (lf 16040386703) (lf 16040386703)) (node (lf 130855844044942) (lf 131953610063968) (lf 130855844044942) (lf 130855844044942)) (node (lf 141303419314385) (lf 140748226936846) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812127763) (lf 89620801880094) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1144014371514466334) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006106264) (lf 8855365002464456196160) (lf 136354006106264) (lf 136354006106264)) (node (lf 136905641238745) (lf 846766900637040676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2080595979) (lf 113262785380430) (lf 2080595979) (lf 2080595979)) (node (lf 12819325111) (lf 900825483422728232) (lf 12819325111) (lf 12819325111)) (node (lf 7047274535) (lf 7674485120582419595272) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 936856485370658884) (lf 3326221) (lf 3326221))) (node (node (lf 31339370061861) (lf 10939531340) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 131952938975308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994218402152620) (lf 1153035862943596552) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3178821) (lf 8560081975002093977638) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 7674692302657953431590) (lf 155653)) (node (lf 57727112224777) (lf 139651063988300) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1080977171810222158) (lf 13893165191) (lf 13893165191)) (node (lf 69826572574827) (lf 720654015100207116) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 110511187370117) (lf 3408249) (lf 7231979461982978293816) (lf 110511187370117)) (node (lf 1071961176731369614) (lf 102264782618648) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 131953610162288) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014896) (lf 1153014972625010702) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 97866602414227) (lf 12482576419) (lf 97866602414227) (lf 97866602414227)) (node (lf 9076653869361651925142) (lf 102265185271838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 1116998268757999680) (lf 1007643) (lf 1007643)) (node (lf 141303956054201) (lf 1071946882005975076) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319053) (lf 13087719520) (lf 1319053) (lf 1319053)) (node (lf 140200551866527) (lf 1080969471201902632) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577798375) (lf 738678308946083848) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 140750643003460) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3359063) (lf 7231970447087142141994) (lf 1597579)) (node (lf 12550758539) (lf 1144046259834699888) (lf 12550758539) (lf 12550758539)) (node (lf 114912455614601) (lf 139649520484476) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194343) (lf 1044923083876270092) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3441023) (lf 1153025970828460092) (lf 11476787339)) (node (lf 168232929878050) (lf 83569326784536) (lf 168232929878050) (lf 168232929878050)) (node (lf 7583965257) (lf 109963645714504) (lf 7583965257) (lf 7583965257)) (node (lf 66528306159701) (lf 1153035863346249742) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 13087244328) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 9371846796239801221150) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 9372026963314640552008) (lf 942187) (lf 942187)) (node (lf 1711436586065690684) (lf 801734202898137130) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 855771900802154638) (lf 107215270133824) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691389105) (lf 131948912312360) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807751488355205487820840) (lf 6789140484234552836104) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 6494001601647080685604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 6936804530807277813808) (lf 11074084997)) (node (lf 130304007577741) (lf 864774695634141208) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 1080969475899916352) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856913489) (lf 1153024868095590412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43432789794823) (lf 878307490654584856) (lf 1153055657642852412) (lf 43432789794823)) (node (lf 16443220147) (lf 864777994169024542) (lf 16443220147) (lf 16443220147)) (node (lf 729111) (lf 1117005969768775758) (lf 729111) (lf 729111)) (node (lf 8121147495) (lf 8707601874500905631764) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 11544059988) (lf 13745439023113) (lf 13745439023113)) (node (lf 21206925373) (lf 12215222312) (lf 21206925373) (lf 21206925373)) (node (lf 1597603) (lf 113258019848270) (lf 1597603) (lf 1597603)) (node (lf 140204243271870) (lf 1062946279820984368) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1315106069458231330) (lf 136351925428344) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 9445602264933327044768) (lf 139650191949950) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1117024664621449416) (lf 1153014972222357512) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326251) (lf 7674674287159932289060) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 8707800048277673082928) (lf 11208302727)) (node (lf 12819243151) (lf 94568201551896) (lf 12819243151) (lf 12819243151)) (node (lf 12249124497688531337228) (lf 136351656640588) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074449) (lf 738678309348737038) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435924489) (lf 107214867251230) (lf 1153049061915164752) (lf 5435924489)) (node (lf 1098981675118133396) (lf 94568604205086) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120901717) (lf 139650460008572) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164280) (lf 1153029266679037972) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715631349897) (lf 139651064365182) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 139650191573032) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 140750105501756) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 855787294031331388) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981061849222) (lf 107215269625920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125357748953282) (lf 1080969475228827712) (lf 125357748953282) (lf 125357748953282)) (node (lf 68727060930637) (lf 8707709954294892953608) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277117) (lf 1153035864822644772) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 1153025969352065062) (lf 155659)) (node (lf 57728185999369) (lf 13087244372) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 131952938975316) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 7674485122781442850828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 900803497552822404) (lf 3506553) (lf 8560226100085774745656) (lf 900803497552822404)) (node (lf 4362477609) (lf 102264782946328) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 139650191573116) (lf 5436465225) (lf 5436465225)) (node (lf 9445818463007429755056) (lf 9002803819577788989454) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1243006692703223812) (lf 105564055535656) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515577) (lf 102265185599518) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 1080969472007602240) (lf 1040479) (lf 1040479)) (node (lf 9445854497302812229816) (lf 792724804620124198) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103364831641740) (lf 131954483052656) (lf 103364831641740) (lf 103364831641740)) (node (lf 17114325151) (lf 109956800512040) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 828750301493657608) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1098992669026058320) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8707746001783609655338) (lf 872488965)) (node (lf 97318390292621) (lf 711652306692849688) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 113262181400654) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485263) (lf 7231862344203410636812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5167489029) (lf 13087244323) (lf 1153029269363392572) (lf 5167489029)) (node (lf 12282388627) (lf 83569326850072) (lf 12282388627) (lf 12282388627)) (node (lf 14027440328) (lf 109963646042184) (lf 14027440328) (lf 14027440328)) (node (lf 66528306045013) (lf 765699907515662356) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080563207) (lf 12483657763) (lf 2080563207) (lf 2080563207)) (node (lf 16711622809) (lf 8855364983772758523934) (lf 16711622809) (lf 16711622809)) (node (lf 1990885) (lf 113256140750924) (lf 1990885) (lf 1990885)) (node (lf 69826975227967) (lf 936842191719497770) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12953329817) (lf 12482871331) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171361) (lf 136347764326440) (lf 106115557171361) (lf 106115557171361)) (node (lf 108807751488355205353373736) (lf 8560027915313891016712) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260709) (lf 7674593222366639472676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 1153022671488221232) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 1116976278524985368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181295691) (lf 109963377213512) (lf 7181295691) (lf 7181295691)) (node (lf 62129722695729) (lf 8560226075896518934540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480967) (lf 1116982327987077144) (lf 1153051259730493502) (lf 10671480967)) (node (lf 12685090981) (lf 86867861372958) (lf 12685090981) (lf 12685090981)) (node (lf 974871) (lf 136351925076052) (lf 974871) (lf 974871)) (node (lf 17114800375) (lf 1153012774004375572) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573011789929414664) (lf 11544060000) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 173731159212093) (lf 11543412776) (lf 173731159212093) (lf 173731159212093)) (node (lf 7852597349) (lf 136347495694420) (lf 7852597349) (lf 7852597349)) (node (lf 141303956250817) (lf 1044932980823097394) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11611185285) (lf 13087752316) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 113262181318734) (lf 581699) (lf 581699)) (node (lf 8255299691) (lf 7674638242969750470664) (lf 8255299691) (lf 8255299691)) (node (lf 3162419) (lf 8560136017098110894116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 8707908134668730171440) (lf 13355835527)) (node (lf 11476983951) (lf 900819991233363992) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 1117005969500340302) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191877809) (lf 828750301896310798) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1225023080049508360) (lf 900827138461597726) (lf 1153055658985029712) (lf 1225023080049508360)) (node (lf 135802102669491) (lf 900819991636017182) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 900825485033406528) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554793) (lf 1153051256911921172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6789122479188201341064) (lf 109963377180707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117051) (lf 113262180548648) (lf 140200686117051) (lf 140200686117051)) (node (lf 16443547845) (lf 6493884492663606050824) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 1062952876890751036) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241189) (lf 109964249628744) (lf 57727112241189) (lf 57727112241189)) (node (lf 125357547602052) (lf 109962706124872) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429734148749317144652) (lf 1153025967338799112) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244351) (lf 9003074047650059616292) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1153035864956862502) (lf 1204357)) (node (lf 1342130965958639626) (lf 136352529055840) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 57729796874249) (lf 131952938975328) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541573222) (lf 7231790286609372577804) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1006739467) (lf 3391869) (lf 8707908139066776682552) (lf 1006739467)) (node (lf 1369155863667154984) (lf 864774697781821464) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750395977) (lf 105565599203392) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896947) (lf 8707709957593427836942) (lf 7986896947) (lf 7986896947))) (node (node (lf 1243039678052057092) (lf 6442778659) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279021593) (lf 864777995511398430) (lf 66524279021593) (lf 66524279021593)) (node (lf 193520556818520) (lf 1080973869248512072) (lf 193520556818520) (lf 193520556818520)) (node (lf 8523849851) (lf 882796797167697958) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777399830) (lf 12214829091) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260913) (lf 6443073576) (lf 35738356260913) (lf 35738356260913)) (node (lf 1908841) (lf 936836692550746120) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 1099005863165591656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1153035865225297962) (lf 1409392645)) (node (lf 130303739125925) (lf 711652309108768792) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 136351925583992) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718439) (lf 7674611223571009454092) (lf 17114718439) (lf 17114718439))) (node (node (lf 94567463469188) (lf 94568939978776) (lf 1153035866433257532) (lf 94567463469188)) (node (lf 133603213631667) (lf 1116976278525444120) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 12483035212) (lf 696403) (lf 696403)) (node (lf 13724936101522781798484) (lf 882793497827508244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 105564659515427) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 1080950779504492574) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 139646433132620) (lf 1990887) (lf 1990887)) (node (lf 14093884494345342271550) (lf 140748898172970) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 352291) (lf 12482936867) (lf 352291) (lf 352291)) (node (lf 106115288670369) (lf 109963377999944) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905372803301) (lf 6789149491433807593480) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 7674611236765148987428) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 8707709976285125509168) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 102266125352984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 1080973873946427464) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510795824) (lf 1153049057351761932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 927828394254614662) (lf 107212987236382) (lf 1153049061109858372) (lf 927828394254614662)) (node (lf 16443187365) (lf 100067102146590) (lf 16443187365) (lf 16443187365)) (node (lf 1777815) (lf 136351925076064) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 7674638249566820237332) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954929301) (lf 136350985551907) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107373) (lf 109963377180712) (lf 12685107373) (lf 12685107373)) (node (lf 7315693637) (lf 1144046255204073556) (lf 7315693637) (lf 7315693637)) (node (lf 141304291786944) (lf 855785095008075832) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1324080283297005574) (lf 900827140743299136) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1613893) (lf 136351925502072) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1153018270757289992) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 8560145024297365651492) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1153051258790969392) (lf 1122313)) (node (lf 16040419471) (lf 1080963976328511512) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 136351656640596) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347153) (lf 1044923084010487822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1204243) (lf 107212987695134) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1080963976731164702) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 1080969471202000960) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283625) (lf 792723705108496420) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7969822190145161576584) (lf 12215148620) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 136351925076008) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 720654014831771656) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 936853186835775550) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174537) (lf 1117002671837872200) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528711) (lf 113261241024588) (lf 4899528711) (lf 4899528711)) (node (lf 132507057823917) (lf 8707800026287440527368) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506497) (lf 6789194543922755797030) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 9003074048749571244070) (lf 1204359)) (node (lf 15772000427) (lf 1117024659922944112) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 1117024660526923888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503584176538450182222) (lf 828750301762093068) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2885804043) (lf 3506557) (lf 1153051259327840312) (lf 2885804043)) (node (lf 132504104607917) (lf 900803493995544600) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510223437) (lf 105565599531072) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 1153029266276384782) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220755) (lf 131954482479144) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 864777998195752990) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 1080973869248675912) (lf 942181) (lf 942181)) (node (lf 8523833451) (lf 1071947981517602854) (lf 8523833451) (lf 8523833451))) (node (node (lf 105014166282383) (lf 139650191573027) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702576) (lf 113256140750888) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642281) (lf 1098966279136378888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244315) (lf 140753327358060) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 1153052357899960362) (lf 4630683653)) (node (lf 97318390243469) (lf 711652312329994264) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 105565330702400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1974385) (lf 1153018271025725452) (lf 1974385) (lf 1974385))) (node (node (lf 2080497671) (lf 102264782217240) (lf 8781713131959281877052) (lf 2080497671)) (node (lf 12416606357) (lf 9372026936926361485336) (lf 12416606357) (lf 12416606357)) (node (lf 12544182333624451366932) (lf 139650460008524) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136355885498596) (lf 1098966279941685268) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12282224791) (lf 109964250415176) (lf 12282224791) (lf 12282224791)) (node (lf 104466222637226) (lf 9150666011339979096094) (lf 104466222637226) (lf 104466222637226)) (node (lf 1925315) (lf 139646433230924) (lf 1925315) (lf 1925315)) (node (lf 140754603131118) (lf 855780696961564720) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1400995) (lf 13087752288) (lf 1400995) (lf 1400995)) (node (lf 7121298999747529801888) (lf 12215222368) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1117024664621465828) (lf 8560036922513145774088) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 7674638258362913259556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 7674728336952530599984) (lf 4764803079)) (node (lf 16040468651) (lf 94568201224216) (lf 16040468651) (lf 16040468651)) (node (lf 12249124497688531386436) (lf 113261912113228) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419363565) (lf 720657313769357326) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3288457225) (lf 100066161877022) (lf 1153052359644790852) (lf 3288457225)) (node (lf 16443023509) (lf 94568603811870) (lf 16443023509) (lf 16443023509)) (node (lf 135254427353238) (lf 131953878597744) (lf 135254427353238) (lf 135254427353238)) (node (lf 9372063017957968363702) (lf 1153024868632461332) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 101715094462601) (lf 11543740483) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581245) (lf 12214599720) (lf 1581245) (lf 1581245)) (node (lf 6778560549) (lf 1144050653250650208) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 1062950677867495480) (lf 3187075) (lf 3187075))) (node (node (lf 12282290311) (lf 105564055797824) (lf 12282290311) (lf 12282290311)) (node (lf 46734412128261) (lf 105564659613760) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930667) (lf 8560117987306438590472) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277113) (lf 1153029267752779812) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4899151881) (lf 3228021) (lf 1153055656971763762) (lf 4899151881)) (node (lf 16040583311) (lf 864793393237590040) (lf 16040583311) (lf 16040583311)) (node (lf 1071971074416623758) (lf 136351656640608) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419314353) (lf 6936723447322287325198) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422740499) (lf 107212987924510) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 864793393640243230) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 9150512907644345892928) (lf 680011) (lf 680011)) (node (lf 136905641238713) (lf 882795697656070180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1270031589404983306) (lf 13087719508) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015911309471) (lf 105558217064488) (lf 105015911309471) (lf 105015911309471)) (node (lf 7986864231) (lf 1152999579059339272) (lf 7986864231) (lf 7986864231)) (node (lf 3375377) (lf 1044942876427747396) (lf 3375377) (lf 3375377))) (node (node (lf 26940786647049) (lf 13087014988) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 136350985551948) (lf 13893181639) (lf 13893181639)) (node (lf 131957302050988) (lf 8707908112678497615880) (lf 131957302050988) (lf 131957302050988)) (node (lf 3195205) (lf 1153018272770555942) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8707709970787567370278) (lf 548869)) (node (lf 31339370061833) (lf 13087014996) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 1117005968829251662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 6272532573176966791180) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 83572078723204) (lf 3424633) (lf 1153025970560024632) (lf 83572078723204)) (node (lf 1071961176731336846) (lf 102264782716952) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 1144046258962284656) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 6936768483318561112078) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 12483584040) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 102265185370142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844098957338) (lf 105561438552128) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 136904835801273) (lf 1098968479770247204) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1548449) (lf 131953610063907) (lf 1548449) (lf 1548449)) (node (lf 12819292319) (lf 1116998268757737512) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 747685508200841224) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 1044949473497514064) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3424599) (lf 7674692304856976687146) (lf 1597587)) (node (lf 15772115115) (lf 136352529088632) (lf 15772115115) (lf 15772115115)) (node (lf 128106595147913) (lf 105565600006208) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735759) (lf 1071944681640542220) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 93468018966667) (lf 3473791) (lf 7674728343549600366652) (lf 93468018966667)) (node (lf 1378164161560985618) (lf 1080947480969445400) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 7584096337) (lf 109963645812808) (lf 7584096337) (lf 7584096337)) (node (lf 68727329415253) (lf 1153055654555844622) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080579607) (lf 12215222307) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297241) (lf 86867861667870) (lf 136901614297241) (lf 136901614297241)) (node (lf 106994141370981130044981282) (lf 1117002667073142856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436585663037500) (lf 828755800662409258) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 104464276177038) (lf 109963645616163) (lf 104464276177038) (lf 104464276177038)) (node (lf 106115691389089) (lf 136347495694376) (lf 106115691389089) (lf 106115691389089)) (node (lf 108807456308923179341512744) (lf 6936714436824497684488) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 6789149506826970382372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 7674674293757002055728) (lf 13221568645)) (node (lf 103915460010125) (lf 927825091356852248) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1116998272918945856) (lf 5302231115) (lf 5302231115)) (node (lf 62129856913457) (lf 1153025967607234572) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480971) (lf 107212584878104) (lf 7674728344649111994430) (lf 10671480971)) (node (lf 12013838485) (lf 86866519195678) (lf 12013838485) (lf 12013838485)) (node (lf 778263) (lf 113262180925518) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 8781388850795878055956) (lf 8523800691) (lf 8523800691))) (node (node (lf 31337759301653) (lf 11543412803) (lf 31337759301653) (lf 31337759301653)) (node (lf 173731159212093) (lf 12483657768) (lf 173731159212093) (lf 173731159212093)) (node (lf 8929278100447367282850) (lf 1080977167783559246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358969585) (lf 1071953479075741744) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10773348921001831055364) (lf 136352529596536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602263833815416992) (lf 105565599924288) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 6789194527430081380360) (lf 1925227) (lf 1925227)) (node (lf 3178801) (lf 8560118002699601379364) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 8781587024572645507120) (lf 13355786375)) (node (lf 16040583345) (lf 1144008873553674264) (lf 16040583345) (lf 16040583345)) (node (lf 1695823) (lf 12214829132) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 747685508603494414) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219405) (lf 864777994168983582) (lf 8781713142954398154832) (lf 5436219405)) (node (lf 1098981675520786580) (lf 1144008873956327454) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 5973385241) (lf 900825483691229248) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466033208) (lf 8707800032884510294036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 119307817394313) (lf 12483739811) (lf 119307817394313) (lf 119307817394313)) (node (lf 174830805057599) (lf 105565599039528) (lf 174830805057599) (lf 174830805057599)) (node (lf 16443613413) (lf 140750105600060) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 882808891795603516) (lf 3285391) (lf 3285391))) (node (node (lf 26940786663461) (lf 1144019866924613667) (lf 26940786663461) (lf 26940786663461)) (node (lf 109964384813188) (lf 1116998272247857216) (lf 109964384813188) (lf 109964384813188)) (node (lf 68726792429645) (lf 1153024867827154952) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309885) (lf 8707908128071660404772) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 163830118498314) (lf 139651063988308) (lf 163830118498314) (lf 163830118498314)) (node (lf 57729796874309) (lf 136350985551956) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 8781289767206029213708) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 109961364447366) (lf 3187075) (lf 8707800052675719594040) (lf 109961364447366)) (node (lf 62126769446953) (lf 1144016570135068696) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 900825491073204288) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 1153018271159943182) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 107215269134376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 1144016570537721886) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 9372026958916594040896) (lf 778271) (lf 778271)) (node (lf 9187586568371679461560) (lf 801732003874881574) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302559) (lf 136351656640547) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 109957605818408) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16577781927) (lf 846764700003172360) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 140751448309840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1153029268155433002) (lf 1409359877)) (node (lf 130304007577771) (lf 774706007527112728) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 12483739732) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718443) (lf 7674584201973245181964) (lf 17114718443) (lf 17114718443))) (node (node (lf 1207006482449645572) (lf 878288798956634136) (lf 8560226102284798001212) (lf 1207006482449645572)) (node (lf 16308953267) (lf 1116976278525345816) (lf 16308953267) (lf 16308953267)) (node (lf 16107839694) (lf 1144024268998164552) (lf 16107839694) (lf 16107839694)) (node (lf 68727329300565) (lf 792721505279934484) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268893331) (lf 12483657891) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 86867861733406) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 1080977167783411788) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 1044928582776586282) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105563922088088) (lf 12482871363) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197728441) (lf 139646433460264) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803303) (lf 8781388844198808289288) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 7010609521500759752752) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 83571205537816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291179273090748661770) (lf 927851486615552072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722499121) (lf 8707800028486463782924) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113810124955783) (lf 1116999920173121560) (lf 1153055657777070142) (lf 113810124955783)) (node (lf 12685090965) (lf 1080950779504033822) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038938879508502) (lf 12483264596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 7231889370199221420052) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988180) (lf 11543511107) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559227) (lf 11543740456) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 8322285652) (lf 7047258181) (lf 7047258181)) (node (lf 141304291852528) (lf 1062947379332612146) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 15369347237) (lf 139650460008483) (lf 15369347237) (lf 15369347237)) (node (lf 614467) (lf 12483657812) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 8560081958509419560968) (lf 7449960491) (lf 7449960491)) (node (lf 3195187) (lf 8707709969688055742500) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 8781695110963702595632) (lf 11208417415)) (node (lf 16040419495) (lf 100065759297560) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 113261912490062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 846764700405825550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1225023082331226124) (lf 107212987531294) (lf 8781713156148537688168) (lf 1225023082331226124)) (node (lf 105015777091751) (lf 100066161950750) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 8855337980866691924032) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 1153055654958497812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7969714099905612644488) (lf 109963377180739) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575607) (lf 12482936872) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 6936606350433440595976) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1071960076145508412) (lf 3350935) (lf 3350935))) (node (node (lf 31339370061863) (lf 109964249694280) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 109962706190408) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590604) (lf 7674728314962298044424) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3350935) (lf 9003083054849314373668) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8707908129171172032550) (lf 1335429)) (node (lf 1342130965958639626) (lf 13087244384) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 99135754527527676485877828) (lf 136350985551968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503521126143666995278) (lf 738678309214519308) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1812045835) (lf 3416479) (lf 1153049060304551992) (lf 1812045835)) (node (lf 12953460909) (lf 8855301930079440338968) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 105565599301696) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395719213236274) (lf 1153024868229808142) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1243039678253408260) (lf 10939531304) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1405158271937216536) (lf 864777996316704798) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 193520556818512) (lf 1080973869248577608) (lf 193520556818512) (lf 193520556818512)) (node (lf 8389615731) (lf 936839992696242214) (lf 8389615731) (lf 8389615731))) (node (node (lf 10551960982613777399822) (lf 12215148668) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 131948912148520) (lf 35738356228145) (lf 35738356228145)) (node (lf 66528037642343) (lf 1044923083607834632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 140753058922600) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 1153049059365027882) (lf 2483134469)) (node (lf 103915460059277) (lf 7600770210677578252312) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035209) (lf 12483739772) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911055) (lf 1153014972490792972) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 94568201084952) (lf 8707908141265799938108) (lf 1171471)) (node (lf 8929061901273685835922) (lf 83571205996568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942163) (lf 131953878499404) (lf 942163) (lf 942163)) (node (lf 13724936103172250566740) (lf 936836693356052500) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671546515) (lf 105564660326464) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1116979577060327454) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892547) (lf 131948912312396) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 801737501433020464) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 13087752276) (lf 417827) (lf 417827)) (node (lf 141300197695665) (lf 12215222348) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789388489) (lf 6936723444023752441864) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 1153014974101405732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1153024870511509552) (lf 1105927)) (node (lf 11879669927) (lf 864785696656195608) (lf 11879669927) (lf 11879669927)) (node (lf 44535388872717) (lf 1117002670965456968) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488242360368) (lf 1153051256375050252) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1006739465) (lf 107213927727134) (lf 8781713136357328388164) (lf 1006739465)) (node (lf 16443187349) (lf 102266125402142) (lf 16443187349) (lf 16443187349)) (node (lf 2023623) (lf 12483264608) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 1153018271562596372) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 136350985551939) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548475) (lf 12214435880) (lf 1548475) (lf 1548475)) (node (lf 7315693605) (lf 136347764326484) (lf 7315693605) (lf 7315693605)) (node (lf 1157564758855909568) (lf 882806692772347960) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 1324114368224616482) (lf 105558217064483) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 46734412161093) (lf 12483657852) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 7674647250169005228040) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 1153025969217847332) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677795335) (lf 3359091) (lf 1153052358302613552) (lf 1677795335)) (node (lf 12819161231) (lf 1116992773347541016) (lf 12819161231) (lf 12819161231)) (node (lf 130855844044998) (lf 12214829140) (lf 130855844044998) (lf 130855844044998)) (node (lf 141303419347121) (lf 1062937482520002574) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1543675923) (lf 1080971123556745246) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 1116992773750194206) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 1116998268757835840) (lf 14564270233) (lf 14564270233)) (node (lf 141303956283609) (lf 801730904363253796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7969822190145161560200) (lf 12214435907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114341567) (lf 12483264552) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 6493893499862860808200) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 1098982773421408318) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999399) (lf 109964250021960) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912860231) (lf 11543412812) (lf 6912860231) (lf 6912860231)) (node (lf 131957302051044) (lf 8781587002582412951560) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522881) (lf 6936768496512700645414) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1153051258119880742) (lf 1335431)) (node (lf 102815948431499) (lf 1117024662070427760) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614661) (lf 131952939073648) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735787) (lf 846764700271607820) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2885902347) (lf 3359103) (lf 1153052358839484472) (lf 2885902347)) (node (lf 131954281685164) (lf 900803494800850968) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965261) (lf 1144019870951653440) (lf 7583965261) (lf 7583965261)) (node (lf 135256306770098) (lf 8560226076996030562318) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 10268876933) (lf 136350381572136) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 9371810767442782191646) (lf 12416639129) (lf 12416639129)) (node (lf 827427) (lf 109959485063240) (lf 827427) (lf 827427)) (node (lf 68727329366077) (lf 1098969579281874982) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971601760398) (lf 139650191876222) (lf 87971601760398) (lf 87971601760398)) (node (lf 1441187619047669808) (lf 113258019799080) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 62129453998121) (lf 140748226887688) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 140753461575790) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 1153055656434892842) (lf 4630814725)) (node (lf 130304007577765) (lf 9371657641756916432920) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 927847088569040960) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856946281) (lf 1153022669072302092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 102265521373208) (lf 9003074060844199149628) (lf 5301723143)) (node (lf 16443187379) (lf 1143997876692549656) (lf 16443187379) (lf 16443187379)) (node (lf 12544308436063486623764) (lf 113262180597838) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 140748226986004) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 13087637580) (lf 12282159239) (lf 12282159239)) (node (lf 103366643826858) (lf 1080950780309930014) (lf 103366643826858) (lf 103366643826858)) (node (lf 1925283) (lf 1144046255204073548) (lf 1925283) (lf 1925283)) (node (lf 140754603131070) (lf 882802294725836848) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1466531) (lf 131953878499363) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545776) (lf 131953610555504) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1080992019110461640) (lf 8781397851398063046664) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195179) (lf 8560081973902582349860) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 8707746005082144538672) (lf 2617368583)) (node (lf 12819243175) (lf 94568201322520) (lf 12819243175) (lf 12819243175)) (node (lf 12248998395249496195084) (lf 12214501452) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107217) (lf 6493920524759159963662) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435940873) (lf 107214598815774) (lf 1153055658179723332) (lf 5435940873)) (node (lf 846777896962130068) (lf 94568603877406) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1777753) (lf 1144046259230720112) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 7674728321559367811092) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 13087637628) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559213) (lf 131953610063912) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 139646433460320) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1071957877122252856) (lf 3219847) (lf 3219847))) (node (node (lf 15503646887) (lf 107215269396544) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 927847087897952320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722712141) (lf 1153022668803866632) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178813) (lf 8560226089090658467876) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4899282953) (lf 3277173) (lf 7674692312553558081592) (lf 4899282953)) (node (lf 855780697633505422) (lf 900822190256619544) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130855776862350) (lf 12214829152) (lf 130855776862350) (lf 130855776862350)) (node (lf 132506789224625) (lf 7674593210272011567118) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 900822190659272734) (lf 135802505322663) (lf 135802505322663)) (node (lf 679963) (lf 105559559405632) (lf 679963) (lf 679963)) (node (lf 136905641107641) (lf 936838893184614436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805747853) (lf 12214599715) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866551) (lf 927847081589604392) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449927751) (lf 720657313366704136) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 1062957274937262148) (lf 3408145) (lf 3408145))) (node (node (lf 57727649128485) (lf 131954482479180) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 11543740492) (lf 15503794375) (lf 15503794375)) (node (lf 130307833233580) (lf 8781695088973470040072) (lf 130307833233580) (lf 130307833233580)) (node (lf 3227973) (lf 7674674288259443916838) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4416c81cf07d917c61538dcd046237841cc91771bf237d438f82d9039e154c1608d711bde0f2c01c845b0c02360c1638dd70d26460c1ef8409230e1d9c42c85f10c7a193487f8df30b0616fa8c3cdf522ee37e41538dcd046237841cc871f0fca0d1a8c1d1771bf208c46f08df50e3e154c1538dcd0ffe20043b1876710ae21fc2f886b10c7a193487f86df1be645b62c185bc969f2004432887e8c03116c01c83cb0e3e154c25c834d07c645443f142d9858245dc6fc9149048e37bc0278d83097245b2160c2a71b9a08c46f0839922ee37e402582470466092c6e18df5036a1c7c3ba9155068d09262f5829523122152123c2a71b9a08c46f091771bf206e40e885650ad637cc6fa82090e3e2d3a118d1771bf20a9c6e681b905b20b346c18ddb0462012c12381d1229215946f78df3097208245a642318582375c16c8d8322ee37e46b88035046245246f783cb0ab212e412483e30c02116c6fa856b0baa17fa300cd71046245246f791771bf20b646c1803509720b046eb80f91b86460c1608dd7036e1ef4300424981f21a4c0db914b0ff508c616c8d830582375c07c91771bf21a4c0db82310492370c6fa85cb0132084c3e087630fa20aa289ec5cb036a44f28bbd18722ed44e61389138a31322443e45187854e373416e82d50592360c6ed8dd7073245f60db834522fa1f7a8c2c39922e51d763ae87bd04251dbe3b7885ca2c7223c3d9513d8132116c89e8214a2b3076402f8d7aa29b1d8c3db48478a4e1dbc4234b4b8b9608420f1c5470052078c2a380290db604fc18447758c0208446b885cb049637d2300c099041d0d263da82db91221efa153c2a722c60a9c16d81b50ee90b6e5a58d8322b245246f782db1bf212e42ac914d1bb606e4300804b03a215942b58df31bea1b841a48de10582375c349917b0d661f34447887a8693360c25c85591bb60e4c38f86b710fa1d8c3f183488c032d2c6c19159229237bc16d8df9097218048b651838eba1e1408a42db9696360c8ac914d1bb60b2416d8dd71bc203e41c982a3230346043e6477584ae370a153c2a71bf21dd48bb517b81f20a8a3bad1591b761dd46f4917b1b8645346ed83930366097412d8df71af6160402f81db0f6646063ae87df068945fe3b387d2a2f745648a68ddb0eea37a41c98dbb054e37e42b781b3037245cc6b8804b03a145ce04c8345041e45568b587de8eeb36ec0d98b4b1b0645cc6fa82591b8645ec015804b00a635c46f780990aaa116c8aa80af1bae1dd48bec0f90eba1f34151517b854e37e42b7915922f306e40e8517785b637828bac6771bf52d2614d8b48a2e736ec1538df91bf615bc0d991590cee17e42e385d30baa37dc6e1858104ca35ec04e805f04261efc3af87b503b545c68b587748ae30f44029857107d545be1e8805322cf15c41f642a79b762d2c6c19159229a376c8a48def0796156401e84b9054e37cc370857b03ee459c35b916f0f661d743fd884907c6169431e85e50bfa37d28b7cddb03ee15ec3c6c1b303ad1dae3b5878ca2cf07dc2bd81b310f61d743d981d68c0315ac8ac8dfb0cee1802153cb4b1b0645648a48def09720a9c6eb81b90aca074402582c122ce18048b6cd711bde37d422d8bf6a2d7223c3de51698baa17e28b3cde11ae237bc3398df50e3e116c5ff42a783662d2c6c19159229a376c07c8693054e1f343ae87fb10f645246f783cb0ab200f425c86b307c21b7c37084091be637ec33e85c2969745640dc804f169637d42b581d0a2cb1ed444887cea2c7097c6f44b4b9696457e6b8817f1b292d2e8af8dc3009e45648a49159037237bc22d81d122b245346ed85651be62d2c0fb82571b75457e04c915ea2b345646f78571039a45823bcc82d0ef145861e883eca2bf172c0da82c705ba375c6fc869322bb08543e0876322b71f441525159847a35c41158dc3013208fc6fa85cb036a116c01c821522af1ef43ae9140a2ab00e41e582c70592360c6fc84b9015e0f8c8a9c77722a322043ff514da29237bc8a6802b009e360c15d82d51bae37e40db80f90d2612e48a7c11522961e128a6d1491bde06e40e882d305760b5416685490ad6360c6eb8df91bc237d407c84b9036e1a4c38f86b510f6452e3ae87cd055145260dc80530ae207428a3c857228b22043d551438aae00ec0e551418eea02ba89fc7631082149a89ec5ed22771ef44478852a27303646bd45fd8bfa14ac3005137836a017c0ec513587ae37ba899c77d226322843cf512f86220c4c520512d862a29aa895d093216a0e4c865512980b615ec0ec512786c2073409182e6a24b1a6c2b086bca2470e7c44388890fe52036438880c8b8b19ec2e1c5c50a52170a890c1f303ce36b27d1c1b3036206d47d1511f885e108426e4445888a19443279094888b4124325904a887f1114268843ea23b0f442b683eca2371ce43ab511989ee05ca88bc4f702e9445641885ad912e207a2d5c5ad0a3216aa889c8971061206e223845e8ee31dc440d44c7899a131c398511187fa11f2887c6d90e8a09d419e510d89f205d20bbc7310f4620e4454416d82ee13540b6510b8aea173c30b510983520682883c6450c8242da882c50909c21452881c49d0a2d440624e845ea1ff37dc6fa86431b9943f628484a721f143ee284849d21f313b428850f7836a084287ac1b1038d) (ReplayFast.packedGroup 6 0xdc04c85fd0ce619846f98df70aa2462243fc7ab110221fa8c4c5cf231208528ccc09d1bee09a46bd475d8b9602643ae8762a2b3360c0c08d94a27315ec2d4511f80be076a33bc211041e148400481da87db1c7c1a543eb8b9617ba175c67700a636ac0d882bf1bf2156c15e8d830076072c3d7882d10061eb4432878b0f56220442b87a7111e1ef415c8de100e206fc8cc8dbb22b207b46f9913905d60adc00a802701ea040c08a84b91bde0fb42b183eb223e46a62c2854687db14ac1f642eb80a636ac15f8df90ab60af46c1803b06420bac17685c30812447c8da519980e2463613182571bee46c46e15159857a360c0298dab03620afc6fc855b0076072c3d3888f0f6601c48c691590b0209746fb515980a636ac0d8825b22b146360298dab03624632160c63f05811ac620080288cef0af46c182bf1bf2014c6d581b10ab600ec0e587ad10ca01c415c8de10f1619dc36f82af0f5622046fd83b70662050c358887f8fc60d2a358c0531b5600ec35581168cef1a3c29d852d00a636ac0d8855b0076072c3d6886510fe1ac438f8dfb1bea19dc2fb513980a636ac2ad863d0cce19cc6fb8df50e3e46a2038c1bf00a636ac0d88dcd2272079c0ff8dbb1be60ba42c481e5003a01c40379199056e0af415f852d0d3a360c6fc84dd0076156c0e587070f5e17044168409223e200c8dacdef234b0f2c25c83e0a33337340298dab2272079c6dd82e9037e07fc6f9858903ca01ac6bd802103620acc15e82bf1b0637e401d855b2332370c0e582270f4e1eac2a3888f1102157c3de87e3234a37d28ccc1b1013a083c8c4c7c111021eac0e55139a27246d46e6913923320ba40df826f04d60cd46fb8de91bc2462431e90ff0c8e37cc6fd855f0c0146be3e088810f5607128d0c01d056d46666e6913905d206fc8dc91b7003a01c4037806b056e35ec15c852d0d3a378426e91a10f4e223c3de91ad1b8609ac8d78de90e0e46648c451b99b9a44e40298dab036216342c48df71be646bc15c86470aa2370c0e28de123121e9c6f4888f04ee1ef46bd91ad813a46b28dbd13905d206fc0f251b59b8646843d3888f0f7a46b404e91b39af609ec6fb91b18b9e43da8d7cdf31b9a44e4137826b1bee37a432382b91bc246268d083950f52462414a51ad80a6468c6d55139a272223c3d391a0831300dc6c181891ae146860298dab230e0afc6fc45f18ace014c6d5802b007e17c28c3c1b10ab6071289ccdbb037e014c6d581b1057a0ae415f8d831bc237e48c39139231b469c6e1514b9bee16042e7918ca273014c6d581b11bc200ec0e187ab1102215c2ad91390bae17548a591aaa273014c6d581b11b9a378401d81c30f5222443e491ad1ae203646bd80a5045244e412a82751bd237dc1ca82950c8e37cc2af91a0a35b014c6d581b11b9a00ec0e187ab11021f8c42b855b014608a411d8df50e3e46ac1398de9072a0d328d5cdf51bee43fc8d4c5c90bd544e689c8dcca30f014c6d581b11b9a360c01d81c30f5622043f18dbb234e461c6e145f9843217e28d3c7bd0f6608441078521001207628c3c337230d46960298dab03622d2c6e18337066a37a46f083950e3e0d1a8c2d1850f55468e0d8820ea34309c41148de9047237841ca8295232f18f42fb47638132014c6d5803703621e9c3b182130a36072a3b1c7a700a636ac01b81b10f821d8c3e891971b76072c0e1851d0ab607a46fc8ddb057e0a946eb51998c7a16f28cbc7a700a636ac01b91971be646648cd8dd6a33f1bf46ed519d8ac216fa8cdc5890376014c6d581b1039615242ab855b0aba37d46fc8def0d360f442a385f30b7a16fc376911f05f601bc0f251998f4e014c6d580370362072c28e82a4a32f1e9c0298dab006e46560d885510395464e03881e4a23b014488e471384f635ea385c70b09a61c4a426c881109946460da839522e5463e0c48d82a31b06d43d987bd03b2462e0048212a30f147c6f45177836a083a3afc7b50ebe1efc10751678f82453489b514f8b9e37da8a5c71f1be91d6e3ad800e969b1dcc6dd479b83660a923c4c78911021f8a3bac0f905511dce0d981d703aa160402f8df704ea35ea153c5750c8e1692123c66f1bf508c61e5855909720f8a029d1771bf2091c6ed82a70462013c6c191771bf2014c6f784b90056091c6ed82bb1bae06dc07c914e8ecf1e1435ac88f0f99147e1ca834485b305443b9879a846345dc6fc82471bb608c4153c693054d08c61238ddb04620a9e15d8dd684630a9c6c181b701f2452c8bb8df90462378416c8df50e3e154c1538d8310f61ad425c8def07a2459a16cc2a71b06091c6ed91771bf206e42b581d1046a0aec6e18dd7036a1a4c07c82a90eea1f4444087c0858317242ba85eb0a4e214c447883c854f091c1698dda848f08c46f091771bf20a9c6e6839905820b64123851f0ab237bc8a482351b8635c48b98de0848f0b648bb8df9054e37346fd824700a6013c6f78d8309722d346f9866f054e37348bb8df9048e013c6c180531bde12e45a68df3046237841e5802b05b215ac1cc876703de36ec2c485bf08120f843ffc7ff230b1d8c8c1c7e306892d361048767839a2d32300c58903ca16f403780710e021bbc26e4247858235c416c8247046a370c0da82311bc20a9c8c28dcc80db01b426e45f1a2c237ba16cc5f100a6)) (q (ReplayFast.packedGroup 6 0x98c1348dc31b7635ec2bd805f013a37cc10b85610cce1f0444087b703aa07a48cf85bc83af148c0388dd700a636ac0d885811b76095c1308dc31af602748ae4001800222443d487cf00e2375c0298dab03620a8c00281ca800337ec3da820f1be61bd433e856100a636ac0d885bd0b1236ec0ed800103ad083e3da820f1bea014c6d582131bb6075c01d82d71b05084e0298dab0362200c1018dc3235e2d2a107c5f103af014c6d581b103961e9c44787b30f7a08448c68dc31b76096c88f8d7a8313462c0ed40078312001c6e141898312014c6d5825904d637340f38dba800f06240298dab0362001c44087c1237e37340f38dbb04f209dc8e04007831201c46eb80531b5606c43d5884103ae084c12f82671b7637dc0f485cf0b02376c0038df90bf2083c6fa400783621a4c00381ca8bf3014c6d581b10e25084e0eb87d10f5606240298dab036237340fd81e71bb636ec13c82771bee35ec8dd87c50fde21741098df5235617e46fc871385ae450c6c145f980a636ac0d8871f228637841678d82842701c46eb80531b5606c41098df90d260d1e0e580050551084e0298dab0362083e2f881ca83af1f440388dd700a636ac0d8851d03ae1dd46c141d780a636ac2ad8df90aba44746f7418980a636ac0d881891b7609ac13c82771b8637dc6bd91bb0f8222043d59198831306246e180531b56466428c87a71af6223c13e914a800f001c293418984e637dc2c0878d23861eca038c20f1b760d1c3d3888f0f7a1ecc0388ddb00a636ac0c48dcd03f606c43b981d703aa370c290918a841f083c6f483470f4e223c3de80531b5606c4135827904ee47046e1420f868e1e9c44787bd00a636ac0c48dcd0362083c6b880d91af609ec1368df71b86173c109420f831237340388ddb072e014c6d581fb068e1e9c3d4888f11221ef43e48295041e370c8d983470f4e223c3de91ac841f083c0c481bf04de43fc19bc5d5014608ec114420f80a636ac0c48dcd041e370c1a387a7111e1ecc0388ddb03f62d341078dc304de014c6d581891b9a083c6e183470f5222443e480711bb60cdc6f4839703f60a5431e8df721fe191c2ea8df30abe17e21d8c58122e9083e0388ddb031237340298dab03f606c41d883470f4e223c3de91a7041e36ec04e87128763014c6d581b11bee173c10887c111021eac1a3c0711bb6014c6d581891b9a07ec8cc433780e2376c0298dab031237340fd81b1066e370c8cc87a7111e1ef48de80711bb6014c6d581891b9a07ec6e191990f4e223c0d88279234e36ea0c4c18904b2370c1a380531b56097c13287bf1b750d1e0c480711bb6014c6d581e904be36ea0c4d19b03110cd627a84dc831337a41a380711bb60ec40c482c30eb906260298dab068e37a41d8918f1bf2156c0c480710362360c173803b066a072c6e187a7111e1ef45a280711bb6014c6d581b103d236ec1308d7b013a083a8c7c0711bb60b143aecde107262eca1d8c2ab0311084e04c8212831337a48e281891bc2466c8c7418980e2376c0298dab03d236ec1018df30b1246841a381891bea1d74339855f0b7e13d4162870d07620a7a8d0c1bf0d3a0bf48d081e4a38b0d1c5a351c3911e1e9c8cc519b9b2a0eec6fd518f80e2376c1a38393178d1d8e26d81728ebb19cc2af85890b7906260298dab0aae01c46ed81b103d236ec1308d7b04ae370c2e5809d04261f0444087ab0396450c0c443478eba01c46ed80531b5606c41a3918f1b8519de2c2869d05f21ce437786dc868f01c46ed83470cee36ea1a3c0711bb6014c6d58de10362098412f8d7b1bd202741c9820f0f821ef4440888f0f561f7c3b1919b068e35c401d82451b0637d438f82cb1bf147066fb8d7b2377173c8dc519980a636ac0d891ba8ebb46643ae8dc28f7f35ec28cc05f03621efc0ec85190a4207142fd91b88f7f06c43d987b5111e22443d387bf038a146c8dc467780a636ac0f481b10cee223c3d391bb838a461c0e185571bf217c46fa475d80a636ac0d88243048237d43ae8d708fcb21943f251b9813a084a8dbc5810c29466e0388ddb00a636ac0d881cb038615440f48df3233636ea8ccc0711bb6014c6d581b1231f08bc1168df51ae2155c01b81cb0f4e223c3d98802a2eb06c40f481d69007014c6d582571b7607a43b946778f661ef433b421580a636ac0d8821487db14840ed407180a636ac8dc807085d7463c6f0407180e237d40298dab057e37e42ad82eb0362072c3d588810fc6200c6e1833507da3782401c7a7111e1ef40388df500a636ac0d88b4a8bf745ac3d34215a362466410741c9905a200a038c2eb00e20724121822f048a0cf46e18d71237e014c6d5803703621f0444087ab057e46ea0e4c2150baa01c40298dab0362095c12e825b1b7637dc6bd858100be45d42fd85490ad2157c6f78df3007e07b40e481d92313458c3d34215842a00ac6e182eb00e20ae419e9189236e1e9c44787bd237f014c6d581b104ce46f68a78210a36f014c6d581b1236e37cc2af85fb0a6616f437e91bb9bf2156c0e5518980a636ac0d886730cc237cc6fb91b70b9e1e9c44787bd042108568c480931b8601c40298dab036217f433986611be637dc2e782150f8222043d591b7237300ec15e8d82a36f014c8ca8daaa36b06c40e551899b86462405a8d70a313014c6d580710362) (q (ReplayFast.packedGroup 6 0x48960f38f38a44701ec0a85221896a041c25f521b8d7e137409a8bb291171ba4306921b1115487e0798dbf8ff21e0a6d7cdff1b5e07b46df48179142205a52cc7cd011e371c0a9c07b00fe29620a5c153098a052a90ecdc310d1486e32b886f90e221ba90cc4d509b61c32109c2ab0425485e7bc83951ee548563f8839ea42722843f888830f220e7c374820b02a14846254911084270c7c1095203a4062252907c37f221e48220bbc50d02ed48368f786e690131434404520b820e0532904c13d034d481e3a292058c521d628ecc5090e2a47623cfc79f113e06542828730868f0d1c3735203912e2212900c2ab23ff0ce4181c25706030c0426d8302a39b4734371417782ee06528fec36923f70d4c6fb51f9896a1aac25f51f786fe001a8fac135063e472a123c195048e0e7a8f9c2ab063e0b8a8f8c63f0e4147be2d688848ebb1424275875ca3db03cc14591eb86ee0ef28f4c4b507ae12ea8f3c8850dcd47960508028a3c7370c44148259142209426751e18da61b5c2a351dfa1fe0e7a3fbc7f90fed4776453881990e220628edc32902d947663988ddb0a29475e1c281a083a30aac1ab82e305c2048c0e851d586d20d4c1de451189d2128428851d386f60cec19e82b51ae14746251807d0001473e09e838703414736264841aa39704840b851c98da21c328e3c4cb0299471606981a2a3870f5c7bd51c189d2128c28951bf81a6069a8bac7f10fea228441c879f106e45d40ca51bd9082049c41d81950f4b1fe43d251b3855646be368837b060946b641991ab91121e528d3c5e521e5468e36786cb0a8d1e8e45087a2a33f1fd441c88370a2921f6440887ca21304c41c09108a3370e040d051998702072a8c9c37903412d1e5a3879ea31f0e143a24f559eaa0e6479e518d907220da8c5c38d230b18a43a1409188021372047c08f0022024230fc5b50c3d46063018656a29f1b343a3914ea2eb131428a51698706459631c8744a2bf02dc078515d861a1c42317c62f0c6a151a8adc07d0831456635c86bb0a8d453e314873ca2970aac19c511f89f205c288ec50d22392d1e450882e8f4714343d147cd8f9a2d1a1b8c37110b9447628a882f11421e8e3cf889f0f452d1627c86fc9007143440147cd8f9a2d14889c2ab06f60cea3d5c4e7096a1eaa87fc83710721fd26fcc3691bef0aac19d4df589ea16ec3884de9825e04cc0144ddb905e370e450889e9b771b4409e8d8385560c841824d7b905e44126b8c2270a8d2d361be885d827a0682420c4ed0a292026398889f11421fc41cd480384221ecc44a84c3112e20c428a4119823e046401447d38e261c8a3e7c89711291f361ab8b468f93207c44b88088f7f222441047bd896a138425f87b7a22a44123d9c50d0e2a08443988895112e228a3d5c4bf029e1e4e40f88970f251e8e0ca84cd0e611e661c1873e8eeb1b343a4877386da1cfa3afc13102e11d7639185150e27444c44a461f8d9a16bc2a3861f0e791bf609a81708d2b0aac18245f9818203c22f8c8390f45148e37382eb906e20e444642478f3e22843f84213826a1b6418242118e2a1c8a0e8c56503a1072e09881a0838f00fc0e340fd862613cc0a8400b8b22163c26e40078db21cfa002c1bb0b22464a000c0011b9a01c46eb80531b5606c40058dbb000a37cc0ff91990f4e223c3de87cd000e0aa400680f9234617c46c14007800237340298dab000a37cc0ff91990f5222443e487a7111e1f343de800b1b76001c6f480711bae06c429282111b8609bc1368df71af6191c06c82951ae20e548bd82ea800b014c6d581b10a4600142a48563039600fc6f740058a4603f46ed82471b06084c00245f19b8609b46bd80d922bd00160388dd700a636ac0d885f9055200140e5855b0be117e60388dd70d2617c616b8df8842700046e680071bd2084c6f083952301091e291800b1b7603f46ed858900a636ac0d8803b2286072c6fa855b1bf21bf412385bc8a47001c6f480011b9a084c6f0839523090fb610e854681fb001c6f480011b9a084c6f083950b2a01c46eb80531b5606c40fd91990f4e1ea444788910f9a1f64152917b05460c5c18c86950d2603f427986e3029a0d1e446823790721e62109c0011b9a01c46eb80531b5606c41098ddb03f646643d3888f0f9a45ec8ac400b800237340298dab03ce01c46eb81b123321e9c44787b30f9a075400582a2842701c46eb80531b5606c41678d83007603e41688df90ab61a4c0e582a90d6a1e9a107c55f0b79075e2b085bc831306f40518237045100060388dd7000237e434980531b56156c0d8820f1b8606246dd826103ae35ec04e82170f8222043d587d1068d06261078dc300e2375c0008df90d26014c6d581b1054a1f4c43287b90f86084c6bd82691bee173c2c081888427027402f83ed042d083e0388dd7000237e434980531b5606c412d825704ba35ec6dd8df700be1604152916503b500060298dab041e00042a485570aa237d46f986730426085611791688427083c00080711bae014c6d58dc3042a1f04440851d0362456a107c0531b5606c429081d71b76083c6fb825d04d2370c6bd805f013a1d7c0ed420f80a636ac0d881d71b7614840388dd70b9e370c12d8d7b00be076c3da88910f9e149415241d784ae098c8a78dc2800300042b980531b5606c40eb8df704ba) (ReplayFast.packedGroup 6 0x12ea941c82f2262064a93fd131033149e62d68831249549be25e85ad24bb20c428947718ee221ca927c137005149361b1923d8d8648be38a850ca413179432a51e78b2a1c3a8e0c2ad020946ee2b683e8a37347bc25d47ab89ce1aac25f87ab0b5a13348f351a1888e11b28cfc50308d9464e2a890f4a2f71aac2899115097d45d609b8104a2e71da4403514380e2014c170512d8dd2103441251298ac60fa23c9c7930299440e88186e29dcf2f945f48bdd0bfa179477351218bca194a887c75b0f090bae1758512a207132420b4dd7a262374641785129b57111c2354b4585560c021fac09507ea2d125a5c179248d2d163b0877694b30ff421d48a18d421c8244bc13f1123019c26e488f8bca1962444c6a10bb61c82443c1390051187e3a3861e8a17142c93748818a12440a420c4f9108121e6284919e90ef14248ba4871836a45ca433c37b221d219628491c0838f15740e3485f836646e242ac311225921460f89120908b06dc8bd484383f244a241fc1b516951cc60d89142832f143c0cb41d583660752152c1b705490aa60db82a8854706dc15141d9836607620edc1b303b5085e0da821687bf0f2c1ef43e187960f821f1c3cb07c507160d881c488db142c23644bf896a12fa25dc4b50975145e28485168a1b143439841938a1e064a0ccc50f03311cce28687328e5f143439747378a1a1cda239c50b08e511c6285847088d7142c235446f8a1611ba0e1c1b103851d8644087608fb722043ed479d91221e723fec8910ff91f8644887e08f0f22443c347a991221ea241ec89110a9204e43888128f0321c43c044cf9112133a416c889110d1db644b876c9023225c40848279142209a283c8a10a0d1fbe3f7886690571fbc42848058fde20121fdc82d07f51f7643287dc8f1721943c5480f911e203a3adc88f0eb520a6447885e8d2f21e434b482790ee1a5a293c8430a4d203e41e8526900f2114293479d907e149a283c8290a0d1db64158506899f209c267444f901e113a1fdc80707f505f63ce817c801f1db400747658eca003a3b0c761001d14462848510832b143c0ca4a5789da144e2848512839706a40e547358a1a1cd244ac4f9247920de0d5919290430c9c5a2458f8b1e4682118c03d0461207e0da91ba87cb0f441f241e5837607921f3c3d107cd0fa61e883e8880f0f4c2034229837a08a2405c0711bad0ade0df82b68ff30df4904479583560dc2369c6d30d3d0cde0de83368f0700a408c812f02dd0d1e36183468a2b13d42dd870e830349e492e8a570f9a01ec5f184ed0f2a2ecc41b8be1220a20c441988971112207c405851517b6023c2518181249a208228acbb30da213d42dd85150e2106065f487cd0f06493c10482030ff219d43408dd11b16368c38f91491b92372c0c084b91b011fe60298daa8f0712d493f84be8a2b2f8c52b84ed0a122fa428a883b0ff21e0c4188897112a207c3a38beb0e2a2ecc36884f50b761c3c5f086a1096a12ec39083d5107229642408491245e10ea52cca57176601ec07980ed041202dc52c8ad9247f04f41c381a694b3063c06081af17be12a47c3483988b62f7241bca570f9a2ecc368807b17c62f9414f90fd0522129c41d87f90f0603c441b84f514b21c446ea843720d520de5f18a5717ca43f441d87f90f0620cc444880b106e20e443984a70f9a0a4414f807b011e48fc6e64a598eaa02dc52c8ad924cb0e2c9044a59816e03045ef83fd0c7211fa3caca570f9a01ec5f18a590f2a377c04784f50b764a04388479597c6296452b87cd00f613b4284874717d22fac28a883311121e540a88125099a47645d986d106c649941824a5994ae1f3403d84ed17ca0a7c87e8291094e20cc52c90471b8e222427a84250f2a054409284dd25031b445d9527f820e49f65e384b506ae0aac17186a1249a12ea848c2af0a8d1806848860109723ffc84481eb22923f1293dc3d7083149e693a925ca4ef126c2f290e8a4eb0c845d9527382a249c603d87cca4df064c281846ca4db111c22e50f989da14240a891ad21f149ae276910505b30b6441d5269a3c61b9a933c041010d49763e68a5717ce2f8c5f48be109da441441b883310722224446879524b949961558bc6a4c7158435e92618a6a16f292fc357178d497618a86ab0dce1334911525b87fa137292cc7290e2a1d5439185bb0d421c3a92bc42709b949561488656902b20e440a482189c612d44058821083a12ec2ca86a10e15494e2b285bea4a31b343a38798a49f138c20e924d87ae2f728d9c32d026a46ca919c13502e52106366832d0c3f1c3438886b90c3d02062848841106e20cc41c8889111a1e54279831501021684919524b8a121452924c2131765491e287812703294916444880aa48746b40a55233a466054244fc8a10a1a227c39847d191021f42920c2eb0dd11cb63968656a47f2f9414884a717b612c4274807f0b3e106c078865707de447605b860308fd05de88e84c5098605da91ec6d1064e1c4291dc32d0e1548e61c58006a46f02a423044bd896a12f291ac37b210d091e2878246a4671334374523186220e7a917c3fd17bd21b632c8887111221b2916c0c117bd48ae388858709b948a6366870ca4270f5c20b479f86ca1b0c188850f024e13cc909879e8ed3003c416876884270dfc10951bd8a1e46f2913c127029d)))) (q (q (ReplayFast.packedGroup 6 0x20d44378831094e10240c092fb25c22f143ba8bb0a5f71a8438589370f9a1c7c03d90b5086e379a82fd05f17794bbe9788bf8a0bf060493e9105094e20bc418913120be4bbc97485ad097e051c08484bb007a0f2c3e7881125f3249c97bd2f1176d4bd64b092f398024bc62f287270e421414280819308c20d1404a80bd25894bbe253818125d74bac3e652ed83562b8a975c07b21f2049c974c1ab15a94a3e0d58ae6a0bf441441991ab030249f4939905e97fb129c882882f226220d4437883110222ff42f2928f0cb12f9603a814917c94b9e1f783fd2576301a972c22706794b8e06080eca0bf1a841dd83b30c7a1f34148807b03562b54093814d020e12e417385fd176e45242f2905ea5c31c5496b52d986e61cfa96bc7cf0b5a12ec25f87230e4200f41a285e50bc61f8c8a883dea5230dbc1df527da4fa29742768c0aa4fb139c2708a5ea4e70c3493e8a5d181643f40d5883315be46ac0939272a4fb49f418e9291111a46348828bbca5230c3418e87cd0b3a1bac3558bc2a51f038c06e92db08c149f6186832b182e298c60781ab15c649e6093927124d549d603d926aa4bf46d4924c8050f6118ce83084b91dad18b6319862d0a8d2fae2b483e897d303049484815902a22a25f3d28f03252f8e89f87e297c304cc0454bdf818239ca5eec3fd08ed2f6e28084608d971b2c34f4bc789a6136c0b74bb3809a0f9a56cc4db02e1060696b81808fb3138424a83d724dd1e1e93c84be8c03069c18bc0c7019a00a20c0c3170c022f6c5f18be109c22fa45ee849507ae144c41885ad030212ea1ecc3f1257106060c086ab17be2f9a18bc18103522f8c5f084e10c022f6c8828833105a49142518be917662f9c35591cd250e0f648bd84b50a122b645f5840b0302050c5e38833105a20bc373882502560c5c08687870fb12fae419882d0dc62f1e5f58bc6a39b01fc2d091cca45b1d1c36687108c3f1b3430f4bb397c62f843008bdb24ea138488288310b5a49f45d94beb83021b0c9248beaa3831b3439e518180ea0c340b64ee7856a1a7a41cc0b701ba460423f4601830204840c08be30c0213dc41c91f517652f7e4108bb2910f3e1c78b81ed1dfd20e60c0888717c22f7424e8be9010a01d427b84e1035205942898ad9105e20c441d9131102e1f3c6df8ee7245a2f9c355928707aa497c21d84a917be111c060846d01da132c41c91c0a4bf16dc8bc925f25030b7c89282e6a45b1384289883b1b7e20c43e785ad030201d427b85bb250237d438787470d422fac25d871507aa1c8421d8839095248b40764be597ca12f296ac81910694a3e265846ca43712146d5488783022f845f4928f0242060427b84e12436120496c8be7110e144a90dc18109ee05bc26c84e1088616ec5f386ab030213dc0b6816f061a136490d843d0dce0f548dc52c982424b52947c18109ee13840d48ad917ba1274289882f1066205c41692d7110e2f9c355928707aa3b9c21e8441095216545ef86e30182111c264846c9dcf0ff4916928e910f20c42d681810b760cb44434be587aa1102300cbe317c213845f284a70c023b9c5f3851310622fa435592c89dcf2f8c5f284a7030213dc2708be90a2620c441a88110f9e21bc96b8bdd0bca24dc77389398e4e1c841a1850108c224d6054818c8f0704cc3c1460197c62f845f284a70c022f9c2708513106620b441887cf030213dc49c893517d21d64355928717ba17f42f283db21d21c8439384af0e2e1c641fe834524361f8c3718597227d4b7e30692dd88e211bc26592db8a06064a300cbe317ca129c2708513106a21bc41887cf030213dc5f48bdd0bfa179449b8ee70e421c545f586cd0c02056426e87cd053e109414890648c032f8c5f284a709c2144c41885ad030213dc41a886f17d22f742f289371dce12ec1ea860108824b2e1fe84ae9dcf0604350832d259524de2ca865905221f32300cbe517d22f742f285fd17c613842538513106216b496b8ee721d22f8c27081810c021be437a8887910e4462300cbe317ca129c0008181126e0cb427b92cb223216e42d987cd053e04d409981e5052218040fa8ff8a5b31aac27081810a2645ec4198107105a05bc0b684d9061a486c37352d78242060296ac32d02d94b4e26b847ea53701f494d52d187160682967c7690b2e201a966c04d07d14b2640885ad0f9e4b2294bc4a9252d1e4e3c984bea38f107420d84b9238d4b2625f925f020e4b22965c70b0e1e1b343aa52c9831a2f7405485e5258f11842808720910f13d426c84db0882221c38752c58fca1d92961c4cb02a14b06055875aa57f1b641c58744a57b132437352af8e2a1b0c95752bb824e4ae6060850aa56f0e3439f52b590321e82048c069012148863509220a5671c5439752b1899a1b9a957c60d0e5d4ab6281845ea5571b54157869ea553140439752a78a0a1432952c225067920f62e4854b0b4e17b441e884aa547206423752a18e2a1b0c39751c18326141439047c9883a1f2425d41398272470294fc5e30e414a763f08344a53713b42cd841d0836132c264814d09721b8a94cc6c30a194a5e1fe8478a52b0f5c943528f87de0ff494748878d42221a949c6c323b14a461f8846ca51f46845ef528d808e0f9a443c3d5097504fe09f8886a51722a42f88198a51320bc92552878d564a168829115a22a) (ReplayFast.packedGroup 6 0xd4c93e800703a22ed403e9105106646ac093814d0212042c253857d106a21bc41d8dbf248a249c4948ae1077e0a2c3e6859f07eb223c1fa4ae18302001c27d83bb0e021f342cf8291011e373a1ecc12707b22f344b1c3770c721d0a4abc6d10e924b624a6c4db034d074693e818103a2253452e8a65220a1aac41788311066370c3e7882d17fa299c5298a5506e647ea4a6c007129a2fbc4a7c0810f9925360c0800703564414419882d248a46ac4a7894d15b5253e253929a83a30604003927d03a224ee52988b7a3fa2952316c1dd005107460c0862d12ae074444cd1fd179d07460c081ab220a20c441985ad248a46ac25381d125da2b6c19286d100fa226425d83d715b90fd603e859f052249e420d80f107ea03ca0e8c1810c7a07443a78bd50fcf0c741ae88b483a3441441888332356049c253883b1b7e49143e78811105e44c40c083250da207445ec8bc917ae24c449688b683a31b440c08325220a20c441991ab094e49143e78811105e44c44a781810da20c9409384a7220a20ec6df88332356491441887cf0b5a074403e926b029a226408584bb07ae1f9c1a2821117fd07460c086d1064a24ec5f892e10d420744387495783022eec4ab92e892c32f8c1a24957824e060487e882f1782129c2be84b5106646ac92288310f9e20446e191310a12255c35f8825079a2f0c4938bc5176a1c5403e83f30e5e49ac0a686050216042497b86a70d5e471c293859f0fba0c624abc12721fa20ec6df88332356491441887cf102220bc89884a7129e2f0c4938929176a22de38a807d24d6053444c810b02124bc439183450fcf1f8c3f387db0ef222da4a7c12717e630944b1896100fa0534085810925e6226635091e7238d18b60c0862d06e622641ae8df717a922de93c831891330dcc36c863d0e920c94388870d0e86160c8ce462d83022f0425390fd105e44c440b86cd0e9215f4386871125d2049c2b087750d9a1d245e48933125e0f6435c8bcd0c5a1cf22bec30d25d5001e00384f524fa06042be8a5f1816306460b81ab0d562b8409388988afb060493e9273000e13d4204857d116e29745328a6714c64414355871512ad22de93e8007030249cc2be81ab09ea1354269894f20be22dc4aac695179d22de87e8833105a20c43e7882f1b8606040d588b709ea060434a8bd70d56255234ac4d509a61a5282fcbd50d2b0da434a4957a5ae20c24a7c18121fa20bc41888331b861f3c4168bbb1782253c45bcae5251e22ce3558bfc8afb13d42048957116622dc52e8a6514c644143559287094e20cc41a917b105a21bc01e857c92af060427a84d509a6417c1b9830525f2255c4a6c4a7024e253282fcbbb030213d45e092e9129f049c253910510621f3c408882f22622f0c49389290d564a1c8bd803d02124bda003c18124fa49cc003894e97cb1d24914494f86ba2eec5e782ab129e0da43bb494f85560d741d5833a929b1f3403d831521f1001e0c08007126f0d745e18df917ad22d61b4879385561dde8ff83be800f060493e927308121ddc52f91051062294c3c988b5126e0dcc00348b58d421aac8e48a628f2710245299105106216b42538793097612fc45a8937a5c2299a45ac03d106a21bc419882d116e22cc0c0874914c615f63e682910b3a195c37186590b9215f436085e50bc621ae40381c907bd1e4e45a86a10d56298c368870f03a229523bbc18124fa49cc82f877703562b844a6894f24e24b9c3c947bf84d211da3c9c1270f26042408587bf097621ac60b8899846e1f32435c40903021b4496c8c1b113224dc970886a929f06041d58181111b0d746fb8bd0846f01ec97a8315111a08dc0a84899a5c21dfa3dfc94f1296207441187bf2262204c44c92ee929b253435086ab182e1b4438781d117a11dde82f818124fa49cc88284a7105e20c4419883b106a370c2d687cf105a36fc4378be50eee12ec25f803d126e25549768bfd12ae4a3a5fec7150d861c84371863f0e5d255e0c0835d06e64bf24aad105106216b425f8109097600f41e587cd024e441441d8dbf10621f3c408882f2262129c03d914124d524de20486d10e2224dc3e685e50bc649e48a983de8eef49f493986a10d561ddc8e492ec8eef441441a886f107636fc41991ab094e49f4939835d25f61aac4aa8957024e1a8431e87cd052201ec078814d017202f4083810b021212e43b082e70eee452493c85fd17f92f9682f818107660eac5f292fd830206ac6fb8ad6a5eb0c542ce86eaa4f30a4403d80f101e602540574be583020eec1d99105107636fc41887cf0b5a20444179131094e417c93e927325ea2f9425d84bf079600f4084927902921f348a0c12705220c5407880f312aa02e405e92f10eb6450296dc0c125b611ba5f2c127220a20cc8d586a10d564bfc5f292fd02994bfe3508127220a20cc8d5814f25fb041c17192f985562f5297ac127220a20d443788310f9e16b4408882f2262129c20481810e924be425d84bf25c20f2c01e810925e94be636886a10e1e1f3449b829100f61c7c6e4843720a1417e82f8bbca5cf127c5fc505f83024ba488288310f9e16b4408882f2262129c82f818124fa49cc093835d25fa4b9c25d84bf079600f408492f8a5cf1aac5e04bfd8bca436a5f2c4a7220a20bc898881725ce049c41885ad17ca16545fe52fda20a)) (q (ReplayFast.packedGroup 6 0x1c54235539d8cde083a9cdc43701150a963f187d105494e669bf90f6a72f10c404741e18a6e0784014539580ca021a9c9c58903c94e46032806105054e3e05880288c5b086c316538d8f82160402f938ba29a076a2fdc81f0bf646d289ec55522794e262c4938780ca07929c2c5cb042d44ee89d881ea453173c91453838b9217b29c0c46922154dfe3e187e5068912ae20484aaa6fb46249b44ceb89d233aa9bdc36515d14de60108546a6ef1c540bb537580b64d829b9c09d042d4dc60b281aea6df173c10b536d8c8e4dae2ba85a6a6d3017c9b0536796ce2b0c9b2c36516f14d8e8b591b0a6c316040ec535f8c7a4cda9aec40909594d6e3f780c10c2d4d663da82db107d4d5e2708512a6ab20ac3dd535380c203529a8c5fb042d4d3e27c8710a69b07fc1028dc6a69713d427c808ca5ef055c97b5349806243d29a3c55726864d168a385eca62315d42a89311268700dc87a5341885a15c299fc1ad03194cf606084911bae065a99dc3f1091611b299cc0d30ff14cde2e985f6a66b032405352e389124b8a384c55f0ace1c22999c4e90a250b062a582c0968f13042658513168e0652235c48f0c1a423c39784c30992144c96a846aa11f229c4548819231a11ac26085128f371a4c3cd43e9808e158c21883e8a11b423c823864d21193e4e7cc8f470c9a3e4a998c2b705c94cbe9978fc71f5e07d46d6532fa65e07a41008dbca65f37740f59000a63b21bc41a4db39b6607fc0f9820b1b4136ce98e820503da36ca98ed31d1b454cb66cb8f1903d63c02995c2e702020ada994c65b041d4c9e00f802123c14c962b591789c2b00ec01f80371c294c8e3f1914523694c866df883aa63f03640738dd703254c760fc8fa4a48313ac2ce924124954c6e2c286dc954f12742538aa6a63313ac92553178936144a067c0cf019200a298ac0dd1cf54bc6256910f8d1a11d434244ff805e491c0cc84ff02f605e402c84cf022a0f3488752eba5d620c240ac4470c1a118440a872ea3c7037474b44fd8e2a1b9c8f1872e86f31d2c1bc83c287f7128c978405d89fa111c2248825100e01741fd531389da492a988c5a7261f20ac3d8530d89aa1364220530b8aa243d48c481d8a61309d40d35249a4920f7a983c1370341148e291924aa60b11d42575303890a4c06223846ea5ff086419c524f8276493a97ec36b07854836355920ca51f0d44947520da41a12ea97dc3770e854be63618c8ca5ef03fc0a052ef89d64bba979c05122c14bc603e90f89bb7376c28952ef89ca13cc55645878b0e161426e52eda5da11e2557caaf09da3532976c27d08ed4bae4088460a5d306d40e351ffa3fe144a973d1ad24954b861eb84bca4d31c54934850c85d70bac37352d98d8629ea96bc6c319014a6e04e9176a51f0dac942c219067949f61108546a4f338146ba80e31cd149ce2538516a4e31dbc2f65229a2d6085a911c3250da225528ffc89f105d472635586e6a2831b3439f505f8c061d02007c805001d305e03d80f097ff02940144bf18ab245ca5f7c0d308fd298e1a786d1064a1a54155870f05c60b84027856522f1226636c91848eef0c5491143d980ca499a0e8c04722c1001e93e800703020f643bb8bf103a2297452f8a6514c6299c35587150eba29541a18df883a306040e881810356226460b8ad69133060444c818117de47f45eb4bef896a049c2848181220a20bc41888330f9e20b45ff86ab250e305c5f78bd8982f47f40c04bef8d86084441286e70dc60d1418a854f0af22fba606c56f0d792ffe8fe8bd497e3294c5de818125d21ddc1ec927d000e2eec5e18127096a1424882882f106220cc6e18bc10f9e20b43559287178a1b0c38a872f0422209437386e30afe0d1418a854f17df102c530c5a7109a1f8a3bbc3d90302001c3bb81810db20dcc530837306ba37dc5e94a618e9646123bbcbef14c21d2c3bb8a5497df4ba45f78c1515c22f425f7cbef181a2b845e74bef824e1f3403d926b062a2f02570c74b0eef0db41fac6290e810f660c0800707b229843a68a53064a0fd452a457d80fe03c21ecc181000e0f642be8325111a1d3414d836f0eed255e3a6832507e924ee41d8dbf01e122368fe8bd28afb060449d8181177e2ed43a684a30afa2ec40c083f586a622321ecc181000e0fd41ec49558e9a37d21fac6d1064a47f41fa874d17a50f660c083d925d1202e19583be87b32eec1ec818124fa001c405893b982a2f44447c74d06a60cac446c29b09f5202e27a800703022efc3a685bb101612041958df50e16135c350843b07aa4a12405c5bb03021d3427a857d0a2637d438588311076135c35085ad0f9e36fc25d83d5088210ec03a84a917862f145dc8bb70e2a0304390845b01d913ee1b583be87b306044ab8181000e13ec97481810eea0f645e7477786ba0efa1ecc1810eea0f645e484a317a10f660c087750e921b345e48bd1220a20bc898881707b113ee3a487750d9a0cac1facdf517a5001e003818103a22ef2150c2ab0e9e1dda0e8c36f1119001e0c0893b0302001c0e884fb24fa223c1928955064a06ac26a84d30c7a129c1fa8adb00fa0dbc18282a1011e12cc40543f5a20a20d4437883b1b7e20cc8d59245024e1a545e4807d029a042c0848bd71792129c498892d0f9a167c14883f4911f2eec0c092e9176206045e1836b0302) (q (ReplayFast.packedGroup 6 0x1aac8bd86970dce0f2c1ed80071a020a748e387e114d1471e186874b06ee0efa680c4eb249620cc41686ab0dce0c3434b83db079612d4003829d05421f844ceca310f1229ea3f0c4eb249620cc41686e30dce20c43e78509062a051c26785790b4e212442587e1068a1d7410887170e32267440742a18e960db41df4137854204dc5c281cb188a0df464c4b85824206a4098819f06ba0ca48e1933f0ebe01840208a9789ee022a09bc2a1026e340c54b8b8519de01f46808d0f89d6125428988332356491459a83d7238e106437084cb21f12e161508137188a0a8409b8d01054204dc68686df054204dc3ac86ab027a340c2758a9724961a5c41983d5093a20b45c286e70dca1afc26686c30b2a43e4687807507161d0c21f9305034d04de09b879518f520de41b81a0826f1e5409b8c72906f068c050908c826f1e5409b8c848d2b26244c68028826f13ac3ca81ab249620c42d691f9020e1a5409d813706ba06344c4898d177e50149c74695905e370c3ca81ab034220dc1b1923d190d0a8615086951a192c6622092cb087d1a5634a82a11a062c6436f8759188a50fc6878d01287a050c3c4c71509d6142492586970eba20c41ee85ad222a47e40bc83450f120432a1fd1f719311a561508a971a1a0a846818695287b1aac680542b86c2060234ad0fb10663114416942b0d2a343aa15c4eb0d861b9c5c2c31517091a569f08c9885431a5415051db89ee47d28e1c1ad0242476a6a5c6d906e604d419181ad267e05b40b888b589ee50aa34ac1ad0dbe04841ae8329267e05b456c88b5026a47d427b8695176650ac1b9874f0966470c6a58d1d093250b61eb90d2a857010490fc30923db019404548b586ba048499f81ad06521b7c45a874f078e0a2c63d812102da01d405484eb249620ec24e921e916b50a445a8cd2a22b1f3c2d684e50d5612eca16876c966b12541eb91150a2522d6275835d02424cfc0d6832902da01d4054924b107636fc24e91ec854322d41508a3a96631b0c29142a1966a0a84279924b106620b48d58acf062a13cc3bb84cd0dce1aac59848b5a85631ec18e835d0dbe50f43a788b519a550f69f08cd2a87711ec23f83fd096550e62b39437a66e1d12a1acdc3247950c614b83bea85750ac1ae9431286a1b7c3a79433151150d69f08a88a863049c275924b106646ac1ae86df28621d3ca179433863a22d2a18c4eb249620cc8d593e1285f1ddc5b9542d88a21c82a15c4eb249620cc8d58a75024e1ddc5af542986da0d4c19e81ad02420ca456c83bd04ba1d12150cc8519ba0c741ae86df27c20da41505427893a144aa12c1b905bd470e6658ca9092a470aa11d1bd0a195086913941fa35a4c4aa01cbb328060f9a9bdd37b161d507614687cca8371e74430486d90da1ba2a0bd1311b86505aa0cc6c306ca0e7c12387f10a0a227aa0bc365282b4a642829246a82703bc3be9411a262370c0cb85052531503e1bd8b44a81b13cc18986e8a817116c82e5203a4061c82a04c38306b1501e3618c4a86b30d64942540581660d84a01c123031950061e984dca37313948dc53ff8cf619d4836478389aa1e0a845d08b213a116c71f53fd84b2095c18453fb85624fda9fcc52b0a6617029fbc12f02092b662698ad8a7eb07840f253f3837e06ec18353f1888610f49f7c56322c14fb6030804101151e661c192070f31222e1468b5c8edb12d43b64771a6021dc432b46eb8d86222a293d17f0a4d1b9637284c30dd54fae3158bdca37346e437553e985ce0b7c34d82b6a7cf032c23f53e591b6237c01448fb91f623f401453e38266020c0b74225844a086405a534d8702068a3d9c6c306ca1eca97ac4eb0a2620c43e788110d5645ec0838938a11b04ec07f8028888b111484644fd8d8613f23bbc4f30eed4a562749294a50f13cc97a48418e8e21020f0c1bb03c12abe101934c904f4bbc557469789c24a1a25bc4b7104d113e25b8696879f0f3c22753298b064ca297bc06325ed1a5618e8694a7c30dfc9ea52d1827a4b420e3c1b1038d49be270926e8da70acc36953df8e2a0d940bb53dd8a2212849edc83527b321bc32c53d78e960efa9eac3571bed1d7e0d4875ea7a70b9c16f869b0d79204e24e846510264d5a9e8c44726754f2e1e984f921c71b3426e4f559eaa0e4c1ca8f3892bf257c870c93f0bca254a80cc3290779208609088209f63228c3e78720902b121c40a4db386b60f1a6d7cdb31b5e07e41028fb097cb0cbc27c8be49fd31c544e64dff824206326ded0e120c6190c8714db39bfe40640f58fe890a336cc9e588511f5e07f46de53cf852e4a429e6c4cd03294bae242844725d64d5a409c81310694f2e6d98dcf1f7e07ac7fd53c989f20f4c368813509b94f1e09e8308a78b27641eb89da941f28144fc83d7141d47063a391c0a7874cdc39e5209893e482252cc4a914b145ee275917aa783375c0cc51bd8a0a46f29dfc1ad000d4ef61b58336a777004400d80b4a77301349dbc56922c11896679849919d9188e31286230a8d4ed60df81bd067d210e01f90f4836706cc42153b390f20e7a992c04b26494ec62b293af809645e29d6c69305514e9e9d391b483ab46240ea53ab8aca4ea60229178a74f1e9c35a82a8a74b19cc14f5379843a086c0f0937903c94e8e3ef916b107d4e862c4939ca73f16340f2446b888e) (ReplayFast.packedGroup 6 0x2e3629985f694bf0e440c78080912f367c98a8f4a8ee701f403d8b8c888b0da41dcd20123a90ed614b943c8767134c26a8304875f018404343ad8e2a3ec21d5c56f047a4eba1b6d44b0722063c04085e506da0ebc1d583b9075a0e9c1da8ebd21e6431483c90cf0bfa0ecc12582351cb6464481f43b3a18a3bbc52f8ff087570ebc1c8818f01021794a2583ab06ba0ecc17384450b1f08fc2fe43b386ba0efc17383b3088b43cc44b909c87671b7c2b585f7266e14cc107909f06de515a1d5c3af06da0e440c780810bca512c1d983ab077611143b991fd28ae163a44bc6ab27ce2ab23b9c391031e02042f2836d075e0ecc1dd944b07561114a2d858fa136412c35582911741111636f874f0bfa50242fe86df0e9e0b9c17182350ad64cdc3a2858f05010ebe1b6835d075e0e9c18e82bf112d0ebe36f835d28960be41c8818f010217941d7909d088a47f4a2b44458dbe0be43508772875f1b7c1ae944b05f20db41c8818f010217943a783ab077611149f0833b224a515c1d744458722512c0c7808106da1b7c3a783bb05f21794931945b075f11141d7851f8c7212ba1d7d04b212a191c84c436d8722063c04085e528960db49eb8ebd1f423af49eb8f9b075e06341d483b71d7a4f5c2fe93b90496147a75ec6ab063a31c228fcf711eee3c1c75e8f831e9200ec2ae93230a3d4f5e36f82f91f3a0afc18e835d0752225e19d8c3086db0e440c780810bca512c1b6835d28bd0db6a2586df0e9e225c9eb835306da063419e83bd014608b405a804b05cd4f5ea258391031e02042f286df0e9e225c9eb8a871f361aac7ae93e7862a2e829ebc5fd06be0634a2e91ea912f1b7ca25874f0722063c04085e506ba063417c93d7112e0db419d833d077a4494116944304ba01043a284d316324f9a44bc6df0e9e2a1c36f82f90bca4f9c7ae8ebb02923664020849f1f1210d4a2886d9112e021aa2cc041289f08b4a2153e78966513a9ebc56d248f01348b042f9a8aa4f9a17bc2f905ee137252fc03b068a1f8c8a294588ee7179484e8773077e0a5c9eb8a5e8ee70d8c3b9837318611dce92385050e421dcc66c5247a48e224c390871519b1491e8988dc3248e48f455c509fa09a427c3239096a8bf0f1c0c6945d1f393ec67d8923ca8bb09142fe545ba7ae2a1aa2cc2910385515ea288a72a8ab14b429d85f6a8a70a5c1de5451862a2d72a27c49f1f11513636c8744a8970e440c7863d0101512614d83c6a88f12142895445a4061b9aa21c0a3016950d63bb8ba0a7cf159c35e4347880a11fa040c081068e2bcc8fe8b06a5830864142434781020d1c53991fd150d471e10c8280a37316841eb91b8868f02041a38c7f23fa335a1a3c081026e4b041a386ab18e247f46644347a38e30c41ae831d27ce049c5b884f319b20d1c3bb53e785420a745e851c7a3fa471a960c08125824f5e18a8b70a5830c5404091fd16b9471e9478bbca25b4f9c23e8d2b81a200a2687c52d056d2c96342862b095929861b687408fc31aac542478980fa30a23b9d43511250a861b993d68103020409b41458be6151a040c081028a2bc48fe8b04828b1dcc04082a10f1247f451984eb249620cc416882f0d8612d42848aff0fb2343c0a2814922591e2657691c714610a861508899164a471c51f42a189d62bb459a86ab15f102063b982a10f122a14652808116dd1e268fe8c5114e202045ad42a18fc20a843b98789151a471c656478994c21e223f0c2a10ee647f439487e11a56298694a8a609a5747f439487e1238e3162150c77305424b0444c9443151e471c6955443a52a32ba960c4eb249620cc8d592c1252a30a2150c2a1063a2b84a2142a186ba47f415094430e960db41e042a18542510e62d8a7b238f01f468742a185420a7400347738ee60c741ae91c706de510614d83bca87b0dbc1de51c7a38e47f4a1e8b048c5b0a1c3168284a87b13ac925883323562a14093877716dd471e44c84eb24960d748e3943d147e28f44178dc3247a0d8c6fb8a32a87b1024a1e8a61287f50fc1b48b0ca87f0d746fb8b0c94c313ac92586ab0d2e0f6c530543d86de0d746fb8b0ea38f471c1b7835d1bee2a3c3c48a8ca38f0a6c18e835d238e4a4409384eb249620cc8d5835d075637dc9f5c77716ed471e09384eb249620cc8d584090d561a5c1ed8a6106de0d746fb877716f12986419882d10621f3c4178dc30d861c5410886e70dc61cbc1a283150aea2982680c62b050d22661b9874b11311f8653d8a790f131aac3c44773893a1dcc2758513106646ac68093eb081250f43f08a79238e2be297ac29b0785471e2758513133b20cc8d591c68fc31aac97a85e7133a1a5c1e5917b0d5612d43f0543d8e9613ac2898833235620b41ae92c10d561b9c186837707813406680849d0ee71b0c26686bf287a29ec3a5877314d150f6275924b106646ac3bb8b6509d6492c41991ab0eee20bc40b913106ee1d2c3a186030c4e2b0496d8b589a031274275924b106646ac68093eb94e22bc4093938f8eee2d6a960ca7915f2471e093877716c534061ae8d01096a13ac9258833235620b44188811105e102428491c70dce1ba435686a514f22be44ca8999024e489c87c84cf0eee12e4085810900ee15e42d3805d10924b0422f52cb89524faa8e3ca79062a2d8a680c4b509d6492c419882d0812))))) (q (q (q (ReplayFast.packedGroup 6 0x1b641c886df0f3122961bd8f7891170a3c1d0459b892e166a441c31314f1208e188828d073d207624291a086ff1b641bf9164901b0a4c90442cb87ae0b2a2cdc3d70b3620321d6c4472829087e10f881d06220eb45ae42cb89ca12ea10fc3ad1862087c16594090f990b2e1d68c31043e0b2ca048c0a85970b2c1d686ab18fd0b2e16584e5075a31c2165c81d075a087c1c190f1051a0b2c45286bf0e890eb64118b71103a087c41183ad27611dc614c8bd0875b0a3430183ad0c5218e466987711981208e10f821311051dc62ce80c10ee10b2e146839f10461fcc26284c10595208e146839f114a1fcc26684c9059720b441186e50b3a0b2a1d6c489093e0b2e31486391a8d087e10f8cd9043e33241d682cb043e24621d6d119043f087c40e83ad1a4224545d084ef111524561d6881d110624544bf8311175525fe10f83ad1a4235448dc8baa875b087c40e888302863a3c4bf898318a613bc63883ad18fd3a3e1ab91129bef38f46ea80d71d1d087e6fb821f199244663558cd69bef087c66c82cb043e2466777881d12320c445b84919923228661468b7092331b0ca0c84c51149087e10f8a1912312e866af86ab1aa1286663f86ab18e1246640e821f1232222c2728d509233207410f8df7103a087c44584c509ca50641468ba0922b1a843c2c12106ae47ca10fc81d043e0c445d5881d043e0c4440e888302862e8448a89190f0a2ea210fc883026a48d450d8a1902420d5c9fd831f0556446460d80850106087c01452358dbe0b2c3a9881d11060d9418f9234904703042238822974b0a345d2488b911637de1888b5c9117252c96b888b114934261199442903b0b2c6218883103a0b2c0908135063e4464042813913be27740418029192e0aac1ab82df05c615bc8bc821f843e0cfa40ec2cb18860b2c67684ef1a0e33fc1eb86ab097620746e18c9727c20d5c684923d06c637da91bc6d906fe1d12406c4ef1019484e35f8798a24704d418f8172a207125c9094885849e09342ed92369047066495a9414901b12ec41185ad101a221488151158b3a1b92452d1230dcd1ece1ab92628f0b13941d6475b86c229521d6c6ab0a1e1b0c1b28715075a1ecca1e88a3114a16b488a882d06da12ec0bc817b0dce00f4086845b08aa0e643c29413017a1d6aa24d409156550f61b2923ca86b035c20c43ad86ca0eb2a16c6ab07595056244846c97d312642238be887eb0e0c1fa526386f6498a9f3cc8d0d5631e2358c3d30d614b1e40887cf258d4f663be80f0a7af0f5c66753d38fe60e7a9d8c6d907121d129d7c6d907124612995c5e122e54c8e058813ea25b0ff48965133a26603ba98ac5e50e414a0638a8c9e9107220c55b928111060b2c54a92ef155a29cc967c6ab27c22ae43618365247a229441686e70622292a940c883150d46462cc92ce92970d946404883929631fc441894b0596063c36f9191177a0864a048753035e3cd40da84ff190146464a58c30a1e30d946188c8128122ef24a5c88312964644940494b91064c541ab82ab27c20dec19c8219129643c298ac88305961b7c4dc84ff19b21e461c486d90f214a0666b93e11abd498e15592fea40f0b9c2b393d2a3df1aac39151918f3e2ea448a84fea1e313fc60d48838596220c18a8b8291070b2c62182cb1a0e13cc878835705564f8468486c323221b9c4418dc3030248f41b192fea3231aac67f50f18596325a3c8d2070e7d17c6a04818089ff0c4c09384f30a1e1b0c1b287150a1a433c45288a911061e442f886e701fa053c35584fea19f44c46e194149ddf325c1b28cd89273179449c4d1f80160792687c52f0a6e16f25c6c52917192a5e29b85410dba500229cc4410ce210f21e0c5310a7216f2165c2cb035a0e4436f835d219e0ca41e083c7152e353c14d8137093e343ca018d1f096650b2687c121267e470c0d6832909ee47d41b58d0e952f0b2c0d6832902420d7486783c7267e470c54b83910dbe47bc09b945d0bca43c48798eef075650a46a59190a1e3427435086e105ce43c4900c23d27613bbe2f28121267e06b419483c70dbe43cc1d592811ddd47be1ae82cb219e06b41949448a3d711fc3348478a19f0b2c194835d059606b436f812123864cfc867874f2852352c8f58d0f80822a5c8c8823d075645e468782e2952f010400e812f152e05c28c8d3d31a1e0b7a867c35d059604848c8836b219d464616581ad06ba51041b78c30a25304d41845125845e17f2867c1ad077a05b499f94590679292603f8a48a13716747cb473d8cbe1cf284cc3d71509425603d8d9e89f701f46cf42cb89f60b2c18e8c7ea09710dc2e14fb18292367227dc2cb09f60a5c60c44fb85960e440c7808106ba306466b863d0dbe3ec427d503fa6560b827d8d4090e9d3e0e068807294bf06e40de824c8f2f134c26a830685970b2c3558a5f0bca2ab45d0859d024e50d43cb849f05224f627bbc42b22510db627291f885970db40c18a5f0bca0b2c7cd836d020e297c7c182cb0c7a17f4a048f769f074bbc6648a8716e247e48f792869eef18f436f874f1f410b2e1b68a5f0bca18f436f82f924c60d7416b8eef06ee0db452f85e50dbe18f417c926306ba0b5c165833b150e2dc42ce831521293bbe31e86df0e9e0f0487883630b3a0eb45d54ebd807e15741f081c90f5e43d272dc5d50bed) (ReplayFast.packedGroup 6 0x44fc3f651f1a3e21b8a958c07f08354a9603e80f0a4371244289882f2262205c8fbc44701822f9a8f9d2db102e20bc52b51c98b6210fa6f9cdf31fbe07ac80741d383a6180c1414403880613728ddc31f024205b2899c5950ca5426e9528028a13304dc67a50959e12079c7904f518062155c87a4d599aa23d8a6aac051237535467a583991ee521661a587e510b134fe3f787ba9a6b0fc4999882f102e486a699c21f17292e8e1bd92c0957f42645404ab382364fea556c7a921e924e6301849b12712aae13493b093730d9461c499fa63a195a4ccc1f126e9265e1c983971e7526567c7873b1ee924e62ce828f0cad24567aa8f64914706fc0de8338910709943a2448387e2120c20c487b87061d02407c2850faf01ac0f247d5840a3c223b5c7150a0d1ba6090835d267d1b96275818f0102179424d8513258e20c22d0c36306860ef22cdc6c30e2a48341758455288913fe27291c889bf1aac2cd43498692085a112ccad27ae32ea02ec4df044a2d8c188822500ba137c5b18365051a0e7ca0c87f5098a46349258c7e89bf089427f831100ba0d9439483910dbe1d4c26f8f7889ff01741b286df0e520e443a98f79044a3d8c18f84ff175243c452744ff8f3e354226fc37b16ed1036407887a80bb01741128213843e34ea02ec2250426323402e822507221b7c206830d186e04843ea440d8dbe089402e84ff072216843cc838309be0d0c1c1812108191686275822510f20e7c293c28d16ed13fe1c88363186e1e640908357081b50245e3818d067a0104a21405d80ba089461b8383081a137e1ab8f64881b0d0c112833d04322f0a02ec225110613ac1c886df0a1e0d8c4cc8997132a266c53c8c370f320d5c09384d309ae1afc63b833d24d612d4882822700ea20bc418883323c22094408882d23561524a0686e7244e16542bc840d0d4a12e40838c59031a110c054848118ce017422f4213844a0e4436f84df063e084c3a98f6306222eba109c2250fae0c441098b7689bf089426f8915157e0c4c0938d5924d601ec5d744df844a2a346678127220a20cc8d593ea854744cc0cb422587221b7c1128729287a1d4c454918d26322464a1e88a9231a4c6445185ad09fe050c09086fd1d7e149c26f82ab0b423d4435582a30975149ea1e88a9231a4c6455544ffa87a22a48c693190a4e0aac7a881b709fe4bbc9678aac8a4f50f4454918d263226e427f8a86844b149c11289188b43087c6994527844a34fc293821315560896293876b044a30e44d0899f02420d5c0c68c7927f631a494a8bc518b6501405884f727c600a2112c1210dca0e4436f89390dca13ac9258833105a0e4436f879907061afc5e386e70dd21aac5ad85a106ae314419e818d010a089249cc30d0fab2b643cc46e582421b941888b508dcb13ac9258833105a20c43e78811105e205c8988c2f0d561a5c5d086e70dca0f5461584c90b2a4a5424e92b9185224e461684f714b230ca3b5c52707221b7c559821305561d4c7a881430222048475f4111908a03e43ea876b0222043401e86969567149c2758ab319a247d435584f7195e2cd465e4ab3872229ee36f87908faf1b7c1c8831f1ec62eac3ac45278fae149c48cc21f18c1149e3eb8ab314f62acc275924b106620b429387d7225e0e4436f8a710d562462559c5270fae0e4436f831315661d4c69a4ab389d6492c4198313105a0e4436f879928121afc37386ab1775149e3eb8527155629a418984eb249620cc09391ab02a220b44178817226230ac3c4849d259630bc61686ab257a4aea3ebc52707221b7c5598313024e13cc3eb8ba3249620cc8d5815100ea2eac3a9909516f12e8e3eb8aab843e32d23ebc31309e6049c31e82ab1556492c419882d2356489c0a8802f17463d8c7a880f9108a1f543eb876b1056045435586971f421b94373854f05aa104c3628f09040a169a555c6df155647dc69fc21f1a792aae1c88aaa9567149c5598ab997562a3a559c52705562e8c8fb8f51157213ac92588310b5a2acc34b836d054700f41514ba387221b7c555cbab0ea5149e36f83910eb22e8c3558fa105f23e742938aab15020c4c0938cb524d601ec5b54aab89ca179410f924b106646ac5448127285d149e36f83910eb2149c5558d5514dd2aae29386df07221d645d186ab1f420be47ce85e52562288ea048c868a4f2e8c35584e50dbe0e443ac82ab23ee3d442938d3f1a7a2aac9258833105a4a1c5cd4527836e1b7c1c8875917461aac7d082f91f3a087c2f285e10bce47cc34b8a2306261eac22a82eb108a1b14360852697472e8c84d86df07221d646aa8a84a1372e8c6598ba30dbe0e443ac8ccb0bca3e7466886d92786157c84d8b6e97471b7c1c887591746317c36f83910eb22e8c63985e51f3a17f4a248d55862634d61988f62974747dc6aa8ba31f3a179469a4ba3a3ee355436f8b8d1746083c84d52b18bfa3e74931d235176d1d9e3fb839c854703e41518767021948d62f28bbe8dfb0c7c37e451d855214748da52138aba46d28f9c6df157a2acc8dcc5e50d563e7417c8fa0a3430a4c1cf435586aa4bfa88cc62f276143c62759417251135461bd8a8c8a471afc36c8c3109d6148a690c61518e31fbc3d842eb89d60baa5d5c62927612e8626292b0930718e49d8489b90de226a4bfc62b0d09246690986e6922b)) (q (ReplayFast.packedGroup 6 0x1c92674ce0d01c63a2a606c6a10f792d1e38a87329553463498949e79bea13d492c499d8b7610fa4b0c4ed284124e62aa9172900f1a9c35788069017205c89880c10332065c265919e8e4f049c0cc47198e9a202a143c37b050e474a308c4eb219e4a222dbc4d90611030e061861122e516c624d8bda8b2f12e482e42258b6e0892291c04b1a11147e1ac8180844b16c42a34111810213ac36f81110eb20894291851f0b2e492c41a886f0e321b641c493e116ee1d0c49c8cdc8e3330dca048bc28b2f32ec9f08c668a3f089429186df0eb213ac9258833105a165c3c884eb249620d4437851f1866126c2f282930cb216745a8451fa812147c5df45978b2e4f845b58cb7196617c63558c0c8b2f30aca048bb68a4713ac291924b10761fdc2cb8e8f19ca33741b2829324622dda2cbc4eb249620ec3fb8c8d190a0d94149923116c5148e275924b105e20d46e1886f287a0db42918e8f19be129c14985e50cb216745bc452389d6492c4178dc3287a20d44378c870936179414986590b3a2d921b6ccbd1d1e31a2112c6df21320894291879106d9148e2f88c9c86db426436f875906da309c28fd409070617f43a0851f24ed0db62f88c90844b13ac92588310f9e08947478c9d155232449409314844b13ac9258833105a20c43e7882f1b86501c61e8c491882179427586970d560f2c1ed87210dc62ff439387190e2e165c4f389608223063c04081af19d204445d58111044a18a4275924b10761fdc4ce8b5106220a34291839f06c61d12112c6df0f3250245e184eb249620cc41686bf17761aac37383110f99044627586df0ea6044418f8e8f06da32ec6728ccf093a1b0c1b291ff220a1414280882f106220cc90d8b47282220449228cc7016e18ac9088cbb093a08946568c79a86a44021b6c4eb249620bc6e1943d16f22f64188828d05324132088c4eb02224be49258833107620b43fb8b6306220a34373839f06ca4f9a088c14309d6492c41788311b8616b4a1e8c7927ce0db40888bc505322d94188828d209a410c15f907899d333a45d58ce90102309c04085f099d30204275924b106620b441887cf105e370c674835719dd33a636f875309d632745548c9f25021b0c39787210dc6180c0c085db19d133be04084eb2226501c624818106b20d8c8ec8c4a99d3165414c8684981b0c4488a4be7981a0b7a55ec49119d12aee25184a719dd1cf633a873c95531aac64a4a79837e5092538c4a70a25298692587130e4920063c58800933b30dc3558c2e8c1745e4172444d897231da096c293177d02060c78391035a04b431e8081089a182c5548391031e020453786c309d647641b191fb1501182e22681ad025a049c3618391031e18f4040850f133a32ec3058cb2933b0e440c7863d010247f409386c30c7a143c6338c5f0c1713ac9258833105a20c42d6882f0d561b8c37383150c151e4e24880c1102e44c4282850117cd113622681ad0722063c096863d010231a41ae8df9025a11340d68391031e18f40408cbc889b11340d68391031e04b431e80810e9618a45308c2a889b2264096c99d089a06b40968abd14ea1b0c27586df06ba0c7455e874f157647641b18793151126760d68391031e11340408d2b18c51fae06092de889b04b40d684eb0dbe11344ce87eb24961d3c41788311066370c3e7882d0fce29e43558a7094f34b645fe86e30b3a29423f5c44d035a04b44ce86df14f20d743f5499d825a46444ce84eb249620cc41688310f9e20bc6e191f117fa4a1c5b2499da322267487e51f189d6492c41991ab024e1aac9c75191889a0d7409686df0fd71d3ca19444d835a113453481ad089a0d7409686df0e9e1faa226c12d09d61134925882f106220cc6e1882d1a5630bc3e784eb0d562ff461c4d2b8dbe04b43a7835d063a13ac925836f077e049c41991ab0eee34aa226c44d21f934ae14b87cc936b032c69547eb863a0dbc1df829714a901ce26b8072850f077c14347e1a53a1f82305c4eb096a47e434b8825007a153c2bc840b0b4e0f7c3fe884a825b182c09647e189224b6a372c0c125b9182e0d683912812001a303c13f06110f3618a92408273047409c412d879a119c39481ad0c0e182c54684eb094e144c41a886f106620b441887cf1502230445e83910bca1f843728721015602b428287190e2e04b498f86592412165c2cc913f10c61872096c4cd025a04ac8c886e2889b20cc8d5844c8c1706b430390fd106646ac305844c8c0f0e440c786068c17049c275924b106646ac3bb88310f9e1ca41c8860b16d6179439087270fd646f2305c12709d6492c41991ab0eee1aac5b743cd835a0e440c783cd0c0f020465b43cd89d6129c289883323560f34546844d824e4faa1e6c4eb094e144c41887cf102220bc40b91310e520e441e688bd11822a0454185e52436111c22692b925b614140bd817908c20fe41fb86070e4202b435186a922e50f3627584a70a2620cc8d581270eee20b441887cf105e205c898872907220f340608b6c879b049c0c98505079a1c842f28cb125764b6c26491f0879b049c0cc86ab0d461aa465f92bb25b60f341fb8607136a182a94ec4cb08e11fae1b3929d0fd5182e89f87ed06cd113606084eb094e144c419882d10621f3c41788170996133423684710a061404226860b267a47c41b386a30d52) (q (ReplayFast.packedGroup 6 0x172c39887a722d6085c04980b481eb3aa401f80f48453096411482390d1103d672e8eab05063ab412180f51d75062601182f10de60e8c15c82d1059a0cc40b28163028650442c293f90b824fec009852d0a92157c36e872907061ce4690804103120a0c14c80b49cc73bf47bf8e711d6a3c54795803b01e9348631e8e131dfa3dfc75a8f811e2a1cc42e485811a41384e7158e130c7a1a6412c867f19da398c07c8e6b09720f8c22b8f8e9cd73e6c7998e791e0e03d478f4e639d5a44f475d4ced9e9e3c9477b8f0f01ea39aa1d3c1890d310cde2c287390cfa3b1a121c24327490cce676848d19f108e639c87528027006c009808a84530ccc0de84db0abe08e42ea8229004a067c8f0838e80470bc4a0886f30b0a008c107867305060e9c198816302ca398c34e86dd07060cdc0c64e63846a4eaa1d3d41100461bcc2c2820f0ce60a0c9ce83a7277a1a62730c1e71c311ac606d8e1a8d333d2c73d80d91c550fae00d8013010d008e17886f300460cc41d28eca804705940b18023031903d62ab91b50f4e45ac2e5885e80470bc4a0886f30b0a01040118283037a028c76583310286058c0b28e6107d6102421b84310d3214b429785490aca158436e86b10e7203d47538e63038a3b643d6878b021a3bb47608ee49cc73a6c7318fdc9d4f3b3474d8ec91d4e3f72766c1c50f5e1ec40e4876f1db20f7c86990dd1fa2436a765c2f10de616141bb8ecb263610dc29685c087d7008c17886f31cc210dc765843107d60cc2765c2f10de616141d483770d123b1e98d852d0b790fae0118e61086e504414180a3037a010434c852f0d6203d41f58e609d8b190c9c14ea7a54a0f8a74dce9b1df9398602082f10de616142e0852d0aca158436e838305ca022c00e82b687d705940a1941100460a0c02082f10de6161420484370d3214b42a485650ac21b7439c83eb1cc2398c74dc03d1d51398e7318ec51d363b1a731c10d0f1e20141f084b91fe1398601f91b50f5a1e2c0868ecd03ce3b5a1f5c5651cc23bf401d83ea8d330bc437985850b7a1a2433b873926361a6434e82330c1539862a485651dfa46d43d6878b021a0fae76981e71d95008e17894110de616141d294590662050c0b18165004608f414c869d0b8616f436e8409086e10c42a485610e520e0c39c82e5056e03d41f58e631f923a9c8da87a70f5a45ac3c5810d1cc23b0622a8ee89cc33984767881f1dc53a9e7ee8e9b88aa3bfa731c1431e063b848da87a70f5a45ac3c5810d1da23bac40f8e6287d73b041f58e9b1fb63fb476284b9007a0f8a74dcea71d363b8601d803f1dc13a6e8da87a70f5e45ac0e483df1d36207c86b4ea79da240b49e6903887d73f247f791b50f4e1ebc3d8916b03921dbc1ef902f0b96085c1f5809d0e3e3a9a7f7cfc91fba3b1e1ef81c910b63b1c7e88fe49d8f3fbc9988ec69fa319049c14fc99db23f7401e8ec89db300ec01f8ee49d83504c7e88ec1007600fc76c4ec19d8200f47e44fd1a00646d47e88ec126623f22801c7a70f5e20a40e483df2156409480190a70c82173c8db54139db63f3c85490bf279b00ec998c4b907c5008e020858527560a7c34e86dd07061764011808b0b8200742b0933080471a7401193cd04491a7634c869d05c9504617a9388a80f05ac21c808e822703e408953ff8e0e10cc2e151798026086c8bc47bb8f761f14004c1d90012085a9fdc5630b811ac627b86b10052020c21e51c586ea47128dfc13d237d2f860b88be102d94fae1c381ca87c7044c40083e2a7cf07ac0fe8ffca7c74e3c58c84b2a7bb379c20990aca7af0ffc22053cd804a006405a40238046005c05a538f89ea12ca9bdc7a9038d4d1e22d9346a6f32e341074df986d637e296dc881264203ba954d2a925b54c261c2873f0e82136c984533da0e21b8483c483782fe20da98ac165010d4bfe2488516a5f307bc3c652e1899a227a96fc4eb0a253b0e40b8dc308dd1b9e27983130dcd38b627c870c9c2b07fc9a14e139c2a3b0c709803d1c593b0e01a80391d854b767dc8fc703e63e9a96dcef51df2082478052a9a55207fc0fd8f5aa5533d0c1018f38a54b3c1c75484b91df9477614c86230d0937e614b835107791cde439918d0a2d132e25192a488df11c423784c9255111ce24892b51bf1065e0cc819709961334281850508e6477439b52b989224644260882f25714b66016854b08b64b5e20983de95772aec67684a51a054b4e197934e97cf2f9c17152cf8d561d72960c36522254af609a86d12579258e3a486cd12c54af619393f2a227370c8989112a57306642628512a56b205c89886e49baf0a342be44c18f42375c40c84c108e11d0e0609131102e202c1b187430c064b7294ec36522014a4634093fe937326e49bd528989c212fa92cc4e109753b9e36a8ee6a483138c970521b89ee4f8a8e6c1bb26f120e606f8838846f13cc11b44ef89de47328fec74722811f2627187c8a3f74b4c3a151f980f62da28f8c3252521467e186839e8fc3030424891010a2e0d8c41787452262205c30187e08ecf1d9c41d47a386ca1e8a8c8c4911015444e0cb81990a0a131a880c4910a2e202c417450b89220304274886507e220bc6eb88170a15433e1c18744913f227c3f85099a262370c39987350a0a4f32821c59f27b937e641785169a5746b40a64cef8e2a) (ReplayFast.packedGroup 6 0x1b5415a8304869f2f0c60f8bd706fe06b41a7437f98223064882883b0fee06041bf8c2506ca0dec6c18d7ba83a0e7a60fcbd71832302423986031822441441791910922205c8989237184a1fac1b28c1f03020ee614d8e7086d31e846bd434f97860da4191834f077125765328ae5024e3064608910512b720cc8d587770f990c0e1a794330722001c181439b8e8e4eba0bbcc2502ee2b946dd8bd682ef3064276895d12b6049c1b28879237a5084a0f8151073600bc6089105021220bc0bb911302f60d2c02c92c4878b0f5c8ad41978926065a192c325078942e61fe847e9b0742e46108d83026a299486bc30f0f9942e641187cca1670dcc45a4fef8182183414884931fdd065e1b2819688df04c477541978c1a11bc0608196a157034c9a648a7a31206ca40ad2af088e183440a8ea9114e03649514445863a0d3c222430386de0c741a782ab06720c0c1de480b90164a340b6508d886e12ca81cc36b078940be36785af0e2140066e38db503ce369249ac107126935c66b882848683089c1a04f0780663c1a7fad00103fe3fd2816c12106ba29e2812cef103fe3c62801c1fd1de1202e02883e68efb202c3be8dd69fe30a6c97e4fefa56a4f627f6c56325993f760a48d929fb7137417a8d1e9f9315ec2d39355226d3e8e41486169f3700f48d24231846200f425c81169eab018c0ae80869e9f0c7c68f4f3381f24eb25f5c4b91f0920660238bea90033e843d2cf970dc23d8a08bc801022d1e861b2909888df1e9445587a110320304306846e9e573c3477a81eb1b1537461b290992429321e2618150990b493c26e494d929a4d5a245c4eb0916321499d88171ba1321627586c30a0247fa0a6c4e50d561b0c934412980b204a40a647878d561e1a641c6cd256d31ee1ad945298e702240004c638e3e119262ac28d01e1311627c832d02e530ce20483d70932388c5d98f7a96bf12248fb4b4f82da2b6421b934e95eb161c2df448387ae120a53ac1a9169d261e4c38c84944720b427f498ba8121d524c3c98716bd26262b385f6930f2624622828d18662efc53a812118f63154631882f106220ec2d687cf0fee288c411839f19060c3427c875f18e62bd4a048c7b09c212744c58987190e1d54889871502ee47fc05e80b902f21afc36386c91c5a1a8425d872107ba15549954a23931231141b181cb15ea0d945114a75931231145df828d14ea0c3c03d8c731866262462284e71e562bd463d8c5524d620ec09287f71b7e0e7c6318363093a457c0d34f31a3564f4a795c989188a049c0a891ab0fe650241cf8365190d31568828c72931b4e3c23c498998664a3c5df4695931a26241ba81ab03421a549279405177d1a561ba835d0356068409281a30d2a29d4050818d18f6318c87d8833235613b4083814d00f62d7a34acc7b18e6318c34a8c5507ae12cc24e81ad1ef63caca014695824213dc0d6921b1e5606345df80b101661a54097832902e13cae1af8bbe82eb1e0c0ba4f25837e06ec1804f078a9e4b5a776c385067900262c085cf001137ce6f98fe1047a393a6f9c245047e38ba42fd16322d644dc290885e838307047d681f91be507060e082051be53bae0d4819e9dcb044410f4ee38abe17da770c38d0e89265e097811b132d3b66921924a9da7167492a46eb89261baa45ac1ad11693b460df81bd0681105e22e863f082d3b3e70d80d71b153b368a980ae9d9704cc4484ec9837606f41414dbb86fa36ea19ac5bf0b7a1b4419a4ec79d8e441c857863f21613b1e85990b90c9642f245ac135065247d48e186e909a622d2760d0831fa607a48044be5a4be0f7a3e4c49907ae1f22365d2d30ac22f920b4c5470b7a1ae415986ca82b705a40ad84dc9d77058c02183ae9d6b155c9a14ead9d5a3f842aa8fd89d5b15742ab90d09d5318342498715241221a46d5c8171b8636ac264872e86070edc1814ea789da476274dc135060939de0d081a302464234052833c9ce30c8c0d691d49cd704845f34e638936145a6d9c2971b6539761ba92f4906f048c41b4e1386ea06ac1de4de989d64a4a359c8790739103620686b29b071b446c14d21835a1ba45249405016237a2676c38d03952d3e0988a498242265e196911e929b3b0c41749158222017243bc7f110f221dc6e184c3254d21ae1be81ca90130e1c8df47738266020c88b45858d860c4c4044525929a1d1228ec6bb0abe1c2a28dc3cb10d50f8e48a8f55132e3d4a1d3d16710bd0e8e28d8525274d0b362ac82cc866f1dcc5248a9c85e3172c9b942d188aa10441ef42cd897246945a786b6857312e48d28b4f0d650a7e26a82f30009090e3e091450fa21472120c563248d08e62c48004845310e492b4005800a079403784dc841f19cc1074189a28e46d2011c26504ce008a089c43127f503d69be90f480470bc4a0886f30b0a008c1d183310286058c0b282cd05a20ae40c485c30b7a083c88d84310a5614b42a486dd070603d412c83a681eb0a0c731829f01ea090401e8ced01f208a48da87ad0f16044c25c8e6a845300f478192a51c2e116c1f141898de65044178802307460cc40b18165059a0b4415c8143031210dc218808504520a0c12183371cc60e8c141824301ea3c2401e83cb05060a647d1855d1c2608e47cd8f4f1e623c6c7cc8e770d2603e402f85810b9e02748b942399e6a)))) (q (q (ReplayFast.packedGroup 6 0x27342898833105a26dc3559287121511b636f8541004e42cc15b8e6a888f02044de43f9934a05dc4a089bd220211cc1b2860313a64ec44b443f7937a0dc40bb811102ee063c4a080250042445a0bbc3f702ee147c1fc879513090fe60bb898506e205dc1fc88c913be0c4c50b8447020e1eac50344478dbe00642a0852f0d7a0d5c15587b30c150fe628f83f7233206a428f43f7937a05de28f817713261e54947892a82ef147c1fb8177134a230c1b883f900f6242a1fcc31309d6492c419882d235603f44db84cd09fe27321fbc51f02ee0dc44a08131039606a47758363016e0fdc4d5848b13a64b444b443f78a3e13dc0d483710dbe473c4fe417782ee0fdc406894106e213ac1fc9447105e370c91e836303960d644a4859b03020c4c45c43f987020d6449f43f7934225941be835882ef0dc436f863b12820f441e98979090a05dc26a84db256e463c3ac86030cd2198c69a843b12e105de4a0837109d6492c41788170c760e140e58979090a111c2a086df0a5e1af4419882d0e5214f48eb81a7030e02dc77691370f324c2413685ff0d7e1d6431e93d1260611b41fb83f902ee252427584ff0d2e1aac42a83db0dc6169c424916310524d8430a85c9203918ee53d83708a3f0dc44728941004e0064010802511ea23f49f2849109d6144c4178dc305560d5c9f0833b249a23fa1b8c37107e326f44c287b312a10eee10482031b450dc61b88941004a00841f880d50776235c28f86031282124431d86cd0e8e1cfc1b192b911de24f698092d525fd18ee3018941092211cc47788fd11fe1c5431d451f8a3e24f44b4839b13a524f69288965134223ae14c8ba28a3f124428f91010a2e0d8c1b2882f102e23ac5f4893d05320a1410c89ab12d2488c4d248eb91d626c249ecbe9127a24ac911818091d744041b2897912ae276228fc51f11c9235e24880c111de239447e925111fe1c5431d86030a3f235c14c851e8c77111c8478dab0e5e20bc26185128a3f0064013802500422e8c9f24483907636fc07643bb877612bc010802501aa2504248853d0a5e17dc241851f0d9a18ec75088eb0fc223da475c7e111de179447e463b8922030447788f711fa23ac86782930c061cdc904451f8a5e14f42fb84af0042009406a89410922281428f875524ee3a9406088f6877712bc010802501aa2504248853d0a6e120c3ba863b0776030447788f711fe11ac47e43bb8a5e14f42fb84911d423a8c4af895311ee27fc5ef8ea507762e8c4c349538c860a5c74544838a5e14f42fb89b1139a23944e180c10bca3a821f8c37109060fc4406c38106b205da28fca2b0eaa441c5104483939a0fc64a083d100320f4c0108483095e147c4d889c307e211ac4d589d309ea10f479880868a3f14bc29e84830bee12bc4a084910a3e3e24870880d226e1d547c7480d86a23da438f8df91f1e1be47c6451f83562034241894113b2278423589e9071a147a406c52f0a7a120c2fb84af128212441c892ff106a21bc505880d0eaa49dc6dd8986901b1b348c794090c0620344a94a0b940a502449f4a0593fe1d548838a048907250424189b31b7625e450589a0945313d42204a0b8922145c417853700421c546d58603070224ac10c829903ca0a02241c9b125fe20cc92289b709c225a473893c909ea230c4d5807d0905264e3ca896889830a7438c447185361d3481c43f19386250420484b11452230c1f8882f10c90fc61f88491102e2eac238860d0982274c4d28a0b13252eae27c80c111ca39c44b44a298812124400c8021028601f46394a0ba5fe20bc060850b258204949e589d293273cc447248f9861a1c2a260c6030c1a3ea44e943b989723b6a1b8c9c7098223e41b880b70ff2264a1b8c4c111f20ee44a088cf142a124452b883b1b7e282c4f181ab06e2264a505c92112b301ec62a44c1877225044e380250042063c06a88cf142a130430180c1031e25640d78e7b0eb21d4c5d589928983049c0608491098247ca4acc473141628a43068a1f06d60a6c142821912b1282ea0489588773271c4a0911f11f228542488a0b26ae20bc95a91911326180c91b8a290c1a0d9450f83b913c544de1c28358a23f264c43589c6a2370dd41e14bdf89122f7a88bc0d5018239ea889c48f09623e3a73cca090d56288272ec0c11cf12a5e0d58e5c93fb04c40e5838d152d244610f89fc882f123c9ab8833248a20c440884e907e2111c1eb84171a6922c6458807d00f6244234ac7950d292cd62708b34a20f250429e85370c7a183431d84af21d52fc601c8bf0a1370ddca184fa98d9a1d2497d4f3182624f2a4d9c6cd0e8e462a445c30f111525ee18986c309fd25064bd89b30f6625022cdc6ab09d6166a3c3c4eb0f0d39ae1ae8541065239aa738c6d1027a500230dc5c90aae17ac8a393488c331864290861a828b17d40a24ddf8fde1f126c1c6d10db21d5a612c54d08263e6a610c0d91d2d307e127865b10a1306606c8d6a9823492c261922e9813369c0f88fa8929b123c306894c97af46645ec4bc39e620542532c1e9209125769da909a926f0c546ef434f983205de5eb8bc302ee24dc0c0834f14ca1f3427687f9016e507403d88091812124449d851282ef05dc610834f12b905de49b8181069e29943e6830f178605dc9f08bd695cb01d458c434f97ae0d3c8848ae486ff) (ReplayFast.packedGroup 6 0x1ec5bd52a38e2a338a1dfc29d0e9a0efa949cdc901ae3a1a247c60d091d4a1e22d90c0a4fb49f419e528580fa01fc528528380fa01fc52152798b02185a15cc03d05712fde3688bf69f37152c7cd4a77872229da93bc64527012fbe1e98bee9ddb00c47764f9388b63e4a168c03305a11b2e3a486ca9c2b154470a40c5809a3dda061c0c5018544b605885fc9cef228c73b4ecfa20e44b20e0c075038120f62ba883c983349e476780dd18313b9e14c91c69afb03646be46eb8b3a1baa310c1c10001088631082210bb1100e36d840297df14bc2a08bee9d870f4c76143419dce503c0ef8340a4d701ec6c643418556503c1bd81bb068149a605b80a69ae3188c6b8480f8432203a930c38f13724292369c6d324ab18bc86751c180f60c3c0a84ba585262e92313c627238124f6242893ca49b0a4c7a052498da20c84387524388f205da8d4c5e5235109fe0dd81bd04fd489e1908600a41b4834170522386ca2c2a8d7c327026a46ba910c36515e52fbe3118bef02ed487624e849118b929662dd8a58a43716ec27a8a58a42f129c079412b825645ca74dc6d11d3518061c38305055a180260dc7b31835485624080f0a41b488416f51e7a3ce19628ffc381250947de12d902aa33b1c348ce8710a3e700fc0c451e98b3e1072407c80f238d478685283972105475e90b8f4a87f31b641c593c6834b0e340d2930702ee43820d2c38d07f2034c26d81a4a37f3acc7b384b91ee146de0b28f728fa71f4c925462f8c7205dc3175141871245028d4c49b0ca946962439300a3431b54182518b9f3a091471543418682151a40ac6c3093e179438a88148e131b3438493c2a31350ec25751678e92426a8afc3752881317e2758c5ea2b70c3c1d05153864e1b4471647678ece49ca8a3c0e31e710f3636183cca27b15942b7870e9d8711fc0bb44c18eee13341e6435b86b61302247c48f1d8543fe3668744996706b47b94c5f94e243fc8d0476785261d9a5fbc135064e4ff22c2c58518bd187e190861e8b0b32cc3d98bf6881b1c542c284ed1006492c8ec882f10621b1c3648dc30f9e1ccc67785530b9210326dac1ed1b6944be6f38fd3040a42ea76cc4ed1db144869cf827ea23f16243eb51178c460a02883c3d308ee05da311c62b02ee188a84ad0951e950c9614d836f0649438618b81a2a1b7125c1eb8464a11f1b4418450498b0e170236bc28b01d2037467446358c6a1b5c86750399b0a07b46c3502d82e204bc9f4493b894e24ec87e501d894e19625cbc4a7093a2e5a7e3c2b30d3d3efe7e38201040e3efa7e3d04903fa3f1a800c49b22413fee09881a902dd120e24193569feb43ec09392828ca748743294faf873a1fc43fa8fa99b8646346084fa78c8219247a24a779e5644bc53b4ddb9bb62f0253bc30f14ed3e9609e83870c0113c6278924523564b0c20c4f9b8c7e4e0a7c9c55500720f7a41ec63f10793cce79980e101d235d2799cd8b01be39a2798cf411b2a038c7114f2b96a644bc5b04eed8aa2081487a4eeb813207ac1a44827904e4bbc27084e715693b860dd81bd05011c4e38987209aaf13ac2708d569d9300540454e8b84f640220c4c557031217b2738c557268a1cc2735c165011d3976216928c9c9709c43a24ddb8626294a2e2c4370b8936ae32185c908b617b26d1c65f266d156e2ad91b48fa3173c9b786470aea1f143f7861487471f043e88f3284870e8c12182169a6b46d43d3916b22ed3456799917f0f8645da689c1f5069131ce022931498ab0ebc9ca828297bf011c9db4bab8aa207b42bd85a6974710240474a7b84ce11fa532c665260928ae0f580f4914f229c8c94a17808201949cd4a0b8cea12ca502c58126d234fc30b49fd8d0212ca4f3c3111581274e25184a71a2926c627191e8934b4b044174993893e129c689497992f2392c869845921b525e64bc90e908ae395a4bcc45508b6394a1a4c5cf0691257e2e7809906930d249ba49578daa46a24a9c4eb1bb64a82165c6ab0595254605b81a6929319cca2e49418cda4c1243bc36510ed0b3601e82cc853f136c14f4633807e18ca168c55505a11b2e36686ca927f0ca481649118ab23e6a485c24b2649030e30780c291fb25544f342879d920a1a316cec90c59078e79281e28fd7124c3f544e589ca483246bc4ed244d22e61b28c26901b3d2c7b181ef1e411cfe24e92da864706b419183bc8c77077c18446338aba49240e3460b9f8e07e47d3459b9f3a18fc7cb45259e56166c2928ef08b3707c40f790008a5b18cc83c452583f63c4215cc5590571147e292851f25ba07bc0fb8fbe8a4b14947fa81fb04063fea292cfa71f4a08247d7451f83ce07b4532448b9f26122c32186471f21122e7a2863f1e85101e204840688db3e7c7c786411f39111e296926087f318e477043f7871a18e4069852486e34394874863f21d505de0bb83f88103020422241778a820dc436f852f0d7a05dc2238081031e2504012802101aa39740bb8371088e02041fb844513360dc40bb844707ee020422286ab12f90fe61fc844782ee24441b843f982ee0dc41fc891503010fe61b886df07ee05dc0c78941004a008408880d5018239eca04875287ef0fe41b88177088e0dc41fc83f712d2274c4e689bd1bd20d8c18e8c7b12650fde4a0837107ee0fe43a5846d118626f44e1848f09d6)) (q (ReplayFast.packedGroup 6 0x26c722802d08123f4c2ae83f32182141c82b80e7216a10dc85d8e1503fe1ec441580d90b9b4db474b90c30b1f197c98245079c8a00b404d83f321822e3c7e9855d0812102c22b90b50cf210dc85d91252056114c86185070b1e07b454f458f8b9e15c69a881c68a0f430c2ae8e45007217ec74b44539282098c74b900903da217c3d381c6881700e442743f3807210245908f930392201442d877b015e026404a902b1d2e05f485a80e704b6415a0bec43704ea42ec7cd90c28137391404d92b720ad026e722809b02fa0fcc33c858e87e72fe46f3417d9bce391401c802d0812430422d8f93100a1dec0be421584ea430a0bec0d7015e3a5c04c91f68137379c722802d08123f4c04d90c101f7039485a8b8f01f642ec77687a722d6035c74b894104b6430c9b7902a81f719e42af82152056035c2578e9708ea2a5204dcfd31bce116c31981eb2012035c04bc2611d2d00b62b88b8b0ae200b482b8e4518423a2c31e83f31c8a00b482b83f51fa615746d587a70f5e1ec48a2916b10521de441580e7216a19c432f84ad2176430c23381ff0aea4db42d2840b09d2036474b8d651ace21947b9882f1066044404b845301564dbc8158271214a1864361872b099e141c07d817c812f00e46b28d67015e025c04d85070b9a185a6d5cfd30aba00e48da43f39c8a15c401683f320ae30866108c15808a2fb6030808a87e73a2c60a8e45005a15c403a83f504aa430422d905717da13a431e90b50aaa12b406c886508ce3a5c4198475221e491486185950b9236ac20d885307e63e8a745cc15096642d2681c58324a53056722802d01ce415a4f5c0e320ad17a62e5902a8ae300b482b92b71c8911661368e96805b00b42f48819215a00b472285710bd219e485a84590ce642ec5c78039081e153c427cecd07bd17a62b8863d005a391486085e9216a19fc33684ad2176430c2e489eb1fa6213c5c5d28d215927ae022808b00ce018423f484f9c8a4d1c1019083011e184e0b28163031917a61fa808f08b2036c2518e971ee62e2c030826102ca022c0228ec08ae300b472283f5096642d422c89d2805b391460a802d2182379c33c8bf8805b18f46f380e5216a19fc33690c3005a119c256402d8b9242ec2ba8de707ea00b485685711fa644bc7a88fa30f4d00b62e485750a9600b422d841325b227ac3fd81c90a3620a442d884f0c2617a42d385a30d86083435182ea971f026404a8b8e98d703946f34c159bce39142598bf981ca42d25d2c5692599116622c8457218220648564b8fa3ee3a5a590c45908b642d421690ac953f09848044a9584c2430c775900895231bcc0024a0584ea3a5a479ce8b21851f9e6f380b501ba028474b4771a18640242e48a0487eb23cc1fa87710fce21ac1be87f90f2a4ce40668a950f662a44a0e90569523096c8a547e787ea1dc48ff8bbc87eb1dc447983f50fce305454f8a9106f642944518ba5064e13e444a93c9205e16d48e94a919522415c3f38a9f182a2c8427c832d210640bc5ae81ef040e40249c38de696434b141468ba6953f1f9c5489057162e0a3456647e79522415c7f88b210fce06b49688a9f0b7642ec5c78e9714e62d7403d81ff1bce3f4c02283ae971f030407090b5095231aa590c7e715e52a461fa829b182a2a445c790a512962c845d2d2c506ca35725c7c63d04ca099c12c825f1d2e430c8159009013a173c2c0821726b61f12548c29b182a2c5c5668af306f62a4459b8b2197ee0cf2548c311063e420a479c77111e6415c5488a97974a340c1488b8295234a3c5fc49dd81d242d2479cbf9043223cc19e494b9296310a479ca9104ca099ca1d477191e62c84618838703962a5c404813d034e033454a877113b92a566798cf9091242d42568b8f20ae2a545c1807b1bce10dc04390bb008a4b0a5c7c29903012a7e54f808f1bce01ec5c7518580820eba54fc08f14962a7c6f34d33a15a4a1c7224cb3852e0f0a053c21b014d2c8654888f3101230c2548c4af216a2a4469b84891a8d2a4625790b5093e4ae2479ccb323e223ca50cd28314fd246e548807f14890c1e164830691e74abc479891b1dde429464b92b513bb286482b491b93ba305436687290c7a18a48c290c31642415c146891712362102590c26504b2097c74b902b201202742e785810c2a218416d821693bb30544ee89df108123ce60a8b17164e23cc93088950b762b34590828d0932415c33f90b491e723cc47a8840974f34cc5d34d5d9a7a087c6ae52d198c2087c63e52c599e6087c6825261a4c2309a8f8ccb3255e0a6c8f88c30a58707fc7e952afa55e2c1a5c7c07d171d2a7e03f8a9ea55f32d410f8cd4a2e3098c8044cb3a55e32cc8b852af960e4abc8b88cb5043e334c96190c119aa13e438452c38bca335a957cf731dde429495a92ae97f317f45fc90c0a57312bc696849321694ade0718de696232c442f28b1ca56b0964133826504be40ac8618e9720124e3440f5171982a45c42fe8f73052e4abe82b8cd3255e061472252af81ce036407190b51d2e379c2599305086e430c32390baa2e330548608bf9052e415c66b8cd3052217945ca4bf997f20d3a60ac1af1ee52ad68b8936e954b2a9451c821f15692fe660a85e517f14a9e64a8c9b0d563272952c1f11f6518ee36d863aa243086c8908284a34b18348d24b7b80fa) (q (ReplayFast.packedGroup 6 0x7b48419009042b3d541ec806502d63d3a0dacfd3036a42d42ab83e9215a00fc22a821508122f9210ac3e9215a1154020944f2056172c04b93ed0c7a199c74b85ed2276430a0dac04101ee42ec10181ed210640247aa83d900ca05ac0458d1f084a043617a84dc81f7430407d90b50f9a0a645cb40fb8082513c81585570b9603dc85d810d081210b48568453038e430c3d8882b01f5043607b90bb0082513c81584b30cda430c2ba93ed01163a5c03283a7201103de33f908c805f00b400690c107ea415c01780f7021a42d40da90bb03e60824804908300ca31cc7b941b58c9e01041f493ab215a08cc2aa84552056172c2f6885310ae45ac8a882f11d2e4fb41d7840902420f7c01e8edc821b0104684902b021a42ec0f982092012420c03281159eaa022c21284351fb504362e58437006612cc25693ed00ca18f433284671d2e402486182f11bbe49e207bc0f7216a04343468b96821b42d486083e9215a2e5c22a8689092218ac5c940f7a0ae01048609341215a1554684902b01ee102421b829f21763a5c32682f11f921f048b59009109a1f1c0328f7326da0a5463990c304f2478207bd0c1096612b42338c151d2e25fc31e80330cca01943b8402fa0ae00340168fd3005e07ec0ff81e7210642ec804806527125044179822900820c7c046403380824e6a017d0c120ae3f4c006802d07ea00bc2048033216a193c07b90ad07d21a34086849d17f504368608fd320ae00bc20490b5049e0434087c0e11d2d043685a80f7215a0fa485d849d107a085207bc4550c6500ce20485571aca359c240842d086e42b485d803f038e3af432687ad0f6213849ab878b0ede20ac41788330b4e16ac41685210aee15e42f5882522f613fc0a380f7021900be8608fd3005e42d4019868d012f12744e9403387d242b422a84a30c6500be8608fd3008212cc256846712fe18f41f48665215a430c0e385c90f4e20a493c800fa3da4022006c02d1bce0034017823d240242ec04b81f9041a0eac8a4900921064314856825705760b4c1e5803304c240ac83d8edd1d2e06d404e80f9184a01640074097847a1f32017c02d001a379c82b80970416081c85d90830aca0b4c15d82d51dba41ec8629247005e03e485684b9022a01fc3c788051221025e82b8de7012e277482b8de7021e10248f1829fa18242ec2a590570c9a012c05080b5046640ac2e5817d201209ec861868526da15d4257884908ce3e8a0bec57b0b4e20ac3dd410fa0ae379c8f192f10965025e82b8de72182277482b8de723c6379c04b804b0142299405a90c30466190c815817d2012043c0bb92cb123905f69ac8998821f06e4035911f013f04e40144097a3c6159402581b9014212cc2568a65016a18f423390c30b92025c804858900d6447c2e0827702720d6c190802923c2243a04bc9991a7e49e2006cde7218200b41fa8fd30aae025c82b81fd1ea21ec4415800d0812037474b809f217619349b68bab11e5027e4ee81fd1ea2037474b87a722d62994861809f107e40aa04fc1fd1ea2037474b87a722c6266404dc26d201100366f383f5005a025c04d800d164a12ca006c3f5005a3f4c82b81fd21823d4404d84810f4e20a48b591631aca359c7f690ad001a18cc75e845126ae20bc25984ad0c7a199423390c31332186c804817d20564dbc04f876b0c3100360168fed215a3f4c018905703fa43047a8809b0f621dbc3d6878b0f4e45ac2ab829f2056093c2e582f11d2e028405a84b3009218f43328edd0bda430c1eb936f001a01f4087429fa0ae07f47a887a722c612cc33290c3133240240bec0dd08b1026e4ee9056812f43047e985571bce025c85a817d1ea2026c3d387b1018a0134414882b2176513c815829f081203ec86189411d2e217c8b8429fa16a12cc256863d0cda119c88590c282fb3f4c6f3912f03d6080433f9009210612bc25982610b124ffc14f83fd09ba1bcc17a84472636098c12f91fa8137026c05987cc81f718fc9b5409ba15a42d46f38557038e1ec4415809b09661024054944f20563af49ab883b1b7e071c3d3916b051603ec804826105e23a5a07dc85f01dd026e31e867f0cda42ec861841326d5025e7e98481012e42b4026809b225e3fb4217842127e1026e02685571bce3d443d8876f093a129ca2785e90bd9025e7e985571bce104422a82d10c6607240f5885b20123f4413190c2805b026c856809717be00b204bc09b215a45bc7228de7005a27ac7e98e4501f6379a016c09b215a00b42048e45218205f421683e9164245bc85d90c1216a192c7228fd307e6402404b82550d1a2fea04bc0db012d0fce0f68bab261e3ad20bed0c1013642b4722802d22de379c4f58fd31bce102463590b5085642ec89780d71d2e2504861863f2621026e016809b08120fcc2838e4520ae05f486085fb086e42ec2a7848100720f2c1fa8235205606d404c80d91d2e163c86186470b9e15d49b787d10f8221348a8913f26da168c1f086c704121a9417542358ad6175411a85fe8bf7415c72280e7216905f62048b210aaa3e4c0e480e70816036442d90b501323a5c0be902a8a0f0fcc04d8507218215ac11f93a88a0f026c01684091c8a2c8428390b5086e42ec7c981c910b615542058f9b012a430c4a08e968a0f3e4c0e4885b0aaa102c7e88099012a430c502902a87e7) (ReplayFast.packedGroup 6 0x15145f74855830e29e2401c187057a063213fc27f1ae118069f986008ffb1bf481642879d860a1a316cec30c591d760c3920c8eb70e4c8be46ed8d9e48aa346c18717cd0d5e1ab8e768787061c903431781a605dc18b4361816e123c662435d830e0ef41e1832b0e9d0b161b282c4830f1bb40c3899885872454671418786ae061c1ab836106860b0c346885506ca50747d742c38eb61c54161834306ba1ff464d92a70eb91ff638a8343192a138488287d3106220cc61386a10f9e4914401475b86ae1ff43ad836106861a3442a8877117121561b08ad68d1b0d5c3464187830e2152346c18710aa0d5c346836114ea072c1b18de917a91a363fe875b09da492c41d87f706c21a32401c4e109f20cb41a186d1249223f42ca8c8f16ce128c03f841d0d670f5c648468d868622e2336c49119e10e764498fa911390c963a6832485870b0c4cc42c590ee0e72161c6ed06ae0d845e982c30cda061c1b0835706ba1d543468181058a4fac56b891517a90b1618f834322a61a84162880306c63a6a346c35d06ae0d841a1818114aa13b4925883b0fee222c3e6466d86c20d5c5d842c38cda061e4cc868d229e1a343fe835706c20d0c5e98bcf09c2441441d87f705261acc1d0836317621f341878a5509f2061c161468d90b61a324eec4e119d51b4e36692550d721b4a4e9c6b9255526e61c581ca90b7216c4cc838d03964c6441d87f70ffa0d0c1b083571172295242dc7fd1332245442d499986c20d5c5e8499389461274673497f841207bc78c4949871a18e406991fa912338f44489074923b35f46b948f39be235cc22d8e02917350748ad87cc9123116c830486383da370242fcebf17d63e8242dc36106ae2b5a3c5c9b90f1521561b08bd8909f1ccc38a8c368bf3124c2fc483d84fe448401442c38da21bf409a82c29033030457548058286215462347fd86ba50aa3f3cd8b1e86081477a47bb9e7a38840718d908f1f36348a38e1c8f17327c45c8aea859f4c1c87042c3859e0b0c182477b861e49aa3bcc32724651dc635585848ed72b5c02e8bd48e57179467746fb86ca2be2376c361069d1a361ab836117a919b61b0866c8ce703840738d688cdb0d5c5ec466781ca3822330c8551e5518ce9428b908c37186c75180e51c1d186e06f80d71ca1186630c8e3501be381a30cc0d701ca3a0a179c4090b810436179810c8bff122424e8cf889570f4c92142d189560b447fb45fd893a2df22fdc49f1a790bd617a8fbb1b9208148294459886e01148f6441188221162039c4db00e50e9e1d38f3a8bdb102425945e990be1e9c7a845d180c622422e6d4070b573d542c345798dda1bec2bc458f8de61c1c7aa8579a4ae0fd2255c2d109563eea2bbc2dd0e1514862a0862f1d85141e2528992895707ac6e44459a52638e2229c16702b21372223c56522d910be927819e8843493c0d34415a2a224421d3c3a71cdd0fce022939481ab0294036c0d507e601b2208c4111ade03646bc441181ba038c70543f58116023c27c8eca87e701a406a43d981d23da21d5d16b00110e9e06e8d8e813f077404f435b8b121c1c548411580ca010408a42f585ea369c1058fcc85eb07fc0fe8de285a330240fe81e71b6d0a7e23384aa849705947b64229a61e4db20dac1c72151045e0208f54821f45340d940fb807e03ea057d407015d03ee8a29212815f10dc019904b011e1bcc765402f81322ad40574013886e004a016d3910065004e3328d02801f09bc342400d87ea00b4006800f12163f4a007c00f048a00bc02080b5021e42ec050944f205603ec009866128b9004e2a890b51d2e430c32284692216218c426801304060fac8db9082802715d42d384090025043e339912c81f7003c017804101f5003e485802f022e42d482b8041001e02d4050810e801f00bc08b90b51fa6415c00790bb03fe08a420481b5277242b2114c1ff103242b420781b4801f08ec815804107d242b400790c30cb6025c2138439049607ec99490830de608a2125c09708120fa40da90ac801f01040078409084e10e40da81fb03ce420c804941104533d5426e41b5893a18ca007c041036a079c00741b5a5d21e9c8b5881f27da3a5a08bcfd320ae010408b9443205606d4861865f0bf9045e08b90bb03fe12042ed80a9047640ac0da90c30cbe4c142598e97081210b404e90ad25d23af431987a726ae45ac41882171022174423041b5822e42ec2a881ff036a1024216936d215a212c3d492e8836b045c85d864703fe12b440c8467215a442c63892e8822f19c4846402f921600ba07dc2450cf244b405a402f9fa6045c85d8551225e03ec85a8de7005e06d49dc843e836b105404b8ba51326198485690c30aea169c42587fd093a3c1a08bc949005d03ee017867928b9026e98e9316805f00bc025824b0fce415a017cde720ae27746f390571fa607f4018802f2176154404d840921ea15440fe87b1105603742e6409b9fa615446f3905703fa12cc32f90c3174a42b49ee936d26f6212a017cfd320ae0314856855d0ce212cc204848103fa176c05493491d7a18cc3d3935722c645ac41880dd10223a5c230858f0896430c9b78999013640aa006c02d07ea0034020802f01f608f41d580b52292431400983eb215a10240a181211dba12e4488803d022d03ee02090c11fa603ec0da90bb0406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c1e081470f2a0ea4088943e8783051c1e087950dbe1ecc957444f862a2e843bb43c1875206b425b8111251e1b7c0a3879507222c045f7863d09d6492c4178dc3161e4a846f486c30e2a238c4708833105a20c43e785ad231a1b7c58283c10d561ab43c392cf0e421b8c3ad83450bc215d42278be2896f1b7c0a38795096e502495744b7828e0d7c1509409075204440a3879509d606b425b86df17cd12de3ca8a328543032415043a9828e0d7c1d44351a1b624d492041ab818246920a3c1ab028e4a3c61b4147828e4a3c6184147828e0d7c06484b70a1213b49258833248a14843a683bf06a20d8c8ec86bf099237d427687891852128c615841907ae30ba290c5090a424a3c5744521930e13b4925883510de20bc40b91310fd64a3c6168b51130e30ac2f28a050522410c05b92091852180c8c491108a134a3c534896712d2348225bc4b7251e30e2272c10b02121d82260c9b113321f6225bc14706f30d7c34a437784123802167cdf7123a03740718e10853b044457c4147828e31f414e81ab86be03240d5429d828e246457941ab852e384a0a3c147251e30d20a3c377028e06ac1af80c922be03243a78db2828f0ddc28482cf104e0e44260829d02222bec57c8af111ba236436191d90e2a492c27284b50f0e1a5c35592cf105e20c40a3875b1b8620943e784b725421c841a2857f0aaa17245f1429d86ee13041af80c906f21d3c14e83bd06c61484646861115f114861b18de906d630e2260c2cf019228c40888df914d10de60648db286ef0de40d58376878f5024670437986f2502461a437986ee0444167882706be0324925883323560de41e38521130d0f1e2608ac086f30ddc167811114610b3e14b88cd035a03241af83c70e9e1b1437480b1238624fc09082cf06f2213c95787731869213e090846f0262018453c477389d6233c1b1877301162f9444e82332722180c33486630c564874289882f123e370c427491f98122d92467c06527ea04bc53c477395b213dc3b9817100da09f409784a91d9d1dce27b87730ffa05c4119812f050600a43158176919b06b41bb47138bca1c4c98b4379835a0de2080c2e702020b82267c57f099d0d4606483508d2b03248b3437781920ddc63d43a981920ed21d2ca9515e90de60648df886eb07dc78642eb9aba2cea167c35f0166047c99f40c986be032414e83a903560b3c3a6911a859f0ea40d5940505d60b3c1d242eb875206ac947835f01920a74a0282ea859f03241d481ab170a50140d5829d06be216c1ba82cf034606ec0dc81bd1dc20ebc60f42eb8f2a2e140d583790c7a0c3434a839105d626f44dd82ce85d730d461782eb18711a5645f88c3059d0ea61d4831d251e2d421e0cb0714662c2c58782eb16090ede9478b0c87530c74194928f061a30c46758a68846f0b6457440c98656032411b81ab280a0ea448f8921059d0ea611b81ab280a03241d48a1d143e0b3a1d4c23707520dd40d5835f19650ea611b81ab280a0ca406483a9034602dc1db8a05142a284c16743b7919e233416743a59246249416740c9846e0324947879516a1032611b8695074a08dc9478b85035650142ce807b05220edc06484a707810ede148807b03560ea41db9307034602dc1d78a0519e20f0624f8cb4874b08dc3ca928f170a29a2064c1ab1a060e940d181a1075e135426c84db1bf638042578d0f078203246424d03a0d641c48258dd499e3373c6e68d0f0782033c2574237863a08da109c21316712f9e9738be6846f4a3c6788cd5251e2ba46788329043e29bc63f821f130e049c5ab85850d5608da67cd28f150d33c6194928f061a29a45a88ceb985e2ba40939274965312745944c21a1fa46b426047e78fce30846c2820b1e01339e75581f31d7131c66738c7127ce4a92673cc711b62079c6e04c719baa4f9c7e04c6b89ce12fa5d3cb391a76087c6ad4a23974e2b3227ec07b01d9139698c81111066288c57842eb8d8613b438a92cf0d563094272834509fa0bac2e484550aaa49c43f44c258d861c54355920309fd30863f381ff03fa365a60acd8f1b3a1c7c6cc4c099f0e3c5c0f98f4085b313b409382d926252fe627681271a564c4a39bc49b0e6e40025f7ca3316162c2458783cd15852fae18e82e28d8b061c80c43ed84aa09440e783ec8d831b14360851a97cf2c2458584c115852f9600e8ec89653129c594499f933e492a5d5c6a10e3e44cc387435186d60d42548c291152115f6148857c85430a741504ba5828a061c0e781cd0c46151c316821d222e09440ee91e49723061c1738889049d1d2e3a793ce8a431d2c84d42278a5e14820efc36b06562d143d9888b03be09bc531826d044e3b0c8ac4b8f837e06e43ae4b8b936a18b2356c3db0d5a4962592c6af253d2c8603f91e894f329e40b64ab58e06214254fc1bf03720b8254ac6ef24ad2a4628884a10b3e267a167c375059d29e60b884f701160054022889c94cb18fc833435186a250c2502c07b052224ea354c07512751a8e9508bfd0c12181435486a3227d27ae15791a093cf180c8d449998d42041c17348fd93ce2baa271c4e3220522e60c3903e913b061c9f44893830e450a402c30f100917a60f585e88e33061c38c488b830e452a34ec1870d390b960c382e485c7061c17142e7830e0b9a170c18705c10b7e0c382de90b7) (ReplayFast.packedGroup 6 0x144c41d8dbf03bd0ea65e7808115be2d345dd42e381022b7c3ca8bba83bf1f34a0e8c1681032eec1a78bcf0102303c4a282e303be0602171c3b514ba13b4925882f024e2f3c0408c0f0752304c4a1894706ca103496087a1068602dc30183210f9a0aac41d87f7106646ac187814f073e041c14582df05c615bc14343b5979e020460784f9064e0aac090878522460b7c35d93a887532eec9f08bce81032f3c04093e1177502062758c130d8602048ec834e8103304c5dd8bcf06ca02040c0431985160c641a6437986d625721b9ce0103d6406a1b3c6450c823f9c80b81eb1bf90d7e1af906320da1904837435f86be192c322907286bf2994832434d9b7a192432790ee8633191c32890e6854329545e98bd5079a2f6214bcf39041636320d5c25d04b63b0a0c9c7150fa5064638a839d0e41051e03d893681ab025c0c840c9828e1e5406a83b7028e03541d48795032603241af836f077e1ecc585419381aa051c3ca8193251e2c1a0c9c319028e064c36880d50f2a0d7c06484ed03560a5c1b7924b105e20c441a87cf10de1ecc150817711fe23bc47b8fe916521794395872106e602dc50288d4854304e479281430da2084415083230036086c128824d010e073c99b862d171602dc257834d165a2b3c248807b00a50d365028ad3091e2b22191cf2506cd0c6606a81470f2a0d7c0648319076a28e218cc14703261b4406a879506be03240d58b29052e0dbc7928323147628fc4578a350a2e1c5423585e5106228dc3e787210d4204e4893831883570de40c9c14706be03243a583a9028e1e5406a9409161506462838d1d093234da06ac1470f6603544de814703261ecc09c80c906be0dbc1df8f250d2a0a5c368819101aa084415081ab063326d40538366835706ac66c42a1839a449c12682550d7608742fb42119e4a02cc05881e3013e0c220f1c0b32645029e05880a68357334c5b8807b19823fbc5b8419381aa0ea40a387b319a9064606a814706be0a5c1b7832319f103561d4814706be03241c880d50322064c0f1928f052e0dbc79283bf197643ec24e882f1076337440b8dbf0356331c6678cdd139a272c4e486d102862ddc03d8291078228145fc80f322fe1f9405b884501520d34820841120a2023c1f5938f086e496c09f82fb039a147a0f1c7b319c1064e06a819306f24a3c6724193875203541e38d62832303540a3835f01924a3c1da8a8c81ab143c1d481470722078c94784d1024e13b4989882f106220cc8988dc310221f3c14b836f0e320a8438a8319137e270465b8ccb093a12d41e780d519de1c841a286af0d4e1f8c272913f032611240bc817b08c2117405684b90ec201dc5fc40d58a1e134409384ed262620cc4178dc30542051c1b781e3052e1c649478319199612d41e78795196e12744e089bf10621f3c2d6913102720ea41af80c90722179c2f08191032605e40bd82110d421c7c3539127227e03521e7c6c9099e4aca06ac9c31e4a1b443e087cb270a0f3c4da84af1986409c28580d509ea32a21e7ce871d223a04316829503de09bc73e4211893a08443de9259068a042c22d87e30ec201dc2414191893a270c4e089bf0e2a03241b78f25052e4c4c4178dc3106213b409c850f072202dc06084e519861f8c1a287d30d42449c31686030c6218dc39984fd0322041c3b6845124dd0c6626882a10e2a03240a3836f1e4a078c14b8719262620d443788310f9e20bc40b9131251e04e436883a9094e1fac18c89b70b0a32fc2f284b70e550d9e04f86068633129c38a836f052e4c4c41a886f10621f3c408882f1b8644c42768127027203241c88b2506ce17943958721068a1a843f19127109a1f6c1e78193140a140c18c845d097225821e7c5e50e2a02dc31686030e661cbc904873703221b24148931f21b616a21b3d31306de0a5c41887cf072226bc4d6836719de0d143f283c116d50d9e4d689af0e2a4c4c41887cf164a20bc40b91310fd60d7c1c885dd06ce0f3c5028b6a879f4c4c417819109ca426442b87e31d8a0d148274367a62620bc8988831024e143c0c9876d017213941e742a1828e0dbc0f182970e321344150928f07220d9a27ec0c905ce2fac0e7909089cb02e405e87db09ca25845fc807b06310d9e9898831102233444e889cf197a337c24e85e509fa14148de8bdb1fea0d9c05580ad017a035c3f6876102122fe227ec9cf13a24c4c41887cf0e4a0d143f283c116f1134615081e3251e051c09c86d106be032414b836f0e320c8c7928aa70a2e20bc41888352262205c3e7886f151e1c5454488c315021fac2f2872b150612de39086a1224e26d41b943c180f628145fc80bd0172042c084876486e750ec3018bab09a226320f1c2a10752051c1af80c906e64a3c14b836f279e1d3c65c849d1e4a4a8c989883b1b7e20c43e78143138e2dd403d8bf9020e0f040f182e7111209520f1cf25027207340e781e3013e0fcc8bc80530cea09420f1c1cf039a3c9418082af174a445c299821b03c50f0603d89c7015202cc05884fd25c6027c05b8d0119890dce1d4814706be032494783b515150a861af8695028e4f841af82a10752336c0a383a906e60f0436c84b727c22dd225bd313106a21bc41d8dbf00f60a442fc91651a62279c3a243c1828e0dcc1d488b527c22a2a1dac1ad07690ea60a387950782)) (q (ReplayFast.packedGroup 6 0x500c1eb8b35092a318c7b3412b832a053c095829b02a606041e08a2f220a20cc56a882d069e25ec571832106f60b820cac34f032a04ac0d88ae30536208456a41b1832a04ac14d815303020f043558add166a2b6c27b91f511fa0c740a64195829e0a6c8cc414f82560a6c56b91cf176104ae0db815303020d941e084e1249620bc6e181950a1a1b1c36484c90f4605e40bd81b1126224b45d8812b258202dc419924510621f3c2d683690c060a6c1a781870642208452a814f06522f3406186af09760c943904329878213849258833248a48445e48bcb280612543ec83d71eae052420c414f878213840a98181249620bc6e18365032a131c085814e836f054c0c0836507821384925882f1b86065428686c70d9206c4498892d176204ac41887cf25820da414d872917a618141a781870eaa2c947bc884706421f147b1929b1aa2096479a419582560f040a9818109c206c4925882f22620d9414d8505237a065452a8125149106c61df83c102a606041b2887703620c346bd41b1830e06dc0a9818106ca0f04270924b105e370c28686bf03621a843d1850302560a6c3948329176e0cac8b782e686570634054834f0d420f04270924b1062204442f91bf0eaa1c7c28a846307ae2ed2194c3c109c2054c0c0924b106646ac083812114a6435c46b41b783621a840a9818106ca0f04270924b105e370c28686bf02560da430192c1016e3b0c0db42e1830e0f8c4458257168906de19082ab05c20dec1a083b3227906c60a9818106ca0f04270924b105e370c28686c70d9213243d1817902f620cc92288310f9e16b4960836905364a2425d8107007a0d3c39187210686063419281b1036e249c155833f0a463bda192c5c90aaa0f2c270917301861e7402c88610c2e190431f82a10836146a095c15303020d9414d872902561d4c02e8f7906f62f02095c3c109c2054c0c0924b106216b419286a109760f2c944803d106620b441792c11b8644c41b48365125a2f5436192990dc6141438e871b0a9e15d405c80bd02560652192c1530302063c14d876b0782054c0c083250652294c8788bc08653054c0c0836505361ca43a988a4864b054c0c0829b00ba0cbc5e0429b87820c9414d832906560444197c1350f0a0c7c0908bd509f20f1c622432b864a0a6c0d4878515ad0ca61e0834f05360c9409a81a909c2492c41885ad0d424a24083832915ae0aac18f91b315c61a346f4836306fd0ca61e084e1249620c42d684bb0e2a1f3c390855507964a2401e815303020c94417836506d24b049ef91d90b9202e405e81790d921b1c8b98e8f12590c9614d81a907821384925882f1b86054c0c0831d064a0d3c38a873315aa2ed430192c1232202dc85c8bb8864b0a6c0d48ad50782128c14d8153030206a418e84e1249620cc9228831102220bc9608bb707ae0d3c9ef91d90a06132463c431d86ca2b5214dc29b14a60a6c1e084e1249620ec6df87f7106646ac0a98181035e1f3418783c1283a01ec1cf815106c604940d380b701a6077c2488bb88537054c0d7829b02a60f04270924b10761fdc6df87cd027a06041e08a55061e50741cf83631012069c5e680b70922077a0a7c3c109c2492c41991ab02a6060486b814e8537054c1d481ae82a70e449df8153064a0a6c2228bc885370c948ed829a85431384389429b865e0d4c1948325063a061c19583c10e5218441b183bd088a0a6c15087cc865f0c9418e86d112aa22340c3832f020e06340548325063a0f041a99313107636fc1b783bd0f9a0a2c03d921686a722dc192432f878230341928a630f9a0cac52a83c100f62fe2195c3250f2a1142192c3c1220a054c5da8bb106a60e441e088310f9e0cac529836b069e1c54192832f08e20ef44c384a709410c961e0834f09c22f04192846b05362efa195c3c110621f3c0a98bb517620d4c1c884e10e520d3c38a8411130e129c1b5835d08d62f0419584a18942498c39044a1878213842358bc109ea0a2c41887cf0e2a2c9441a886f0d421a9c25086bf05c61c3c7b285950e59128641887cf105e370c49389292566182430288470fd22edc1a2872a88d720cc41688310f9e20bc6e188b2882320cc4168bb10722223c5e086c3064a13fc18a8b4882a710440a983c10a2220bc25a8817107636fc3e68833248a44c425084e1096e2b543f58a911642180c1eb846a896f054c1e084b506d6068c8e280b7129a2ee225ac445082111ae2cf83c1094201fc2be841b016e0fbc23f8bf48823054c1e085111066491425084e10f9a2c841eb8bca864b1b0c41788311066370c3e7882d08d60c3427f415382a60c9452a844514a5054e0a9894f0781054e2048411064a0ca43a687cd011e054c6cf4329978211145ea432588220f04432882f1062370c3e7832506520a6c1a7846b178247545ea446b8e2a48f42d091ee864b10243a6832f10163e141eb8325176d11462228ad68823104460e83c117f62cd4350898714c62f4a208c391026e2fea1abc38106ad10368b48bb887d71d0c5e643cf830e06321e6cab518e10f1e17393ab24910f065e88e8f17790efe38a834e876f16b43508c6a876b1dd41958187024206b48e184f90d964ea43fe43a98556061c1be833a85c71a8438f91e68103302c0408adf179e2eec3fc80b7075206a452e84ed05c6060499c8c030922) (q (ReplayFast.packedGroup 6 0x231c2f2852f0a7a17dc0d78f9d1316230a113c227130e089c74789c2844f032411382930522243a113c3f104a2139c538883b1b7e129c05a83d1003200841708603133e165411380f1016e12ac04393e2844f0fc4253825109ce0b84301899f0b2a094c11383d100ea01f458c89ed0bca27da170c25307e23b0c05b8a0512261794492425387e209442738a71106a21bc25383d1203a19542ca8603220e3b0c9f180b70d5109465038585141a13b4538883510de20ec6df84a7044e03241e885e513b60a4c80e86550b2a180c76180b701e22b94128422789ea03241138abb13aa01f427a80c913aa02d400c802101120f449c793c51bdd089e05a8019004213d404483d1044e284450489f3094601f49c7913513fd089e06480b5044e06bc00c80270a8a4e3c18b84aa84a327bc503807d127602dc25984aa844f02d400c802109ea022411389ef00fa12942598d94844f02d400c802109ea022411386a10dee1bfc27d8d9f1ec627c40a487bc844f02d400c802109ea022411384fb13e2129c119c4b31f1d089e05a8227020e0a4c00c802109ea022426a87050466094425284b3112509464f8893b17f202dc0cf88ec8467006401080890ef622c2113c0b50032008427a808907a2217c382877b044e22c46bf4227844e12e47ee8f56844f3ec47b041b7830e0652064c0c9000d054e1328a7a816b054c05a81ad830e37fa0a9c1a9035a054a0d8d409000d00be01c802e82a705dc1e98007036212ac88392ed04f609a40a941b1816a061c09093c9090206dc0d886cd046606542a085450a5e18bc7258226846715042a2852f0c5e220c11341b1930a237c28b882f02ee0f4c4b589a1036244743d041b7865a13e40bb83d1003214f429780210bee296433a8671011613e43b1934e832b0944003414f871e1d543c58f78816b009400c80b501924f244b58181029e3b0c05b91070902009400c80b527920654a0489850363145c41788df258226820cac181029e3b0c05b91070902009400c80b501924f24013853700420cb4090889d047a08cc0f2828106c60e3c9e5812511ca49fc41785171309060600c80270a8a0c5c237414f804a006405a8177029e09a423a827b04fa054e0bb862b065a18e406493c90eaa054c1ac878a82a7416c806908721962a5c0f78b96829f12ac090832d02ee18e43158025003202d406484b3030a1d545a7412b992a1acc647408184a6001e0c38007025602040a78a6703522f5a0a7c08119da001c0408a55241e294a040c0070782053c0ca81810db248dc30181b101020d3c1708473036e054c1e042e1a16628ba040c195029e060436c80810f3106c60ca814f030248dc30186d901020f04571847322d2301a0c0c18101022f020c0cad5032a053c0d88181000e50a452941b1922a0f020cacbb101022f5456b814f032a0c7c09a86d902420f0408891f5031a05b427b80410712487a0a9c1531a9506560038a54810306545d8814f03621b3400393b5010228bc27c8121065a1b4c14dc6bb227a0b9a040c3c10102441441a886f069e1b343f09251219e45a43018bf5180a0a4c8d441b7a2d2296a0d8c007029e06043ba83b514a90656003814f078202042708321220a20c42d68b8f27c21b7c52a8933065e1aec35c9118829f053c0958bd90256001c533812115ce25941e08ab3010206540c6834f18024eec0d88c23122a4a540c08bf3238602141bc41b1878204ac0038a67032a300424e8121031a4eec0548ab3107636fc4b292c900ea01040798379283a06020cac3c102562b9c04088310b5a001c533811118462f1419684f907821384090832f0556448c35d93a90eb9001e0038195036e0a6c040818107520f048828833235613b40958ae7024e06c214dc195000e050c18141df86f6222a0dbc00727c206560ca8181000e06dc44c8bd30f2a2b5c1e084ed249620bc36c81df094e2f543a4896307d5077e09383c109da256c92541b782562f620cac195024e0f04276941f036347043e6419582562f64003819507162b5a0cacad7283a001c0a7883b1b7e20cc8d5882d078204f40d380b7099606545e984a703bd06565e4812b17b224cc497834f010206545ea84f50c3d0656355844f0f99053e1e09105010104b606e80e92781001e1a7814f1762001c0c083c1025a2b5448a8bc10d9a1f84206412d878213b4925883510de053c5d880070302065436689b3231e261c096860323522eda0cac007029e2ec41e081810286376c5e084ed249620cc41687990d7e13fc040414f82562f12003cbb10722050c003834f029e04ac5e287751781053e1e0814f02a7041c3c38080829f0f04276924b10622044095818d010202a43558bb7178a2b844c392350b620a82095c0810536053c0958b4d02a624ac1ab41538536061c0c680a9029e0d3c0958b4d032a054c0c083c109c21ca49258831106616b44168a53176e25ec5e081b109ea06dc75f8eb30f7a12f43aa871f07aa4bac52c8bb8836f053c14d834f02a606041e084e1249604ac5a68833105a0654529897b1782061c0c680a903622edc41885ad0e2a06dc15084bb130e0f542dd934d23360334933930c836f2d340c3834f031a02a45db83c109c2492c41d87f70d4212e40db871f237e45bc173830d283a0e820dbc813078106c65db83c109c2492c4188811176a) (ReplayFast.packedGroup 6 0xdaa04fc1bb013d0d7609e835c8bf3488c91743bf828a0a641df45f598ca3a3c65c45f3851a01ec6ea45dd8cc229dc2ee8f2a8be31b5434645e183da36e22eec805153117062a186bd05c916fe5bd891a8b63077c19845a19c523e340738f488aff018401044fd89fa15fc70280e71cd115fe07086b08afb3ccc7a08e7301ba3652297c32f1f8d142e22a91f28a133d047a284551e7d0d7e1af80010a1614bc6bb435f86be14222a3c123023a00a22a2c2ab0661150608e8123004114f66c38d8b03ce361229bc0a100d600a2297c6d70ce5148627586e127b64c5a28fc2ab063e0b7a288cc9b192e044457e42538da2094a046c4090119143e0fd8dce8a17038406d8d6c86bf037c1af450999d203a433345019f7e14041028fb889cb139414245078db20c2a280c20b1f7d13f67a08e2301b239ca27dc49d093e0f2a272c2ef0505135618e858485830b043a244d184f64afa0c9c4eb03250d7e36b8ce901ae38ea1a6c659263a144a18cc35f063219341a644cf85a60aec8ba44c78f6e496225bc1871ed912d60c38f728957261c7478a88826f047418b400d830e0032053ccf5026e342a003c0a7000d006600c80068423084400344a19722001a1bfc37f000d0886110800686d70dac003449591d6001a23ac80f000d11c6773800688d747fc0034463a316001a228d137000d05160a28006888b37cc003442f910a001a1a8c351000d10868e3800686ab0d5400344198c5a001a208d405000d10368e6800687e3449c003423f847e001a0e6c1cd000d08f611e8006848b0914003423b8476001a059c0b3000d08ae1158006845f08bc003422d845a001a10ec21d000d086e10d80068447088c00340b18162001a1f6c5f3000d0a6614c800684ab095400343eb8bea001a0e7c1cf000d0936126800687a706fc0dc8121065a0b7a1dfc3bf000d0f4674789868797261c7478cd2876b048414d89eb07690f261ac870e878f420437090b68757458c1d543c18da204fc18441e38e2a335a00cc01903c50c8e00c83228423006410843bf80320fb21dec0191369033e00c80ce876b006488c43a18032489a1bfc0191079027e00c809e86f30064217436f803210821b5c01924f909fe00c827e86bb006430043598032468a1abc0191f490d4e00c8956828b00640a24175803205d20b4c01902d10d4600c91dc844b0064112434f803220da1a1c0190f0504fe00c813e86830064420432f8032456208cc01902310cae00c8546805300640144329902216b41a84325862a309218ecb2f043e353210cc219000d0b8620485be85831d04366875884a713e4387424fa04640d4324903c8343006492781a08357089c0d58489092234da113c493093e129c69641ab9a8e127469741818cf202020bbca5f000d043e127800681130d640034027816e2562010c019037a2ffa00cc08902ee03241f8801913ca278c4ed89d90d562cd44ea92cb019200644f2808913c6276c35589d90a8214bc35e853d0bee1d648d389e080330fc40bb80190042216c31591070902145c41d8dbf004e043c48a8252821f05dc3158ec3016e441c24092cb011227d46eb8920804f0fc400c802110b6043c0bb862b220e120428b88310f9e204496580270e42140438a845d05c2283a087c0891402245447740278042022406481770c564b2c0038299004e0b843a940278bb6022429b852f0b821a12010c01907e2022406485410a5e1af40bb83d10a7a17dc3ac8021143e282411389ff09d6245486f90f308aa144c47b8833129206044168a2512f6232a010c08901921d6429785410d7a0084013829320f1009e010808901921d64297853d0bee006401385e5052641d2013c0890ee22802012c187218100860d5828b011203243ac852f0a7a17dc00c83f1094e49cc419883b106a20b46df886f00421794904901d2076180c2e78ec321ee098405b87c1203e043c0784021811228042c285f1122500661f88089019200643ac8a21144e343c492859d18420c4484b899b063e234200cca03115a28340448a2707e205dc1e883c90032009c012802110b64b2c31588fb13ee441c7728b3507ae1a947c28f810cea19ec7bf82c11ef90c0e0d481ac85c30fc41708b35136e48dc4be42e1935648dc4b8409b813646a2129c6ab11e109460c390c4844f022473c8a1e816b02a40d6408984a6089c0bb80890c4e286a044c25104a60324113830313e202d400c80210112277c03e885b11ea06bc1b28d91130a0dec4de4253844e216c11383030192094c4ea825100fa02d400c802101120f440d793c51b25094e12980c9016a006401082270606022412882e1063a216c0d784fb11d90c7612884ed04a6492c170883b1b7e089c18180c9016a216c0bb83d323d602dc00c802101120f440d788ed00fa128c8e880ed1b2623bc33a845b1b31094e0648253044e0c0c128817707a627e44f4807d09464ccc417883b226236fc18e91eb016e132c42d88ff05b20e5c393431d8192094c113830313f2094405a80190042022427d885b035d0c0e0bb83d124350b862768365155246f445487330c06441c7618481016e26942894251816a094445780c9118a05dc11388c904a6234c4638881105e4b0431580b71d85094e0bb8627044d094642d822784a2089c05a8177101222ea128c227016a032400388d11196)))) (q (q (ReplayFast.packedGroup 6 0x240228061011610dc85b802320aa06540f9874a8047061c004822b205202641308187001208ac8148061008a022c21690a9086e42dc204818d26de0b5475d87c1217e105476d4009830e3f3c0118009018a070c6f2806101ea1a9412a40f5830e00cc85b81ed040603d480341c3830e07f40f581c2818b061c0628255030a12da0dac1870b0206d2062c1871f9e07146f280090046098412d900701024dd406287b4838b061c01180610012071485b80330d4907160c38fcf0aa2008c0e287a7030e098412d9007075640a2004c18700463f3c30190b103b6379403080090b4a191475d83c71db642dc763803b0aa215d48c987b11056169c204840f0116011c8544645830e008c0ed8de50012191412a424b830e092a322c187049646122d2c1871f9e169482a810f03ce1d2a2d2c1871f9e0f1c85b81ed03690f1e0c38fcf1d763b6c01d87612152157412d808100824fb42e6858f0812430433e81d7217e497c4884009830e008c7e79081001207ec0f481c3a0aa06d613090068013061c8408fcf036a3b6c01d80090386061c011826d200e3f3c3d39163076100260c38fcf036a3b6c01d80090f4e070a0dac1870046076c6f280611f9e010c1e390b70b4a1e9c0458431036916960c3802321023f3c8b1800904da0ec48034009830e45ac8b180232052043c1308009200d0f1e0c3802303b637948588fcf0b2a15442ba86450e3a1ec441585a50b4e0f1c33f90be8e3b061c7e790f5006e390c09091848cff061c204840f1aaa42a20e1c18703863f3a0edc18703b641540118fcf04c2401c33f825b205119fe0f5828980620eac3d381c283b7061c08bc0e92161037e06e8de4818b1ea40624023830e3a5401180df1bca061c06e9054818b061c77681c7216e031485440f5822a420206fc1870046415474a80df01c242c206fc18701ea008c82a8e951f9e037c803805f03ce4d843da87a9038e42a42168bb281bf061c07a8041004641547e78a1723da42dc204842d0aa207fc9b690a9109600fc5564023830e03d474a8fcf01be3794020822d2052207c3e09145229a008c858811703b6401c50b91ed022a42dc21690810aa242a4101884283b7061c9b481e903da420405790b6822f061c34090c08047061c06f8de501ea08b48148e95103e1f143f79277216e1f048a6914500823f3c860802323da10c40ed4023830e3a54301900705124da40f49081022e501c38e802324ad037e03a81871d2a03d47e78de501be42c41169029103e1f048a28eed216e03140edc607215103d60c38e951c861d8c07a80d71bc903d60c3825501ea19fc0408fcf086e095c047904b200e050c36f805f0b02076c3dc87dd0eb642040f4831a81eb061c04082551f9e42dc07a81ed0e9d03d60c3808104aa095c0c38fcf216e1544721803701ea401a3b1c1871d2a390c06d90b08ec310c43adc71d00491d3e12b90068c03158430043b9830e0b5416983b9217d1d360c381f10e9709b48034727830e3daa305c1330ba205ca297c52f065507de0fb860a8a031404393460ba65e182c6da8da48c17081430546418082028432047498c9e3d2a3a1c5310a7e17dc34e473797864b841cf47359f8e0caa399c0d71d491cbe82a90b70c8e42f236bc6d71a0d17fe2ff8cf283ef4cbc10181f68e5b393c726863f1ca11c9e6ee8aaf1b49094e193825286870d0c0b747258532075a391c1ab1e611c7633e87030b851c6e14c825d21fe1d62283c13f0a0d1c4e25787128e33007407f8d1e8e2706ac7c746ff8242215234ec1b9037a043a34bc2e50d3a0ada2f0c5e10d2d0d1e1de83470051194e32987348dd306bc6cf46338c664a1403d8aa08dc30c8484746d782222c7236ac3bd08f51b4e1c1833c8d97048489146c5863e185a35ece7b01b638aa359c03114551ac6586811119c117066b1811116850a7614e8c88837f06fc2e045e18bc2402c0f58dea8bc308142f046978d2e3f52354c1f91de11a9612d80808d2f3eac0fc8da88d2b12740798781106a220233cc08f0b7e0002312c9930c4919ce7f58fb303f236c2199c33309462af22fec5fd170507de0fb820d1b4115362a7854d0a964362333c25d0101198640c8c3e8cab0a4c25546518ca228622ebc5d70ba6043a328d28323f1090e04e82428c970c7c050804902da190603080288c6f45541a5463183ea257a317d3a3069518b605880288b6f0ba49c345938db616dc2c943bb841a0eea313d307019e068a06ac1ab2222035230fcb970796127c5ca461782420f0a2a2c5d1010d063684081f7200d013e027804b03190fd621b904b0dde0fd20c0c18104990126020804902d9150e33f867104a91216242926c867720bc19d44cd816e48fa262c39320b10e462f285c90bce506c30b433ba4963044262928a82a30c3c1cf87f10fe61fd46e191ab231a054426284cd0a1a48bc925833b03c6356c59c8dbb18fd0cee03a830f2356052c41686df0dce353c0a184b91672078c0c3839118fe0df43fc833b075e1514023908482a301d41878151098648bc27684e71a9d091e0938365073e091c3f887f30a0a370c8d58c870a1914be2a1852e87833c941e043c9953e0f22308c4a51641181e01f92128a6f06ec29b422187da0882065c0cb000d0ad61bd88a306764b9415a832a8c0306fc34d832a82fb07cc0be436b9146) (ReplayFast.packedGroup 6 0x20c46e187a125822044315850d016e1b24363921107222d5422e83d716b502ee0648b53262620ec3fb919f017502fe0648b5306ca49445b240bb96b61384925883b1b7e1fdc4199245106216b44178dc323b22d1c26480eb01762d5425183c516ad02ee05b860309c2476436386c90d7e2404481851524221a845ac84bf0976064405f80bb0c1e0424085893881d72d6c27091d90d8e1b2435f890109962d5428a86a10d3a12fc25d819101d6042c2e4855508b6146a34ec0c916b613b45a986a1097e05241cf467f825e046c0b9467d81920d9433e894b18363bba33ec365058624541b28e8f191519de38587110d9e0cba0c3c1871a6506060c381808cd7061c3a14669830e3562333c1870d39175e0c385d68c8b061c3694543830e150a309c1870c250ad60c382b4809f061c02743bf830e0efa235c18708d50ca60c3832882ef061c0bb461d830e30522e6c18725c90bd60c382f4874f061c1d343d9830e0f622d4c187237d0dae0c3836a885f061c2174255830e0952143c187050d0f8e0c383e2849b061c12645a7830e44aa2d2c18710cd163e0c38f668b03061c8534579830e3a4a2a7c1871edd02060c380808a9b061c77d44e5830e369a25bc1871f85043e0c3810e88b3061c7594415830e42ba1f9c1871ee10f1e0c38fba8773061c8284397830e40121b3c1871c810cfe0c38e1e867b061c7e54339830e378217fc1871e250bf60c38f3a85b7061c6c742d1830e41fa152c1871ea50a560c38dc88497061c19f41f9830e0ce20edc187204d07660c38f2883a7061c73741c5830e41120e1c1871bb106d60c390b4832b061c841418d95a201ec51e4165830e0cf208bc1871ed103de1fc889c81eb36bc1b3862081bf15440f6913881b70a941a240c5830e475a012c18705a1008e36c8389063e44a2009c0c90ea100260c3801320aa002474a80d91c8606147b64009830e002485e8023218219a49824023830e004c82a90b11eda039c07a40138192061c00490bd018a061c0118e43004a401c00490bd01b6035c8588f6d1bca03dc1158013205242dc08b818d1cd60b54204842d0a9a42a401c80df0ff645ac94d4117830e002485e8013216e15ec814805f03b21ed416d929a81ef061c0048667217903161348e948047061c0118de5001242f412e9029004a401c11e8fcf03d609a428c8e94814307e44534023830e002485e8023030e43040c384b7004a401c0c3823d1f9e010400490bd04ba40a41348e9501424c540b2851903da42dca03858f0ba2360c19840a1830e3f3c84081e90a3100960c3800904c642f2011c66b218100260c380252162008c00480a11c8603140739055045606d481485cf0132085c13087c1200e45343c640c5830e028472180252162036c74a40a1830e00948588009047a415405080e11d2902860c38009047a148c01290b10046180c0508de5018a1a1c30f40a1830e002411e9055022e00960c384b701423794012905501c603d60c28e42814303240c380f7200e03d4030802520aa028481485cf032a0024022860317da00cc204842d216e1cbc854854f02f903de0c3800903720094050819501ea1904030804520aa008c1f991ed022a13dc09784252102347c26e827705fa428c19c839716cd03d60c38025014240a4004804520aa008c74a809d03a6401c8f68459081210b485b90a90a9e4db491488488143061c01290550012148c72181c3200e028407b818700c203d20e1c1870012148c721802520aa03641368e948143061c00485231c86009482a80a101ef036474a40a1830e009400480a122c61f1c82a9081008a008c301806104e2428c1cb829527361cba050c18720aa160497c9080804b002411581872052061c0648025014237942e78009047a390c04c82170f8a1fbc3e0884d0d02008c9a089fd01ee12bc8548409216e119c2a785750b52187436f87290ead02860c38009047a390c050900704c2035c74a40a1830e008c004823d069202647214023830e008c74a80a1001208f472180db21620a6401186032311037e1dc83e08143061c0118e9520aa037c00480a10096180c0e1852318a9070e00480a10a46061c0e1908102d60024050804b1eaa415401186032052071485b81f3200e01942728d1e838b061c0e1908102c63b6c0b580090142012c7aa82d5217e008c74a85650b9a163c40f811320921f0485484090829070e0c380090142012c82a80230c06082410381ef216e3794803852307e64e248f6828509ee04d421382ff09b903d66398f6c8143061c0118e9520aa03647214023830e00240118de5014203d482a874d032903d60c380090046379405081871bca0984803805b036a390c12d90290b9e026410b938b0f8102860c380a1047a4152050c1870096082c0f890b7200e01ac9c981390a6d008e0c38009004608f482a80a10372190407a90b70a46031207ac187008a0ebc0978061011613dc10481f32102401c13b81651a3e4c1c08683fd26a50316004823d008a0ebc0dc8641025e018404584f7084e13740c3811b0c0604e49fb90c1223e19dc14040238046031413081871c86002401180c5045640a404c90b1008a0ebc030808b09ee10249b787c122a2092c0c690b7086242a401c845707be15647b690bf02b2161c2bc8724818b061c8588e4301ce4152011c1871c86)) (q (ReplayFast.packedGroup 6 0x53e064814e8257032409547cd819227723c5c0c90f151f2e06493668f8f032495347b981922c423c8c0c90f211ede06492808f6b032477747b3819223a23d4c0c911cd1e8e0648b828f3b032448647998192312a3cac0c916f91e360648cf68f13032461e47838192275a3bac0c919e51dce0648cfc8ee3032467d476d81922dfa3b5c0c919251da60648b128ecf032461f4765819232523b1c0c918811d860648cfe8eb303243ac475b819234323abc0c91a0d1d560648d108ea70324562475181922e023a7c0c9170d1d360648b888e970324549474381922a6a397c0c914d51c960648a448e3b032464d46e581922d9a369c0c9184d1b3e0648c908d5f032453e46a98192325a352c0c913451a7606487528cdb03243aa465181922c6a325c0c9162d18d60648aea8c67032458a460f81922bf22ffc0c9163916960648b1e86630324198438f81920e3a298c0c9188d14560648d048967032464f44a18192327223ac0c9193111460648c42870b4cb410286a8860f12d419f867501ce045a162c32f24910b0616a8306846710fc04b41df87a606fe29881b9037d02ee31480ba835f2f7404b40bb8c6a0e0c91b8474812f02ec65682c1035e08cc04b80bb03be26cc2288caa858308cc30741af835e02ec6544233817606bc65485ff0176077c04b8915229e32aa04bc097195e02ee0d881df08d606bc04b8d250176192a0f0c1a101660f3a0d7c1af185206bc62c80c90bfe077c0d781e115da08cc1c281cb14da43f441a886f052618f41608603235231320f0c233035e17fc0ef891518ae30a436681e08467025c62d81af835e025c7478cae835f06bc119860e835f17fc2539273105e44c440b81ae846749940ef89b90b4a0a4c32841e18fc245a428a41afa762260c30186e50a29025e0d780c9012e078439487550bfe261c626849b046506be74781ae83c306bc39481df03c202ec31941af8192077c0f08cab035e1ca43aa8097094229fc6148321058a3d8a250c0c903be078465581af012e1ca453a8821029d06be25082990192025c39481df035e29d4410832d071e0f8a0d7c1df035e025c53f8c2906423ce4162c30f16d106be33681de812f025c16284b303be02ec614409781920b142598097028606bc32ac6d10bcf0c84247c13d27e6179a162c48f0d4a0b1204bc2c503be1a7432a80970d4b077c1498ca88cab0b1432a869d83be12cc05d82c50cdb0a345b446558caa077a162c0c9058a19b40d7846b0589091e187807b048d19b604b81de858b0b140d48c290ca329fc2ff8809247e145405b8651092203c49908a568bcf0e1c108863b13d60efa162c1df0a5e17fc57f80eb061a0b141b284b309f232b44d389a9194a4a74270910506d2145461491d9105e20d43018ca10da21b2436392c110de12741c880b703221a84171915304a632a423d8595252114be06481ae8967123c250c1df03c232aa247c46b0192077c04b81ae8683179c357819083bf03240ef80c9191d077e10c81df1875025e06481e10e5217fc1a084e1220a20bc41888110f9e442424787151d1e2bb462b896d12de0d949ef8369258202ec09091d90a0605e40bd8755130e025c2598c4d0d921b1c59286051dd202f42f28461006a45ca247c1e11a4e46cc62c434198a207848d98d1883c317fc24781e10bfe072c1b18de9068203240d4846f0dbe1ca431e875701a618f42ff91130a2907862ff81e1091f245430741e18bfe123c2358a7f21fa20bc614923f101202dc0f0448f891e0d061a08cac891f0d042ff819319490d062ff866d1a46064c68b41e1891e145205dce8f0bfe07842358c5914da2bb42768127283e470405d41e187a60d0462d8ab302420cb427c8a7507a631442709105105e20c43e78c5915da1c5494e836506d24b0428a91d90c0602dc14c86bf0432032c110829b09420a0c0e681e10a5d19b636f81b108d6192e3078633122a17fa319c5ff1a5211ac5918633105e4b043d080b70c06125462b4633a20a3462181c139035211bc18181210c9518b6059862c88a31144307caff1d1e2bb20c9c6ab0325114622885ff994e3a3c629445188a217fc30786ab0c66064e0c98de88c671aac5508313262620cc41691ab174218cc07e419389d6064c1c98b308c1f346c54e86c31d4e32941b193d518a117fe0e583630bfe21ac6538de9195d17fe62981cb06c637a462d445188a21b7c28dc0c92472481495f445188a230a228acca31d1e313a265c0c918910f162cf84a525610d0e020804504a904a60588128854f15441538849109645ac3d4936f0006464a094c21b0499042e06485ff093a19b2002c535000a2142084c3d309f20d0a075c36510ee0e7a05fcb6301772d740648b5302122b0448a8b6116a2042c05f80eb14824c4c417925105322d943d08603035e104410c8c550176049c276812d05b20e6416d410b96a203244c38b5302122b0448a8b611202240c0d88b5716ca398c2f2849b06ca4ddc417883110660644075850302f205ec3d092c1102246ac52086050c12118422e84ed16b6201c01c84b902521da2084c46b16a103ae5a880eb03622d92075c0c909f22d4c38a8b5101d6261c14984a724e61d9c41788351b8621bc286832d0d7e2d6c17182a116ad03ae064871516a62404481846b15824ddc880850316b22d5c440849d105e) (q (ReplayFast.packedGroup 6 0xcb491d86770d7614ec1f68350839f073c1f5810e834b0cbc1ac8734829f1b7c0a2cf411f163e1c79682a71dfd03462eb852b049a02cc0c2916101a23e147848f351f3e181c084d3630f4d0346126853f0bae034408793910c5a14cc29d8145030a02cc3ac8997010d0346126818b049a14fc299853b021e05142eb818501a246242be40d18a6614fc29d810f028a0934059852b030a04a413980d1034a08940848bc70eb24f0c0a741a58a6614fc29d810f028a09340c280b301a606940d584af0cda3e3a112c24d030a14cc29f853b021e051413980d10bae053c11282770e8243fc3ac4225849a043c0c285330a7e14ec0a280b30a564584094827301a2175c2ed827d095e0d1c1448759044a201a144c6e918e23c2479a8f9f05123c8213ec27d0dd23e3c0748f4a84fb1d6413e87050e060f3458c861f16e6493433c427d9172149437a86f70c3e2dcc58c8f4105260ca2139c2730c8a043c299853f049609342eb853b028a04a433682b101660d1c3894273830a0932068c24d0bae04a405982730a7e093406881390c8103461268185049a09f405980d10a7e175c09c86d50a6e06ac0008f2d1e823e2c77f8f1703fa0a22068c10f07da09342eb829505060a7c06884ae853f14fc3124295849a02cc094809e84fb0fb40874273813e0a0a118c50107763efc2878dac844b1bd4381810083ff3e247c586431e8107167c787491f390686514809682fb073404f412b85fa0b6c1058726814b110404b408f85b603a417e406b8a9605f2034c2db1b12365c6ce8d990b9619343f4402184aa159c3fc401d879e00740218121075e0f3c0908021003a023c34c84fd086e10d4034806b0cea12ba035c3cf02420074047869909fa10d4021808702ee09540db81cf0a8a08741ac93270d3901a694b87590cda1b3438786bb05ba1fe2010c3cf05a6093400e8043023a15fc0bb806900360de4032805705ae184c035808f09fa10b421b80a501b20082052ce651cce00dc0248e7480d7093470d8e171c0a01941868107014a01ac70c833f1c520e548c38e210f4e09cc8b193691c4d02960328e6080d71d4c39289610f4501a61e782d3049a05dc02fc21b0a8d00867348f3f1c363c3477a8f4300be00e4024401d84620074010806910060d52034c1ff0043007460c83cf00420b4c0954021835a007460c8177079e068408e82d302460b5c12a824d00421754052826d04ea01a43dd806b038a141c3668330838b1e2c3e592ab0db61f9c0a28ee28343200c00e406b8e8a0c2c3c5401d8f1e0f3c091811d183205dc1de8225079e0c340918121023a007460c8271036e4edc0e283070732042c0358f31034212b20ffcc1904e207fa118c3cf0246047460c8177062d0896186801d1832362c70d827104ee09f47918f0d0c623d1a0ffc3cf049a0b1c12541a1879e048c9db83ed03420b1c16e810702ee07fc34f8145044a472433a873d01921e3c1188f4b040e0dda118c74f0e9a1e8c3c3875083ff134c26b85388343007460c812b84e20932064c69d0cd101b687f866c803b0f3c091811d038a1e3c1f18c1902ee0f3c090801d036e09340b282dd058e45bc03581ff06020ecc13d92ab289a051434e858927ae04ac7c2406b849a0b74036899d019216fc449401d879e048c1f18c19020e05dc0528541034201ac00e82c70a4a1d343d187510f0e1d3c1e087d880db06dc12686750ce215da00ec3e300223064034806b003a006c0bb835506021eec3c7878b077a07fc88686cd00da13d419991fd096219e20ffc1ad0bb907160bb8c19077a12bc39141b384da3062024c57b03da4c2a012c759030a02cc01280090dbe1c0438186f50dde0a941f980490316090422c85450b1e16a416d8585066e052420484ab0bca0b32024c0490242050c1f9845902da2f8421b83e9022e163c27d823081ff0bb41734091893e124c5c94025830a091448582fd0a9a07141d3802505b60f6401886750476076404887270aa2464c3d387b122c620a441581b305fe09ec2a7864726da0a7c8854091848a0bf40e282db07b208ec0ec80b3004a0e9c485854d1eee163c0e387a71416102421984231d7a024499493a10a9e0eac17f40918e061bd437785a9153e024426e80ff0c59071612282fd0082071433781ff03a603841fa811683ff19bc020880b075d07160e28bdf012e282c20741c597be163c485854d0e4e154412282fd03fe102475e81c70f6220ac9b6854f0ba619740c589890b51070e3318446804b242c01282f527421c0c0e181c5052a08041e341c5840e07ec27241c3838612dc0fe81c4855b046c18f86fd055a1e5a176c2ed05c90ca604b87950f461d4419487cd24b9202e2af875927da13dc1d283d3025e1902403d3e30eb107fe2a681ff0e4d103e08b858f081e1c9a402c87f0c0d1ff620980968ff704cc31647f984aa396c12647f3824601041e7471788220c8a353c7170d4e0a823f8c66d00191fb6301893c8fd7477c52b46d989a21b821fec3fd012d0ed61c48327026a13e436c83b48fd3154c38f88590bd51f6e354926f0ec9189609c862c81930324312471b81921c6a36bc0c90dad1f660648b528cf3032433c46e981921ba2199c0c9066517f606485fc8cc303243304511819214422d8c0c90b61177606485dc8b7f03242df47d381924dc2053c0c9014d) (ReplayFast.packedGroup 6 0x1a841f88029013e04fc36a82891746109a150ca6907520a3e54082a1150603dc939882f2262205c1588a3316be0a3c54642b185422a0c54080f724e620bc40b8a69247e02dc8d29303151e180c95f42a194d20a844048a3285431abc5468a6901ee063c48a8a8b0da20c8414793df0a5e2a3c208838901960c8a147c0f70d5e24545458a8509c22a04731883510de20c44088a6906421b442f2849b0a06141422e82a114c22afc1d982e3051e290a153d105106a21bc270814924de1ef4171871f05da0eca14dc4f90ef1078e31580a6818304cc0608821035a02a40f14133865a04841e984f92246311433f84db026622740e680290536032c616429b81ee4a743f08c38818303dc0ac80c1053630b494e8c390d9a1f8214dc0c1065a04841e984f90da204e414d89d309ba182c15383b50802225419483bf0cd90a9e36884f909ba03dc43284071062161c2c585910b5a094c2c986a106c6440465889b1197d0a6e2e8862c81830f4c27c80c10152010405881e30da204e42e8802883c701d407b8c2b093a220441d8dbf01e60a3405f40c180ea03dc06084f9031e078c6158c2f093a22042708833248a084426e86bf0d9a1e2c8ec8c3884230fbc93d83fc83c7048427c832d0da20a6c4e9813900ea03dc1e9860b0806137419583ef07fa13a443284a31066491420d8595112a078c065802883c707340f183ed266e4ec433641e384aa2fdc04040c1997603dc09084f9186e448c667910516ee0f4c293883b1b7e078c4e98833248a01d43688135093a03c40608cc7072a0a9a0f1c12109f2448c03a80a9197612745bb828d01e5051e39c838e81ef03dc5b8411f8532029a07bc21103c603dc19882b10a36047a07bc2b101ee03340a342b184224aba0a3c11f24ca30c207bc1e3023e051c043801502461fcc022852f113a03dc2689264828f084466a86a903c62a1c187807b051a051c6e382990eb1084635481e3150e0c3c03d828d023e1b341088b070a5e049c66484e717860d8c61883210ef61c5c208801b010d084608f8c3124ca0e2c09e86d883c730c408f81cb86521e4208fcc3116e21aa408f8a87061e0a3466c81e300f60ac41238b07027a0d8c0d381cb0da226ec19083a107e21aec3708211091e073413087f885631cdc1cf84c3113d047e15882990562047c66081cb0d522dc44dd8303160e1ed41928121026a3114368832709f20a6c26e860b05be094c35c8623076a107c19783ed0d0d0c96060848d0ef90b7e20785af080d0ac666c81e319ae072c3548b71051a0ac465a411f8d5233640e584f9026a0c9c0f18cd716e20a344dd8cb505620c9408f81730082011416f82e70d360e5620183be864b332409081cb064e04d427c817300ea1aa45b8828d19ae33640f18cb505621b4414d9161072a103c192808b0d42018403391eb22a50e5627c86d106ae17440454357884e0ff421543258b2a1f2420742b1864e1b44053866d09f6179444a8e2d0b2a1a8432c889b0e410a9e05384dd07de0ac41fe4247851a091a0e5cb7119b21aa466a81cb150e1e7c58384f300f630c4188828d1376335c0f1869d0e6e0e5409c8cc106ae0a9c05382990be60d0c2ed83251991072e66b83d106c61ed40e58b0687a32dc4354828d19b248f445583cb8fee48c21d4c39b014d0e9e1da842a872b0d944048b0686e70ff423e40d381a612ba199c3b307fa025a053c333130e33741d480a68667261c0538809095e0e1c199866d08d60ccc1e58373196e337c66584fb0326169c1908cda86670f4465b80a7130e499405b83d107960fdc66187ed27610bd604b93ef0851029e17a8333014d0dde1fe847886670ddc36682f508ea0f2c17a8377074e45a43f0877085eb0ddc0d883a7079624544c38cdb05ea0ddc199914085eb12ac2768127283e0e520e0c2f5038110ce12c871a8863126c290406b8c9a01aa1c2c075070902ee14c80ba81ff03fc34b43a18da20e820d9c2570365102614c824c8117102404543e588120f921f3c40907cd10b620485c2812f110c04b442b8876025a214c43d012d109e2548096884b10ac04b4423885a025a20fc425012d104e20f8096881f16ec04b44058b66025a200c427012d0ffe21c809687eb16e404b43f38866025a1ecc423012d0f362188096878f10dc04b43c18852025a1dec435012d020e0418096810b021404b43bb8802025a1dac3ff012d0ece27a8096874304f41d042c3858612ca13fc29904fd05d637f817486ef0e9c1b983b307960ddc48a8d5287670ddc05383cb06ee0ecc48a83d119b50ece1d9837707962d040c98b3c87670ddc33683cb0eb6358459f81110cfa261c7bc837b19b90dde1bb83a787a22c221bbc37707a2332a1bbc98707960dcc8828833235613843368e8f06ee12ac0938395a3822dca1bbc12109f2448c44a813506421b4426e86ed084e46721b9c9871d1e11d207dc0fb0f810d4610c824a867f19cc1b9820510c50cde31e875886671d644c3866d06534af41da43158c5a06da185d061209a41e476b933d05990c1e6c58f3101ca386a180c26d059d0bd617a8fad1fca07d43818fc485eb08040f590150e063ffa176c41306990b5e21f87fc8563167c27142a789e60c5437542a5843a034214fcef51b0a0374732429589ee025a144c4051f0509f636b875484e702a41e7422589f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7422d823f1b31015607b86cf093a008c27694270dca004c3698321018220ec6df88310b5a01ec0a184c107660154297860f17f20a84083827280ab1b3c07b849d00261b4c19080c100aa1b441ae4055824602cc02a40538d9e008c07b84ed284e20c42d6849d0dca01ec3698013018a01c402983210eba1d92062c02300261b4c368814317460ecc06280cd8ba21fcc04340c58026008c0a18ba307661b3c07b84ed284e20bc40b86e50da61b44297813d018a1dac91f80b7075e281440e8047014e0fbc207842a818b2e8c1fe84dc81831d941ea916f0fb62664263401381820334009891501ed004e0628c37019e03145748023019a13cc07b924b106620b4009838d0c52033406080230626031400987450d7e13fc61740cf819a0304011831309e6031400980a7052603dc3ac8c5f06c630ac82f809a819b30d4062c7910025030600987910da5004e00984a101ee004c0608ce481870c4c27681270cfa21e4a0f839f025a03f2060c01319c2008c00990f1161a008c0098c37101248fc66380b70922295c41d8dbf12b22dda009c0cd0026030407b80c3018a047c0119313106646ac416869d014e033c66886ab089e2de2067c13d00464c4c41d8dbf106620b44178dc3032637a436192a106c6503430181a70b2a02dc345848112b22dba066c0c101ee031461c8193185d031606180c101ee30d42668023262632e424e883b1b7e25645ba40c38026030407b81bf014e1a740618023019a2c2a061c02301ee050c6f48363053214bc06240c18e3a12cc361802309e61edc00980a701ee1a74753924b06c620bc41888331076370c3e7882d1b7e4a8430180c10a221b4c09e81a7016e1d943e3878709fe1c8437181490bb61654342868305164852060c4b30d8603dc0118ea706c6030442e86d28183008c07b84f3249620cc8d5860f024e1ddc3724013802612cc07b80230e3a13cc87e882f106220cc6e187cf105a1f1c5fe40138046030c00980f718422de2009c0c30026008c06080f7094e30840c989530c1a2db44048c2e8187004c011814319c630d4297802301ee43f4417880906c248fa009c0c300261c7430784b30d9e20542f2876b0d4a1044313876506c650b2009c0c30c7a004c067813306da46e4668413380460c4c27982930d8604cc58091cf185504ce7a585e5093e3e74231886d047e08bc05580ad0b323c2469a8f34819f0a4c06189c51616338c2088c35197204e409e8ea9033e033c66240c38046030c02e8ce3019b091c5ba40c38e3a12cc367821f00461c5487e8833235620c43e7882f1b8613b42f287210f8e008c093943d23822dd2060c023016b050c29740678766103c190922c806b100426e402381ee00d406680c30046019c53a80c115d1019e01a93eb006a030c01186d109f2174401a80c300460f4c31280b5110220bc40b80230da204d41e984f9019a04e426e83ef00ce02141fe8401076a00a416280c116060eb4111926880cf008c4408833248a127403a80cd00ce030458240b5819a008c0608b0080cf13a459a83d70d4210742ca825280470b0c05a813306060844882883b1b7e1ac409c8075019a008c041808500520a2424e862d00ce04440c98791161d019e5ba828d01e2086c9344023858602d409983030422441441885ad063e008c045804509820a22011c2c3016a04cc1818211220a20bc6e186b102ce0c7c0908135019a0194011806706121afc0df81930bf1019e03385d105ee17c2011c065004602d2161c0b500ea033418f91f5035a0a540548865094620ec6df80f305161e4406441bf85862c3a099c31f0dfd02d603a80cd186a24546158ae9093a11bc0d480b7185e02d424140c3806a033409981bf186a30dc48a931918562ba441885ad185e048416580c2851332e40888b00842333340888b04837f03340df91bb0352333448a8b04837f084409081bf019a0c0c65c89151601084609081bf220a20cc92288310b5a1384066830322460c7c8dd82950d620f5c94a84c122de2dd4146807f0c22047c6e54133806a084409980cc842313e453a86cb15d1033606682890a220844090829b0da50a261088288856304bc3fd4289a3761b4a108c6cf04221d94158812109421f1c14442b1842206b43528a49132e1fea108c6cf019a14443b28075042212748828833248a138459a83d70d4210742ca82530da5084606685110eca128410886a10da61b44129840108a5084626383d5220a20ec6df8833248a20c43e7882f09c2059c0ac80cd0a2201d4307849d166a1b94150845b0e421edc3c986cd0ed6084426e42a181e64b8c148876b051f029c207835685130f3c0549105107636fc4188075019a183c24e8b3525c6120c963876b016e17941fe80a70c5611fa066c6a506061b4a061c2951ff500d65408a8d14d20a3c0538ab901ee1abc01a8a3314d204f414780a7117e04e40618363034e033418b862d039a1024542826d03261b8454540c381ee00d45198881105e370c534828f014e37a49178a8b0d7e179a01ac0f7118222f4357891515160a84547836527be140c0bc8a8509c244141b4834123b220bc41886c7258220442d6828908d2030c1ee84bd006a117a144c6af01ee245454582a1151e0d9414780a7150a13848ec86c90d8e0da45348321027222fc46088bd150618ac06583910322) (ReplayFast.packedGroup 6 0x43c12680d10abe01041a9806901160ffc01a4069808204d404340538202002c77a81091e7208046c580531e824e24136826f1e8e13f411d80691f4e029a029c589142e014a084c0c100161624087855f021216dc17487d706b615f433885bc8213002c087855f0b1206ec03b82ef04ee001c06893870afa19c40b441018016030408081090afa4e2409682e905de01da096c00b0b120304087855f03760404084857d01a20cac9c4812d055e01fa096cf2703f63bca084c00b0182043c2af8589037609dc3eb807701a20ba417d89eb0655040600580c1021e19c407cc291014d014e02983c680d307740dd821d04de09ac11d80a3001609b450b8041083204fc005858903761a2407c85610c021bd41a982f300d20c1207cc10105d20b940b1808d00d30ffc200810c801701a400580938182043a005c00b00d2042481287e7012603e4126812b8082085208ac165000d04260f981e71e0103e611d801c818308640034069825a01a411a80c480d303e40968069091609e4137807680d303e4096809300d20074291807704f20302034c0f90016024c0958069036606da034c52305aa01a41058f911f2a04f479740f98126002c09680f905aa045408482d319ce04e40f98f1b0c9a04f40668f0a827b172c3f441399f223d3400e85231e5e0e8c41f40f985aa0454084890b05a6339c11a80f903e638947978f4d0132345207ccf0f0d2603e415486b50fbe0a341a2412d8576024a08acf1f03e63e52084c2ff03e61c9a005c0931e86002c78681ed1dea0aec049800b1e863c340f68ef505aa3d240668f3705fa3c8c096890b1c360b4c04c8d151d5d002e049800b057603761a88006801704547a180930fce03747578ef5007601949c3939f0a6a3d1c09c8109056e0054081800b269605ac19841099dea08647918109232904e67578ef500763cdc07c800706aa09ac13b8f23048639a208ac1bb01260b4c3f3806502c6010c08a938706624d2c005871925ee0c5c099d34d000d045604980dd85d20bbc067c355000d024e06e80931e863ce410680cf1b15024e04992a881bb03744bf8f5b03e63c4206ecf4306ea3ce2067d2a9019e024e08a8092819f4aa406e82fd1e46033c03b82c91e920454096cf45107e1c7c31b40cf808a01940458f2304ee09e47348f47103e1f043e2884d0fde033c08ac90b0039033e7a385cf1e8615d47a2848b019e18547a586df01fb1ca434e40dda5520336291801c81274aa406e8209052e01140f98f1100ca0334326854b0cce021c045829501fa14a429a85730b1a002c04f8f5f026a04bc0ab84230b924fd42068eb11eae024c0db8f27007a4dbc3e886410f821f141bf884d22a21dbc1b185a307c205342f540fd81ba0824954829703e63c440328045010e022c14a81e5026a472a06ed2a91eb6081c0f78d971e32019406e81e501ef3a3c00340dd808a163404f85350a520194333808701160ef40058135025e103418a40cf8a96168a066cf5d04123e42062c24b000d030608a890b013f0c6403c407f80ee001c1bd82770b124e2460c809f00fe35d416d929b06b61f0c3f2834b0182043c9ce8d9e81830b54485861c80ff01dc1bd939300de4e2413b81fd00fe0a442be829f07e6029c169816f081e16c204fcc19013e081c06e8e6c813f35d416d8d8d253607ec3e18d850fca242c1a5861d1b3e1bd416e816d0bb901e634380a680ef07e4003406783760774312405384aa150c2af82e080970eec17a4023881e029a009c405074d001e07b802300a601ec0098b6f017e0c840258067014e0a4c2538007027a1b4403e8b7700ee499426883f880ef029c1d9866d0fe21c44153909307b21372033c0070046004c029807b0181001e01180f709da004c029807d076601ec05f804b1586049c00380a7081e019c3e5924b025a4ecc4188b6f249205241db40078046014c03d8ac3028614bc00980bf0da2012c03b8b7907121044190832307c62aac0034077804603dc87e88310b5a20bc6e1913100960a4c276805300f62424482807900ee03ac1b287a125820524a118b4b0c12181405c86c722e62dbc25e83db16d5014e0298907017e008c0258013028603dc276809f014e492c4178139018a14bc561839b26ca2de48c8909916da180c0658411068d03160298013013e029c060c655017d027e01180f700a602fc0258293127602dc91f804b0526008c07b84a721fa20ec6df80f3015220cc8d584ed00a6050c2978ac3079e049c905405381ee008c025805300aa12742488c2b101232c202ac4ed051a0c3c52b87eb106620ec1b191ab1b7e47044ac812512a1009e146830f094621941fd87eb107604941b18dbf004e069a029c0130046012c18781430a5e015419080530ef62e8c1d94055846e008a029c1430da20c84066877a8097004c01181430da61b9403d86cf01ee13b424e9427107636fc029876500962e8c72e83c70766492435087bd020e0154297860f079e02a4150405580461d94009814300962e8c1d986d300a6107c368813d09b9012e01186e500f6004c36986d10d4a050c02a80c10096242c0588019013e0e8425082c10a5e1872060c05500261b4c01186e5064201ec3688143018235ac29781cd06b9030602a80f70d9e127401186e500261b4c19080c100f61b440a181cd018a0d7429740c59b26)) (q (ReplayFast.packedGroup 6 0x3bfc79681170ada3e3438f834b0fc61f7c8a2916b0ab6000c9c24041809a0f9a019c033047a03041e782c7018900e67c38d9505ae3dea019cf410027002c0208b950016004c02087a30526029c0198499000e086432280391f1d0106005801d002602a4022800b0026128c7c780330526029c00382190c8a00e6087869d0cde19740a740138066024c005801d006602a42ed823b0026029c14987a30f2a17f47318eff1e5a20c4408842f08ca112422585708027002c00e823b00664ee41f583ed008203842fe8007002600e448b40419dfe3e3c7bd866f0cba071c2ae8f8704523e2a009c0e10bfa00e45ca8489173a42ac51183b30026069201cc491093a2e645c990ab0c8a2b1c5cd836525820cea019c00b003a242c019803900123e240318f5c807300cc005801d007202a402081171eb20e64022c79518661d42020c49909462e5201cc033001600e403280411eb6018c7c34041801600e400e8065006601040dc806b1eb20e640228e7326fe0bc2022c00b003a00e40328033037201ac7ac83990f2a1e8c440883b1b7e20c42d68f8f0082172c058890b009e02a405b805301da012c380829503861d3c3928751008a1ab40a487870491012e7ac81750e4a052475b804b0a8d01ae07480e10bfa0e646c68e6d00a70ffc0294065806606e400e8727022e023c07083ff03a6014e32080d1230900e601c800b003a00cc020c52303b23c9c0318f2c8073002c00e890b0b2a027c01980390082014c7888f1700c70e642fe4053803a02c413d858d0afa05f49c34041822e0bfc070827b03a500ce15d80328073172c0354033803a148c062400b8016033401980a300fd00ce0058053006607c41038f108067002c0298f0d03ea3ce2005c0a3001600b4053802f0072043c0db856500820194825803302020a4403183a51e95019604680410016028c01c810f0aca00b40538053008a45b4032808b0dea3d2a046c0410072014c78d8f4503de3d72045c00b005e00b40518039021e159405380450b060b841e6916d0dbe0104029806505fa3c347918f491e7e14242e585530e3e0b342f78eaf10a60b1c35a879b1e6d01963278f1703de3d62020c0a30072043c017802d014e002c02087030386412c022c1ff1f4e3d1c3278f988083028c01c810f005e00b4053800b0082111c825846c808300e4017800b0e0e01041e3808c8083002c0518039021e01940174039805a029c1488039121604b401780410016157c0168f39015e3d0402283ff1e961c0c2d585bc808b00b425280a68073002c2af802f005a028c126804501c600e42168ba305c2022c27c80630b0d00e60518f231c360264005824d008a05dc2af83ff08020f341e38f3f09fa3d0422b8061010e00e49b78f472652160c2e986df065e0cac1ac85a10d1e137415c81571d5d00e601c80a31e4602648ab40e3805a03e2017c02d014e0a446c5402d8146014c31e802d005e362408582db1b16361c07381ef121636346cc82d5027a3672017c0a300a6002c017866f0cc606dc07191850505038e00580a30cde043c1a181b70cce198c029828105064e44320808b025e046c55982ad07fe10040b884dd099e051a017c02d00a6425400580e31216196c1f480a31e6a38ac7c78f9f1f0a115c01740e38c7a028c25a8f351f3a042416a813d1f4100b6051800b0cca19c433d81b7005a367a051c0530016028c08585231832038c6c582351b32039c13a8d9b0c86029c33d8d9e81cf35ac6c580e71b29038e05180530216148c0898f0d01c63862089c1f503e23ce4051800b00a6042c29183071e961c0c33d8758821714f4066c0cd03d607c477a40cd80a6400c78640a380a6002c066812d01460ffc089810b1e21044e00580a307fe033409c810b82d62e8a051c0cd0016028c08981390e0617140858ef51e8204fc21683cd1e7e00fc2ae86070f5e07241ef850908ae08ec70d413f80161c0c77a85c50c7a19bc3318f451e8e172409f83e90a1104fe00581891ce200fc7578f3f02c64e5a085c00b0226033405181390e0617140f38eff027e029c33786631e063c142e483e91dfa155422a8fd110a620a493c8467051a042a09fc6490c9e3c149948f02827304b49128ef8822703340299094814703340299095019a04b40298f1100161c0c05185c51e2d028e00580cd025a014c78887031e1a028c3379329014e192478e40a38016033409680531e221c0c7788f0d037a09541a18f1b0146193c05386631e3a172409c8331027e161c089850b1e2904e60b1815d1d56161c01d81130312115478a412d80a604b478681fb1de104b60f781e91de90426029880c8203014c00587011019034608d812f02e102362078703038a029a032c04500ca0574031808c80cb01142b2858705e61bcc19685d10119014e005805300ca00d40688c190a4601fe15d80c480cb002c01a80d11832148c032810100fe3c9c1038d888203002c01a80d11832148c48580070aca16240dd82b30656040413c85d88203002c2c4803501a2001c159856500ca09fc07c4065801600d42c482fd00ca03447348c190afa242c2918f451e4602749c287c30fca0d2c17e800b0e3e3d2c7a4867b0dea075a068c00b0b1209b413b87d700ee01a6155800680cb002c029c0f7271100d600581bb02023bd40848f390402362c9c4806500a6) (q (ReplayFast.packedGroup 6 0x12940d781aa807709940584037807e00d414c866d000300d4000825b04ca0134002916f1fca40548758077206a46c43e09145229a0ec484982bf21da156c01d80371f1e3ba40bf8e52808f3f9480a81ed21c9000601f803500960004023829907d24edc033406f8a5e000a035cfe5202a3a9428c903480cf029c002866d06e101461c08006800300042b1804722c1012e01a8299014e00140334001809a00d414c800522de012c122822f01aa0004310861b0c3201441a4809d01323832033c4a5093e124c25383731a59012e0239161006a01348b780050532029c07a80670a9206ac03f804b01ae1cb4116806b00de40cc80985191fc501be31f8fdf0d66403a035c00522de40c480885191fc1019e002847a80a339fc06b8e32809b013401a4047806a011c026c25f0161011e003804d00a2158c0238035053200140d880890cda09941f28373035601fc3998e5280a3013401a916f000a0a64053804700a20f94252856900020204045806a80a30134028803522de001414c80a700ce0f3c023806f09b20ff4048807f00d6024c2978c450eb1024e049806c80d7011c026802b000a45bc035406f809a00d48b780050532029c03380470056025c23b83b3012201fc3ac806b80d6405405090e480cf011c31084a5035e089a01ac067006a10840034035800a00d404f924700dd027e002803503a101be002916f04aa093411d827106bd019e8b7800500ce0134023824d04da0d7a033c005006a458202cc363016100d62b48563013d00c626586fb191900562e9847e801f118c6cf80d71cf50016060916f000a005403280a3084a108c027829904c6099c2578639001e19b48068031219a3a646f685e91fad005698289410cbe043a002c06522de001424083d5006a0a2c14c8059016e034c00a8569010202a4077877f0f02204441a8517172a2b3495682a2802b45bc01a829900b2034c13280a30826108c1e092f3248e45841e78015011214bc891889d02b603fc15f807680b300d414c84af0146104c23f4035a2de013a018cfb71b8a40dc7428ff300620164024400f8ad2368a002c0a3084a108c8b7800510a20cfc340800f095e18e4336400f8146108c002842522de214400782650bc2096c032400f81461094211916f000a214419f868108260332002c0050146104c131826105320332002d16f0146108c2128067000a00d492393b9001d00d61808180800b45bc05183c10846104c2128067037600d433a800504aa0ac40c2816e80cf45bc0518423084a08c401a84130782029c148806f00ce3f02037d16f01460f042098423084a08c40538291006a01bc6ea806780ce0012037d16f01460f042118413084a00d40538291040a41c4002823100cf0cb43ac40058462043419886f90de20b9426e800502060adc037846b028100d601a80af0146104c033826104c6033623f84ae816302240034067824202bc058805101461094211916f003a08c409480e10376019c2a3833100de0332070c01d112e047429b4035815e02c48b78299006903467cb87d51b3d033637880cc815f02c4051842522de108c05740cd8146104c1e084dc816301440518425084645bc0bf80cd10a207dc0b0852f00be096405840cd82fe01448b780cd276e0952066c17f00a2095c058d3b7010102be99683852071028e2f680a322de01041f283eb04a9028e14c85ec81270e343364073884e029a014c029007201cc305408b886619b2031c0fb042d017e031808b037a04ec02f408b8116018c09d8053069e4cd42a3408b81260a6425781ab0126018c045819b04d201b47c740938316023c12682c700ed023e031813b0a82022a046d35d0cf60292045c183034501b60368758810b103c213833280ff06ac257800080d738c46d880e51fc9018e09181a7026e014e768800680973a8c74f863f1d4100e60428038807f06c40034039810600a2007c00f039d00ce8d98006802700cc0098f4a8067047c1458003094e124c24f89fb0eea34b4019846d0c0600e411e80b101663c24134826306f23c845ca8b2703d218e46e88d3c807309a435e40338006129424f84a7092634b41fe82450f7e1af2001cf8f018200cc7968063001600e400187a722d600fc7ac804b110e098c0958f8b079e207c75d8e72809700fc7ac804b0e061d6201fc0030f4e45ac031800b018200cc77f8f2d03d23c5c1318f8b04c2207c739400380663bfc00186071ef500e6031800b009600cc77f80031ef600fc6ca803903d6080478b8f590b121c0c10781d71f123e34029855a80c7030403280631e823dd403582671f1501ae0198eff00063dec06081c70f4e3cb41d5825f1e2d018e01980c100960a2c08780630dbe19b40328995028a0a94771406586c60452031c759009700cc77f80031ef60304796863d0532002c08781c70f4e20a40258f871f1e19747c581450b9e15d436f80fd0c29012e01980c10532043c3378f8e8007000c0198eff07d23654018804b1f12155c8da80538f4e45ac060883f1e59012e00183e91b2a03040198eff1e5a012c1228e2301ae39cc1308f171dd609a47c5404b818200cc0254003818200cc001804f821e012e9dc824c800700cc77f8f870aa203047968299000602047118569013200dc8da87a722d6085c2e385f6808b0e0c0034003848a3e2492380c10066) (ReplayFast.packedGroup 6 0x1a069c0d3000d033606680068147028c003409f813e001a04ec09d000d026604c800681cb427c00340e3a6be001a06cd273000d03265fe8006817720e400340af8c0a001a050c59d000d02461488006811b0a4c003408b8c12001a044c5df000d021631f800680fb178c00340778bca001a039d197000d01c6243800680c3125c003405d8936001a02ac49f000d00be2538006805b12940034027866e001a011c657000d007e0388006802f19640034011800e2024089400b807e001c00584a7093e089c3ba85fb1a760a4c0088d3918c2005c91e88ab07962e5200bc7750cfa005a008c007093e129c6308007093e129c1138011002f20245934011831e00cc297400b800e1204009803f00e1001e003814301ea14bc008811f01ee002c3ec401180ba001c07b80bf061e01ec0088c7d18ca0b640488af6802303dc05f8011023e022c003807b028600b4641852e802303dc0088007017e01ec1878143003e005c4c0808705b2008c46d4011800e02fc03d8143002203d4297811f005d008e003802700aa021490e4011817e001c0a18011010e104400dc0f50a5d004600381430022006c03080730a5e008a039c28d000e0c3c0c7836f06c60e7c0a887f51552320202ec0f700ba01cc48a80f515e2064c05d8afa80e703dc36f80f525a22bca02ec0f718ce001c27980a1249620cc4168831102220bc40b913101ee01741898143093a03d429780c9079e02a4039881b18ee2be425c92bb09921b9a039c49d00fa001c0a1852f000601cc03b407d800e13cc9258833105a03dc189807d17420fea03bc0f718dd01760038107011a02bc044807b00ee001c18987ab028614bc02e8aca815f041c0038313028602bc1098ed912c20632057c077011b041c0578c7f000e0c4c04680c9800e084c4b08af8815f041c003831302861eac07a852f00ba2bc2050c6df01ea2e9a044c0070626041c03b80888123001c24e8055017d023600380bf18ce127402a40898dbe001c04487ab09a9022676c800680fb001c03e91ab09e211340a54077870e017a003c0f5000d00d614a81210ebd008e08f800a800f039401a800700ee008c0448b271a7202ec175867d0e2a4a6445587f71046288a044c08901ee4b42044c31d01762cdc59d8089004603dc9104089804605341888a2280ef2e9c0198c7e806b00fc072807700460484044808d012203dc44088310f9e20444178dc3093a19f4880869d122a263c4c88c8b18da4f7c38a9099258248bc28186c70d92047c01a83910e42118463a86a101b214b2048c9150be9023600380e48113001c01180770cfa0224440882f024202342e0829d21324b0405080fb0c0602dc2b7811f015d023609081ad01520234145828d01920c7c05f408d910220ec3fb839f23021a52044c02300ee350c1b280890d3a04dc63380671ef102260198c6680ef01dc003c32d07a613e400382b1030a2922003c11f0182042404880fd01ba001c16483c880ef02240328023007e01dc07b803103262bc2044c0650112008c275924b10761fdc4118ad0811301940118de9263220ec3fb8823017e072c569406581ee2bda011c02300ca114203cc12114920ac41e74065804600cc0954023804602c4033863480470194011810f01ee220441885ad0a621d8c16584ca80cb01940f18073035d0196011810f110220bc08f80650272002c3b64065818201948c8402387a603dc27c810f110220bc40b80c1023e008c5f4876701de1d8c59a86a1065a042400383c880470f4c07b84f9021e220441788170182047c011810d025a19843b38473232201e440e860306c6001404483ef050a038c0db808d00c20ac468f410f81ee1e22072c52f01ca047c005872481cb14bc072810e825b00d4096410f823e002c52540e581ca02ec297811f001604f2072c52f021e000c05d8073266620bc0f1813b023e002c528811f00164b0405b80e5017d04ee297811f001628b2087c13b093a128c248802307662a8c087803583c600d209dc0bb0a5e04ec240869d002504ee05d852f023e002c001813b00e604f65238a2d253a294209dc52f0176047c0059333105e370c5168a51149a50f4527407781ee2bea003c077000d04ae095864a82731da40888772826f35040888b2a80f320c4408882f102e24f440e860307de01e421585db07aa1212097c0f715e5024610e8091036d04ae0958774825b0ecc147412b843e1452094c73b00e101fe1348034800f01fc0034123833a017a08ec25d0069046e31e9304822f18f417040a78c7a17b2046c08d014d021604280a6822718f4257406d8c7a01b2016c02d014d043e1ab80a6800f069400340258c7a0092010c63d0041043611280a6821718f43fc4109839e029a05dc0070176029a081d1af000d040631e866a81ff21ec00340fd8812029a07dc51f000d03e615a800681eb11ac00340ef814e088400340ed8b9a001a074c63d0e11039e1b5800681cb001c24a80a681c7001c23880a681c318f4a1c40d58c7a3b8a069c63d0669033631e9378815f0a1c00340a38c7a2e32050c785000d027e31e9436813b18f4a2a40998c7a0be2049cab3000d02461f680a681171d1c05340898cea029a03fc5af014d01de2da80a680e318f4336406786f6001a026c37d000d012e09081de806f07040384035800a00d414c80a7006e)))) (q (q (ReplayFast.packedGroup 6 0x1540018265031e0d2c3f187df228a45ac0228607218e0d94772803707261f4c844403784c200da022c02900aa3f640228e2f088a08b441f8fb4808b00a402a80ab08b645dc7f0822f1f6900de014801100aa00fc0678baf006e358a009c26508fd0046008803f003e02c41338265008a004c23f8112808b00a402a805d21d50046014800b00aa023401f801f00b2030400880f500ee011483a906b0a5e147405384f9018a060c03982a505921c2c90c83c702e50116014800b00b219a41f18045003d0176005802900aa0234835807721d2091472980ab047e3f9411790350c06173c10b87c1228a181c00090d280a700a402a806e809b00a41b3845b0b0100ae2b5809e801700fc00580f70f31006e014940b20c9006601580288027029c0ae400b8032004c005804d0035004e00980f70e5d006e0088028801700a402987290016007c00d84f900ba132c03b80c101620d8c02f86a1065a1c3438586bf0b2a052c03080af00124e6481d4061803e1c2c28e80e3014613e400f818500c248640c1817280c3057c1738117047e0f1c0a281b510e2394a02fc02900ee0644228405d826a019c193810322a62254076863b0c01014e014801300a600440d4874280a700a4008827c8027050c00d801280a3025c00280a48027004c028813300be014c06381e0802700a400986df0022006607b84ca802700640898729003e004a00cc0610ca21ca42ff8715005217fc086864b00ba13b428988310f9e1c8401486a10c96007c00980051f0a18cc1eb84b907fa006403a83c711f23b62030c729024e01841fe801f0026120406e83b3003201d41e380650e2a01a403c832108a101e6394801f0e221b442284069805201dc276851321f220c418687cf114201f2032c01f0eae132c87c86d122b90066014801f1b3e01ec009848102c2165420283f50e9a1e743d187d901a601dc276814700320a2c00e406180520184019c0a7000500ae02a815a805304a401480f701ea2bba014c065031e02d401f80f718d200cc01f801f01ee0194034808d0242024c38a8365021231844b9897712ea317408880d9073a03ac9ef80cb18ca20bc419830d02f605e427c8dc321324b0492285850a1a022c05780b7017a02fc270813d0d7e13243639173029a4d3c0158239005101a607b8a6e80cb00f40198013011a044c0538f4b07fa054c058404d87a601e2019c033007b00fc00f40338f2a02443ba802f009a16149ab883b1b7e00cc01e874b00ca04dc03d85db0f1203cc09683210da20254034407d8e1e1c2c366801e809b1dd4017878d25be20cc41685850d5601342c28027007b1dd40179357106a21bc4199245105a20c42d684e10f061e5404880990e9600cc3c6917b0d56028407784bb09de04e437185c9007a01f4360403380661e2204cc79501221dd40179357107636fc1868143028204dc03d87890f1a03cc368809500d22e8c0538dfa80d300bc9ab883510de20c42d684e107661c3438886a10b2a12ec09c807d08150196032878d00d20c843c440698eea00bc2c29357106216b42708195213a424c03e871f014e12ec25f803d0ffe0f7a032c775005e161496f8833105a1aac026c13f0f2900d600a851d00e5004606d8035004e00447b18077213a0234826823f03060f0a008c00b00ca004407b8c7c802300d41888313004e036c032821f00d2515c008804d0b4d00460088aa480d3009c56681a90026029c064404d954a0134a2b403580ca14543b080fb0256036c01a80650a2a1d8435580270256036c072809b0132515c0348fa081cb015403b909d21d20044a2b40c9824204c414a817081371454013876101321aac850406580ca036c013809b00ee3b947ce8099019a200204dc0dd01ee026c0328881106220444178dc300ba01dc4c78991007e19f464593df258248bc3d081910a0605ec0bc80bd0d921a44057845d17e2118204dc91500cb03d402e806525be20cc41688310f9e20bc6e184eb004e01dc083808d0136051c30180a101ca032407f8ad281cb0194275805d25be20bc6e188310f9e20cc416802701b6041c03b808d028e165404d860302921e9484e80e50a5e08fc30b41078f521ecc01f85a5021e047c8c1406581ea0192034c069255648fc091868c81b7016407a80270256036c06ec0f70a61036e06e80db01ee1d8a06dc05d25be20c403b814f0d5645ec12892c7020e02a406d83cf20fa0444034863480b303dc02c803f02ca03d403b830d14e60cb418e82eb184a31f20b2c03f003e01dc0a180f5018214bc0468f9d1e9609140b283ce80b30c3404680d910761fdc02c839e82cf165c76a4165857a031206ec2bf01b90586053816082c7411c26283b882c3044c00283fd034105761fe811282b7044c001412981ee319a003c129000d055e2cd800682a30dc4003411b8236001a08bc117000d029e05380068227044c003406d80da001a012c025000d00860108006829f1a9c003410b8216001a0a6c3c5000d040608080068297194c00341498862001a0a3c34d000d026e04d8006828b093c00341419842001a09fd115000d04f65928006827718440034139a03a001a09bca05000d04b68218006823f1a8c003410f8e56001a086c7b9000d03a6074800681c303840034109832e001a07ec417000d03ee26f800681df3b4c00340d581aa) (q (ReplayFast.packedGroup 5 0x55c0688f9f149e2eb431c80c2801b03d40058011000e10941e3808d0046003400a80270dea1b7c009801d0a5e048400b80d71ba6372c1668d80802f002c0038015004e1c0c37a801f07fa0f1c21283f300461204009801d0a5e009408d806d06c616540468173024a00c400b85db04e206da018c029002221a44399131231a06644408b38804b002c00886df011a3a2474690e302aa0b3472f4013803e0ff431c801300d90056014800709020f1c2128023001a165400a801d1f0a367c22d80d71f3a028c2af8024802b002c014800709020f1c2128023001a165404683fd008210141fa80311baa23cc01280d5016e0052018c0290022002c003852f00820fd42028481078e1094011800d01560fcc2ca808d01ae009416788910216046c2ed823501d2060c83b801720460a6c43a87d700621fdc7fe8d13073d0096014800b0022023401b845b002e21cc8c688810049010600580110052001c2128481078e008c0068595011a2e9c0668d57112223cc0a380d708b600de01d8e9c801b00f40058023011a0ff40068e3d006e395c04e80a301aa157c0738265002900de00880c10c5e38da011c00b005200440548595011a0ff40118b390036036439f883510de02ea011c0370b2a0ff423f802900160044003808d0902180c011886910e61e848c688810c72357a01bc00b00520044054808d016e1cfc5d3840507ea009607c8c7e8037002c0088029011a1a5459c400781ea004400380f715f1002600d8e3a800f0094004803722de08f41158029022a09944bc800708f500de00580290022015404683b920ca45bc00d8e3b0a4618bc8104025801600a400480550006023411f890b046a38ec81080ab004a0314014801122de41748bb82c90f823b94834887d0ab2059c35b4025805201540c180028013002401b8569004a038c23d4025804a01fc0044037806e0204012800900fe01041bb4037804a0474004402580520044005800900aa000c04683b91f7a00942b4804f0476042a004c011001600a402a808d00120ee482e88051f79009612a906502fe3b5443f873080130094004822f08f6099c08a40098052015401b8581067a15e400480b901120134116806303b500de01480551d5a000c01b8fd9002200a402a90d106961f8c8a291b50e6202b476f817f1c9100de008834b0fc61f7c8a2916b0c0e0112012c02900aa00dc2c0833d004a0ce4130839703d6016c0ea81c6804b002c01480550006099419e8581016e02340c780750fa603c42d382d11b7e21d47728025082a080c0c786070f5a1f7405a831a804b002c0148055011a1654012804d002d00de00880290016) (ReplayFast.packedGroup 4 0xc61eb8028804b0234005402380220d2a010c071005100760088b9e803700446a440178022351200ac0111abd004e0088ab0801f004455b400d80222cca002c0f5001600440038013007e007c002800d011a0ff4065800f02023d2c297829500a2184c01c815f02b2041418582c90041003e0148011001600542ed8007002600fc00f800d047e005c2978e2b079e3e5c78480ad003605846cf800f031a099433e8f788037010c043939500ae01247904017802a004c01f801f047e032c051809d001a0ff414a80510096184c0418119079e114c01d80350d8a1b7200ac0290016001c009803f003e0014006808d07fa22440c380151f3a14bc14a80510fa6422c1c9815321990056014800b002a00140c3808d1122116c7c290d50a5e021414a90dd00a2099c3e990c90726422a00ac029001600140c3808d112239547158e570a5e021414a8e5900a2099c3e98e47072638fa009c00d07fa02a400980f5007a00a40058011011a3d2c297829500a201d434a8ba7112a31fa009c0290022002c07a80a9001a02341fe8013052a012c158805100ea1a545d384dd0da231fa009c02900160044003800d015203d411e80b3048a0234009801b0d2a2e9c55b8ba9076605842a282470d9a357a009c0110016001c297800d00ea06340b08027174e))) (q (ReplayFast.packedGroup 3 0x15a407180008023001408980210012002c7f290d3036a181c3d687e50045002e11e823f22de00a2004c009000a0062004c009000a0084012811320d6009c36f81851c7600d40058011049a03148b7905d03063b54164802e80230014010906b004e1b7c2ea823501aa3ef483191950f6209ac41580df1ff1002e01280050042044c83580270dbe007c366800b013e038401587030ad241a4126823320ba184c0088053011e3b52004c005004200940898185001100be0089068801309548b78008804300bc010801a8017058c005402992f200a201dc109001500e607e802880230044166403797d200a201ac0ad0051) (q (ReplayFast.packedGroup 2 0xe00088651066491427480a7000e000c00b803102760072001c001005a029c0018865105e205c01b8039001206a40064009800200e40094005800200b40d48032800300f4000801100120014089800b0042044c00c811d0102090413181508033044c08e808104820544023826900d5000600880050042) (ReplayFast.packedGroup 1 0x30002029c0a180f500a5000e0008003001e001409780a7000e006c01d803f0029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34970 : (runProg 6 (evenMask 217) (s34970,get4 s34970 0) p34970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h64 h78 h84 h87 h90 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7526,(R u1 Z3 1)⟩,⟨Z1003,(R Z4640 u102 102),Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R (R Z5487 u22 22) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6877 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z161,Z3854,Z7737,Z161⟩,⟨(R u87 Z1196 87),(R (R Z5004 u29 29) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,(R (R Z5701 u27 27) u112 112),Z2049,Z2049⟩,⟨Z2886,Z7098,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4265 u27 27) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R (R Z5260 u29 29) u102 102),Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R Z5775 u106 106),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3095,(R Z7302 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4494 u27 27) u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u87 Z1612 87),(R (R Z5376 u84 84) u106 106),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2588 49),Z6752,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3395,(R Z7380 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,Z7572,(R u65 Z27 65)⟩,⟨Z1077,(R Z4716 u126 126),Z1077,Z1077⟩,⟨Z1866,(R (R Z5506 u22 22) u126 126),Z1866,Z1866⟩,⟨Z2816,(R Z6924 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7768 u64 64),(R u65 Z221 65)⟩,⟨Z1254,Z5028,Z1254,Z1254⟩,⟨Z2066,(R (R Z5717 u29 29) u102 102),Z2066,Z2066⟩,⟨Z2946,Z7159,Z2946,Z2946⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4304 u84 84),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1443 90),(R Z5280 u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u49 Z2495 49),(R Z5810 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7319 u16 16) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4512 u27 27),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5403 u84 84) u106 106) u112 112),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2648,Z6779,Z2648,Z2648⟩,⟨Z3464,(R (R Z7397 u16 16) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,Z7634,(R u65 Z62 65)⟩,⟨Z1135,(R (R Z4940 u27 27) u84 84),Z1135,Z1135⟩,⟨Z1887,(R (R Z5666 u27 27) u106 106),Z1887,Z1887⟩,⟨Z2843,Z7003,Z2843,Z2843⟩⟩,⟨⟨(R u8 Z309 8),(R Z4079 u29 29),(R Z7793 u64 64),(R u8 Z309 8)⟩,⟨(R u90 Z1338 90),(R (R Z5196 u27 27) u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2212 43),(R (R Z5733 u29 29) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3002 43),Z7193,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z559,(R Z4344 u22 22),Z559,Z559⟩,⟨(R (R Z1518 u77 77) u125 125),Z5309,(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,⟨(R u113 Z2518 113),(R (R Z5835 u102 102) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7337 u16 16),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z883,(R Z4539 u29 29),Z883,Z883⟩,⟨Z1674,(R (R Z5451 u22 22) u27 27),Z1674,Z1674⟩,⟨(R Z2678 u84 84),(R Z6805 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3521,(R Z7433 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R Z7672 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1180 87),(R Z4962 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1967 u46 46),(R (R (R Z5682 u27 27) u102 102) u112 112),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2870,Z7046,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z363 8),(R Z4209 u29 29),Z7833,(R u8 Z363 8)⟩,⟨(R u90 Z1355 90),(R (R Z5217 u22 22) u112 112),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2243 43),(R (R Z5750 u29 29) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3067,Z7274,Z3067,Z3067⟩⟩,⟨⟨Z603,(R Z4365 u22 22),Z603,Z603⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5360 u27 27) u84 84),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u113 Z2550 113),(R Z5869 u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,(R Z7360 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u87 Z981 87),Z4576,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1755,(R (R Z5467 u22 22) u106 106),Z1755,Z1755⟩,⟨Z2742,Z6850,Z2742,Z2742⟩,⟨Z3599,Z7475,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R Z7538 u64 64),(R u1 Z8 1)⟩,⟨Z1007,(R Z4680 u106 106),Z1007,Z1007⟩,⟨Z1837,(R (R Z5492 u22 22) u126 126),Z1837,Z1837⟩,⟨Z2792,Z6889,Z2792,Z2792⟩⟩,⟨⟨(R Z189 u72 72),Z3861,Z7748,(R Z189 u72 72)⟩,⟨(R u87 Z1200 87),(R Z5008 u29 29),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2053 8),(R (R Z5705 u27 27) u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2890,Z7111,Z2890,Z2890⟩⟩,⟨⟨Z463,(R (R Z4271 u29 29) u84 84),Z463,Z463⟩,⟨Z1411,(R Z5264 u29 29),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5782 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3099,(R (R Z7306 u16 16) u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z714 78),(R Z4498 u27 27),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u87 Z1616 87),(R (R Z5380 u84 84) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2605 113),(R Z6766 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3415,(R Z7384 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z7601,(R u65 Z34 65)⟩,⟨Z1093,Z4728,Z1093,Z1093⟩,⟨Z1874,(R (R Z5654 u27 27) u29 29),Z1874,Z1874⟩,⟨(R u87 Z2822 87),(R Z6930 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z247,Z3885,Z7778,Z247⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5034 u102 102) u126 126),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2081,(R Z5721 u29 29),Z2081,Z2081⟩,⟨Z2957,(R Z7173 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4323 u22 22) u27 27),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1451 90),(R Z5288 u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2506 113),Z5815,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R Z7323 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z804 78),(R Z4519 u29 29),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1658,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1658,Z1658⟩,⟨Z2652,Z6785,Z2652,Z2652⟩,⟨Z3489,Z7402,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z7647,(R u65 Z66 65)⟩,⟨Z1139,(R (R Z4946 u84 84) u106 106),Z1139,Z1139⟩,⟨(R u45 Z1898 45),(R (R Z5670 u27 27) u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2850,Z7016,Z2850,Z2850⟩⟩,⟨⟨Z341,(R Z4104 u112 112),(R Z7802 u64 64),Z341⟩,⟨(R u90 Z1342 90),(R Z5201 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),(R (R (R Z5738 u29 29) u106 106) u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7201 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z579,(R (R Z4348 u22 22) u106 106),Z579,Z579⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R Z5317 u22 22) u84 84),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨Z2522,(R (R Z5845 u112 112) u126 126),Z2522,Z2522⟩,⟨Z3297,(R Z7341 u16 16),Z3297,Z3297⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4545 u29 29) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1678,(R (R Z5455 u22 22) u29 29),Z1678,Z1678⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3546,Z7454,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,Z7676,(R u65 Z125 65)⟩,⟨(R u87 Z1184 87),(R (R Z4991 u27 27) u29 29),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2006,(R (R Z5686 u27 27) u102 102),Z2006,Z2006⟩,⟨Z2874,(R Z7056 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z372 8),Z4215,(R Z7839 u64 64),(R u8 Z372 8)⟩,⟨Z1388,(R (R Z5247 u27 27) u29 29),Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z5754,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3077 u64 64),(R Z7282 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z610,(R (R Z4472 u27 27) u29 29),Z610,Z610⟩,⟨Z1599,(R (R Z5364 u29 29) u84 84),Z1599,Z1599⟩,⟨(R u113 Z2554 113),Z6713,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,(R Z7364 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z991,Z4588,Z991,Z991⟩,⟨(R Z1780 u102 102),(R (R Z5471 u22 22) u126 126),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2755,Z6857,Z2755,Z2755⟩,⟨Z3604,Z7480,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7553,(R u65 Z19 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4696 u112 112),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1850,(R (R (R Z5497 u22 22) u106 106) u126 126),Z1850,Z1850⟩,⟨Z2804,(R Z6900 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3868,Z7757,(R (R Z193 u72 72) u84 84)⟩,⟨(R u8 Z1220 8),Z5012,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2058 8),(R (R Z5709 u29 29) u102 102),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u49 Z2895 49),Z7128,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4280 u84 84),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1431,(R Z5269 u102 102),Z1431,Z1431⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z5786 u126 126),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3103,(R Z7310 u16 16),Z3103,Z3103⟩⟩,⟨⟨Z738,(R Z4503 u27 27),Z738,Z738⟩,⟨Z1625,(R Z5389 u84 84),Z1625,Z1625⟩,⟨(R u113 Z2617 113),(R Z6771 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,(R Z7388 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,Z7619,(R u1 Z38 1)⟩,⟨Z1126,(R Z4925 u27 27),Z1126,Z1126⟩,⟨Z1879,(R (R (R Z5658 u27 27) u29 29) u112 112),Z1879,Z1879⟩,⟨(R u87 Z2829 87),(R Z6945 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4060 u84 84),Z7783,(R u78 Z281 78)⟩,⟨(R u90 Z1286 90),(R (R Z5045 u106 106) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z5725 u29 29) u102 102),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R Z2968 u26 26),(R Z7178 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4327 u22 22) u29 29),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1464 u84 84),(R Z5299 u106 106),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u113 Z2510 113),(R Z5820 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z7328 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4524 u29 29) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1666,(R (R (R Z5443 u22 22) u27 27) u29 29),Z1666,Z1666⟩,⟨Z2660,(R Z6792 u64 64),Z2660,Z2660⟩,⟨Z3496,Z7408,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7654,(R u65 Z70 65)⟩,⟨Z1145,(R Z4951 u84 84),Z1145,Z1145⟩,⟨Z1949,(R (R Z5674 u27 27) u106 106),Z1949,Z1949⟩,⟨Z2859,Z7024,Z2859,Z2859⟩⟩,⟨⟨(R u87 Z345 87),(R Z4116 u126 126),Z7819,(R u87 Z345 87)⟩,⟨(R u90 Z1346 90),(R (R Z5206 u84 84) u126 126),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2228 107),(R (R Z5742 u29 29) u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),Z7223,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4352 u22 22) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1547,(R (R (R Z5352 u27 27) u29 29) u84 84),Z1547,Z1547⟩,⟨(R u49 Z2526 49),(R (R Z5856 u106 106) u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3312 u126 126),(R (R Z7352 u16 16) u64 64),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4551 u29 29),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5459 u22 22) u29 29) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2700 49),Z6825,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3557,Z7459,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7681 u64 64),(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),(R (R Z4996 u27 27) u106 106),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,(R (R (R Z5693 u27 27) u106 106) u112 112),Z2021,Z2021⟩,⟨Z2878,(R Z7061 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4232 u106 106),(R Z7845 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨Z1393,(R (R Z5252 u27 27) u106 106),Z1393,Z1393⟩,⟨(R u43 Z2251 43),(R Z5761 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3085,(R Z7293 u16 16),Z3085,Z3085⟩⟩,⟨⟨Z614,(R Z4480 u27 27),Z614,Z614⟩,⟨Z1604,(R (R (R Z5368 u29 29) u84 84) u112 112),Z1604,Z1604⟩,⟨(R u113 Z2558 113),Z6725,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R Z7368 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z995,(R Z4604 u112 112),Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z5479 u22 22) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2760 u22 22),(R Z6868 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3614,(R Z7488 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7558,(R u65 Z23 65)⟩,⟨(R u87 Z1070 87),(R Z4706 u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1859,(R (R (R Z5501 u22 22) u112 112) u126 126),Z1859,Z1859⟩,⟨(R Z2811 u23 23),(R Z6918 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,Z7763,(R u1 Z200 1)⟩,⟨(R u87 Z1231 87),Z5018,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2062 8),(R Z5713 u29 29),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u113 Z2921 113),(R Z7151 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4295 u84 84) u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1435 u26 26) u27 27),Z5273,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u49 Z2490 49),(R Z5804 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3113 45),(R Z7315 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4507 u27 27) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1636,(R (R (R Z5395 u84 84) u102 102) u126 126),Z1636,Z1636⟩,⟨Z2639,(R Z6775 u16 16),Z2639,Z2639⟩,⟨Z3437,(R Z7392 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7628,(R u1 Z42 1)⟩,⟨Z1130,(R Z4932 u112 112),Z1130,Z1130⟩,⟨Z1883,(R (R Z5662 u27 27) u29 29),Z1883,Z1883⟩,⟨(R u87 Z2833 87),Z6973,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4064 u22 22),Z7788,(R u8 Z302 8)⟩,⟨(R u90 Z1334 90),(R Z5050 u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2175,(R (R Z5729 u29 29) u102 102),Z2175,Z2175⟩,⟨(R u90 Z2976 90),(R Z7183 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4331 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1514 u125 125),(R (R Z5305 u112 112) u126 126),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u113 Z2514 113),(R (R Z5829 u102 102) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3244,(R Z7333 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4533 u29 29) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1670,(R (R Z5447 u22 22) u27 27),Z1670,Z1670⟩,⟨Z2668,Z6798,Z2668,Z2668⟩,⟨Z3503,Z7424,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,Z7661,(R u1 Z89 1)⟩,⟨(R u87 Z1176 87),(R Z4957 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1959,(R (R Z5678 u27 27) u126 126),Z1959,Z1959⟩,⟨(R Z2866 u64 64),(R Z7035 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4205 u27 27),Z7828,(R u8 Z356 8)⟩,⟨(R u90 Z1350 90),(R Z5212 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2239 107),(R (R Z5746 u29 29) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),Z7258,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z596,(R Z4360 u22 22),Z596,Z596⟩,⟨(R u78 Z1553 78),(R (R Z5356 u27 27) u84 84),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2530 49),(R (R Z5862 u106 106) u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7356 u16 16),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4560 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1746,(R (R Z5463 u22 22) u29 29),Z1746,Z1746⟩,⟨(R (R Z2731 u101 101) u125 125),Z6839,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3582,Z7468,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3840,(R Z7687 u64 64),(R u8 Z152 8)⟩,⟨(R u87 Z1192 87),(R (R Z5000 u27 27) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R Z5697 u27 27) u106 106),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2882,(R Z7066 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R (R Z5256 u27 27) u126 126),Z1399,Z1399⟩,⟨(R u107 Z2278 107),(R Z5769 u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3091,(R Z7297 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4484 u27 27) u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,(R (R Z5372 u29 29) u84 84),Z1608,Z1608⟩,⟨(R u49 Z2578 49),Z6739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3378,(R (R Z7376 u16 16) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z999,Z4620,Z999,Z999⟩,⟨(R u43 Z1802 43),(R (R (R Z5483 u22 22) u102 102) u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2782 u126 126),Z6872,(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3620,Z7506,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7532,(R u1 Z4 1)⟩,⟨Z1004,(R (R Z4644 u102 102) u126 126),Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R (R Z5488 u22 22) u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2787,(R Z6880 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z176,Z3858,(R Z7740 u64 64),Z176⟩,⟨(R u87 Z1197 87),(R Z5005 u29 29),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,(R Z5702 u27 27),Z2050,Z2050⟩,⟨Z2887,Z7101,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4267 u27 27) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5261 u29 29),Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R Z5779 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3096,(R Z7303 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R Z4495 u27 27) u112 112),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R u87 Z1613 87),(R (R Z5377 u84 84) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3399,(R Z7381 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨Z1078,Z4719,Z1078,Z1078⟩,⟨Z1869,(R Z5507 u22 22),Z1869,Z1869⟩,⟨(R u87 Z2817 87),(R Z6926 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,Z7772,(R u65 Z226 65)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5029 u102 102),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u8 Z2067 8),(R Z5718 u29 29),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2947,Z7160,Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4306 u84 84) u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1445,Z5282,Z1445,Z1445⟩,⟨(R u49 Z2496 49),(R Z5812 u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7320 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z4514 u29 29),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1652,(R (R Z5407 u84 84) u106 106),Z1652,Z1652⟩,⟨Z2649,Z6781,Z2649,Z2649⟩,⟨Z3465,Z7398,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R Z7642 u64 64),(R u65 Z63 65)⟩,⟨Z1136,(R (R Z4941 u29 29) u84 84),Z1136,Z1136⟩,⟨Z1888,(R (R Z5667 u27 27) u112 112),Z1888,Z1888⟩,⟨Z2844,Z7005,Z2844,Z2844⟩⟩,⟨⟨Z315,(R Z4080 u29 29),(R Z7795 u64 64),Z315⟩,⟨(R u90 Z1339 90),(R (R Z5197 u29 29) u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2213 43),(R Z5734 u29 29),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3005 43),Z7195,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z565,(R (R Z4345 u22 22) u106 106),Z565,Z565⟩,⟨Z1519,(R Z5312 u126 126),Z1519,Z1519⟩,⟨(R u113 Z2519 113),(R (R Z5837 u102 102) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3262 u111 111),(R Z7338 u16 16),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4540 u29 29),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1675,(R (R (R Z5452 u22 22) u27 27) u126 126),Z1675,Z1675⟩,⟨(R Z2679 u84 84),Z6812,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3522,Z7444,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,Z7673,(R u65 Z116 65)⟩,⟨(R u87 Z1181 87),(R Z4963 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1968 u46 46),(R (R Z5683 u27 27) u102 102),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2871,Z7049,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z365 8),(R Z4211 u29 29),Z7834,(R u8 Z365 8)⟩,⟨(R u90 Z1356 90),(R Z5219 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2244 43),(R Z5751 u29 29),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),Z7275,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z605,(R Z4367 u22 22),Z605,Z605⟩,⟨Z1572,(R (R (R Z5361 u27 27) u84 84) u126 126),Z1572,Z1572⟩,⟨(R u113 Z2551 113),(R Z5872 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3322,(R (R Z7361 u16 16) u64 64),Z3322,Z3322⟩⟩,⟨⟨Z982,Z4580,Z982,Z982⟩,⟨Z1756,(R (R Z5468 u22 22) u112 112),Z1756,Z1756⟩,⟨Z2745,Z6851,Z2745,Z2745⟩,⟨Z3601,Z7476,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z7541,(R u1 Z9 1)⟩,⟨Z1008,(R Z4684 u106 106),Z1008,Z1008⟩,⟨Z1840,(R (R (R Z5494 u22 22) u106 106) u112 112),Z1840,Z1840⟩,⟨Z2793,Z6892,Z2793,Z2793⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3862,(R Z7753 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1201,(R Z5009 u29 29),Z1201,Z1201⟩,⟨Z2054,(R Z5706 u27 27),Z2054,Z2054⟩,⟨Z2891,Z7112,Z2891,Z2891⟩⟩,⟨⟨Z474,(R (R Z4272 u29 29) u84 84),Z474,Z474⟩,⟨Z1412,(R Z5265 u29 29),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5783,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3100,(R Z7307 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R Z4499 u27 27),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1617,(R (R Z5382 u84 84) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2613 113),(R Z6767 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3417,(R Z7385 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R Z7604 u64 64),Z35⟩,⟨Z1122,(R Z4732 u126 126),Z1122,Z1122⟩,⟨Z1875,(R (R (R Z5655 u27 27) u29 29) u102 102),Z1875,Z1875⟩,⟨(R u87 Z2823 87),(R (R Z6931 u16 16) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z251 8),Z3886,Z7779,(R u8 Z251 8)⟩,⟨(R u90 Z1281 90),(R Z5035 u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R Z2096 u102 102) u112 112),(R Z5722 u29 29),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨Z2958,(R Z7174 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4324 u22 22) u27 27),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1452 90),(R (R Z5290 u102 102) u126 126),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2507 113),(R Z5816 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3226,(R Z7325 u16 16),Z3226,Z3226⟩⟩,⟨⟨(R u78 Z806 78),(R Z4520 u29 29),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1661,(R (R Z5411 u84 84) u112 112),Z1661,Z1661⟩,⟨Z2653,Z6787,Z2653,Z2653⟩,⟨Z3491,Z7403,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,Z7648,(R u65 Z67 65)⟩,⟨Z1140,(R (R Z4947 u84 84) u112 112),Z1140,Z1140⟩,⟨(R u45 Z1899 45),(R Z5671 u27 27),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2852,(R Z7021 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z342 87),Z4108,(R Z7807 u64 64),(R u87 Z342 87)⟩,⟨(R u90 Z1343 90),(R (R Z5202 u84 84) u106 106),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),(R (R Z5739 u29 29) u106 106),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),Z7208,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4349 u22 22) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R Z5319 u22 22) u84 84) u102 102),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2523 49),(R (R Z5853 u106 106) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3299,(R (R Z7342 u16 16) u64 64),Z3299,Z3299⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4547 u29 29) u126 126),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5456 u22 22) u29 29) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2688 49),Z6822,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3547,Z7455,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R Z7677 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1185 87),(R Z4992 u27 27),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(R (R Z5688 u27 27) u112 112),Z2017,Z2017⟩,⟨Z2875,(R Z7057 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4216,(R Z7841 u64 64),(R (R u8 Z374 8) u16 16)⟩,⟨Z1389,(R Z5248 u27 27),Z1389,Z1389⟩,⟨(R u43 Z2248 43),(R Z5755 u106 106),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3078 u64 64),Z7287,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z611,(R Z4476 u27 27),Z611,Z611⟩,⟨(R u87 Z1600 87),(R (R (R Z5365 u29 29) u84 84) u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2555 113),(R Z6715 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3326,(R Z7365 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z992,(R Z4589 u102 102),Z992,Z992⟩,⟨(R Z1781 u106 106),(R Z5472 u22 22),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R Z2756 u22 22),Z6858,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3608,(R Z7482 u64 64),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7554,(R u65 Z20 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4698 u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1853,(R (R Z5498 u22 22) u106 106),Z1853,Z1853⟩,⟨Z2808,Z6902,Z2808,Z2808⟩⟩,⟨⟨Z194,Z3873,(R Z7758 u64 64),Z194⟩,⟨(R u8 Z1221 8),(R Z5013 u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2059 8),(R Z5710 u29 29),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u49 Z2902 49),Z7139,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4284 u84 84) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1432,Z5270,Z1432,Z1432⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z5791 u102 102) u112 112),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3104,(R Z7311 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R Z746 u16 16),(R Z4504 u27 27),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,(R (R Z5390 u84 84) u102 102),Z1626,Z1626⟩,⟨Z2626,(R Z6772 u16 16),Z2626,Z2626⟩,⟨Z3433,(R Z7389 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7620,(R u1 Z39 1)⟩,⟨Z1127,(R Z4926 u29 29),Z1127,Z1127⟩,⟨Z1880,(R (R Z5659 u27 27) u29 29),Z1880,Z1880⟩,⟨Z2830,Z6953,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z290 78),(R Z4061 u22 22),Z7784,(R u78 Z290 78)⟩,⟨(R u90 Z1287 90),(R Z5046 u106 106),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z5726 u29 29) u102 102) u106 106),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R Z2970 u26 26),(R Z7179 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4328 u22 22) u29 29),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1494,(R (R Z5301 u106 106) u126 126),Z1494,Z1494⟩,⟨(R u113 Z2511 113),(R (R (R Z5823 u102 102) u106 106) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R Z7330 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4528 u29 29),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1667,(R (R Z5444 u22 22) u27 27),Z1667,Z1667⟩,⟨Z2662,Z6794,Z2662,Z2662⟩,⟨Z3498,(R Z7410 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,Z7655,(R u65 Z71 65)⟩,⟨Z1146,(R (R Z4954 u22 22) u27 27),Z1146,Z1146⟩,⟨Z1950,(R (R Z5675 u27 27) u112 112),Z1950,Z1950⟩,⟨(R Z2861 u64 64),(R Z7026 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4120,(R Z7822 u64 64),(R u87 Z346 87)⟩,⟨(R u90 Z1347 90),(R Z5207 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2229 107),(R (R Z5743 u29 29) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),Z7231,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4356 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u78 Z1548 78),(R (R Z5353 u27 27) u84 84),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u49 Z2527 49),(R Z5857 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3313 u112 112) u126 126),(R Z7353 u16 16),(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨Z936,(R Z4552 u29 29),Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5460 u22 22) u29 29),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2708 113),Z6827,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3559,(R Z7460 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3831,Z7682,Z139⟩,⟨(R u87 Z1189 87),(R (R Z4997 u27 27) u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2022,(R (R Z5694 u27 27) u106 106),Z2022,Z2022⟩,⟨Z2879,(R Z7062 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4234 u112 112),(R Z7851 u64 64),(R (R u8 Z379 8) u16 16)⟩,⟨Z1394,(R (R Z5253 u27 27) u112 112),Z1394,Z1394⟩,⟨(R u43 Z2252 43),(R (R Z5763 u102 102) u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3087,(R Z7294 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z615,(R (R Z4481 u27 27) u102 102),Z615,Z615⟩,⟨Z1605,(R (R Z5369 u29 29) u84 84),Z1605,Z1605⟩,⟨Z2575,(R Z6730 u64 64),Z2575,Z2575⟩,⟨Z3339,(R (R Z7369 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z996,Z4608,Z996,Z996⟩,⟨(R u43 Z1792 43),(R Z5480 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2764,Z6869,Z2764,Z2764⟩,⟨Z3616,(R Z7500 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7560 u64 64),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),(R Z4708 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1862,(R (R Z5502 u22 22) u112 112),Z1862,Z1862⟩,⟨(R Z2812 u23 23),(R Z6920 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u1 Z201 1),Z3877,Z7764,(R u1 Z201 1)⟩,⟨(R u87 Z1236 87),(R Z5019 u126 126),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2063,(R Z5714 u29 29),Z2063,Z2063⟩,⟨(R u113 Z2928 113),Z7154,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4296 u84 84) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1437 u26 26) u27 27),Z5274,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u49 Z2491 49),(R Z5806 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3117 45),(R Z7316 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z755,(R (R Z4508 u27 27) u126 126),Z755,Z755⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5396 u84 84) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2645,(R Z6776 u16 16),Z2645,Z2645⟩,⟨Z3439,(R Z7393 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7629 u64 64),(R u1 Z43 1)⟩,⟨Z1131,Z4933,Z1131,Z1131⟩,⟨Z1884,(R Z5663 u27 27),Z1884,Z1884⟩,⟨Z2834,Z6976,Z2834,Z2834⟩⟩,⟨⟨(R u8 Z304 8),(R Z4076 u27 27),(R Z7790 u64 64),(R u8 Z304 8)⟩,⟨(R u90 Z1335 90),(R Z5052 u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2176 u46 46),(R (R (R Z5730 u29 29) u102 102) u126 126),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u90 Z2987 90),(R Z7184 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4334 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1515 u77 77) u125 125),(R Z5306 u112 112),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨(R u113 Z2515 113),(R (R (R Z5830 u102 102) u112 112) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3246,(R Z7334 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4534 u29 29) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1671,(R (R (R Z5448 u22 22) u27 27) u106 106),Z1671,Z1671⟩,⟨Z2671,Z6800,Z2671,Z2671⟩,⟨Z3506,Z7425,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R Z7666 u64 64),(R u1 Z91 1)⟩,⟨(R u87 Z1177 87),(R Z4959 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1962,(R Z5679 u27 27),Z1962,Z1962⟩,⟨Z2867,(R Z7036 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z357 8),(R Z4206 u27 27),(R Z7829 u64 64),(R u8 Z357 8)⟩,⟨(R u90 Z1351 90),(R Z5213 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2240 107),(R Z5747 u29 29),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),Z7261,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z597,(R (R Z4361 u22 22) u126 126),Z597,Z597⟩,⟨(R u90 Z1556 90),(R (R (R Z5357 u27 27) u84 84) u106 106),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2531 49),(R (R Z5866 u112 112) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,(R Z7357 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z4568 u106 106),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1748,(R Z5464 u22 22),Z1748,Z1748⟩,⟨Z2734,Z6842,Z2734,Z2734⟩,⟨Z3583,Z7470,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3842,(R Z7704 u64 64),(R u8 Z158 8)⟩,⟨(R u87 Z1193 87),(R Z5001 u27 27),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R Z5698 u27 27) u112 112),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2883,(R (R Z7067 u16 16) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z417 1),(R Z4246 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1400,(R Z5257 u27 27),Z1400,Z1400⟩,⟨(R (R Z2294 u106 106) u112 112),Z5770,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3092,(R Z7298 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R u45 Z633 45),(R Z4488 u27 27),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1609 87),(R Z5373 u84 84),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2579 49),Z6742,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3380,(R Z7377 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z1000,(R (R Z4630 u102 102) u112 112),Z1000,Z1000⟩,⟨Z1807,(R (R Z5484 u22 22) u102 102),Z1807,Z1807⟩,⟨(R Z2783 u102 102),(R Z6873 u64 64),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3632,Z7507,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7533,(R u1 Z5 1)⟩,⟨Z1005,(R Z4648 u102 102),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R Z5490 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2789,(R Z6885 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z182,Z3859,Z7741,Z182⟩,⟨(R u87 Z1198 87),(R (R Z5006 u29 29) u106 106),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,(R (R Z5703 u27 27) u126 126),Z2051,Z2051⟩,⟨Z2888,(R Z7106 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R Z4269 u29 29) u84 84),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1409,(R (R Z5262 u29 29) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2311 45),(R Z5780 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3097,(R Z7304 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R (R Z4496 u27 27) u112 112),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨Z1614,(R Z5378 u84 84),Z1614,Z1614⟩,⟨(R u113 Z2603 113),(R Z6764 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R (R Z7382 u16 16) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7598,(R u65 Z30 65)⟩,⟨(R u87 Z1082 87),Z4720,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1870,(R (R Z5508 u22 22) u126 126),Z1870,Z1870⟩,⟨(R u87 Z2820 87),(R Z6927 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R Z7775 u64 64),(R u65 Z232 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z5031 u102 102) u112 112),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u8 Z2068 8),(R (R Z5719 u29 29) u106 106),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2949,(R Z7162 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z512,(R (R Z4308 u84 84) u126 126),Z512,Z512⟩,⟨Z1446,Z5284,Z1446,Z1446⟩,⟨(R u49 Z2499 49),Z5813,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7321 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4516 u29 29),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1656,(R (R Z5408 u84 84) u112 112),Z1656,Z1656⟩,⟨Z2650,Z6783,Z2650,Z2650⟩,⟨Z3467,Z7399,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,Z7643,(R u65 Z64 65)⟩,⟨Z1137,(R Z4942 u84 84),Z1137,Z1137⟩,⟨Z1889,(R Z5668 u27 27),Z1889,Z1889⟩,⟨Z2846,(R Z7008 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z318,Z4084,(R Z7796 u64 64),Z318⟩,⟨(R u90 Z1340 90),(R Z5198 u84 84),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2214 43),(R Z5735 u29 29),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3007 43),Z7198,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z567,(R (R Z4346 u22 22) u106 106),Z567,Z567⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R Z5315 u22 22) u27 27) u84 84),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2520 113),(R (R Z5841 u106 106) u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7339 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4542 u29 29),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1676,(R (R Z5453 u22 22) u27 27),Z1676,Z1676⟩,⟨(R Z2680 u84 84),(R Z6817 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3525,Z7447,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7674,(R u65 Z117 65)⟩,⟨(R u87 Z1182 87),(R (R Z4964 u22 22) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1969 u46 46),(R (R Z5684 u27 27) u102 102),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2872,(R Z7053 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z366 8),(R Z4212 u29 29),(R Z7836 u64 64),(R u8 Z366 8)⟩,⟨(R u90 Z1358 90),(R (R Z5220 u22 22) u126 126),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2245 43),(R (R Z5752 u29 29) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3074 u64 64),(R Z7277 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z608,(R Z4368 u22 22),Z608,Z608⟩,⟨Z1582,(R (R Z5362 u27 27) u84 84),Z1582,Z1582⟩,⟨(R u113 Z2552 113),(R Z6597 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3323,(R Z7362 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R Z986 u84 84),(R Z4584 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z5469 u22 22),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2748,Z6852,Z2748,Z2748⟩,⟨Z3602,(R Z7478 u64 64),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z7545 u64 64),(R u1 Z12 1)⟩,⟨Z1009,(R (R Z4688 u106 106) u126 126),Z1009,Z1009⟩,⟨Z1847,(R (R Z5495 u22 22) u106 106),Z1847,Z1847⟩,⟨Z2795,Z6895,Z2795,Z2795⟩⟩,⟨⟨(R Z191 u84 84),Z3863,Z7754,(R Z191 u84 84)⟩,⟨(R u8 Z1218 8),(R (R Z5010 u29 29) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2056 8),(R (R Z5707 u27 27) u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2892,Z7116,Z2892,Z2892⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4274 u84 84),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(R (R Z5266 u29 29) u126 126),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5784 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3101,(R Z7308 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z4500 u27 27),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R u87 Z1618 87),(R (R Z5384 u84 84) u106 106),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2614 113),(R Z6769 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3418,(R Z7386 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7614,(R u1 Z36 1)⟩,⟨Z1124,(R Z4921 u84 84),Z1124,Z1124⟩,⟨Z1876,(R (R Z5656 u27 27) u29 29),Z1876,Z1876⟩,⟨Z2827,Z6939,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z260 8),(R Z3966 u126 126),(R Z7781 u64 64),(R u8 Z260 8)⟩,⟨(R u90 Z1283 90),(R (R Z5042 u106 106) u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R Z5723 u29 29) u126 126),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨Z2960,(R Z7175 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4325 u22 22) u29 29),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1455 90),Z5294,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2508 113),(R (R Z5818 u102 102) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3229,(R Z7326 u16 16),Z3229,Z3229⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4521 u29 29) u102 102),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1663,(R (R Z5415 u84 84) u126 126),Z1663,Z1663⟩,⟨Z2654,Z6788,Z2654,Z2654⟩,⟨Z3493,Z7405,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R Z7651 u64 64),(R u65 Z68 65)⟩,⟨Z1142,(R Z4949 u84 84),Z1142,Z1142⟩,⟨(R u45 Z1904 45),(R (R Z5672 u27 27) u102 102),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2853,Z7022,Z2853,Z2853⟩⟩,⟨⟨(R u87 Z343 87),Z4110,(R Z7814 u64 64),(R u87 Z343 87)⟩,⟨(R u90 Z1344 90),(R (R Z5203 u84 84) u112 112),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2224 43),(R (R Z5740 u29 29) u106 106),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3031 107),(R Z7214 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4350 u22 22) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z5321 u22 22) u84 84) u106 106),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z5854 u106 106) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3308,(R Z7348 u16 16),Z3308,Z3308⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4548 u29 29) u126 126),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5457 u22 22) u29 29),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2692 49),Z6823,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3553,Z7456,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,Z7678,(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),(R Z4993 u27 27),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R Z5690 u27 27),Z2018,Z2018⟩,⟨Z2876,(R Z7058 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4220,(R Z7842 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨Z1390,(R Z5249 u27 27),Z1390,Z1390⟩,⟨(R u43 Z2249 43),(R Z5756 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3080,(R Z7289 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z612,(R Z4477 u27 27),Z612,Z612⟩,⟨Z1602,(R (R Z5366 u29 29) u84 84),Z1602,Z1602⟩,⟨(R u113 Z2556 113),Z6719,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R Z7366 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z993,(R Z4592 u102 102),Z993,Z993⟩,⟨(R (R Z1782 u102 102) u106 106),(R (R Z5473 u22 22) u102 102),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R Z2757 u22 22),(R Z6862 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3609,Z7484,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7556 u64 64),(R u65 Z21 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4700 u112 112),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1856,(R (R Z5499 u22 22) u112 112),Z1856,Z1856⟩,⟨(R Z2809 u23 23),Z6910,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,Z7759,(R u1 Z195 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5016 u112 112),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2060,(R (R Z5711 u29 29) u106 106),Z2060,Z2060⟩,⟨(R u49 Z2908 49),Z7141,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4293 u84 84) u112 112),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1433,(R Z5271 u106 106),Z1433,Z1433⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z5792 u102 102),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u45 Z3108 45),(R Z7313 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4505 u27 27) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1627,(R (R (R Z5392 u84 84) u102 102) u112 112),Z1627,Z1627⟩,⟨Z2628,(R Z6773 u16 16),Z2628,Z2628⟩,⟨Z3434,(R Z7390 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7622 u64 64),(R u1 Z40 1)⟩,⟨Z1128,(R Z4929 u102 102),Z1128,Z1128⟩,⟨Z1881,(R (R Z5660 u27 27) u29 29),Z1881,Z1881⟩,⟨(R u87 Z2831 87),Z6965,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4062 u22 22),(R Z7786 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨Z1293,(R Z5048 u112 112),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5727 u29 29) u102 102) u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u26 26),(R Z7181 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4329 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1497,(R Z5303 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2512 113),(R (R Z5827 u102 102) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4529 u29 29) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1668,(R (R Z5445 u22 22) u27 27),Z1668,Z1668⟩,⟨Z2665,Z6796,Z2665,Z2665⟩,⟨Z3500,Z7417,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3811,Z7656,Z87⟩,⟨Z1147,(R (R Z4955 u22 22) u29 29),Z1147,Z1147⟩,⟨Z1955,(R Z5676 u27 27),Z1955,Z1955⟩,⟨(R Z2864 u64 64),(R Z7030 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4192 u84 84),(R Z7826 u64 64),(R Z348 u72 72)⟩,⟨(R u90 Z1348 90),(R (R Z5210 u22 22) u27 27),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2230 107),(R (R Z5744 u29 29) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z7232,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z592,(R Z4357 u22 22),Z592,Z592⟩,⟨(R u90 Z1550 90),(R (R Z5354 u27 27) u84 84),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2528 49),(R Z5859 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7354 u16 16),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4556,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1731,(R (R Z5461 u22 22) u29 29),Z1731,Z1731⟩,⟨(R u113 Z2714 113),(R Z6828 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3560,Z7463,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R Z7684 u64 64),Z141⟩,⟨(R u87 Z1190 87),(R Z4998 u27 27),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,(R (R Z5695 u27 27) u106 106),Z2032,Z2032⟩,⟨Z2880,(R Z7063 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z406,(R Z4236 u112 112),Z406,Z406⟩,⟨Z1395,(R Z5254 u27 27),Z1395,Z1395⟩,⟨(R u107 Z2276 107),(R Z5764 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3089,(R Z7295 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z616,(R (R Z4482 u27 27) u102 102),Z616,Z616⟩,⟨(R u87 Z1606 87),(R (R Z5370 u29 29) u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2576 49),(R Z6732 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R Z7371 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z997,Z4612,Z997,Z997⟩,⟨(R u43 Z1793 43),(R (R Z5481 u22 22) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2773,Z6870,Z2773,Z2773⟩,⟨Z3618,Z7502,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z7562,(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),Z4710,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1863,(R Z5503 u22 22),Z1863,Z1863⟩,⟨(R Z2813 u23 23),(R Z6922 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R Z7765 u64 64),(R u1 Z206 1)⟩,⟨Z1242,(R Z5023 u106 106),Z1242,Z1242⟩,⟨(R u8 Z2064 8),(R (R Z5715 u29 29) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u113 Z2934 113),(R Z7157 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4300 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1440 90),(R Z5275 u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u49 Z2492 49),(R Z5807 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u45 Z3119 45),(R Z7317 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z758,(R Z4509 u27 27),Z758,Z758⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5398 u84 84) u112 112),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2646,(R Z6777 u16 16),Z2646,Z2646⟩,⟨Z3445,(R (R Z7394 u16 16) u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7631 u64 64),(R u1 Z44 1)⟩,⟨Z1133,(R Z4935 u126 126),Z1133,Z1133⟩,⟨Z1885,(R (R Z5664 u27 27) u102 102),Z1885,Z1885⟩,⟨Z2840,(R Z6981 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z305 8),(R Z4077 u29 29),Z7791,(R u8 Z305 8)⟩,⟨(R u90 Z1336 90),Z5053,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2177 u46 46),(R (R Z5731 u29 29) u102 102),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7186 u16 16),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4336 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1516 u77 77) u125 125),Z5307,(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u113 Z2516 113),(R (R Z5831 u102 102) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7335 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4536 u29 29) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1672,(R (R (R Z5449 u22 22) u27 27) u112 112),Z1672,Z1672⟩,⟨(R Z2676 u84 84),Z6801,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3517,Z7428,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,Z7667,(R u1 Z92 1)⟩,⟨(R u87 Z1178 87),(R (R Z4960 u22 22) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1964 u46 46),(R (R Z5680 u27 27) u102 102),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2868,(R Z7037 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u8 Z359 8),(R Z4207 u27 27),(R Z7831 u64 64),(R u8 Z359 8)⟩,⟨(R u90 Z1353 90),(R (R Z5214 u22 22) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z5748 u29 29) u126 126),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3047,(R Z7264 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z599,(R (R Z4363 u22 22) u126 126),Z599,Z599⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R (R Z5358 u27 27) u84 84) u112 112),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u49 Z2532 49),(R Z5867 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3318,(R Z7358 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u87 Z979 87),(R Z4570 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1749,(R (R Z5465 u22 22) u102 102),Z1749,Z1749⟩,⟨Z2736,Z6843,Z2736,Z2736⟩,⟨Z3585,(R Z7473 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3845,(R Z7732 u64 64),(R u8 Z159 8)⟩,⟨(R u87 Z1194 87),(R Z5002 u29 29),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2047 u111 111),(R (R Z5699 u27 27) u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2884,Z7086,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z420 1),(R Z4248 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,(R Z5258 u29 29),Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z5771,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3093,(R Z7300 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (R Z4492 u27 27) u106 106),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1610,(R (R Z5374 u84 84) u102 102),Z1610,Z1610⟩,⟨(R u49 Z2586 49),(R Z6747 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3392,(R Z7378 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z1001,(R (R Z4632 u102 102) u112 112),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R (R Z5485 u22 22) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2784 u102 102) u126 126),Z6874,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,⟨Z3633,(R Z7511 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7535,(R u1 Z7 1)⟩,⟨Z1006,(R (R Z4676 u106 106) u112 112),Z1006,Z1006⟩,⟨Z1833,(R Z5491 u22 22),Z1833,Z1833⟩,⟨Z2790,Z6888,Z2790,Z2790⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3860,(R Z7747 u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨(R u87 Z1199 87),(R (R Z5007 u29 29) u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2052,(R Z5704 u27 27),Z2052,Z2052⟩,⟨Z2889,Z7109,Z2889,Z2889⟩⟩,⟨⟨Z459,(R (R Z4270 u29 29) u84 84),Z459,Z459⟩,⟨Z1410,(R (R Z5263 u29 29) u112 112),Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z5781 u112 112) u126 126),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3098,(R Z7305 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u110 (R u78 Z713 78) 110),(R Z4497 u27 27),(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨(R u87 Z1615 87),(R Z5379 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2604 113),(R Z6765 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R Z7383 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7599,(R u65 Z32 65)⟩,⟨(R u87 Z1083 87),(R Z4724 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1873,(R (R Z5653 u27 27) u29 29),Z1873,Z1873⟩,⟨Z2821,(R Z6929 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3884,Z7776,(R (R Z244 u77 77) u101 101)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5032 u102 102),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u8 Z2069 8),(R (R Z5720 u29 29) u112 112),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2952,(R Z7172 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4321 u22 22) u27 27),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1449,(R (R Z5287 u102 102) u112 112),Z1449,Z1449⟩,⟨(R u49 Z2505 49),(R Z5814 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7322 u16 16),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4517 u29 29),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1657,(R (R Z5409 u84 84) u112 112),Z1657,Z1657⟩,⟨Z2651,Z6784,Z2651,Z2651⟩,⟨Z3488,Z7401,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,Z7646,(R u65 Z65 65)⟩,⟨Z1138,(R Z4945 u84 84),Z1138,Z1138⟩,⟨(R u45 Z1892 45),(R Z5669 u27 27),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2847,(R Z7015 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z340 87),(R Z4092 u102 102),Z7797,(R u87 Z340 87)⟩,⟨(R u90 Z1341 90),(R (R Z5200 u84 84) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2221 43),(R (R Z5736 u29 29) u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),Z7199,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z568,(R (R Z4347 u22 22) u106 106),Z568,Z568⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z5316 u22 22) u29 29) u84 84),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u113 Z2521 113),(R Z5843 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3295,(R Z7340 u16 16),Z3295,Z3295⟩⟩,⟨⟨(R Z906 u22 22),(R Z4544 u29 29),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1677,(R (R Z5454 u22 22) u29 29),Z1677,Z1677⟩,⟨Z2681,Z6819,Z2681,Z2681⟩,⟨Z3545,Z7448,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,Z7675,(R u65 Z118 65)⟩,⟨(R u87 Z1183 87),(R Z4965 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1996,(R (R (R Z5685 u27 27) u102 102) u126 126),Z1996,Z1996⟩,⟨Z2873,(R Z7054 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z369 8),Z4213,Z7837,(R u8 Z369 8)⟩,⟨(R u90 Z1359 90),(R Z5221 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2246 43),(R Z5753 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3075 u64 64),Z7279,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4470 u27 27) u29 29),Z609,Z609⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R Z5363 u29 29) u84 84),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u113 Z2553 113),(R Z6599 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3324,(R Z7363 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z990,Z4585,Z990,Z990⟩,⟨(R (R Z1779 u102 102) u106 106),(R Z5470 u22 22),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2751,(R Z6855 u64 64),Z2751,Z2751⟩,⟨Z3603,Z7479,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z7552,(R u1 Z18 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4692 u106 106),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1849,(R (R Z5496 u22 22) u106 106),Z1849,Z1849⟩,⟨Z2801,Z6898,Z2801,Z2801⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3866,Z7755,(R (R Z192 u72 72) u84 84)⟩,⟨Z1219,(R Z5011 u29 29),Z1219,Z1219⟩,⟨Z2057,(R Z5708 u29 29),Z2057,Z2057⟩,⟨Z2893,(R Z7117 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z481 u14 14),(R Z4276 u84 84),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1430,(R Z5267 u29 29),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5785,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3102,(R Z7309 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z724,(R Z4501 u27 27),Z724,Z724⟩,⟨Z1621,(R (R Z5385 u84 84) u112 112),Z1621,Z1621⟩,⟨(R u113 Z2616 113),(R Z6770 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3420,(R (R Z7387 u16 16) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7617 u64 64),(R u1 Z37 1)⟩,⟨Z1125,(R Z4922 u22 22),Z1125,Z1125⟩,⟨Z1877,(R (R (R Z5657 u27 27) u29 29) u106 106),Z1877,Z1877⟩,⟨(R u87 Z2828 87),Z6940,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4056,Z7782,(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1284 90),(R Z5044 u106 106),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z5724 u29 29),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨Z2963,(R Z7176 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4326 u22 22) u29 29),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1458,(R (R Z5298 u106 106) u112 112),Z1458,Z1458⟩,⟨(R u113 Z2509 113),(R Z5819 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7327 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z4523 u29 29) u102 102),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1664,(R (R Z5417 u84 84) u126 126),Z1664,Z1664⟩,⟨Z2659,Z6790,Z2659,Z2659⟩,⟨Z3495,Z7406,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z7652,(R u65 Z69 65)⟩,⟨Z1143,(R (R Z4950 u84 84) u126 126),Z1143,Z1143⟩,⟨Z1913,(R Z5673 u27 27),Z1913,Z1913⟩,⟨Z2856,Z7023,Z2856,Z2856⟩⟩,⟨⟨Z344,Z4112,(R Z7817 u64 64),Z344⟩,⟨(R u90 Z1345 90),(R Z5204 u84 84),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2225 43),(R (R (R Z5741 u29 29) u106 106) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),Z7220,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4351 u22 22) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1546 90),(R (R (R Z5325 u22 22) u84 84) u126 126),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u49 Z2525 49),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z7349 u16 16),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4549 u29 29),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5458 u22 22) u29 29) u106 106),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2694 49),Z6824,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3555,Z7457,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7679,(R u65 Z128 65)⟩,⟨(R u87 Z1187 87),(R (R Z4994 u27 27) u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,(R (R Z5691 u27 27) u126 126),Z2020,Z2020⟩,⟨Z2877,(R Z7059 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4224 u102 102),Z7843,(R (R u8 Z377 8) u16 16)⟩,⟨Z1391,(R (R Z5250 u27 27) u102 102),Z1391,Z1391⟩,⟨(R u43 Z2250 43),Z5757,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,(R Z7292 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z613,(R Z4479 u27 27),Z613,Z613⟩,⟨(R u87 Z1603 87),(R (R (R Z5367 u29 29) u84 84) u106 106),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2557 113),Z6722,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R Z7367 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z994,(R Z4600 u106 106),Z994,Z994⟩,⟨Z1784,(R (R Z5475 u22 22) u106 106),Z1784,Z1784⟩,⟨(R Z2759 u22 22),Z6863,(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3613,Z7486,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7557,(R u65 Z22 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z4704 u112 112) u126 126),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1858,(R (R Z5500 u22 22) u112 112),Z1858,Z1858⟩,⟨(R Z2810 u23 23),(R Z6917 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R Z7762 u64 64),(R u1 Z199 1)⟩,⟨(R u87 Z1229 87),Z5017,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2061,(R (R Z5712 u29 29) u112 112),Z2061,Z2061⟩,⟨Z2916,(R Z7144 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4294 u84 84) u112 112),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5272 u112 112),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5803 u106 106),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u45 Z3111 45),(R Z7314 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4506 u27 27) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,(R (R Z5393 u84 84) u102 102),Z1630,Z1630⟩,⟨Z2633,(R Z6774 u16 16),Z2633,Z2633⟩,⟨Z3436,(R (R Z7391 u16 16) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R Z7626 u64 64),(R u1 Z41 1)⟩,⟨Z1129,Z4930,Z1129,Z1129⟩,⟨Z1882,(R (R (R Z5661 u27 27) u29 29) u126 126),Z1882,Z1882⟩,⟨(R u87 Z2832 87),(R Z6970 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z300,(R Z4063 u22 22),Z7787,Z300⟩,⟨Z1306,(R (R Z5049 u112 112) u126 126),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5728 u29 29) u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2972 u26 26),(R Z7182 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4330 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z5304 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2513 113),(R (R Z5828 u102 102) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R Z7332 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4532 u29 29) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1669,(R (R (R Z5446 u22 22) u27 27) u102 102),Z1669,Z1669⟩,⟨Z2666,Z6797,Z2666,Z2666⟩,⟨Z3501,(R Z7422 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7659 u64 64),Z88⟩,⟨(R u87 Z1175 87),(R Z4956 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1956,(R Z5677 u27 27),Z1956,Z1956⟩,⟨(R Z2865 u64 64),(R Z7033 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4196 u22 22),Z7827,(R u8 Z354 8)⟩,⟨(R u90 Z1349 90),(R (R Z5211 u22 22) u29 29),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2238 107),(R (R (R Z5745 u29 29) u112 112) u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),(R Z7237 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z593,(R Z4359 u22 22),Z593,Z593⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R (R Z5355 u27 27) u84 84) u102 102),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u49 Z2529 49),(R (R Z5860 u106 106) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3315 u112 112),(R Z7355 u16 16),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z4557 u102 102),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1742,(R (R (R Z5462 u22 22) u29 29) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2720 113),Z6833,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3561,(R Z7467 u64 64),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3833,(R Z7686 u64 64),(R u8 Z146 8)⟩,⟨(R u87 Z1191 87),(R Z4999 u27 27),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z2043 u101 101) u111 111),(R (R (R Z5696 u27 27) u106 106) u126 126),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2881,(R Z7064 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z408 1),Z4240,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1398,(R Z5255 u27 27),Z1398,Z1398⟩,⟨(R u107 Z2277 107),(R Z5765 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3090,(R Z7296 u16 16),Z3090,Z3090⟩⟩,⟨⟨Z617,(R (R Z4483 u27 27) u102 102),Z617,Z617⟩,⟨(R u87 Z1607 87),(R (R (R Z5371 u29 29) u84 84) u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2577 49),Z6736,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,(R Z7375 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z998,(R Z4616 u126 126),Z998,Z998⟩,⟨(R u43 Z1801 43),(R (R (R Z5482 u22 22) u102 102) u106 106),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6871,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3619,Z7503,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7563 u64 64),(R u65 Z26 65)⟩,⟨Z1076,Z4712,Z1076,Z1076⟩,⟨Z1864,(R (R Z5504 u22 22) u126 126),Z1864,Z1864⟩,⟨Z2815,(R Z6923 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z211 1),Z3880,(R Z7767 u64 64),(R u1 Z211 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5024 u112 112),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2065 8),(R Z5716 u29 29),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2942 u105 105) u125 125),Z7158,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4302 u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1442 90),Z5276,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u49 Z2494 49),(R (R Z5809 u112 112) u126 126),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3176,(R Z7318 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z4510 u27 27),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5401 u84 84) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2647,(R (R Z6778 u16 16) u64 64),Z2647,Z2647⟩,⟨Z3460,(R (R Z7396 u16 16) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R Z7632 u64 64),(R u1 Z45 1)⟩,⟨Z1134,Z4936,Z1134,Z1134⟩,⟨Z1886,(R Z5665 u27 27),Z1886,Z1886⟩,⟨Z2841,(R Z7000 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z307 8),(R Z4078 u29 29),Z7792,(R u8 Z307 8)⟩,⟨(R u90 Z1337 90),(R Z5056 u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2178 u46 46),(R (R Z5732 u29 29) u106 106),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2999,(R (R Z7187 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4340 u22 22) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z5308 u126 126),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,⟨(R u113 Z2517 113),(R Z5834 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7336 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4537 u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1673,(R (R Z5450 u22 22) u27 27),Z1673,Z1673⟩,⟨(R Z2677 u84 84),Z6803,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3519,Z7429,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7669,(R u1 Z100 1)⟩,⟨(R u87 Z1179 87),(R (R Z4961 u22 22) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1965 u46 46),(R (R (R Z5681 u27 27) u102 102) u106 106),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2869,Z7041,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z360 8),(R Z4208 u27 27),(R Z7832 u64 64),(R u8 Z360 8)⟩,⟨(R u90 Z1354 90),(R (R Z5216 u22 22) u106 106),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2242,(R Z5749 u29 29),Z2242,Z2242⟩,⟨Z3052,Z7272,Z3052,Z3052⟩⟩,⟨⟨Z602,(R (R Z4364 u22 22) u126 126),Z602,Z602⟩,⟨(R u78 Z1559 78),(R (R Z5359 u27 27) u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2549 113),(R (R Z5868 u112 112) u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z7359 u16 16),Z3320,Z3320⟩⟩,⟨⟨(R u87 Z980 87),(R Z4572 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1754,(R Z5466 u22 22),Z1754,Z1754⟩,⟨Z2737,(R Z6847 u64 64),Z2737,Z2737⟩,⟨Z3598,Z7474,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3847,Z7735,(R u8 Z160 8)⟩,⟨(R u87 Z1195 87),(R Z5003 u29 29),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R (R Z5700 u27 27) u112 112) u126 126),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2885,Z7089,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5259 u29 29),Z1404,Z1404⟩,⟨(R u45 Z2308 45),(R (R Z5774 u106 106) u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3094,(R Z7301 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z4493 u27 27) u112 112),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1611,(R Z5375 u84 84),Z1611,Z1611⟩,⟨(R u49 Z2587 49),(R Z6748 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3393,(R Z7379 u16 16),Z3393,Z3393⟩⟩,⟨⟨Z1002,(R Z4636 u102 102),Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R (R Z5486 u22 22) u102 102) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6875,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3635,Z7525,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34970 ok34970)
