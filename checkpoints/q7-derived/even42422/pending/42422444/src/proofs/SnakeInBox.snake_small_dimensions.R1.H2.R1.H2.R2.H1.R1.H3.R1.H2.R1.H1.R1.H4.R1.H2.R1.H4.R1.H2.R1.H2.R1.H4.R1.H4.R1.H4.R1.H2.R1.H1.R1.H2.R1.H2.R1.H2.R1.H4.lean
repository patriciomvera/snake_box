import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s27119 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7896125297933001785398) (lf 90119) (lf 90119)) (node (lf 135801968320663) (lf 1098993768604794962) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978131) (lf 801718803561332750) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326211) (lf 9002902918560800620594) (lf 3326211) (lf 3326211))) (node (node (lf 96767761850510) (lf 10804625416) (lf 96767761850510) (lf 96767761850510)) (node (lf 12819292319) (lf 1107967979624251400) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 1125993373518610452) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 9224480031222948347974) (lf 3342663) (lf 3342663))) (node (node (lf 1319065) (lf 141298384551956) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 945833992576417804) (lf 120410416455883) (lf 120410416455883)) (node (lf 139653681889454) (lf 909809593067536406) (lf 139653681889454) (lf 139653681889454)) (lf 3506559)) (node (node (lf 12819226795) (lf 1157540564364312618) (lf 12819226795) (lf 12819226795)) (node (lf 133055269994707) (lf 1062958370958917644) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153058410315055288) (lf 945847188192903206) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7527172387765978988572))) (node (node (node (lf 40133852274697) (lf 9298276008120105762874) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524441) (lf 78066265194504) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675210) (lf 7748524301755060109326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 9224471013028577312818) (lf 3211535) (lf 3211535))) (node (node (lf 47830433718279) (lf 135250735710216) (lf 47830433718279) (lf 47830433718279)) (node (lf 1515681) (lf 97861098684424) (lf 1515681) (lf 1515681)) (node (lf 581671) (lf 909835981346619412) (lf 581671) (lf 581671)) (node (lf 3408215) (lf 1108000964973756498) (lf 3408215) (lf 3408215))) (node (node (lf 3154436103) (lf 1157516373765963798) (lf 3154436103) (lf 3154436103)) (node (lf 130306960629963) (lf 135247849226252) (lf 130306960629963) (lf 130306960629963)) (node (lf 16309182643) (lf 9076707893861119770646) (lf 16309182643) (lf 16309182643)) (lf 7379472327789397770256)) (node (node (lf 11879653521) (lf 1062947379399721010) (lf 11879653521) (lf 11879653521)) (node (lf 134155184283858) (lf 134148204068876) (lf 134155184283858) (lf 134155184283858)) (node (lf 138004481663163) (lf 7453286339975785627690) (lf 138004481663163) (lf 138004481663163)) (lf 9371765736944066543656))) (node (node (node (lf 42334217805837) (lf 9371900864724097204300) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845889723) (lf 801718802353078280) (lf 16845889723) (lf 16845889723)) (node (lf 16980353181) (lf 1098956382189453326) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 1098993765584617540) (lf 3490077) (lf 3490077))) (node (node (lf 101165808427158) (lf 115459526115340) (lf 101165808427158) (lf 101165808427158)) (node (lf 5302181895) (lf 945864778902454280) (lf 5302181895) (lf 5302181895)) (node (lf 1925323) (lf 129749620686868) (lf 1925323) (lf 1925323)) (lf 3285391)) (node (node (lf 1342104577746755594) (lf 1125988427595989014) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 122609439695047) (lf 1062940778772611084) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618382004) (lf 7453250308979743342630) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 9372062961325334003728)) (node (node (lf 64325255864371) (lf 135250735710276) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415255) (lf 78072305057806) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664527037) (lf 891806191687614506) (lf 139104664527037) (lf 139104664527037)) (lf 7527109346167288709164))) (node (node (node (lf 81605370651179753903570950) (lf 9150666042126304673878) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685058205) (lf 115454224007176) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 891803990382395412) (lf 17114587343) (lf 17114587343)) (node (lf 3326259) (lf 9002920943954426413126) (lf 3326259) (lf 3326259))) (node (node (lf 14832607389) (lf 801729253887852558) (lf 14832607389) (lf 14832607389)) (node (lf 48933166948361) (lf 1126015363751493640) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057627309) (lf 9224119716864478986262) (lf 132507057627309) (lf 132507057627309)) (lf 3473785)) (node (node (lf 15906250925) (lf 91270270484518) (lf 15906250925) (lf 15906250925)) (node (lf 14027448465) (lf 945853783786012684) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 91266444984358) (lf 136905775308983) (lf 136905775308983)) (lf 7896134288639582126104)) (node (node (lf 65424633258023) (lf 1157560357452955718) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 747675608032788494) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 1107978974741200938) (lf 2105473) (lf 2105473)) (lf 9371909854331165917228)))) (node (node (node (node (lf 2617319431) (lf 9150666024534118629430) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 1157562557281550418) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770185290) (lf 801718805977251854) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3482023) (lf 909824988243640370) (lf 3482023) (lf 3482023))) (node (node (lf 29139004497941) (lf 91270269943816) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325151) (lf 909818389160312840) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 945853783786012692) (lf 1925349) (lf 1925349)) (node (lf 3195211) (lf 9224317903835385970762) (lf 3195211) (lf 3195211))) (node (node (lf 15369347241) (lf 10805084180) (lf 15369347241) (lf 15369347241)) (node (lf 128657491869899) (lf 1107963581577674764) (lf 128657491869899) (lf 128657491869899)) (node (lf 16175177905) (lf 1098960780235669526) (lf 16175177905) (lf 16175177905)) (lf 7822104113566684741648)) (node (node (lf 11745419407) (lf 1098971778372239402) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 945866977925742604) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 9224317884044176670758) (lf 69827377979451) (lf 69827377979451)) (lf 8043699236229295472668))) (node (node (node (lf 9740205152083120300038) (lf 9298077857433082495048) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33539064487979) (lf 93461307031560) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820701) (lf 9076689875064563744782) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 1062958370958917700) (lf 3457297) (lf 3457297))) (node (node (lf 10256632915856673923078) (lf 88520752545804) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 2105505) (lf 97863514603528) (lf 2105505) (lf 2105505)) (node (lf 7584161833) (lf 1098987168514752532) (lf 7584161833) (lf 7584161833)) (node (lf 3342687) (lf 9076897078030818508882) (lf 3342687) (lf 3342687))) (node (node (lf 100067236446375) (lf 88520752922646) (lf 100067236446375) (lf 100067236446375)) (node (lf 1062970472298815690) (lf 909809593067159564) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727597867061) (lf 9002956946363166375958) (lf 68727597867061) (lf 68727597867061)) (lf 7527055287578597376016)) (node (node (lf 32439284441139) (lf 1157562555134066738) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587159) (lf 1108015258624950284) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298289549712696230074) (lf 9002812842170206535722) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7527172394363048755240))) (node (node (node (lf 1171471) (lf 9150666036628746534988) (lf 1171471) (lf 1171471)) (node (lf 16845856939) (lf 945833992576417800) (lf 16845856939) (lf 16845856939)) (node (lf 6376087583) (lf 9076897040647423164430) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 134148204068932) (lf 3162411) (lf 3162411))) (node (node (lf 12550660253) (lf 8657895436) (lf 12550660253) (lf 12550660253)) (node (lf 117661570236615) (lf 1107994367903711240) (lf 117661570236615) (lf 117661570236615)) (node (lf 15772246187) (lf 1099008059235991572) (lf 15772246187) (lf 15772246187)) (lf 3506545)) (node (node (lf 128654538801323) (lf 801732003941990438) (lf 128654538801323) (lf 128654538801323)) (node (lf 13893197967) (lf 801734195516096524) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 9002776811174164250662) (lf 2023543) (lf 2023543)) (lf 7526983234382605828120)) (node (node (lf 134702591025331) (lf 909835987185123398) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 1125977980355641358) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 9224263843047671382058) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 7527172396562072010796))) (node (node (node (lf 113810124972175) (lf 9298239996915272777818) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091037) (lf 135247849226248) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 1062940778772611092) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 8707809067571555745862) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613844549646) (lf 1157536164438687758) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118761216090310) (lf 137447141605384) (lf 118761216090310) (lf 118761216090310)) (node (lf 9298240007368016167084) (lf 7453250300183650320406) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244411)) (node (node (lf 26941189349391) (lf 1107976778603741222) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948553) (lf 1107983372787269644) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822262) (lf 1125991174495567910) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9372080980121890029592)) (node (node (lf 101717107957927) (lf 111061479784522) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 747675610448707598) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 891810587452407858) (lf 1056881) (lf 1056881)) (lf 9372062976718496792620)))) (node (node (node (node (lf 4764852231) (lf 9298059835337991585850) (lf 4764852231) (lf 4764852231)) (node (lf 8120639513) (lf 135250735710312) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 909805195021025294) (lf 14832853203) (lf 14832853203)) (node (lf 3178761) (lf 8707809056576439468082) (lf 3178761) (lf 3178761))) (node (node (lf 1243039678521868309) (lf 108856349040648) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1564849) (lf 1098969576328445960) (lf 1564849) (lf 1564849)) (node (lf 16443613413) (lf 1125997771565187092) (lf 16443613413) (lf 16443613413)) (node (lf 3342667) (lf 1126010965705162826) (lf 3342667) (lf 3342667))) (node (node (lf 1482925) (lf 115459526115348) (lf 1482925) (lf 1482925)) (node (lf 59928551710789) (lf 97859890479116) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 7748524306153106620438) (lf 16846332147) (lf 16846332147)) (lf 7379400270195359711248)) (node (node (lf 7583703087) (lf 97867339956274) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045637) (lf 1107996566926999564) (lf 64327672045637) (lf 64327672045637)) (node (lf 1702429936701104186) (lf 1125991174495862822) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9372026939125384740892))) (node (node (node (lf 5033271307) (lf 9150666034429723279432) (lf 5033271307) (lf 5033271307)) (node (lf 103916399648939) (lf 115454223941640) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853197) (lf 8707773007988211138574) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 945866977925742660) (lf 3293461) (lf 3293461))) (node (node (lf 117658348617879) (lf 141298653020172) (lf 117658348617879) (lf 117658348617879)) (node (lf 1459212463857270853) (lf 111055641018376) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66528037642313) (lf 111057654333460) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 1126034055449444456) (lf 3490145) (lf 3490145))) (node (node (lf 1384489) (lf 945844442500841494) (lf 1384489) (lf 1384489)) (node (lf 44535523139599) (lf 1107967979624251404) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675405039931916340) (lf 1098960780235964438) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7600977371862391160848)) (node (node (lf 102816619602099) (lf 115459526115396) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 1126035154961088524) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366109) (lf 909820588183814186) (lf 68727329366109) (lf 68727329366109)) (lf 9298140890235679752232))) (node (node (node (lf 43431850270727) (lf 9372062994310682837068) (lf 43431850270727) (lf 43431850270727)) (node (lf 8389107765) (lf 1107963581577674760) (lf 8389107765) (lf 8389107765)) (node (lf 105785658223678075989245982) (lf 891795194289242132) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 1108015258624950340) (lf 3309867) (lf 3309867))) (node (node (lf 14631026844) (lf 134151224066060) (lf 14631026844) (lf 14631026844)) (node (lf 1646665) (lf 1062960569982205960) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 747680006079299606) (lf 62129722466349) (lf 62129722466349)) (lf 3342709)) (node (node (lf 26941055131661) (lf 91268122705958) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 945849385739436044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 7305712385186817523750) (lf 8121147479) (lf 8121147479)) (lf 7527046284777389129752)) (node (node (lf 16443220149) (lf 1157540566243360838) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061571270) (lf 7305586271203111387150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093889002893577470046) (lf 9002920928561263624234) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 8043699245025388494892))) (node (node (node (lf 113261375783055) (lf 9298276037806919712880) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228309039) (lf 801723200399654920) (lf 4228309039) (lf 4228309039)) (node (lf 2105567) (lf 801734195516096532) (lf 2105567) (lf 2105567)) (node (lf 3473729) (lf 1062958370959196230) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627843072142) (lf 1062938032275816462) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14497218761) (lf 78066667864076) (lf 14497218761) (lf 14497218761)) (node (lf 17114734767) (lf 9076563778673043652630) (lf 17114734767) (lf 17114734767)) (lf 3375485)) (node (node (lf 11142112670088899641358) (lf 1157522972178006058) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 50033618231379) (lf 115454224400396) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 8707755006783841157158) (lf 2039929) (lf 2039929)) (lf 7895918118056491204636)) (node (node (lf 135802102669479) (lf 1157559258209747018) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 6567806580245934718990) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 1062947375842623538) (lf 2105585) (lf 2105585)) (lf 7822320306140008218676)))) (node (node (node (node (lf 13745036271623) (lf 8855419042361449857082) (lf 13745036271623) (lf 13745036271623)) (node (lf 16711622839) (lf 1157562559026380908) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 1098956382189158414) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244301) (lf 1098976173398753330) (lf 3244301) (lf 3244301))) (node (node (lf 17044108140551) (lf 111061479538696) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548465) (lf 909820588183601160) (lf 1548465) (lf 1548465)) (node (lf 860231) (lf 6979878932) (lf 860231) (lf 860231)) (node (lf 3277139) (lf 9224471026222716846154) (lf 3277139) (lf 3277139))) (node (node (lf 125356406571176) (lf 141303619682324) (lf 125356406571176) (lf 125356406571176)) (node (lf 44535388872717) (lf 115454224007180) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 9076689879462610255894) (lf 16577880275) (lf 16577880275)) (lf 7526983229984559317008)) (node (node (lf 11879702673) (lf 1157536166854606898) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854716114) (lf 1098993765584617484) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067229403) (lf 9224471006431507546150) (lf 139105067229403) (lf 139105067229403)) (lf 7600977379558972555294))) (node (node (node (lf 15944059559947) (lf 7896161338824648720460) (lf 15944059559947) (lf 15944059559947)) (node (lf 16845873339) (lf 137447140851720) (lf 16845873339) (lf 16845873339)) (node (lf 16980353237) (lf 8707809036785230168078) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 1107996566926999620) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 108862456250380) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 134148203773960) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1126010965704917012) (lf 16846266603) (lf 16846266603)) (lf 3178861)) (node (node (lf 101166882300070) (lf 1062938032812687382) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912858300615) (lf 891803990382395404) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641205941) (lf 9224434968838395494422) (lf 136905641205941) (lf 136905641205941)) (lf 9371864802941729341456)) (node (node (lf 133053390684339) (lf 129753177489476) (lf 133053390684339) (lf 133053390684339)) (node (lf 103367511432038939215052822) (lf 78069889138702) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245805) (lf 1107978974740906026) (lf 139105067245805) (lf 139105067245805)) (lf 7527055302971760164908))) (node (node (node (lf 43432789794823) (lf 9298122900026426048596) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685107373) (lf 97859890479112) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 1098960780235292692) (lf 14967070879) (lf 14967070879)) (node (lf 3162419) (lf 1126035154961088580) (lf 3162419) (lf 3162419))) (node (node (lf 1286173) (lf 88520215658510) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 115455700910088) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 747680008495218710) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3277175)) (node (node (lf 59926403964941) (lf 909818394999078950) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965201) (lf 1125993373518610444) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 9076599816266155704358) (lf 69826975031351) (lf 69826975031351)) (lf 9371765728147973521432)) (node (node (lf 65424767508531) (lf 141300532576326) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061472918) (lf 8707538820807587446798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578889919) (lf 9002956957358282653738) (lf 140204578889919) (lf 140204578889919)) (lf 9150539918246993887276))) (node (node (node (lf 9346855575561) (lf 88520216551438) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325111) (lf 945838390622994440) (lf 12819325111) (lf 12819325111)) (node (lf 2105565) (lf 945849385739436052) (lf 2105565) (lf 2105565)) (node (lf 3227973) (lf 9076861042636729712710) (lf 3227973) (lf 3227973))) (node (node (lf 270361) (lf 1157560353694859278) (lf 270361) (lf 270361)) (node (lf 1486237360290627659) (lf 801718802353078284) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139654084772046) (lf 7453286328980669349910) (lf 139654084772046) (lf 139654084772046)) (lf 3506557)) (node (node (lf 11879702695) (lf 1157533967294447658) (lf 11879702695) (lf 11879702695)) (node (lf 185823505596499) (lf 137447141310476) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955257345633878072) (lf 7748542329347709157414) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7600842270470639566876)) (node (node (lf 135801968418983) (lf 115455700910113) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 7748398200965493506062) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 7453376416366379712562) (lf 3227907) (lf 3227907)) (lf 9150666023434607001652))))) (node (node (node (node (node (lf 17314168838) (lf 9150503894947532996662) (lf 17314168838) (lf 17314168838)) (node (lf 7010591510958326464662) (lf 1157559258746617938) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905995) (lf 7305712371992677990414) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 9076689894855773044786) (lf 3350935) (lf 3350935))) (node (node (lf 114359947894926) (lf 17247076360) (lf 114359947894926) (lf 114359947894926)) (node (lf 17114325175) (lf 1125982378402168840) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 97861098684436) (lf 2105553) (lf 2105553)) (node (lf 3457353) (lf 945866979402203210) (lf 3457353) (lf 3457353))) (node (node (lf 1319057) (lf 93469293232148) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 78072305008652) (lf 119860593524939) (lf 119860593524939)) (node (lf 1974385) (lf 945838390623371286) (lf 1974385) (lf 1974385)) (lf 6641512492847125954576)) (node (node (lf 11745452175) (lf 141298653528106) (lf 11745452175) (lf 11745452175)) (node (lf 133055538430163) (lf 1098987168514752524) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153058410180837560) (lf 8707809049979369701414) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7600977378459460927516))) (node (node (node (lf 40134926082057) (lf 9372062984415078187066) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622825) (lf 1342275592) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 891790798524825614) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 909835981346619460) (lf 3244303) (lf 3244303))) (node (node (lf 47832447000599) (lf 88520215609356) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105529) (lf 891810587452260360) (lf 2105529) (lf 2105529)) (node (lf 1612353544764571686) (lf 945864778902454292) (lf 1612353544764571686) (lf 1612353544764571686)) (node (lf 3359067) (lf 1126015363751673938) (lf 3359067) (lf 3359067))) (node (node (lf 3691307015) (lf 765700457405693974) (lf 3691307015) (lf 3691307015)) (node (lf 1062970472298815690) (lf 137447140917260) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9224480056519836713138) (lf 9224281846451064619030) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7527046280379342618640)) (node (node (lf 16174686377) (lf 1098976176418750514) (lf 16174686377) (lf 16174686377)) (node (lf 134155184308437) (lf 135247849914380) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372081034555501134042) (lf 7748434245155675324458) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 8043618178033072422952))) (node (node (node (lf 9887797112474236461066) (lf 8855419052257054507084) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550824107) (lf 78069889089544) (lf 12550824107) (lf 12550824107)) (node (lf 6376087639) (lf 1107963581578412046) (lf 6376087639) (lf 6376087639)) (node (lf 3490079) (lf 1108000964973576260) (lf 3490079) (lf 3490079))) (node (node (lf 972878685320454294) (lf 141301337702412) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 5839052807) (lf 108858631045128) (lf 5839052807) (lf 5839052807)) (node (lf 1925291) (lf 134148204068884) (lf 1925291) (lf 1925291)) (lf 3375473)) (node (node (lf 1342104577880973322) (lf 1157562553255018518) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13893198023) (lf 1098969576328445964) (lf 13893198023) (lf 13893198023)) (node (lf 9150688575524852891828) (lf 7748398214159633039398) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9372080975723843518480)) (node (node (lf 33538661834773) (lf 141303753916484) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631495) (lf 1062927584632930318) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104127525053) (lf 8707755008982864412714) (lf 139104127525053) (lf 139104127525053)) (lf 8043618180232095678508))) (node (node (node (lf 81605370723237347941498886) (lf 9372026971011221946454) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16980091061) (lf 6979485704) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 909818389160312852) (lf 14966972575) (lf 14966972575)) (node (lf 3359031) (lf 9076707920249398837318) (lf 3359031) (lf 3359031))) (node (node (lf 120958896832669) (lf 88520216051726) (lf 120958896832669) (lf 120958896832669)) (node (lf 57729259970569) (lf 129749620686856) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 6567806584643981230102) (lf 139104127590605) (lf 139104127590605)) (lf 3187075)) (node (node (lf 15906349229) (lf 141298385092646) (lf 15906349229) (lf 15906349229)) (node (lf 14027432137) (lf 97863514603532) (lf 14027432137) (lf 14027432137)) (node (lf 135805995245751) (lf 1062940778772856870) (lf 135805995245751) (lf 135805995245751)) (lf 9150539907251877609496)) (node (node (lf 65424633258007) (lf 1157562556476244038) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 7305658328797149446158) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 1125993373519118378) (lf 1056895) (lf 1056895)) (lf 9150666019036560490540)))) (node (node (node (node (lf 4764803079) (lf 9372026953419035902006) (lf 4764803079) (lf 4764803079)) (node (lf 3825655861) (lf 141303082745960) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191374922) (lf 9076599803072016171022) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3514795) (lf 8707773027779420438578) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 97867339808776) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788214909369626001440) (lf 945847186716147720) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 97863514603540) (lf 1990885) (lf 1990885)) (node (lf 3244363) (lf 1062960569982451786) (lf 3244363) (lf 3244363))) (node (node (lf 1482921) (lf 17247535124) (lf 1482921) (lf 1482921)) (node (lf 1679437) (lf 82464848642060) (lf 1679437) (lf 1679437)) (node (lf 16174948529) (lf 1107967979624628246) (lf 16174948529) (lf 16174948529)) (lf 7895891089861657165840)) (node (node (lf 7010555477762724118670) (lf 1157559256062263338) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 111057654333452) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727731871803) (lf 1062940778773151782) (lf 68727731871803) (lf 68727731871803)) (lf 9298077833243826683932))) (node (node (node (lf 9740205152083657170950) (lf 8855392028460266979400) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34638576115755) (lf 4563501064) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 9224263827654508593166) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 1098987168514752580) (lf 3490065) (lf 3490065))) (node (node (lf 10256777044238889312262) (lf 91270269943820) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9445588753034933305504) (lf 1098976173398310920) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8121032777) (lf 1107994367903711252) (lf 8121032777) (lf 8121032777)) (node (lf 3375457) (lf 1108015258624950376) (lf 3375457) (lf 3375457))) (node (node (lf 11678318759) (lf 141297311055894) (lf 11678318759) (lf 11678318759)) (node (lf 129757137707210) (lf 945838390622994444) (lf 129757137707210) (lf 129757137707210)) (node (lf 66528305913909) (lf 9076743922658138800150) (lf 66528305913909) (lf 66528305913909)) (lf 7822230214356251344912)) (node (node (lf 168228903354419) (lf 108862456250436) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232641470535) (lf 1126029657402867724) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372076526007534436538) (lf 9076599818465178959914) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7822320299542938452008))) (node (node (node (lf 17043571204107) (lf 9298239989218691383372) (lf 17043571204107) (lf 17043571204107)) (node (lf 9224227824150620029098) (lf 78072305008648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604055) (lf 9224480000436622770190) (lf 8523604055) (lf 8523604055)) (node (lf 3195179) (lf 135247849914436) (lf 3195179) (lf 3195179))) (node (node (lf 14698143901) (lf 17247830028) (lf 14698143901) (lf 14698143901)) (node (lf 13826064583) (lf 1126008766681628680) (lf 13826064583) (lf 13826064583)) (node (lf 1941613) (lf 1108019656671526932) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 128655344107691) (lf 1157522971909570598) (lf 128655344107691) (lf 128655344107691)) (node (lf 14966972615) (lf 93463052107788) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 9076563787469136674854) (lf 8523817079) (lf 8523817079)) (lf 7822131139562495524888)) (node (node (lf 12685058227) (lf 909835985037639750) (lf 12685058227) (lf 12685058227)) (node (lf 135804116164759) (lf 6272568603073497448462) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 7748542331546732412970) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 7600977387255553949740))) (node (node (node (lf 113811198828687) (lf 9372026973210245202010) (lf 113811198828687) (lf 113811198828687)) (node (lf 9298010295745849426076) (lf 137447140917256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1827037) (lf 1098969576328445972) (lf 1827037) (lf 1827037)) (node (lf 3375425) (lf 9002956972751445442630) (lf 3375425) (lf 3375425))) (node (node (lf 10671546511) (lf 945844441963970574) (lf 10671546511) (lf 10671546511)) (node (lf 13960290502) (lf 1099008059235991560) (lf 13960290502) (lf 13960290502)) (node (lf 8855504637150434525356) (lf 7748398205363540017174) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277179)) (node (node (lf 34637770743847) (lf 1157560355305472038) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027399313) (lf 1125997771565187084) (lf 14027399313) (lf 14027399313)) (node (lf 1117028513516011702) (lf 7453376409769309945894) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6346391615862070296604)) (node (node (lf 101717107957911) (lf 141300801011786) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384969) (lf 9002758783581515202574) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 909824986230325298) (lf 2105599) (lf 2105599)) (lf 9372026949020989390894)))) (node (node (node (node (lf 2617434119) (lf 9371846811632964010042) (lf 2617434119) (lf 2617434119)) (node (lf 12416639157) (lf 141303753916520) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 945833992576860174) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 9002956961756329164850) (lf 3211529) (lf 3211529))) (node (node (lf 1243039680132481045) (lf 108862456250376) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564833) (lf 1107976775717404680) (lf 1564833) (lf 1564833)) (node (lf 1941733) (lf 108856349327380) (lf 1941733) (lf 1941733)) (node (lf 3359055) (lf 9076861044835752968266) (lf 3359055) (lf 3359055))) (node (node (lf 15369412781) (lf 141301337702420) (lf 15369412781) (lf 15369412781)) (node (lf 42336231399437) (lf 4563566604) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 891795196571336726) (lf 16443662547) (lf 16443662547)) (lf 7600761199080276983824)) (node (node (lf 7583703057) (lf 891810593559330866) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 1126010965704917004) (lf 64327135043605) (lf 64327135043605)) (node (lf 1702428837122097210) (lf 9003074048749571244070) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7527046288075924013086))) (node (node (node (lf 2885804043) (lf 9298239987019668127816) (lf 2885804043) (lf 2885804043)) (node (lf 12685107379) (lf 6979420168) (lf 12685107379) (lf 12685107379)) (node (lf 16980353243) (lf 9076707889463073259534) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 111057654333508) (lf 3326229) (lf 3326229))) (node (node (lf 117659959230615) (lf 97867339808780) (lf 117659959230615) (lf 117659959230615)) (node (lf 178125984563269) (lf 115454224400392) (lf 178125984563269) (lf 178125984563269)) (node (lf 66528037642281) (lf 1062960569982205972) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 1126035154961088616) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 1157540563022135318) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232104534087) (lf 765703198936973324) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675407238955171892) (lf 1107967979624923158) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7822338300747308433424)) (node (node (lf 133603213615283) (lf 141301337702468) (lf 133603213615283) (lf 133603213615283)) (node (lf 47834326425623) (lf 675618010907705358) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 945849385739649066) (lf 68727329366077) (lf 68727329366077)) (lf 9371927866530652176424))) (node (node (node (lf 25840603766799) (lf 9372081008709192351820) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 82464848642056) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 909809593067159572) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 1126029657402867780) (lf 3326251) (lf 3326251))) (node (node (lf 119859250970780) (lf 135250735710220) (lf 119859250970780) (lf 119859250970780)) (node (lf 44535120453701) (lf 1098989367538040840) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 7305658333195195957270) (lf 68726792233005) (lf 68726792233005)) (lf 3211639)) (node (node (lf 59926672416811) (lf 141298384797734) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 93465468026892) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 7748434242956652068902) (lf 8121147447) (lf 8121147447)) (lf 7527055291976643887128)) (node (node (lf 1098981675520925874) (lf 108858631045153) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8191327264458147414166) (lf 7453160223793056235534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093889002893577470014) (lf 9076707904856236048426) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 9150503889449974857772))) (node (node (node (lf 927837191354318991) (lf 9372063014101892137072) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8523341879) (lf 82467935666184) (lf 8523341879) (lf 8523341879)) (node (lf 1826977) (lf 93463052107796) (lf 1826977) (lf 1826977)) (node (lf 3506497) (lf 1098987168515031110) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 1098966829294845966) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 675618010907656204) (lf 1663051) (lf 1663051)) (node (lf 16174932143) (lf 9224137731262988501014) (lf 16174932143) (lf 16174932143)) (lf 3391869)) (node (node (lf 97318524510375) (lf 93469293445162) (lf 97318524510375) (lf 97318524510375)) (node (lf 1522266157846528083) (lf 6979878924) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440393833) (lf 9002902911963730853926) (lf 66528440393833) (lf 66528440393833)) (lf 7379472334386467536924)) (node (node (lf 135802102669463) (lf 1107996569813041226) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 765690006542303246) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 1098976173398458418) (lf 3162371) (lf 3162371)) (lf 7822338320538517733428)))) (node (node (node (node (lf 40133315338247) (lf 9150566947541339553850) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416622761) (lf 1157560360539963508) (lf 12416622761) (lf 12416622761)) (node (lf 14698569931) (lf 1107963581578117134) (lf 14698569931) (lf 14698569931)) (node (lf 3293453) (lf 1107983372787712050) (lf 3293453) (lf 3293453))) (node (node (lf 30238650343447) (lf 141301337702408) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548449) (lf 945849385739436040) (lf 1548449) (lf 1548449)) (node (lf 860199) (lf 129749620391956) (lf 860199) (lf 860199)) (node (lf 3293523) (lf 9224480033421971603530) (lf 3293523) (lf 3293523))) (node (node (lf 1368103) (lf 135250735710228) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 6979485708) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 9224263832052555104278) (lf 16577880243) (lf 16577880243)) (lf 7822131135164449013776)) (node (node (lf 16174686383) (lf 945853789087875122) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315090) (lf 1108000964973576204) (lf 120960776315090) (lf 120960776315090)) (node (lf 139105067229371) (lf 9224480013630762303526) (lf 139105067229371) (lf 139105067229371)) (lf 7822338308443889827870))) (node (node (node (lf 24740957921293) (lf 8855392030659290234956) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325107) (lf 78066667864072) (lf 12819325107) (lf 12819325107)) (node (lf 14832803997) (lf 9002956941965119864846) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 1126010965704917060) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301653) (lf 141300532297740) (lf 31337759301653) (lf 31337759301653)) (node (lf 5839069255) (lf 135247849619464) (lf 5839069255) (lf 5839069255)) (node (lf 15906726091) (lf 115455700910100) (lf 15906726091) (lf 15906726091)) (lf 3244397)) (node (node (lf 1400875) (lf 1098966829831716886) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 909818389160312844) (lf 14027448519) (lf 14027448519)) (node (lf 139104664461525) (lf 9224480004834669281302) (lf 139104664461525) (lf 139104664461525)) (lf 7822347307946563190800)) (node (node (lf 133053390700723) (lf 141303082745924) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311441748167) (lf 891790796242714638) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 1125993373518823466) (lf 139105067245757) (lf 139105067245757)) (lf 7822230229749414133804))) (node (node (node (lf 43433863536647) (lf 9150666041026793046100) (lf 43433863536647) (lf 43433863536647)) (node (lf 12685107357) (lf 4563566600) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 765703198936973332) (lf 14967038159) (lf 14967038159)) (node (lf 3227955) (lf 7748542346939895201862) (lf 3227955) (lf 3227955))) (node (node (lf 10478164998020239958036) (lf 725162012908371982) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 57729259986953) (lf 1062964968028782600) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441399271468) (lf 8707610882799672016918) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3408249)) (node (node (lf 11879686315) (lf 1157536166049300518) (lf 11879686315) (lf 11879686315)) (node (lf 14027448525) (lf 97861098684428) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 891803990382641190) (lf 7986667575) (lf 7986667575)) (lf 7822338305145354944536)) (node (node (lf 34638307680295) (lf 1157554859894734918) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798001593970114710) (lf 9002686725987477143566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816735) (lf 9076743933653255077930) (lf 17114816735) (lf 17114816735)) (lf 9298113870836938735660))) (node (node (node (lf 26939175837705) (lf 111061479989322) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819325103) (lf 82470351585288) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 93465468026900) (lf 1810593) (lf 1810593)) (node (lf 3260741) (lf 9224434995226674561094) (lf 3260741) (lf 3260741))) (node (node (lf 270353) (lf 88520752545812) (lf 270353) (lf 270353)) (node (lf 1486230763086635018) (lf 78069889089548) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139654084772014) (lf 7748434234160559046678) (lf 139654084772014) (lf 139654084772014)) (lf 3383707)) (node (node (lf 11879702671) (lf 909820594022334506) (lf 11879702671) (lf 11879702671)) (node (lf 120410953392339) (lf 909835981346619404) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775554777) (lf 909818391173873702) (lf 136905775554777) (lf 136905775554777)) (lf 7822230220953321111580)) (node (node (lf 135801968418967) (lf 115459526295634) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711884953) (lf 765690008958222350) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 7748524321546269409330) (lf 3260675) (lf 3260675)) (lf 9372026952319524274228))))) (node (node (node (node (node (lf 1006706695) (lf 9371864823832450269238) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 1108000967859552338) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 7453286324582622838798) (lf 67626072694859) (lf 67626072694859)) (node (lf 3416479) (lf 9224263847445717893170) (lf 3416479) (lf 3416479))) (node (node (lf 936845490254913678) (lf 88520215609352) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819226783) (lf 91264028819464) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 891810587452260372) (lf 1712289) (lf 1712289)) (node (lf 3490121) (lf 8707809069770579001418) (lf 3490121) (lf 3490121))) (node (node (lf 12148121769) (lf 141298653020180) (lf 12148121769) (lf 12148121769)) (node (lf 128656686547147) (lf 1062927584632881164) (lf 128656686547147) (lf 128656686547147)) (node (lf 13577380161131920359472) (lf 82470351962134) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 7526956208386795044880)) (node (node (lf 105015105872015) (lf 1062942981353209898) (lf 105015105872015) (lf 105015105872015)) (node (lf 133055538446547) (lf 1107994367903711244) (lf 133055538446547) (lf 133055538446547)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315)) (lf 7822338307344378200092))) (node (node (node (lf 9740061028098951421958) (lf 8855355999663247949896) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16711622809) (lf 82464848576520) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 8707754993589701623822) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 945864778902454340) (lf 3293455) (lf 3293455))) (node (node (lf 30238650327047) (lf 10804690956) (lf 30238650327047) (lf 30238650327047)) (node (lf 1450145) (lf 909824986230177800) (lf 1450145) (lf 1450145)) (node (lf 8121098345) (lf 108858631045140) (lf 8121098345) (lf 8121098345)) (node (lf 3391835) (lf 9003074072938827055186) (lf 3391835) (lf 3391835))) (node (node (lf 10846928735012546469894) (lf 801729254424723478) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 120960239378634) (lf 747680004065902604) (lf 120960239378634) (lf 120960239378634)) (node (lf 2007157) (lf 945838392099880982) (lf 2007157) (lf 2007157)) (lf 7600833256674315042832)) (node (node (lf 16174686353) (lf 1107983375673507890) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 137447141605388) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501134010) (lf 801734199140040746) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9297996775047603634216))) (node (node (node (lf 9887797121270329483274) (lf 9150566957436944203852) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 138001260109995) (lf 891790796242665480) (lf 138001260109995) (lf 138001260109995)) (node (lf 6376087631) (lf 1125977980356329486) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 1126015363751493700) (lf 3211559) (lf 3211559))) (node (node (lf 972878685320454294) (lf 6979592204) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12027664488512367419398) (lf 1062958370958917640) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846250187) (lf 135247849914388) (lf 16846250187) (lf 16846250187)) (lf 3457393)) (node (node (lf 102816082665643) (lf 765703206922960934) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 1107976775717404684) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298262528114529304756) (lf 765703203097755686) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7526974227183351070744)) (node (node (lf 64324987412501) (lf 137449758998596) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068499) (lf 1098956382188765198) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872513900345131228) (lf 9002902914162754109482) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 8855274919476792344620))) (node (node (node (lf 81605370723245044522893318) (lf 9298276023513268551766) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684992669) (lf 129749619998728) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 945847186716147732) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 9224281872839343685702) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 891801246435426318) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 134148204068872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127590573) (lf 765694404588814358) (lf 139104127590573) (lf 139104127590573)) (lf 3195259)) (node (node (lf 1062952877965025450) (lf 1157554857747251238) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16174948557) (lf 1062947375842476044) (lf 16174948557) (lf 16174948557)) (node (lf 140204310192311) (lf 1098969576328691750) (lf 140204310192311) (lf 140204310192311)) (lf 9298113859841822457880)) (node (node (lf 65424633159703) (lf 945866983227408458) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 7453232281387094294542) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 9224434979833511772202) (lf 1056893) (lf 1056893)) (lf 9372026947921477763116)))) (node (node (node (node (lf 1543626759) (lf 9372062982216054931510) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 134148204068897) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439179) (lf 9224173755661961019406) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 9076707909254282559538) (lf 3547567) (lf 3547567))) (node (node (lf 46732801155093) (lf 10805084168) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 91266444738568) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1062947375842476052) (lf 1990891) (lf 1990891)) (node (lf 3260747) (lf 1098989367538286666) (lf 3260747) (lf 3260747))) (node (node (lf 15369412777) (lf 108862456250388) (lf 15369412777) (lf 15369412777)) (node (lf 44535388921925) (lf 91262015406092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011597390000) (lf 1125982378402545686) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 5829873768000938803216)) (node (node (lf 3288719405) (lf 1157560355573907498) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158293) (lf 1062960569982205964) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243499579) (lf 1098969576328986662) (lf 69827243499579) (lf 69827243499579)) (lf 9371864809538799108124))) (node (node (node (lf 1006739467) (lf 9150539933640156676168) (lf 1006739467) (lf 1006739467)) (node (lf 67623924949035) (lf 108856348868616) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 7748542316153569624078) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 1107994367903711300) (lf 3178773) (lf 3178773))) (node (node (lf 118209782210711) (lf 141298384551948) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 1107983372787269640) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032745) (lf 1126008766681628692) (lf 8121032745) (lf 8121032745)) (node (lf 3408225) (lf 1126029657402867816) (lf 3408225) (lf 3408225))) (node (node (lf 12215189671) (lf 891801246972297238) (lf 12215189671) (lf 12215189671)) (node (lf 129757137731789) (lf 82470351585292) (lf 129757137731789) (lf 129757137731789)) (node (lf 68727329169461) (lf 9224317875248083648534) (lf 68727329169461) (lf 68727329169461)) (lf 9371765723749927010320)) (node (node (lf 168229171789875) (lf 141300532297796) (lf 168229171789875) (lf 168229171789875)) (node (lf 65427317907539) (lf 1108019656671526924) (lf 65427317907539) (lf 65427317907539)) (node (lf 2072701) (lf 9224173771055123808298) (lf 2072701) (lf 2072701)) (lf 9298077839840896450600))) (node (node (node (lf 25839664226315) (lf 9372026965513663807564) (lf 25839664226315) (lf 25839664226315)) (node (lf 1548349) (lf 1062927584632881160) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 747680004065902612) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 137447141605444) (lf 3244331) (lf 3244331))) (node (node (lf 14698373279) (lf 129753177489420) (lf 14698373279) (lf 14698373279)) (node (lf 14362935495) (lf 945866977925742600) (lf 14362935495) (lf 14362935495)) (node (lf 68727060930637) (lf 1126034055449444372) (lf 68727060930637) (lf 68727060930637)) (lf 3277173)) (node (node (lf 128655344124075) (lf 91264028819489) (lf 128655344124075) (lf 128655344124075)) (node (lf 122609439662223) (lf 891806189405683724) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511255) (lf 9224137740059081523238) (lf 69827109511255) (lf 69827109511255)) (lf 7895918115857467949080)) (node (node (lf 134702859460787) (lf 1157536168196784198) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804653068487) (lf 6567716508253387145230) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872510601273245884) (lf 909820590197129258) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 7822338316140471222316))) (node (node (node (lf 95668115996815) (lf 9298276025712291807322) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228341815) (lf 747680004065902600) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 1107976775717404692) (lf 1827033) (lf 1827033)) (node (lf 3408193) (lf 9076743949046417866822) (lf 3408193) (lf 3408193))) (node (node (lf 12819095695) (lf 88520216346638) (lf 12819095695) (lf 12819095695)) (node (lf 14497161414) (lf 1108019656671526920) (lf 14497161414) (lf 14497161414)) (node (lf 9298226494919463764140) (lf 765694407004733462) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309947)) (node (node (lf 25841409253391) (lf 1157562554328760358) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 108856349327372) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 7748524314949199642662) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7526983236581629083676)) (node (node (lf 135802102669491) (lf 1062960573539254346) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885015) (lf 9076545759876487626766) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 945853783786160178) (lf 2105597) (lf 2105597)) (lf 9371765743541136310324)))) (node (node (node (node (lf 4764917767) (lf 8043699252721969889338) (lf 4764917767) (lf 4764917767)) (node (lf 12416639145) (lf 141304022384744) (lf 12416639145) (lf 12416639145)) (node (lf 14967070931) (lf 78072305451022) (lf 14967070931) (lf 14967070931)) (node (lf 3326217) (lf 9076743938051301589042) (lf 3326217) (lf 3326217))) (node (node (lf 1243039680132513813) (lf 108860308766728) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2105535) (lf 93463052107784) (lf 2105535) (lf 2105535)) (node (lf 2007269) (lf 111055641018388) (lf 2007269) (lf 2007269)) (node (lf 3162451) (lf 9224434997425697816650) (lf 3162451) (lf 3162451))) (node (node (lf 1876141) (lf 17247830036) (lf 1876141) (lf 1876141)) (node (lf 59929625469003) (lf 108856348934156) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 8707754997987748134934) (lf 16443662515) (lf 16443662515)) (lf 7822122127965194256400)) (node (node (lf 11879702701) (lf 1157533967831318578) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 115455700910092) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702429936633724986) (lf 9076861025044543668262) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7895990176750040891422))) (node (node (node (lf 5033287691) (lf 9372026963314640552008) (lf 5033287691) (lf 5033287691)) (node (lf 138001394393267) (lf 129749619933192) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 9224281842053018107918) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1062960569982206020) (lf 3277079) (lf 3277079))) (node (node (lf 117659959279767) (lf 10805084172) (lf 117659959279767) (lf 117659959279767)) (node (lf 178126521434181) (lf 6979878920) (lf 178126521434181) (lf 178126521434181)) (node (lf 66527500509225) (lf 1098989367538040852) (lf 66527500509225) (lf 66527500509225)) (lf 3539297)) (node (node (lf 11879653543) (lf 88520753217558) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 801731996492808204) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576213) (lf 1125982378402840598) (lf 139104664576213) (lf 139104664576213)) (lf 8855355968876922372112)) (node (node (lf 102266796671155) (lf 10805379140) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426781003799) (lf 765690004797292558) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 93465468239914) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9150666016837537234984))) (node (node (node (lf 43432789811215) (lf 9150666037728258162766) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107741) (lf 91262015406088) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 945838390622994452) (lf 14967070927) (lf 14967070927)) (node (lf 3359023) (lf 1108019656671526980) (lf 3359023) (lf 3359023))) (node (node (lf 14631256220) (lf 141303753916428) (lf 14631256220) (lf 14631256220)) (node (lf 48933166964805) (lf 1107996566926999560) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868428) (lf 7453232285785140805654) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3228023)) (node (node (lf 33538124898317) (lf 891803996489564198) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436448841) (lf 1062942977795899404) (lf 5436448841) (lf 5436448841)) (node (lf 8523800663) (lf 801732000116785190) (lf 8523800663) (lf 8523800663)) (lf 7527082313574408159256)) (node (node (lf 1499191) (lf 108862456528966) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7748308128972945932302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093889002893308837950) (lf 9224281857446180896810) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 9298077842039919706156))) (node (node (node (lf 113261375897743) (lf 9372081028500401651824) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228243487) (lf 891795194289242120) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 891806189405683732) (lf 1810649) (lf 1810649)) (node (lf 3522881) (lf 1107994367903989830) (lf 3522881) (lf 3522881))) (node (node (lf 270367) (lf 1157559254183215118) (lf 270367) (lf 270367)) (node (lf 50033081294923) (lf 747675606019325964) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114685647) (lf 801723201607843862) (lf 17114685647) (lf 17114685647)) (lf 3416479)) (node (node (lf 11879702699) (lf 141298653233194) (lf 11879702699) (lf 11879702699)) (node (lf 185823237144659) (lf 129749620391948) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440393785) (lf 9076689888258703278118) (lf 66528440393785) (lf 66528440393785)) (lf 7527046286976412385308)) (node (node (lf 105015642841255) (lf 1157560357721391178) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 7305676343195658960910) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 1107983372787417138) (lf 3187075) (lf 3187075)) (lf 9298077846437966217268)))) (node (node (node (node (lf 40133852209159) (lf 9150666026733141884986) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416622745) (lf 1157562559563251828) (lf 12416622745) (lf 12416622745)) (node (lf 16846119123) (lf 1125977980356034574) (lf 16846119123) (lf 16846119123)) (node (lf 3326221) (lf 1125997771565629490) (lf 3326221) (lf 3326221))) (node (node (lf 47830836387863) (lf 10805379080) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105533) (lf 93465468026888) (lf 2105533) (lf 2105533)) (node (lf 974919) (lf 135247849619476) (lf 974919) (lf 974919)) (node (lf 3342675) (lf 1062964968028962898) (lf 3342675) (lf 3342675))) (node (node (lf 30239724216359) (lf 141304022384660) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 129749619998732) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 909809595080851478) (lf 16846315731) (lf 16846315731)) (lf 7895918111459421437968)) (node (node (lf 11879686313) (lf 97863514603553) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 1126015363751493644) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067032763) (lf 801734196724121642) (lf 139105067032763) (lf 139105067032763)) (lf 8855355976573503766558))) (node (node (node (lf 42333143965709) (lf 9150539935839179931724) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610995) (lf 675618010907656200) (lf 138001528610995) (lf 138001528610995)) (node (lf 16980353229) (lf 9076743918260092289038) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 115455700910148) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252200188107210760) (lf 111061479538700) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4899528711) (lf 137447141310472) (lf 4899528711) (lf 4899528711)) (node (lf 15906726059) (lf 1062964968028782612) (lf 15906726059) (lf 15906726059)) (lf 3309933)) (node (node (lf 1342104577880981547) (lf 1107974029086474262) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912858267791) (lf 945847186716147724) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513108) (lf 765703200681836582) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 9298113855443775946768)) (node (node (lf 1482805) (lf 134151224066116) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 909805195020632078) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067180253) (lf 7453376411968333201450) (lf 139105067180253) (lf 139105067180253)) (lf 9150395803058917769260))) (node (node (node (lf 43433863667727) (lf 9372026969911710318676) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091067) (lf 108856348934152) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 801731996492808212) (lf 17114587351) (lf 17114587351)) (node (lf 3277107) (lf 909835983359918150) (lf 3277107) (lf 3277107))) (node (node (lf 10478164998020239958028) (lf 747686058359308302) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 44535120437257) (lf 1098993765584617480) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 9002758787979561713686) (lf 132507057823917) (lf 132507057823917)) (lf 3424633)) (node (node (lf 12684992683) (lf 945847192018108454) (lf 12684992683) (lf 12684992683)) (node (lf 14027448521) (lf 891810587452260364) (lf 14027448521) (lf 14027448521)) (node (lf 13798732086666477617206) (lf 909818389160558630) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 8855355973274968883224)) (node (node (lf 65425170161715) (lf 1157559257941311558) (lf 65425170161715) (lf 65425170161715)) (node (lf 5973401673) (lf 9076473702282449567758) (lf 5973401673) (lf 5973401673)) (node (lf 17114816703) (lf 1062942977796407338) (lf 17114816703) (lf 17114816703)) (lf 8043744281021662281772))) (node (node (node (lf 44531361882121) (lf 141303753916449) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819325087) (lf 1062931982679457800) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 1098971775351734292) (lf 1777873) (lf 1777873)) (node (lf 3293509) (lf 9076897071433748742214) (lf 3293509) (lf 3293509))) (node (node (lf 1319071) (lf 141297310679060) (lf 1319071) (lf 1319071)) (node (lf 1486237360156401674) (lf 891790796242665484) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 131957100495022) (lf 801723204023762966) (lf 131957100495022) (lf 131957100495022)) (lf 3408255)) (node (node (lf 96218744414351) (lf 1157536166317735978) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 945864778902454284) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554745) (lf 9002920926362240368678) (lf 136905775554745) (lf 136905775554745)) (lf 7527091322972686172188)) (node (node (lf 105015642742935) (lf 141301337882706) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 9002776797980024717326) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 891810589734125618) (lf 3293443) (lf 3293443)) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 1543577607) (lf 9371900852629469298742) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 1157560358258262098) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844770185298) (lf 7748434229762512535566) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3449251) (lf 7748542335944778924082) (lf 3449251) (lf 3449251))) (node (node (lf 114361021759633) (lf 88520752545800) (lf 114361021759633) (lf 114361021759633)) (node (lf 17114325167) (lf 891803990382395400) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 909824986230177812) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162443) (lf 9002956974950468698186) (lf 3162443) (lf 3162443))) (node (node (lf 1417385) (lf 97867339808788) (lf 1417385) (lf 1417385)) (node (lf 128657491853515) (lf 1098956382188716044) (lf 128657491853515) (lf 128657491853515)) (node (lf 16175177937) (lf 1062931982679834646) (lf 16175177937) (lf 16175177937)) (lf 7600743184681767469072)) (node (node (lf 12819226791) (lf 1157554858015686698) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1126008766681628684) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 9076743931454231822374) (lf 69827377979483) (lf 69827377979483)) (lf 7896125283639350624284))) (node (node (node (lf 9740205143287027277830) (lf 9150503904843137646664) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1531963) (lf 91262015340552) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 9002902898769591320590) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 108858631045188) (lf 3375377) (lf 3375377))) (node (node (lf 47832447049751) (lf 17247141900) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105521) (lf 945853783786012680) (lf 2105521) (lf 2105521)) (node (lf 7584161865) (lf 1062958370958917652) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 9076861049233799479378) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 1157522970835828758) (lf 100617059377319) (lf 100617059377319)) (node (lf 129756332400842) (lf 891795194289242124) (lf 129756332400842) (lf 129756332400842)) (node (lf 68727597867093) (lf 8707809041183276679190) (lf 68727597867093) (lf 68727597867093)) (lf 7822194185559232315408)) (node (node (lf 1466419) (lf 1157560356110778418) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 1099008059235991564) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372081034554964132026) (lf 8707664936990316838954) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9371783751342576058408))) (node (node (node (lf 9887797121271134789642) (lf 9298140910026889052236) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16845856947) (lf 909805195020582920) (lf 16845856947) (lf 16845856947)) (node (lf 8523604059) (lf 9076861011850404134926) (lf 8523604059) (lf 8523604059)) (node (lf 3309863) (lf 129749620686916) (lf 3309863) (lf 3309863))) (node (node (lf 118759605141657) (lf 10805379084) (lf 118759605141657) (lf 118759605141657)) (node (lf 118211393167559) (lf 1098987168514752520) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 137447141605396) (lf 16846250155) (lf 16846250155)) (lf 3482023)) (node (node (lf 129205167038635) (lf 1157518573862993958) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1125991174495322124) (lf 14966972619) (lf 14966972619)) (node (lf 9298276040562678857908) (lf 8707628905994274553894) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7895909108658213191704)) (node (node (lf 12416622771) (lf 141304022384708) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164807) (lf 1107963581577723918) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 9076689890457726533674) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 9371783753541599313964))) (node (node (node (lf 96217938927759) (lf 9150666044325327929434) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091053) (lf 134148203380744) (lf 16980091053) (lf 16980091053)) (node (lf 778321) (lf 91266444738580) (lf 778321) (lf 778321)) (node (lf 3359035) (lf 945864780378947654) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613844549654) (lf 909815644944941070) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 118761216090310) (lf 135247849914376) (lf 118761216090310) (lf 118761216090310)) (node (lf 9298240007368016167116) (lf 7305676347593705472022) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3219847)) (node (node (lf 1433647) (lf 1157559255793827878) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1098976173398310924) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371822294) (lf 1107976775717650470) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9372026936926361485336)) (node (node (lf 93696104730989123407757334) (lf 1157540566511796298) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 7748380186566983991310) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 9076897056040585953322) (lf 1056889) (lf 1056889)) (lf 9298276000423524368428)))) (node (node (node (node (lf 2617368583) (lf 9372080996614564446262) (lf 2617368583) (lf 2617368583)) (node (lf 8120639541) (lf 141303619682408) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 891790796243107854) (lf 138003542139091) (lf 138003542139091)) (node (lf 3383707) (lf 945853785262669874) (lf 3383707) (lf 3383707))) (node (node (lf 46732801187861) (lf 17247535112) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 1062940778772611080) (lf 1564857) (lf 1564857)) (node (lf 16242262244) (lf 1098976173398310932) (lf 16242262244) (lf 16242262244)) (node (lf 3293515) (lf 1107996566927245386) (lf 3293515) (lf 3293515))) (node (node (lf 1876137) (lf 111061479538708) (lf 1876137) (lf 1876137)) (node (lf 59928820162635) (lf 93461307097100) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 7453376400973216923670) (lf 16577896691) (lf 16577896691)) (lf 6420169578360718196752)) (node (node (lf 3288719377) (lf 1157562554597195818) (lf 3288719377) (lf 3288719377)) (node (lf 48933972254741) (lf 1098989367538040844) (lf 48933972254741) (lf 48933972254741)) (node (lf 1702429936701104218) (lf 1107976775717945382) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 9150666010240467468316))) (node (node (node (lf 2885787659) (lf 9298113886230101524552) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751533025091634) (lf 111055640559624) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853205) (lf 909805197034340366) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 1126008766681628740) (lf 3277077) (lf 3277077))) (node (node (lf 100066162573463) (lf 93469293232140) (lf 100066162573463) (lf 100066162573463)) (node (lf 1459212463857270853) (lf 108856349327368) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 7047028777) (lf 945866977925742612) (lf 7047028777) (lf 7047028777)) (node (lf 3440993) (lf 1108019656671527016) (lf 3440993) (lf 3440993))) (node (node (lf 12215238823) (lf 909815645481811990) (lf 12215238823) (lf 12215238823)) (node (lf 1695823) (lf 1062931982679457804) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 1062931982680129558) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7527172381168909221904)) (node (node (lf 168229171806259) (lf 111061479538756) (lf 168229171806259) (lf 168229171806259)) (node (lf 52232641470487) (lf 1126034055449444364) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727732084845) (lf 891806189405896746) (lf 68727732084845) (lf 68727732084845)) (lf 9371864816135868874792))) (node (node (node (lf 25839664226311) (lf 9298276018015710412876) (lf 25839664226311) (lf 25839664226311)) (node (lf 4094124061) (lf 1098956382188716040) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 82467935666196) (lf 6375989279) (lf 6375989279)) (node (lf 3260715) (lf 1099008059235991620) (lf 3260715) (lf 3260715))) (node (node (lf 12483543196) (lf 141303082745868) (lf 12483543196) (lf 12483543196)) (node (lf 14362984647) (lf 111057654333448) (lf 14362984647) (lf 14362984647)) (node (lf 68727060930605) (lf 6272640665065582018582) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 1417261) (lf 91270270189606) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 909820588183601164) (lf 13893165199) (lf 13893165199)) (node (lf 69827109511223) (lf 801731997700866086) (lf 69827109511223) (lf 69827109511223)) (lf 6641602569237720039448)) (node (node (lf 16443154611) (lf 945864784204152902) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 675618013994729486) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 8707773023381373927466) (lf 2089087) (lf 2089087)) (lf 7896125292435443646508))) (node (node (node (lf 113260302041231) (lf 9372063002007264231514) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341807) (lf 765694402843820040) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 1125991174495322132) (lf 1827025) (lf 1827025)) (node (lf 3440961) (lf 9224317901636362715206) (lf 3440961) (lf 3440961))) (node (node (lf 14966579343) (lf 141296774479886) (lf 14966579343) (lf 14966579343)) (node (lf 118761216090310) (lf 1126035154961088520) (lf 118761216090310) (lf 118761216090310)) (node (lf 17114734799) (lf 9002776802378071228438) (lf 17114734799) (lf 17114734799)) (lf 3342715)) (node (node (lf 34637770743823) (lf 801734202965245994) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728595) (lf 111055641018380) (lf 1728595) (lf 1728595)) (node (lf 1144050111280234678) (lf 891803992664358950) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7600770212876601507868)) (node (node (lf 101717107859607) (lf 1098989370558283850) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 9224119712466432475150) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 97863514751026) (lf 2105593) (lf 2105593)) (lf 7527172400960118521908)))) (node (node (node (node (lf 4765048839) (lf 9298077849736501100602) (lf 4765048839) (lf 4765048839)) (node (lf 12416639129) (lf 1157560360003092588) (lf 12416639129) (lf 12416639129)) (node (lf 16846151899) (lf 1062927584633323534) (lf 16846151899) (lf 16846151899)) (node (lf 3178765) (lf 1062947375842918450) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 141300532297736) (lf 1237015) (lf 1237015)) (node (lf 1548473) (lf 891806189405683720) (lf 1548473) (lf 1548473)) (node (lf 974953) (lf 115454224400404) (lf 974953) (lf 974953)) (node (lf 3227987) (lf 9076897073632771997770) (lf 3227987) (lf 3227987))) (node (node (lf 1876149) (lf 134151224066068) (lf 1876149) (lf 1876149)) (node (lf 59928551710733) (lf 111055640625164) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846348531) (lf 9002902903167637831702) (lf 16846348531) (lf 16846348531)) (lf 6346391609265000529936)) (node (node (lf 11879702697) (lf 909824992068845618) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206611) (lf 1062964968028782604) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140467) (lf 9076897053841562697766) (lf 140204713140467) (lf 140204713140467)) (lf 7527091324072197799966))) (node (node (node (lf 5033517067) (lf 9372081006510169096264) (lf 5033517067) (lf 5033517067)) (node (lf 12685107371) (lf 135247849160712) (lf 12685107371) (lf 12685107371)) (node (lf 14832804045) (lf 945833994053369870) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 1098989367538040900) (lf 3408153) (lf 3408153))) (node (node (lf 1253401) (lf 17247535116) (lf 1253401) (lf 1253401)) (node (lf 178126521466949) (lf 129749620391944) (lf 178126521466949) (lf 178126521466949)) (node (lf 1941739) (lf 1107996566926999572) (lf 1941739) (lf 1941739)) (lf 3506535)) (node (node (lf 12416524455) (lf 141297311350806) (lf 12416524455) (lf 12416524455)) (node (lf 12322848423588720590862) (lf 91264028819468) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 134706483601589) (lf 9076861016248450646038) (lf 134706483601589) (lf 134706483601589)) (lf 9298077826646756917264)) (node (node (lf 133053122248883) (lf 17247830084) (lf 133053122248883) (lf 133053122248883)) (node (lf 65426780905495) (lf 801718802353127438) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792886373586534460) (lf 1098971775351947306) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9372026945722454507560))) (node (node (node (lf 43433863553039) (lf 9372026966613175435342) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107381) (lf 93461307097096) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 82470351585300) (lf 17114587355) (lf 17114587355)) (node (lf 3408175) (lf 1126034055449444420) (lf 3408175) (lf 3408175))) (node (node (lf 14631256222) (lf 141304022384652) (lf 14631256222) (lf 14631256222)) (node (lf 57729259987013) (lf 1126010965704917000) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441600868396) (lf 7748380190965030502422) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3252619)) (node (node (lf 59927477723179) (lf 1157533967026012198) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436416017) (lf 1107978974740693004) (lf 5436416017) (lf 5436416017)) (node (lf 8523800631) (lf 8707664934791293583398) (lf 8523800631) (lf 8523800631)) (lf 7527091320773662916632)) (node (node (lf 31339772796967) (lf 108860309045318) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 675618016410648590) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114816759) (lf 945849387216158762) (lf 17114816759) (lf 17114816759)) (lf 9371864818334892130348))) (node (node (node (lf 1187857) (lf 9372081032898448162936) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 909809593067159560) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 909820588183601172) (lf 1810641) (lf 1810641)) (node (lf 3178821) (lf 1126008766681907270) (lf 3178821) (lf 3178821))) (node (node (lf 270365) (lf 1107974028549603342) (lf 270365) (lf 270365)) (node (lf 50032947060747) (lf 765690004797243404) (lf 50032947060747) (lf 50032947060747)) (node (lf 17114456239) (lf 7305712376390724501526) (lf 17114456239) (lf 17114456239)) (lf 3473789)) (node (node (lf 97318524477583) (lf 891806195512819754) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505580115) (lf 135247849619468) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445145505848) (lf 9224263840848648126502) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7527055294175667142684)) (node (node (lf 100617327796375) (lf 1157562556744679498) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 7453250295785603809294) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 1125997771565334578) (lf 3195139) (lf 3195139)) (lf 9371864822732938641460)))) (node (node (node (node (lf 22541666230281) (lf 9298239979323086733370) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622837) (lf 1157562559697469558) (lf 16711622837) (lf 16711622837)) (node (lf 16846119115) (lf 7453376396575170412558) (lf 16846119115) (lf 16846119115)) (node (lf 3162383) (lf 9076897060438632464434) (lf 3162383) (lf 3162383))) (node (node (lf 30238247673863) (lf 17247830024) (lf 30238247673863) (lf 30238247673863)) (node (lf 1515697) (lf 1125993373518610440) (lf 1515697) (lf 1515697)) (node (lf 974887) (lf 137447141310484) (lf 974887) (lf 974887)) (node (lf 3359063) (lf 1098993765584797778) (lf 3359063) (lf 3359063))) (node (node (lf 3691372583) (lf 747686058896179222) (lf 3691372583) (lf 3691372583)) (node (lf 130306155323595) (lf 134148203380748) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846315699) (lf 8707773012386257649686) (lf 16846315699) (lf 16846315699)) (lf 6420241635954756255760)) (node (node (lf 11879686289) (lf 141299190399026) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848402) (lf 129749620686860) (lf 134154915848402) (lf 134154915848402)) (node (lf 138005018534075) (lf 7305712387385840779306) (lf 138005018534075) (lf 138005018534075)) (lf 9372026940224896368670))) (node (node (node (lf 42334217707533) (lf 9298113888429124780108) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325099) (lf 765690004797243400) (lf 12819325099) (lf 12819325099)) (node (lf 14832738461) (lf 1062927584633618446) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 1062964968028782660) (lf 3473693) (lf 3473693))) (node (node (lf 84628054252200188107194376) (lf 141300800765964) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5839118407) (lf 909835981346619400) (lf 5839118407) (lf 5839118407)) (node (lf 2056427) (lf 1108000964973576212) (lf 2056427) (lf 2056427)) (lf 3342701)) (node (node (lf 1342097980676988938) (lf 1157560354231730198) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027448463) (lf 91266444738572) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618513076) (lf 7305676356389798494246) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9372026932528314974224)) (node (node (lf 31339638579221) (lf 141303619682372) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 945833992576466958) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180221) (lf 7748524317148222898218) (lf 139105067180221) (lf 139105067180221)) (lf 9297969755648862617644))) (node (node (node (lf 81604190059559036492267526) (lf 9298276022413756923988) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685058221) (lf 111055640625160) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 91264028819476) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 8707773038774536716358) (lf 3309875) (lf 3309875))) (node (node (lf 85837127663781805736230924) (lf 765700456868823054) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57730333745221) (lf 1108000964973576200) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091565) (lf 9076545764274534137878) (lf 139104396091565) (lf 139104396091565)) (lf 3449251)) (node (node (lf 15906218155) (lf 1157540564095877158) (lf 15906218155) (lf 15906218155)) (node (lf 16174948559) (lf 909824986230177804) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 945847186716393510) (lf 140204444672183) (lf 140204444672183)) (lf 9298077831044803428376)) (node (node (lf 30239992635415) (lf 1107994370789785670) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 9224047654872394416142) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099733975230) (lf 1098971775352242218) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8855401020266358947884))) (node (node (node (lf 82209907429036952849072136) (lf 141304022384673) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819292335) (lf 1098960780235292680) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 1107978974740693012) (lf 2105561) (lf 2105561)) (node (lf 3342661) (lf 9224471024023693590598) (lf 3342661) (lf 3342661))) (node (node (lf 1319069) (lf 91270269943828) (lf 1319069) (lf 1319069)) (node (lf 1486237360290619402) (lf 909805195020582924) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 139654084542638) (lf 891795194289618966) (lf 139654084542638) (lf 139654084542638)) (lf 3441023)) (node (node (lf 11745452199) (lf 945849391041364010) (lf 11745452199) (lf 11745452199)) (node (lf 119861130461395) (lf 108858631045132) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153058410315284664) (lf 9076707902657212792870) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9371765730346996776988)) (node (node (lf 135802505322663) (lf 1157554860700041298) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398278219) (lf 9076563774274997141518) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 8707755013380910923826) (lf 3318163) (lf 3318163)) (lf 7822338321638029361206))))))
set_option maxRecDepth 524288 in
private def p27119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f43b340dd8046025c2f885eb08fe0aa4151829d01861d9c044808b0ff621740e984950a6e123a00fc3fd0046025c2f685eb0be211fc23882a905460a5412384c50b46145c28e820707aa007c43180a301861d9a03ec5eb0bde17c4439821107ce17b443a8255085a03dc2f0848305520a9c06d863d0c0a18dc35680bf08d201f43db40bd81ee0372011c0bd0c0a120c31e847f0efe0bc42f585f105520a8c23f80c70ece02243fd8483054e021c39f883500462104082803b0fc91dfe2f585f10bda21d412a842d0de703dc06d40df8bd617c424182a70552021c39f86f30c7a17b443a8255085a03dc2f788730bc211e429385b709961dfc06f803d065a044a3bfc5f10bd611fc15482a301161dfa420c5eb0be2120c15382a9010e1cfc23f82a3110600843bfc0c70ecd02f62f585f101ee17bc439848308fe0aa415386370efe1d9c1f38211017a021c39f883780420bc441a477f88fe0aa415180c68cdf17bc2f581f90efd18e614580bd0cde1b7c31c480f8be217ac79442ef890611fc15382a302720bbc011480d831613ea331c6fb0cc5202e2f885eb031213ea341c4b709f1037e12a80de896b12d434189ad05b626da314c49913b918263048628900f12dc27d48058932276a369c6e70da51ff61ba8ed503551fde7a18a168fdb125429f44b58d060b8c25a47d7880a3d423dbc0870e7d1ebe4e1831113e912c62f685eb0bde21dc2f88875090611fc17888370962008444f47a187a6159a25ac2d913b1008e2f885ef0bd621cc3b387b7106a12d4011889e8f1b269c768896a8dc314a404489188d8f17bc2f6847f08f214fc2a085130735044e36385ef0bd621442f8884d054e0a8c14e811309661ebc370816502721ce62618eb48dc317ac2f8884d1eb21ce436385ed10a611e4154829d0fae133c467803b01c61e32089c6c70bde17ac42885ed10a617c44268a0b099e1f5c37084950226283c29487f68dc30a7436382a70bd617c442685ed10a6282c26787d702ca1b8450785af142a131c78585171426127c75a89628dc30a7436382a70bd617c442685ed10a6282c26787d702ca130c24785ed0bde144c370854108fe11e41cd46e18a2627f42f589150a6e21041c589b68d8f124c7a746c58c121b12341c897111e0b5c44f45478dc21b1c34145418a8e122c2a0477f8a3615a200fc5eb0be2202c2f7880d0eb21ff4258801f0bda203c24184791416133419688048eb3120c23f82f0803f124c2f585ef101a11fc23c801f0eb20f8c1cd88068eb3007c2f5847905520a743f6877f1eb6132c2f585ef101a17b440785e108fe0aa415187a104221d623f6c5eb0bde20342f6880f08fe11e42928527073a201a3d0c255085a15e42db86db0e5b1bd4379401f8bd61fb43d08f5b08fe0aa4151889f1eb21cb400f8759818e1d627acc48305520a9c043467d8d4e19f23f6c5f10bda12dc27485eb0bde20344078f5d020a1fb42948f589ebb144c247477f81c61dfa7adc5eb0bde20342f884a510153d662f5847905520a7448c80e30efe17ac23f82a905463b4c40380c701161d627abc4bf0b4d3d5628f824703753d4e01a82fa9d8b125428a8ec49ea308b476b4f4f8be217b425b84e69e9b0de434cc0030d321b042fd4efb8be217ac77d4f4b848e033a7a4c0eb01a13d1e05c8f45800600ac2f986118dc618427a1c49714153d061e482ce9e7f10141bb4f3d898613e279dc27104160a2a79cc51b03753cde0cb812702713cd607f825b04f20aaa799c19502c93cc624d8b1a9e4317c479048b7916a22dc155450d8be21432797c5171e013cb618083509e5717bc1fb85829e53130c27d4f278cda0a2a792c51b03711b7628b85668d6b08b40d7460d8c1a1ad2358c1270405181e30386dc8c17182c35884689e470fdc2c04f2186d2143278fc4b909d908f611e81f50a3e06ea78ec1011e1e11fc1554f1b8a2e123a060c10101813c661f8836305e13c5e25c848e9e2b31ec24c8c749203061c2ee850091ff23fc48082aa92e325c44b782aa928f177427d4945928a251c1554f138d82193a482c903120a0aaa788c2fb1d833b040a040c582020fe40624f0f82020312786c68b0d2d3c2e263848e9e1313242474f078986123a311c6d70c453c1628f8f008ccf1bec3334f03898609140a64f01897e123a77fc5d70add3bf62eb8efb897e13e22eac5e30ba93be637a863c8ce317a4282828b0d8a1b1c3384ef78bca17a426b4eed85f63bb43434ef58d2e1ba636b86e89de71254247469f8a36123a34dc6fb0d3d1a4e36186fb0d2517fe1bb869b0a6617fc3674ef18c921ae637186b89ddf1924776c5f50d72136a31ac6c10c693bae76482fe8bf317e40014ee9806e3b9e17f8ee59d82050a329c03302da050a301c6030ca53b8e32885fd800617fc2fe46218dce1882345c6d70d153b8633b86e30cb13b7e75e86948c5b1b8c3164edd835a3b541bb4edb8d4e1a6a76cc6c10d313b5e1bc81af1dab1a6c353865e9437286c1c489c29da711fc23c83a29da3077c49f4ecf83c206ba30bc6e30c2d3b36360865c9d970bf4764c0030d161b5c2fc4ec7806e0bf2762c5ef0bda073c29f4ec39d7e0aca760c6510d1f1a9c3474ebf8d0e3af637186769d7717bc2f583c70acd193636b864c9d73123475bc3c90709191637386449d6b17c42f5817f09f5) (ReplayFast.packedGroup 6 0x1964347867305fe0bec1b884d30a5d07060ac88c51192055c0a980370456248417f82fb07fe0dc418784d30c1a14bc0e086d10cc206aa490c68d1d9a06ac0e28b1a913f0e94167832f1242227c49b89350dc604344938cfc821b12fc28f8f550d9a07a40fa848f0396043415581790255249e698832f006e249c17d83171659252e14080f0924f1a3476681ab038a315a490c0370c0a0c443f58816913f0e94167832f006e227c34782fb11eb0c5c1888b72913f0e94167834f065e0b3416886e3006e194432f86bd027e3bdc0b3826f025e07dc44f868705fe0bec1ff8317061e2d8c4628ba11606182c11481ab038205a4145489f8dc6226e75e8617113e229c5b9889b1829229e18882b2913f2b9455a831107120aba44dc317112f01e4022488386be068c286487786220e2c15b467585f619d426c487583aa04ba435c2ff10d30e9419782ce90c7001c2fe485d8c36194242bc1890255214e1a782ca90a300dc326868b0d5204fc17d84d902ce19d23fec38d038a1ff2426c2d1065e0b2a420c1890c4d20de1c586c08db313f427c81670b9e04fc2ae86d90c9d20d600280790bf2186402244d78d121a1c34686910da61ae476c86030aba0de409f85cf07fa059c26b48238a3e07dc0dd4819800a29ea40bcdef0dea341237dce191a621bd60fb8f548dcf04c40b3812a8dc712fc35946df839e1b3236bc159062e136a366c51f048e06e2356c4971b1612fc35686b31b1a358418886cb87121b061ba86bb9dbe0ada35bc52d03591ace2888ef28d630c5c17d46af827e05a4793872d0b6a136a356c497093a35bc1d282cf065e0d3c5f480370d5a0bec18b8b3e8d5b1a2c2fc800515191a9e28083fd065e0bfa342c2150d6115e62f385788aef179c2bb45d18bc617422e9c5e30ba516d62f285b48cd31acc34246438d66190a2fbc6690bed198633486608c6719a4319461d8cd2187230ac6690c2918c635386308c371a9c30d46658dbe1992352c6f50d491a8e37d86a28d571b04366462f8d8218ba354c6d70d75186636b86188c271b9c30946738dc61b2a251c6b7094511a635784688c031ab423445f38d5611a2228c6a908a10a2e339828a800717cc00145f78c02000a07ac5f70005039e07a80e681d303d4074407f81f601fa3b4c4c50ed116de22a85b6902b17bc79145e98bda17a20c6c2590319021e08180868107040c041408182060202042c103010903c607e80f0818f040406345cd8bda17322c1c5ef0b0516062f785808aff17bc2bf45df8bd6177a2e5c5ed0b9517262f685c88b8f17b42e345c58bda17123fdc74312f11fae0d7865d028119d6281832f09f9183614584690c1a19d2335c66b05151f960d781430cbb3c4c32e47d181d601ba2d3c34f059d135e25f85a70b5a135c28184fa8f6f03ac06b47b38d86195637d86548f4f07540d747a18ad208043d0479f8612033403a4791893a287a336c4c70cd917ee2fd80028f1b05f4097477f80f2018a3b4c5ed0bd6107c28b85a28ecf0ff41138ed68e871ce43a189570932258a3a1c4a109362762312c6a70c4919b62f685eb0a3e19b239fc4a113b11ca620d83088db31b0436c46eb8d821baa33bc9d914260ec44fe466d848a1692320c5ef0bd6007c43784b30f650aa62f885ed003e21a42c4881881c70aa423c829d01c507960f289210f1a078c4a5463d8b2a3bd41bc463781d602d20f2c78d03c20794493462b8b12161c773462781d601d22c6c58d0b1612c2307c5ed0226205c2c388148c0b00dc78845f58e521cc402e87188a77211c42184cf0fa114d629a853b091d0bb6132825085d70bac23e82ec8bd309a42e545b786b63cb2282c3630862121a213c5e90a09094607f80e2831b051479940bf84a217940c684d31e7602fc2f284270a5a16da258c5eb0bda0aa423f82a30962031c3b444b18bd617b424182a70552021c25887428a6f27ac4db83131195119e0be814c889323d4477857311f1102e28c8eba85df1b24359862a81bf0f2405840dd8d66190206dc50f091d030e24a81110d8d02fe396866c80fb12ec1964069803e17bc2f5882309661e9a011c5f10bd613e200fc5f10bd611e4154829d003e038c3c8401f8bd617c424182a9054e0a8c14e82950046025c0438f1d0e7e1d9c00f8113007a220c05c88a6803f120c00f84790649007e2f885eb003e17ac2f785f110e60a9c14a829d0546008c04b8f1d0ece08441f384830552021c39f80f708fe022c06f86050c6e20dc05f401f854e0a5414e82a30046025c78e876709060aa4043873f003e21ac20d8759106a0084441889b007a0ddc34a85f5111e19dc15b401f8046025c2f585f108fe11c415482a705460a7414a801f088a112422188570f3e218c078834507b201a43378f1d05dd01a62f885eb003e110c4318023012e11fc238844510ae0a5415484490f3e03c41a283d306de17b443a842d05e6119c02480690e7e01ac3f5818f00fa183c351840b0b0a0ff406c80d5053a092c264814902be14da03ec023012e17b42f585f110ea095421680f7054e0a8c14e82950c4e18ec03f80db01723c743b3401f87fa036406a8023012e17c42f5847f08f20aa4151801f01ba030c03e87670116217476283a28a6f120c23c832d060d037614e82950496132406e807d8046025c2f885eb08fe0aa415180c3114e)) (q (ReplayFast.packedGroup 6 0xd0c27c4f9d89763e627cdc65f035d0dce1c483729f33124c247462b806e18aa7cbc40b08413e56362863e9f2710141bc4f91806e0bea7c7c24902993e364fe8389141d3e2e4898a0307162462489c3890726244a44bc02d112d20d601688349f13090c0a64f87805e1faa7c2c3cf0ad9251625089449f0719bc1254f8189721aca7bfc49309cd3df6017813e9ef700bc11687ea900f17c42f588069ef312ec1824f77843216027bac51d083a0e0a7b9c0751ee301bc0cc80869edf00245604f6d8012004c53a4f6b82ce21d27b4c2f108de0f527b3c3b509ad3d960578f6387de031a33ac311056e0bf41c383fd070519c60ea812c8af33b8c0a040fb81f619c424b84bf0a3a1acc247810f0cea0c4401b849d093e15e432889790cfa39cc7968ca48af30c4401b813f02b22c6c5198ba1167e0e4c0958189056e2c0c2bc867e8ceb00dc5b98ab502b20c5c09f86750ca2186c794892700f2062460a4851826e07a40964671892e127c0b384bf01f61474247867102b2043c0958b3e8ce303ec25f851d091e059c371810f0256249c6c688c518ce21441c986708ceb192435c86510d1e19d27b0c3c91ebf10744644f5b84be06541554eb596320e4c5cc48c3800a24da2d8c5ab0b4a10cc75a40fb8b6203ec01b849d092e399c71e831112f22e540ac813e9183230c46082aa928f12fc0c389469eb30ff47634f4f9dc604fa7a1c3890a6516c624f85b09e770d942864f1d87a202c2789c31706222d6a4fcc38918d5231618b8311166d0abe15786790d160bec19788c5059d077628f81cb03b91ab60018ebd1dcd16c626585b10d590d7e1af82ca926b00242fb48a78d160bf20b4c1cf036d03ee265849d092e05a445380fb1ccd229e0b486d3893e24d2338c6791dcd15d632d88768abb0364023424d876a3c4a0b4c49702ce132c0b48f1d025604d407d8c37097e05be1a7855c82d3125c0b384cb006e05a40b78f1d025604bc09a813703aa03ec71e89fb13fa27e456c84bf0dc60c4474f824d05f60cbc2aec2cb1e4213f2126c311097e125c26586890d0e1b4c75e86b9114e3b9c16882dd05960b3419d83a50a1a13ec2e785dd0aba0aac2938575049a19c426a4f2d87263b9a157c2af05a20b34462c3a511893ca60ac80449e4f0dd4791c2d1074a0b3278ec4cb092e127c3568d808db71b6c34847a78f4e04ba789c1e309ad3c4615b8ef9870e0e0a77bc67d056d3bce00385f89dcf0c4415b4ed582ce050a49bc5f911361a2c49b4ed1835e3b3e76685fa9d7716ac2d1825d0b993ad613185cc965b078c0d748238596208c1664a6d892e399a32ec1410cba06b2506c2271d9d269e1fe8383070e267632d82b692f3194433e868f056624de42682fa926b127424b8d6e924f127c490c4971ac1232628e8384918b0dd434b86950d163af417d884d055d226e32d82b290e7001c2fd485585fe3c341bb482386960f5240bc005179d1ece1c683748f1f3c3417f46258c4a19423a0c69906e91bee30e867e8db7180c09f46d98f6605c236ac00b14d90a2e321828a8ccf0cbc31345538aa614c232dcebd000516ee0b6813e8b63125c07d45738ae614c20ecc1c103b115e600285f689af02e400380ab815618d42fd43318bfa197c0d5420f81d601b20eec2350371070611c81c083b3144425f85ab0b5217742dd82aa821b07140d540fb91ea127407d89d913aa04346fe8f550d9a07a40fa81cb0555043624e810d02b22dfa0e0c2410555043624e8037021a1b8c73981d903aa04bc0c48c231586070441a8b7e83b31ff4652410d893a12fc2ad86e31ce60704428865b0219070618b8b7e821b06ac0e28ca481f7083c0ac810d041e055c0ac815303821b8c47a84bf006e152426b81d50aa6155c0ee81d9025e04b40c38189026e15fc07d802305963c8446488c7118a2e845818a3305563c9c00282391df23b242bc83310ce220740d487f904c60984438878f0b6202f22bcc85509a20bea07dc33b09ee13cc04288730e8203ec1ac867089af05643718ba10ffa2c6a1f1c12f02560e9e09b8206845f11041348250841f00dc10781d50aa6155c097812d02ce062409b813f0c921524371857f0dc608bc16582d1113508be27b81070fd1083e0e088f506de152411783e3065e083c37184bf006e135c42882fb0c0a1a5c34383a7044e0dd41bc86b907fa136c2d685270b52147c70c44d7862e043646588c7021a2d8a1f1c4bf059e0b2c1f58f2107aa176c27c422f8382083c04b86e311ea12fc01b86fb07c6214433c86d5045e0b2c1688f2109fa1b640b3813f0c921ae426d8527055e205a117c4bf006e1614197833b0a1a0bec30286870d22089c35c860310463bdc26c84db027e26740c885b302ce09bc27d822f0b9e199c2ae85750cd50f8e1888816874f1a4426b8603044e0502107c1c111ea00dc3f582290dc612fc2c283a705963c8427e86d902ce04fc32886490c9e3b6c35c8ecd06ea0de40d5852b07c60ffc1078ba10af21b5c36d872d0b690e9e1a783a691eb05e4357c13502550e9e01b87eb045208ac11386e3097e161419788f505f62144343869109ae196c34b86b90c06179c0d5837506f2083c29583ff141a1abc62041c18ab60e9c1da83ad0aa2070244fc6730cb1070644f8159074a0b3c19786e3006e232c4638ba1021a2d8c0e081af0cbe) (ReplayFast.packedGroup 6 0x1e464038249130d1da642284a510851cb62c3884b094a213a29dc5f10bda14ea37fc8070e7227c2315c0e7100e120c23c8329091217c42f584fb02ce13e419784950dfa044c087872d141e2874259862b13161ce437f472d8dfa17ac24485f109f20cbc40387691416232c50a872d006216bc0a78eec8ed3043c0738807090611e419486fd022612242f885eb09f6059c27c832f09661da43c885af0c56261a3c8c4890be217ac27d816709f20cbc4038a19131e235c0ac86da8ed3043c0738807090611e419486fd09661ce43b4849b12d91da640385af13e11cb637e849501ce201c2418479065217ac24485f109f20cbc2f68a0b136e232c50a85af00621f5417d81590d0e260c7d2882d1d7a102c7c682b68dfb0a9c151829d052a1bf418b88b706221bf237fc49b12cd1bf640389bb0626233a33bc1f7015d181e2f785ed109e133c3e942298bd617b4244848b0b4a089c2d183fd01ce17bc2b3856908160e940ea89e704523b5c4cc44698c0e11a2332c3890569190e01b85d59d823b1a259c5f10bde17b442587ad0966213a2e9c4030f91039e244862501cd0f467cf87688757284c24e89d881cf11e4073847f0ba612541cc81090cca122424183ab1f3e0b9c4d689dd13b20e2425a87aa875712242f885eb09f60ae424485d3091622ec37e849904ef127450940e78ba6122c24485f10bd6039c7cf84fb0e861fec45d86fd093a2632073c4891f3e039c24585d3091204ec2f885eb09f622ec37e89e113b1039e24485f10bd613ec24585d3091204ec45d86fd100e1cb407385d30916122409d88bb0dfa056424e88d481cf11c423f85d30916122409d88bb0dfa0f440b386ff0cca17c42f584f906920cbc3c883b107660eac47c8033002204fc325862100ca09dc073801e84ef174c2f785eb01ce1fa4252867681cf09dc2ea87010c86039a3c8c5eb091217c427c848b0bda1f7c3f087a1099a1f3c18085a30fba161c3c847a1900e1cb624e8a168dff174c2f6848308fe11e424c8495136e0b9c1cc8f8d096a20ba37ec5ef0bd611fc23887a080c700cc03146658ba612247cf89d1093227f2314c6a909b112c600f84cd096118967cf87428ba7122425784d188360c1a257c48308f2201c19643ff8c4a01921bec4cd0f8109ce10584af090611e4403832308fe0b9c1ff837d0c5209cc1888499135912a62f885ed095109ce2f885ef0bda20944148827080614a425987c904e61fba257c80710090ffe40388050416201c2f885ed090611fc23c83ff06460b9c20184a989a2134c41944038be217b441284cf10510ffe1ff850f13c10ffe1be820b100e17bc2f6848308fe11e429f832305ce126425489ad06221ea408287c884e704143d4420b8be217ac24184710352082c25f84f906a2202c139437d89322732139c4990936255a114c51f0bda17ac3d1420b83520df424c89e283530df410581a908161ec20d4c20b06fa06a424d87b10cde25b20d4c37d0416282423c8471084227dc25589a905a217c42f785ed053a0a5424b84a70936007c438886712da100c1ff87390ba20b344c7824b0dfa0e9440e872d045216d429281a90ffa24720d4c5f10bde0a8c14e81a90ff1082e255837d05a217c42f785eb08fe11c47d484bf1e0213ec28f85110a2e3eac40682cd07aa125c25384af04161ed409388088417025c08d85f10bde0a8c14e84a7003e09cc2e986ff0cca079c10587f983a61fe27d5cf010a2e04ec4b54fa98a3a3c027bfc3fd1ead27c624d8964901b17c42f584bf09f217c42f582a7052a0d3c25f880c90b7145c1ea47e393ee0c444e3437d894e0df425588070be217bc2418479065221221becf7f1f5216bc253801f0b0e16242c285f10bde134c2558867103a1f8c23c847108420a7414a837d091e051c1258ec513e10df62f885ef06fa144c42d82ad137d3ea625385f10bde17b47d449f193e20c444df4f7f894e17c42f785ed1efe3ea625588709eff129c00f85850b0e3dfa7cbc3a506f13dfe40385f10bde11e42388499092e12ac4ed8a171f2e219a4d9cec504951ec63d88a14922717b42f585a30b4a0ff41138ee8900f12dc403490b85663af4324482d9426127c39c89629057244c4d9838d12151eae2f885ef105a1eac259882a932b126c4ad486d939a12844ad48218932265240fc5191f31206e23c847106f6108236dc0370db51ec624b8a1e8f4b124424747a3848e169236dc6db05f5190615484a5103501a63d180690b1a19023d1c5f10bde17b43d1858d0b0e207c41084b30f491e8e2f682a9103612cc3d885890f45206e2f785ed10da162440d496b892e126c4c6873912d520c61598ebf1f2112a62f885ef095a12a44184807900e17c42f6848308f20c947bf4fa38a263e862488813896e123a408c58d0bda17ac40985871021278624b849913c122ee2f885eb054e0a540c5834909f1201e7d088070ed322ec4ec8a15093a1da450948bb892e12644f0876913c5201e25d85f10bda3dfc7d08fa51f4612ec40381670be217ac18588bb13b2232c24e84a109f20d240178a1312c623bc3378011133e08b47d3cee3028522ee2c287430be217bc14e8295092e126c24c89e112ae22ec337802f0496265411681430ca219f415984ab094e20727d2c7430ff612644c14fa39f4226b424c89b69f4312ec7cfc5f10bd6))) (q (q (ReplayFast.packedGroup 6 0x131c124814a811f11fc15180971e1e120c23c88070646023c2f682a701861d7c043873701921fd4088810b0faa12cc01d88ca8193039c2f6847f08f206f404486c712320e8c295883e81871bf403440bd811e01a440385ed090611e419186fd0f15023e047825304aa02f4071822900d2030c37e8774811f025c14a853b04e601a407385ef0bda11fc23c82a3011e08a405e80e30192144429f853d0736102c269820702161bf409681e50ef9032629280c9003e11fc23c87a9138e1e2422384250b6a1bc4351840706de24741cd838b0f09032600f827301ce17bc2f6847908e210842058513143e1ea429e854d10361e1a05ec5ed0bd602f410580c901963d5a105c0bd0452082c1c385271eea3e2c4df420b80d23b4c37e8784817b007c29d8273017a102c06ec54b143d02f600f8a1d0a52149c2388479084202f4328865f01ba038c06a40dd80d209dc00f8227035a26a4121898f006e05040ac88d6817b007c31880951239023e04b847f05463c3c2168277003e01a440385f1090611e4194820b0a4e16d437c80dd0de602f4045808f062e1d743aa84cf02221d42105c807090611e4194806901ce11fc10586c70dfa0e8c3f986e10eb5163629487f28417201c24184790652082c088858c841710b400f80e7090611fc23c80bd01ba1be408585b50a4a0bc446583a304161eaa2c6c27700d2039c241847f062e163448a82f10416174a2c6c06904ee0c5c01881bd04e6120c23f82f105960cbc17d86870c5a3af404980b9056e223a29dc807090611e413b83290225134e2f685eb083a091c7ab42c782ce1e9a13bc8070fee007c40387c11431044e2588112803f09cc00f8277081625ac13982770816007c3ee427788f216142388421003e201c13b82c7130e1bfc50542c7900e120c23c8329003e01a4163898311960c5c29d8791031a203a163c807090611e419480690be217bc24d82c711621ce445642c7862e1da213bc807090611e419480690be217bc2f682a705460a7414a840513fa27fc46083170e5a044a00fc58500d2201c14e8295027609dc00f83fd080a163424d8497058e257c503866f0496134c4ff4537800e3d1a269c069100e120c23c82a705460a7414a832911820c5c30742c784ee125c00f813b04e6201c2f6848308f20a9c14e840b0a6e0ca40b282c70226161c3ea401f84ee1614139847908e2007c210840b09a614de40384970f5e285a269c2730816039c1058069006e0bf43438ebd092e0acc4e1401f84ee201c2f885ef090611e4191876904ee04ec03485ef0bd614dc269801e8c830bfc1978f97059d14de09d84b10622161414e82950936125c32089531f06270a00fc01f094a21ba269c585100e0a7414a849b092e19044b28f83142d0aa6374864d0282134c2c9427784e609dc1978759059509de4038a0b00d209dc3f48f9084ef01a401b858508f211c434686910dd6180c13b842113fa10141548807141601a42418479064626dc18887a28553201c505813b0b0a0a7414a8593028216bc2678a0f13660aa213bc6910c0609cc2058a13100e282c03480370be217bc2f6848308f20c8c4db83110226152c42788490b12133c0a0427381ce09cc39f87e101ce09cc3a1880712c6260c50587df01ce09cc241847106a2202c25f8a1500d21d0c4c189d9065e14dc302822d133e19bc13b47e9862226da3f0c0e704e6258c3f087e9100e039c1398a0b0e8601a42418479054e0a7419189b7062205943e547e981ce09cc4ec80690be217ac19a84ff031223ba3f1c1670db51f8640380e704e6282c3a189830fbf056446547dd905a260a163c807142e056446a406980d2039c13989ea80d327ac2f885eb00d213ec25f89f7091a1f8409781d509fe1ce44be80e70bde0a7414a820b092e27d4205866f0ace279c4cc824b074a0b1c4088f5080d3039c3f0873912fa0624474803313d6082c0b385ef0bd611e4238829d052a125c4fa840b0cde279c4cc87c113ee1084125822d00d2050c09386510ada15a476d83a5091a0de401182c710211f060738f2e8f6b131c7c7462b8bde17ac7c24229900e120c23c832881cf039c315822912fa1ce43f042298c56039c2f585ed0912122c11485a513ee1f044fa87b50be213e41a788e90bde15a40ea84fb02ce0a9c14a813b031600cc33789990f9f08b43f247b581ce18ac24485f10bd613e424184710fba0d42114c62b091217c42f584f901ce1f7c073862b0f6a17ac24485f109f2120c238804906a208a43e747c181ce18ac3e047e1932a27aa3dac0e70c5612242f885eb09f21ed43efc8e9069e1f76405886c8f6b012431580e7091217c42f584fb054e0a7414a87b50496062c33787cf93ea1f0624b89ea8f6b039c315873912b6003c11388bf005a090c073862b12b6266431580e7091617bc2f585fd093e197c4fa81af03aa15a23d6c24303751ea640387e314311e8e113858d0f211e864ba82a3053a0a9c14a8905100e261c2f885ed08fe11e44c0839b07161f3441f84cf10751e462f68113108e1624307462b891217c42f584fb02ce13e4197848b0bda18ac2d289130f2209244588317052a12242f585f109f20cbc24584fb02ce18ac489829d05460a9c2f685a50492091c4b885a3044e0ff40738807090611e419485ef02260be43468ecd035e07542ab85691319) (ReplayFast.packedGroup 6 0xfa416647598ade15a41de85828eab058c0b080228e9b0dd476f82b48e8f0d141824743859e13f427f84bf054d0d7e790835f0a191cfe16582cf07d60bc239cc4c51e351cb6260872386920c12390c1fd025d1c461d983748e0318cc33f46ff842e04b237ec3eb07a91be617882cc8de310cc2e546e186c2021a36ec10b02551b1e24a80da8d470b5c15946898712120a33bc50d09f51406264827f04f20532230c4610506177a27cc4f9033714040cd850c827b0b2c1678453027919be1b380868cdb0c4c159463582be18ae24984ec8c4b101442a461f8986052230ec43f04a1185621d82508c1f187435f460785c60aca2f8c3e907b117be03c80288bdb062409745eb9bfa0b646f7432b879e02ca193c32b08ee0c9a2f0c5690ade174e1f685828ba3185433f45b78c22187a2c6c2d90565161e11080ae8a9f02e401544cf82fa130c233c4cf08cd1536261814a827b0fac09e454b9e1a0de229ec4bd091d14ee33c85058d163d4a269c43106490676095819d0299133e095819d829209e410a819c815b0a04056845f01e11336264814a896b0cbc03b8070833b067412c802289630e4c15a44af81fa040433b44a981fa03fc12180ce890f040c07e847e890711c415b447f82fa01b223cc0330bed11c676f83768897092c0674449820603f408087610e1601543a644478a420e02205c9c909422562201c17f025d0fee1f483d188b6039a1d5c5d70acd0e6627d8501110604aa1bec419060d0c5628f81b8861f0c447c842f987da1602155c3cb0a320e02111c2230b050a9e22e82830aca177a00cc0010032010a151c3fb044a031a14ec29d007a0104390429d8ee600fc3884295834a021a13bc3eb07f202ca139c3cf059d094e0ac8f2910ba3df2114c3fb0b05076621884370705007e00f8f5a8383007c0ec41a9803e070209ec01f0a09044e00f8f3481cf007c24340238556007e00f8023098a16141e840698cb60ad2011c01f01ce12347cf8fa5004601a4116801f01ce12347cf81131042267a089c0e7091a007c7cf851b13c20eaa011c0e7091a007c7cf88070046276c24c8a0a8047007c073848d1f3e008c7d240658616044a011c065054e0a74403813d02ca008a09ec01f01ce12347cf848308fe0b9c25a84a9095e100a011c0e7091a17c42f584fb02ce007c01183491f3e0194034829d052a04f4324864f0d721bac0d4830b0b6e136c2d7822904961f1c2c387c28453039c246801f1f3e08a20d4c0e7091a007c7cf806500d217c414e8295060e0ff42c985af0352092c114c5150a36278450741a986fa1f12089c3fd060d039e00f80e701c7130424740dd856e030e33e86ce811f3b6c367406980d2278c00f84c11f3d01a624c8a1480cb007c2648624803f019400f8a15011e250c13987b1093618ac100896c80cb08a4129806904ee09cc07388070bde17b42f5848308fe11e4153829d0186038c0a7816502223c2c26386c70a2e094406e839b05e20b3416583a5065e044c7ab814d07fa059c17c80cf0d0e039407586b909b2019441e8f8b0351019603482f90d1a3b643448621089200d4032800506f2129456c4113900e0a74153824902c9038e061827701c6044c0ac80c90f41044e06482770bde1f4c08987c1088e01a42f885eb1df612fc27d832f0fc5038e13b80690192038a0f2c1591ef9037604788fd126609dc08985ef08fe11e41cd892b106e0e2c1d2883d0732153449f408f811e03742f785ed012e0c3c151886501ce079206ec30f054609dc06e808f012e039c2f885ef099a21840f2c1e51e010c3e06e801f0f510a8e06e801f0f5209dc06e830f076a01a418b82a705460a7414a825311810c3e1d2801f04e60c3c1d483150816094c50f431594120e64503430f803e0e94238827701ba12c42258069062a0c3c2f0860b0e021742238c87f073221f206ec807090611e419180dc873317bc2f586dc84a7039c7d441e588fe11c428e885a81bb09dc04785f10bde212430382a7053a201c0f280dd02c906a613980e70bde209c0d489b683cb023c034801f100e17c42f5848308f20c8c4e381e505a2094c46b8031056619e434582fb065e3cf2129c08f090611e4403832304ee17c42f788490c0e0a9c14e816483cb007c13980e70bde209c0d48a14815321cc31a80a881bb023c04b80e70bde0a8c14a866d1e16145c10388030e720792047c08f01ba3b14139840b0a3617ac2f78567074a1f0400f8a1d138e1ea43658a0881bb14ec047801f01ba147c129408f8a76025c00f8807090611fc23c847105460a54267808f06460e64287851107aa081c50f87a909a50e6607385ef0bda11fc23c839b0a79023e04780690dfa133c2a585170bd617bc2b383a50732280c4df883712310e6623c847f0732120c40383230bda0a8c14e81d31056163441f454b803e201c2f6848308fe11e4151829d143a28241918399138e1ea41c4883f0a52074c3f9408f852a0a8c04b8207099e023c29d8277100e120c23c83230a9e152c3d7454f88f211fc1cc809708e20f542698a0714361e6c41c80a70ffd134e2a6854f1001133e29d801f04e6102c267851d01b9133e139840b0a76007c12980dc89671dc404d8746888f152c4c6425381ce3c02105c41d01a1038e45880fb0f82235205ec7930e46015402986da811f038c04780bc8193)) (q (ReplayFast.packedGroup 6 0x1a6438848a7914e19e24cccc0f093230524cac1f91255263e1f4839a931b31144c5c4971895261e61b84971879260e33e8edb13033c9c15a43fb893e0fea3e3c3c90599160e00487c684bf08c412f814a843f087c2c1497d87d20e8a4bac0150bf917fe20285fe922b122c48a486f90de21fc5f1497184fe007a4b6cecf035925ae16c889a9163061c09748ad915a22c24b2c27912c9259e24583bb07e20e021e8c3090fd20f422c3c1ef0b0e04b24b2c27b025d258e0d580a30125257e235846d074511de23b847d0745168e2eb85a292b7085c7874957850a03c24a9c49718810cee19d85070e85251660484971815250e33f82b6927f0af42fe493388661712495c92b1852125c611492b893a1264621491d923a29144278c22923b126416c8a4a9233308424c8c36913f227c29949158bae15a2489cbbb09322f02482c4991881088e24582010bae1a1409685690782088a47ec1f7036d23e60fc81b691df1a7433f837505760ad2474c42f086e0c1a46bc8d7093e125c5f448d797da0fee24d8c4286fb10641be83fb0611235621780e6919f2fac24d8c4091972f9424d8c2e917f0b4431c48bb87fa219a17bc2f706ed0e8612181b8873f0e8423a839e916f16bc26d486f894221ba047c08f0a6122c65df8393187522b61c4838b1789223e1a18305027b04f41844883894221fe24d8c2290fb21bc5f148718d320dda437c49917d10f9e07c83e68ee309e43b84505806a14121ffc03307fd094e017825288d303e4234419d833a04ba436c02f1e51051e12c8146885b05cc3574255885a09523d8c4950f61219e29083848ebb00443ae44cf899e17b21bec4c506f91a1628b8efe8757145c1d544658486035a1b6c27f0d090a26264830684530a242324225844a08a214ac36d05292196264814c90c314840dd485d8a4206e2176c43b05d917a622085e890b70c2c18241698a2a05a2427c2e30569212e21c85ca909312540e88118908f05e40974845840204ba421c51b03f606da0cac5150a85062e0ca818a8323064421341478b42051c1254639879e0b321f3c3e7042218e241fc51d091d20f62878812907712dc3d2483981fa040405845ab8bae16aa419c349009920b607e80ff01a520ae1a487d4905310942c58408904f05fc095454b8a960bf2412cf950de520860b3806c903b131c2d444698bce08441f384690aed174e2eb85690ba63bfa40dc3b10f65204616582cf05a20e943a6480f846606e237cc7f70df116ee01985ba901b130c27e480b89920c12404c19f010d201e26181830299201610085ec8fef0b341ae82ce8f4b143c3d243ff87fe050a3f4c30706b60c223e3c0370d5917560178159062e17523e2c5131f31006600c80908f833b64259446588ca177a3d8c1cf0a2a15123d1c729083612341c247958372084c0dd470b898a3aea1fdc35b0a3a076428e88c907f60e0a259c38b06ed01362608308809710141bb8ef50b2500e623d84730f460dbc01c842100960134205c4c703063e3a026c10301fa01bc036834f0312102a025c7c100731ec41a487c70f460ff43f484a909660ae41b7848108e6040c07e80ff0202033c113803911461fdc1e988a907661f1476b870b1156012c026817f0f291fde07e81010fed00e607f80fd019e089c3f484a90966040401c87f78fee075405747f781fe03f406782270fd212a425981010fed00e601682b906de120423983d311b60ecc01c8ed68f8f1ec41a187b106921f1a3d8c10301fa01bc3d848039006275424d89549007126425089608f631ec4476802d118d1ec63f48803060a126c404802d1156121415287b1060a20140bf88069013121415288dd100a05fc286880789c20522402c17f09f9200e26487d50fd31fa445780331145200624f891e8fff127449647fb876a20da3fcc3b51dad1fde76b80a7874a02c2025c10301fa040402580a70e151fd63fa89df093e25523fac4a1093a25a23f7c38b090517fe2d785fe8fd300bc01688de8073040c07e80ff020200e23f1c0fd02021f4e10080ae8f8f22e401688e48f8b0ecc0ef8ed6896722cc01688e0807312cc01c870a8f471e8c3e287df0f8d1f163d187d3005a1f123e9c7d30f451f5608180fd00dd1f1e3d187d508361e8c3e9802d0f8a040c07e87c708fe12844ae47e1820603f40c1834900e51f7e08180fd068a01ba3eec481090a0bc416547d58836273a3e3c7a30f8e00bc3e9c2a105360a94149841b11811f1e3d1841b12fd1f1620d88ea8f871f0c01b803511bd1f0e4bd803311cd1e8e3d187c18f8200c401a88a28f831e8c473802d11791ec60bf850d09f91ebe25088aa8f471eac3d3440b88161e8a3d3c7a90f4d1eae08180fd030601b206fc0fd0202037a3d4c037005e22f23d3c8af006225ea3d1c2a105360a94149894512ed102e01b840a8f43257425089ce8b6b0a8414d82a5052623041c588b484ab09542da479b869201ba3c8c0fd01fe033a3c4c515036d1e1e197806e8efb0b8c16b88928437086c109812c8eeb122c246825f04c613b23b9c6310cfa17f4049801d05691dc60118233040d1da607587b70e3b033c21a82508e171c7404d870a8a0b004419a85050bf10f6e0c98359084d0f5e1ed846d07ad1d8610a8f368ebb003c0028a86832f1234097812d036e06ec13d81970436073401143f187e2) (ReplayFast.packedGroup 6 0x146447c4245898e0912849c3530321423e184830507fa0c2c847509186860c2418283fd0616423c01c888e9fcb3b6c33e8fe4a11f3d3444d83a505a20b225c2c49f170942361fe80d69fef1b1c62044cf82da1f920bac17500450cee7fb88570676068c1af4487890e133a6a5cd4b2117125c6a2508989363a3a843ce5d092e398a842c38b1365420e6b784971ae9420624d8de0a0ff126c759507d893639d20bec48702f93f5e0098fd69ea31a7433f8f50a0f70d0c1bb83fd00993c7e2dc8f1ea0f312746d55077801e2f4283ac49d09322e8a839c49d09323782838cdc7092e3702837cb85092e2dfa7d9c4c51f6527c626289f0a0db057c064506b892e39f2834c49f1cc5419e2878e7e81f303dc07c8090a0cb07fc0c2812ea0c7418c6e184c91cbd418e25e84bb1b7920de6de85e380622d32238c40508e111a66c5831d167d10ae1c581c50ffa20dc08683af0cbe1964318867d0ce6025404982b50a6210ac1aa84688b23178c2f28590a0c31014188864288e311c4773505f8932364282ec49b1ced416e24c8de2a0b3130406d505786921aea377ce03092e37f22aac55b0aaa1bbc0d750558a1e3c1a3fcc1e30ff1414e24f84a11955400e2fb899d0d3a0c2c8018376a0a300d4815504f892e30ba408c3891021413620284b286770d3c2d385ed03120b2c1f5833b05e1412e1b582f0a093125c70446ef8dde1652823c00d208b00d42fe4feb9fd60432821c4971b0d41062888f0a8a8317042a0503f845a00340198ecf16593b86770810c8d770e2c182830906160ff435d503d88e612041ea86f8a077003c23c46bb8d7612ca81cc4971af540de1898b40a06b00342fb5033806e26b2818c4bd0f4940be0178afea05b00bc5c5502b8bee3f6a814ca1b0125409e74e849b1b05409618989369ab3126c5c5485580263562408c8551021408e1c48f42a0430c4c157501f880a21ae2fb8f4d0d2221aa80ec3891301406e01b822d1da140661c98e868d371a6c1dc50178a2e3c5a80ac00f045a3f860198fe0a00b0e2c8028855880a0cbc42a5013863a0aca7f2c3771fca0ada2ddc0330b7540462d685929fcb0ff47f2500f8ade13d4167500d876a3d3241bc38b106d402e01a803115e9402679b8fda833b05fc261819ca00f11e47ed500587162042801c3fd05113dee0ac8f7aa0030cbc13948bf917e0ad27ffc2e30266213c2e8854e9ffb126c6584ffb8936373241bc1c5106d3a8624f8ea086c70d8c39f4ff9898e1aca21ec43d0659153e003854e9fef0d3c0c487430bd93fd601a8936869b001c1a64ff3863a0ada447c4c1111d3d1600380b905c63d1241fc4c5107d3fc62d687b09fdf003c7cb4fed892a39ca7f5c6590ce615ca7f4c311114d3f9e1e785a68bcf125c70a45bb801e16ea1f3c5e707cd3f9618582889fc7122c1e7856a9fc33b8c3294fdf844e06ba7eec661024604327edc38b1e853f6624d8d1c9faf077c1984fd58936375a7e9c49b19493f4624d8cc09ab3077c7684d559aaa125c6ac4fcf85c6001c44d4577872626b22a3c5770a8e0b927e6c497197d05be249848911ea06240b74fcb892e376a7e4c49b1d053f1e1878ebf1dcd3f161e385a69f87126c6e04fc1893635b27dfc39318f10d36171854e867b0d3419e80e69f7b126c65d438f8936399a16fc2df071e0ad217bc67d1db60bdc15b48a7914e0ada7ddcf0d09653ee606c80949f6f17dc7a14fb5879a0d2c1674fb3883e0c1a7a3c3891e8d3ec624d8e729f5f126c6d24fad805e2d7a7d5c49b1c113e9624d8e5c9f3f00d42ba45bb8bfa16ea7cbc31d005a26727cac01313393e3e31482b684cf099c2d24f8b9f1637f27c6c311055d3e0e1888f829f17126c6a84f85874a169a7c1c037055d1fc617187f092c700cc1984837906e0adc33f86330cc2258a7adc00714953d4603282b6827b1f7c09e4f4788f23d0e34e867f1301028e04980a306e9019603283769e7b0e947a64f37801a11e23a3c3bd059904f63a3834502793cd624c8e169e53125c7214f27892e3a9a790c38d06ed3c6e1c9899c9e0307144b6419b9dfa066c2858f209dff0cd417f4efb8932336277ac49919d93bb611681429dbf12547464ed789263a2a769c49917153b1624c8dcc9d8300c44ce42c387120b0a752c49316e9332624c8b5298fb07140d64c3b82b205025f6c4951d3d1bee37d804697d30e2c5f44beb871600bc5f4c2c3143f17dc4774a1d863a267250dc62d0cb11d360e287ba85870b0c15e874c943306241cc479f900e060c1a4879e94130e2c5044a1787160e246644a1587160e246614a1387160e2458f4a0f892634ba505c01113391c461c687108d470c743514a09871231f2503c02d1135018631080609407126c74f49ff893236d24fec00b002a29ca4fbc4a1093236324fac30b1ded27c620f830893bb002c4ee49eb893a3a822ddc6510b75279e25084991ac1278e0978215025527862d78f428f1b12646aa4467871226720bec48902fa119c3c649dd802a29c24edc2010259276624c8dee93a3071404946ef8cc21bba4e6c2d90961272624c8e32938f0e2c15a49c387263a92122c245029526fe24c8d049377126468e49b7893229ea314c6290cf126ce00380b905c6213c2e8802a833712242eb819b1df926b642780070cb526a6184830507fa0c2c241499f802a)))) (q (q (q (ReplayFast.packedGroup 6 0xc2401c83fd11161f7c470800501fa040479e80b0895f029c07e81010b42432a102c38b1339029e3f1810301fa18ac3cd8205095e029c07e909f01be1fd2053c0fd0202029c10284af0bea1c7c007800911091c7e10284af0bea081438f881b093e28122fac03907fa257446e88891e99015608180fd01fe01542fa872f0f7200ec3bb472f80a6015c3cc462b840a11cc07e80ff08f618ac7a584208c57081407e909f01be12bc3fa45a18b4202c2102c1650c5608144c8462b883e112a2d0c16501be0f2c86d899286e711ec2428325132e0414459896f07fa03f407f80cf0ede089c2ce85a10baa18ac4d0420582ca25bc1fe899711660c4c763868d1db211ec2428325020a03f407f8839019e43443b783a5044e16742d0899b06e617544d189a1092a13b20b2c72f02ca037c07e8101040a02bc10089d4840b05940d382a101fa0a4c080820501611cbe0b280fd020202c41e587fe853b040c07f829d0f021cbc01d87c88fff126424e8a108fc703f407f80d08b430a6c14985a104951e86767810c840b02bc1e582048ecf3d342fe83fd0cbe3f7c416416582ca0ae43ff87e302ca0ae43d080fd020202bc05883a503aa1d9a40dc3fd00723d323ffc48108e603f40808f1c82cb1ffc0ea81648fff03f408080ae82cb059407e8101014e1d9e07e80ff019e1d9c0684165939e05944fd444b81fa03fc14d829308951c961898f1a8e3f03f408089b48e1f0c5c76482fa8c9727bc4878f1b135d015608180fd0c96015438780410e2e017438f470f820603f407f870f00ba1c3202ac0fd01fe00fc02a803d0ed5192e392803d0c951c9608180ff0e4a010438947c38a361f0a0a3c517219d04160a3810512c21f0e28c851721a9059607e8101079e02c2082c165028e146c0fc812d020a23e20a3c165218e051a224c997121e07144f7414782ca051c257844912d240f2224c165028e12bc22487ff127911260a38165095e25a4240847307b212141a888930892127445044498892127448d4449921a1f0c05c88731db2112426b88f711d6075440d816911e524361d983b71409224e44988e513be24344e780b9076a1122870c8990172243a4b4c1470a42258614d82a512c119064b4877d1355051e3b780fd01fe0a4c06780d1022a051c32050df820e04b286ec49d1279436e24e89a493f7281424b89fa93ab277c24b89d4a1b30bd47a650d78c2603d2401c4a1125905960b28802a19b146c46949b583f602ba4b4c77d136a0b6c4464779848e1074416476fa1a24352325c0fd01fe1de4029876e8b3f192c322812483171474867416585360a940c581650cee14842cf496182ca19de25b8f988317434414990cd0092062c24282a521aa12fc4b08f2f0bae124c33b4961a1ae25a424b8960a1af126c24f8a10a19b434486a84bf219a434c28b88dd093e23da86ac473053611ec149824b084220b2869c10301fa0d3c037459f88e603f407f847b01a210842cf90cea1a303f407f829b0526082c22550cf89723e62866c29b054a3e640b250cb88e603f407f847b01a2033c1248420a1930ecc7a645a38a2e168a44ec30101a12226002800f11111df63be889d05b22752863c10301fa43160c4806c92d7002c4b5459f88e603f407f847b0842167c06750c3806e43067648f908c83167c24745739db61a3c32040c3909e030c2b950bf8a3606da85ec137025942ee423812f050a008a0cac1cf092a065285cc313114d42de316809287df0fbc787440f8b8e1734207843911d116062c082f907e60e0285ac1790256068c3a150b384ba15be2e386f1072e172a1a5c4fb0696177a2b4c21d21310fbe1f783f50701087e28d85690ade0fb410f46018342021a18ac3e90872039a11ac2350629102630086a5081142c61b283248333066427f444188821732857c4bb1ea142b61308250a053098430a4397872e425a781c02f01e925c61c681c520520432357c1770d5d0916109824512e23c0a855c1870e41065e0fc8196a15314540dc418d8eaa0632853c3931ffd060629084d710e6075431781b7037a024a0bac18102e942964be88e98a420e0a1e8c8e907a118d625e8634a147124c27450a1839e125408c509f879607ec05a456f8a3607e42b749f987ae357c6b2838d18bd0f5e1eb89f918c90f5e1c9838b1b090f561eb83d507d60b2a84ec0cf050206ea84dc15d0396052c24681b8a13314840db50978a260e0a049c0b901250efe1df9091818e02ba1e8c3e907a1168e25f85a2a11f10bc1f4845301cd41ee018831305f9086610982190a7d3f963308095035a3efe06c822701a93b7622c80d49a8b34fc4d4c4991a89216e1c48fbe8eff188c3bf442b845a3b7209ec3891ea1019624d84a10982077c0098fe5027a216c1c4849f085617dc4ce869d00c910ae2158389006626a41a48bba90b73f9409e81df0026216c7eb85fd10aa06f4323822d1fda127c7fb8c23069227c473f80db1d013fde0b685bb024a053c098811890b73f94019813d093e308c1a486bb19561b1c654413d8686216c1a18013211e04f408d80331fee235a801c7e9087e0cb27f2d0911b82127c0ef8013023641ec1c48fe52006197c0d78227100e21bc0168b7ea0f73fb473990551ce9216e1c4907b0d2a3af442d82b6a123004c84848b7863a22da3cfc4c10f3d0df6262837ca12b) (ReplayFast.packedGroup 6 0x120424282e90c820a72173c5b9089200bc05e805911ca005423f88e50902121447682e705ae0a722dcc449017a040c07e88210fbe00bc08180fd028619442fe90c5013d112605e8449114616e445c90c70f5d16e608180fd0fbe22f4225c7e300de01b41fe832f02ce3ba2224c0591e6e022c225844888ff053c2bc444b89820c141a188b908961274866444b806601642608881091e229424a88c70aee2342224c691006622f438f82ff065e0cd43ee88b8873b3cdc02c420386263b1a05ec2270f21029e2608304813f0164009801512a9022e07e80ff0116089c067408b817a112c04587e30072027c2fa8059132e040c07e885512b211fc473800d0bfa197c59681ad13e6112481889ed117a0c74870871a813f112c05e87e300720ff402c810301fa029c04f890709661a742fb8013001a252423f88e0813f432c02c87f900ca132424082a1020603f414d847b054a0a4c1cd809f11fe246c23f88d9001a1b1c48b80a58bee04f204fc05901fa0404259838b0d3a19842fb81af013e02943a540a78896432c3f180591336132401c810301fa21544ae847f11d600342fe865f165a06b45028911038a1b1c500408b81fa03fc1ce844b0d620bcc05e8059020603f40538311011622cc42a81af1156197c23f85fd001a228a045c44b00b20a6c23d88b3119a078c46990310b92022a053c10301fa029c23f82030e2616e42fe865f035a228c02c80fd01fe1c6c04d876d01122292389c10301fa1c4a38dc10102061c1407e874900a605fc3a946b1889602f435881d5020603f41898713814e11fc02c8713001a3b441014713820603f423f805911c206bc32f870790c62212358c103089603f405e8313014e1e4402c80ff0e261c1c04d87190eda00ec35887928e0f040c07f81010e8a1c1401d87510d63051409745b980b203f408086b08407016438388e1206a1a42053c0a705420a4c10185b900b2252438380131d911c4e02c80fd02021e5c3ab80990bf21a2c383c71f05f916e602c80fd020216e438f82fd0d2217dc358c09f014a1d22315c3fd01a116e602c80fd020206bc3cb87570cbe168604c85fc817b01644c880bd129e11cc3c8822710a911ce07e80ff073b00e406840bd889605fc05e89af0206112c07e847f11c600d44e28991014e11cc150847b05260e7409781d5040e168421089b1105a101411385731f35168602c800d006a0f1c3f182cf07fa0cbc775439d80b2040c22580fd08fe238c00680bd135e00d44d583350fc60ff477540bd88960a241fe880b08361f8401c8343017904463bf85f8817b0164471800d136243244d5405d9ed61ad202cc0a700b224bc05e8929062622a202cc0a7115202f4494831d1272016449d805d125a20ec86e405d817a0c2c05388a912520d0c02e40bd814e02f449784c1014e22a408888db073a20d4443439d814e016449d814f092a036c1ce80a71152248c0ac8939014e016449d86771f021454225439d8c3e05fc1ce44af82fe187a1cec0a7100224f2194c0110bf9044608180fd218a029c05e892f0fbe12ba05ec39d06520bcc0888105014e248c08180fd090a11ec46d832501790e7619480a70222248c01b810301fa0e7441683fd1d8e1a443018821027d0e7608180fd044e1e1c3024329814e22a4194811112460bcc08280591276121423d81591272125425c85b9064a13b2194c0fd01fe034408882f3014e248c01b80fd01fe0ff476386910c06033c0538059127611cc23d84210a26248c1138141014e22a405381590cee24e20d9c0fd01fe059612480ce82231c7c179811102ca029c02c893b05fa1a347668329208206ca194c0a700b2125449d41b385e6029c02c893b08e60a8423d82930986036c49e848f0a2a144c49282070842100c4168a0d123d044686980a7020603f423f84ae8117121423d83250c69016605388a9014e016446d88fb01161f7c08881b30fc617d41fe803910e224c20d9c0a70e450446053892d0016221a045c0a711f6149414d85a10542074c240810301fe121423d892f12520e8c192839306261ccc3c2803b095204143e6405d814e0c4c18e892f1ef224e202cc0a711f601641c681111261016605385250542168414d81d3011618ac0168481020603f423d84a90222248c498839d0e36016402e85f70bfa1a74328837703ca0ff449c882d036619da088c5250536168415081d30a4218ac0538103090a11ec2fa8779125e25042e4867712720ca418b85af0e6d022e045852508f612041d1408b8b42044431580a7020603fc08088fb0d621c4c383808b0e751ac6315810301fa03fc242847b0e5e1ac439380410e662274192472f8c56040c07f86b10e291c8e1c989288c57029c39145a1814e22a405388fb0d621494240847b0746168431588db0e4701e4443462b8d62029c2928481090a11ec47d83a30c561cbc19285f50e451cbe07f81010fe61e14044875a8e4718ac05389290d6224c4241871f87fa1f8a315c0a7125218ac1858313063a24bc49c84bb0e451ac60538929072623ea315c0a7115117d620d87e28b43040c07f81010e561c540448708895f200c48f43098a2e15aa0b2c0a711b600d449740df80621ac2014d0d70051029e06f84a9014d037e0b280df132603f4080849d094226943e9894881bf12bc1a1816501be266c05384af0992)) (q (ReplayFast.packedGroup 6 0x13e61098865099a140400f43618bae12fc77e84f90a163cea13bc2770df101d6036836100e912ae255852e84fb034413e80d48b430e1c7ba456d87fa229a176c3fd1e2108fe7ba841d0192092417680d482e7052c0a4823f046e05ca272c4e50b49154e1e78201016608942b544fb85ae0b8c56044858916106c242838489ef39dc24b8e8082e705cc01144a9895234841e48e6289530f1c1e58d0e890b122c244841b053a0e0a0b2c48b02ca0e12240c41907050d4e0dc8795003d091628f8f55048a0e820d1c1a3042a008a19bc35321261a4c19b447b850e177a0f0c1e106610bbe12e8022834b0f6c1778342833306940cc44739c5e08b46d7427d84fa03c21a1c35906850f1628c83c50709113e0978285043602bc7b180b4889b146c409444b869e01c21b0c3610c0111262248aa115460b5c55444498bd60b6c1718de887a333fc68982e314e90ea64908d668747126c70d439d90b636cc1c68c7286fb28246db43739936285c65e4343832601fa14cc299053e074a19ec55302190c5622a82ce81e702c405a83f501e5040e84f83cb02060334433430581a2096c1254301806e00bc59d42e9859e0b3409786f907ee13dc2b642e78a2e12fc2d542a5837606dc4b28257004505d62458eb70792059201cc03902e90a8601c8314853b00e41e842458072091214dc039211d063601c818c832f00e40cb4293807242ea0cec03903390a2e01c833c84eb00e41be42178072223a105c0390ee1070601c8754803f00e400f41b3807207020d4c0390351039e01c80e6804700e4011416580720b3c22a87f70702259c46a4105880a152a081c1fb1e7104060778f7281ff03ac31b80fd816203ce10b80c681d317dc3488efe8177146478340a78bee1a04162409f878e3d7a04cc3351ea5022e20282fc80b3049c27d405589821a7a01cc0fd01fe034402a80990602040c07e806f0072022c1858481090a0164178889b05961df204ec4050fdd016604f805881330154242847b0649022e38f808b13620154242847b0bea0c92045c47b090a0154192805901fa03fc06880390602026404588e2813311ec2428055064a01643ef809b1355022e0068f4d074a0ecc16789aa80ab022c7d9808b00aa03f407f8f4a80ab015445a89af013201544c8808b00b20a84081829b0202223448480b901d20c5c4dc80bb137a074c0e2874f007e1c0a04cc08b0132041202ac08b1f66015204dc3b3002a3d3202ac08b0132015415080fd01fe0a6c1528293115e1ea4452809b118216d404e85f70d3a18ac1bb409d80b2001c440409b81fe022c07e820a80ab11cc045858500b21204079847b00aa0c4c18e8319063621ec48789ed013204140538165017617dc1d189ef0d3a3dd41c989e506ea12cc22683a90811026607e80ff0416432a02ac08b00b201543d5810501d2059404c809d013617dc34887ab01fa03fc1058f4b03661d9c1b980d083671f54197897f1f2227920b2c275051503a607f8101053a1d1202ac08b01d205940d9890f00b200340828903073a1a4402a416580b2022c074800d1e3617dc3488165020a0b9c05d898900aa192a173c10500b200342fc864d0006185c173897b13da056409f886d00a60a2a173c10500b200342fb869105ce261402acf911d8e0cbc1fe8055105a059c1138fa685cf016400685f70cfe3b9c2ba870f11360e1c197833505a23dd416589ce82cb06cc04540e981fa03fc46c816511ce016408288df01d2001c442429d820604043a8803b0e0903a62fb8f1b0d2223cc76380bb07fa23c44168159044e03a213ac10301fa03fc13a876d00761c6213ac10301fa03fc020803f0e1902f6189899c8177124478f40a780b2001c44c409f800e0034442408b813e029c04584a9115d027e04580a7017a12a44bd80bb06261e9c3f183fd05fa1a4413a90d3218e027c2fb4275814e02f404584a912f602ec18987a705fa1a4402c903511bd02f6053808b00b203f407f84a90bea25fc06883fd00721304396830511be0d0c00690c912ed02ee053808b095225ca053c0a7116a029c05e810301fa02ec4d782750896238a13ac0a7017626bc045802f138a04ec02c800d04ea1f0c29089c1136210148064275814e02f413a428b820603f407f87930ed600f438b427580b20034017857902b219dc4dc40bb80b2029c04580bd1056238c006802f1f4e059c174834313560164006802f0bf219340a0849d02b227044dc851b0ced029e05e808b020603f4224802f014e0a7405d88e700da059c0a18651113200bc4318058817704ec082802f062603a405d8f910b721a4417386031da902ee189802f020603f419780bb0fc601cc1fe81671dca080a05dc02f00b202ec0a187070ca103a602c80fd020205043a887930b42194205dc87900b2040c07e80f3020205440aa88d901d200ec38280bb0e3103a602c80fd01e603fc080876d0e8a02ee13a844f01d202ec14545b9820603fc39887cb00761e0a173c13b020a040c07e832f0c0a0564036829b08f623c425b85b8853b029c09d8105089200bc05e8059001a0b9c0b38055065e0a7418990c0853b04ec0828481090a22644f482f105c60a72173c02f00b200347d340a785ce029a174c02f00b2003423f805485cf02f4224802f00b20d0c173800d08fe0ba22dcc4930cee13b428a85c885d3) (ReplayFast.packedGroup 6 0x125c5bb4175891612247cc416f892e2eb2000c48b09123e643f38a35000200140058b0502de2e02000c11b00020d2c0be87f5171a00dc0ba810f0ce105d623087f880033a9400087ff0cbe17f40ba8b97090a2e343f7849b0fb505d6330865f0ff212241c4813d05ee2e32000c7ff00022c140ba87e78fce2d020bac16f1702002c51a40018002197c3fc8329001a2e040ba8b970eaa3a923ffc7f9035a071458e47f9892a2e9a3fac48b0912089c1168bab1f66107c3f4843d0b510d2e1a58495174e1f6c75287f5172e12641c48b811e8618cc51a8b1d038a024a3fac7f5006a12145c647f59d4a1f6c51a82e3092a2e9c0018ebd09622c721a5cb2f0fb60d2c3ed849b1682125424585531752125c3ed47ef806e00d40be47e789362e7a230c7a11639103e3dc849717510d2e24c8b8082eb2cbc0ba8b8084c7147c25f85a8846b103c1318234854f091c3668fb3083e01fc06a41a3854e11820bcc489004642d40bc812b03460d2a230c461059d1f8e474885d205203523f0c22f01a91f7e59f849f17451f760fd822482cb0f1c0b244dd8912060c0a484dd09f91f6e24584891f322e7a0becb41160a05f45aa42ad858a0ab447747d989121f561c58f508fa707dc15247cb8bf217dc34584878cfe19d2177c3b50d9506ee0dd81b684f709ec17743999cce0e6411384871f810e665608e251cce124c7348489092e126c7368d6d090e1f2c40381891b7e0e6411685d71cdd121e5608e25092639a473387d31b7e121c3e547d39c4a124c7348e670fa617b40ea8b7d02b23e1a3e9cac10f9730840028b7d09f60fca3e1c4951eb91efe17185ee8f7b124c73847bb8916122475d47b983f20a96423848b054a086c0db47af8b7e13a2164c2d1065e0b223c8c31702b220d22b9c441018114b601b852b880a15cc328865f00ba1e42294c03700663012293c5270a521f6429687e68a5314ac29487da8a4f1efc3de85270f751bfe009800f17a51a167ad8bd68883088437f4225879e3f8c11280b284d309a4220457199d21014679408f871a1a1448a83a50ae2023c3d947ab839a04b23d4c4971c591e9e24b8db88337214c1a7819a8f37124c714478f8f1e3c823ccc4971be91e5e43a86b48147003401984790bf60cc434e862f01451e56439862f01251e4e24d8db48f2300dc776440d881a039a1f9c31d140d0dae29f854507e63dda0ddc36b03750efe1df80b48edb08b4387c5af04bd167e01883131f9d11be003870e842b14943b64213801e167a104c2150411081e109820687df14841f7410188de040210fc1f9043d04e614781388f0f08ec84e418d84f60632027c357009d120628e84808f0700dc09f42318462426a378c25d0de1172628c85c88ad310c42b44781806e3baa387c0b90e1d0f4e0178a1c85370f4c14d477f893a359a3bec3170062101476547798942127c6e3477785b20b5c0d24771863a094a3b7c4a11951133e0ef84ce877b0ef4073476d8e4e0e341c98dec8d431a94350476b89362d123b3cc31182e0c4c58247659aea12646c7475b99be1d5e24b8cd88d3700dc0a044cf8066133a2f9c69b0be51c6e23a847d06491a060ac889684bf227c0d6414da12a07e438d40398986084c0d8825f007205321a9c2431f120d4c0a545b583f6146c2da848e858b17dc3408691058a23ba0e6c1ff03e2008a0e4c1c9039a008a3aac67d1db640723a9c51907091d3e77d8cd28e970c44344474984920b9a3a2c3130d111cf606f831700f21a1c30b886c889f090c0da434183ee211c22780228673002c2fe427d88361344181848d06820ce41c1838504fa0fa421d80e68e7714644094737862e225a398c73118b234241c58d288e631cbc62a83931a051cbe1c68389189d032e06680cb04d50086417876500421cf2394c0d901a50e762508e2685330a6408c437d873a0df46ec47279912323c1c48c828e47126c5a946f18b3a1bc203fc2610c39013e00d818f009e01fa390c52103ee1c6c0db43d388de11f41e9471fa1321c6e1b5886080fb104c237846b0e5201f4181471994de003451f471782d23ddc0ca436b84ae2594423821b00450d761ae836b00dd1c4e2d68ed91d9a12fc28b85d70b4616941fe82270d6e0dda29cc48b0ad614e40db406b88c601ac4ab470fa1ae009a12dcf490f6e096c128470d883620ca1e2c41507891c1e05982a30ad51c162fb90228b3f05b42cf8652885710142154703892e28da358c84700451a4e0c287208c97125c5644641893a2b9a315c2790502033a302c18707320a0c09746018932292a2facac9092e2b0a11ec851047a0a460ee88f500450a1e18884050d1108261048135004504e614881f50271081e103828d03a508a64288287045205e42f5c2330045177e6e98457892e37321b8cc17183603ec6084229850e21440bc802303961b34143885102f2008c0e5880f050e21440bc80230396122c28d82290bbe115c1b8812703690dc642881790046072c08c826501a5007e0e3801e80c300b4002807900c203d2162c2c506e20bfa2e4c3c70b730e1422ac381059e1fdc22a842f07e2039a2dac48d201d15a622a835b01cd153e168854e87eb06ac50d809287df0fbc1fa895b0ad116ae24c8b3e8b1b0c740ac84da89f306e427c81ba8a17035c068825b0c39140618e858c88970d3c22582950e85))) (q (q (ReplayFast.packedGroup 6 0x3f3c52847d788061f1c28e90cf1ec2310c25f860501f60e9c5fd47c78a3a433c3d6c7c7187d100e41680350a3a433c7b084bf1f5218141d384030f5a125c68588170f951eb601a851d001a411c2fb87cb0bf219443488619092e36e45bb873381be0c5c0f2805710d9100e28e90cf1ec21eb401a800d0e661f5a1d3c403074e209a40cc00d103120b601a851d219e3d847d4882d110a341440c87ca910b00d428e800d0f96392c07d823f1b6920b601a8e471a5e003439947c7892e311a3d6c4971a6d1cce7ba8387017a000229dc5c90a75059628c81651e0d14ee3ac853b0e6625144c58497033a2ffc4428a51000e2f743e38f4105a20cbc60d883106262c223d3c497102d1cce29d875918121ccc3e38f41033a0b441978bfb182a20c41898b028e6731143428885033a2fea29dc7a7000a14ec3998ab48a771e9c3d68005001a125c40b87c71e820b44197853b062628da3d6c005001a29ec3e38f4105a20cbc29d831314651e9e3d687a70f331e646f747a78f5a1d64416819d0f4e125c72c47a7910a1e9a416c7ad0eb2067472688851b691eb63ac80350f5a20b449b8313092e2da2416c7ad006a24dc1898b628f5b00d43d689370626125c5d88885033a2d5a3d6c035126e0c4c5d28885033a2d4a3acc5c911ae17243ac8005151a20b4006849719be1f1c7a082d1065e098c29dc53b05651d663ac87ad105b125c6b347dd8b5e0c5c26a47ad9ac21d6601a893704c70c4c33842358dbe1074123823504c50b26348867f05f60b24159454783f21d621f2c3e50a8d1c960188724804b001c012431588a60c52217c4a111450dee217882c844b08943ee429b86f60a6a1d0c3131d810526261814886a72fec0068cec80730e8401c87ac84ff1eb41a9827f1f1106061c9818092132f3c5dc84d71485241e6828ab509ae32623cbc1671d9a1e5a40bca81000a2f72406c81714e50e5e208839686d30da4520800d14e10da60028007179905261a7885303062034038814906d220222d8c51f0b61009605c802486bb0d743fa4903806e00c45a945cd89361732393c727042a0e2c70948ff806223b247dcf490876096a47ccf2f1a3123de00488f3806240923fac0eb0fe923c621b839a84c3091c36680eb0ed209847a548ed8bee1a4418989a720f50ec61d883b31a1523ae55b80fb1575239e004801314ed23962508fa491c7128458a48e1806a00b45b748df89422bf246ec0091491236e072908c91b31c7406b46a7897e175c35382e691ab12846fe48d3862625e2133c4bf0a2e175c133843291a33e4475f82b6919b2f5c24b8bdc918f03cc1c047a98f52389a2e6c49f1a6510ce2eb8517097e0b9c2d284330b99230624f9080917b126c24f8e1a9173126c573463d893e18f245ac49f211116c62d881b891671e9c6da48af893638ca455cb1f1f022c72454c38b071232d2446c5f711191c2e0098f1a871f12841c744e389c6168a1b0c72d06920d8222ec45d0e15229e24d8b7e914b002452248a3893e41f2450c49f1c59227e24d8e268c3f060c30f489d800e21aa44cc01111271014775488f897e175c50c488d8d2241ea445c2d905892226002803510d5221e1c5884e8a0b0c4c2824885845a00dc80d88819ed63e9a43dc1d5066121e676c88728d330e2c23845b5806e1a6479f419b83363c1229cc19b1e5d08961e781fb0a7216d20f9c3cf0c7208941d581f31e550b0e1c482c290eb00242ba48698a2a3e82222c31101310cde26c8445066d0a2e14582cc90cb00dc3e54861871a07147f54759825e146c114875890b721440e090a08f7342dc34a4197832e1a7e3dc869e9097146c0fc81ba8fbb0f3c3ee85b48127024c317862d0cf61a5480e48399dc212c232dc65b109d1c06380809285170a2c16545b98a4211561e484551d6d0f1e1e385b88273073c24a851502d20dac09c81f7041209740dc443d860e1fa421e4781806e1e044348f4c905b0dec4c7482b845a25b2182c30501ad208612b824a85170eec145476b8ed635723e0c7c10bf50a7628c8383053a1d4a40dc2fd10173c3479f432186421342181c25d109509f620d84d106063ae413e45b98a4216e2401c1c50ed903f607e80b490033ee406a437f886210dc1bf41a1834219ba3ffcca7195a16bc65443f5838a077c1fa43cd82fe04a2190c48d0705076619080e703b20c0a13ec34504f90ef61e683bc8ff32b3403c8c2c8feb3dc4313456d85560f2c1c3856d0ea5121e34884868fdf00b45a947cf82b2104a38ac31d0e29104e18e84128c5300cc3e744138c520aca206c40d0936410a206cea11b010c86209840c863f0c8418f80e6899f08b426747e786ca0cb23efc49b19311f6e24b8a8c8faf125c72846fb8df60aca3c2c4971c791cce24b8aba86e70dcc3998e3f071a393a399c38b13851c5648581e48c7b126c725457b893638f22b3c6510c92186c35c8045034a13622abc135026e008a26dc31109b51556202822d0aaa08b420287d70aae18f2161c2c3143d00ee01d8715007e1e1201dc03b00821cca27ac2cf092a143c06d84f50ace15ec37c476b9ad210146af46718ce21f7a207c40f09422e12207cb45093a2ce20bacb57092e2d4a000c7db02ea00042078b648ce3125c3b54461892e2e42207c49b081e2d021a5c389076a1d020bec17d16e50bde24c8b7282fb) (ReplayFast.packedGroup 6 0x684095490d8926070427540d781ae044c06848db838a1e52461c38d13a104460028110853f10d421041c9851e072214ec41b0539072614f81eb03911f460188eea8be311d42368420822300b4088445b91d217c4433407d88360e0c1c283e907b2116c03e478991f60e0a190c41b01d6142c47d8320839307243c447a589761e922b4cfb3083e142a1b3c3670ad21f42460c3cb0ea50a6e14d83d908be0342383c51904020f2c383463783ee03ac31b85871ec921e643c871091730c5c8614885805e3b8c4184797845a050c3cb85fa906300bc61d4639805e3b8c0f241fb83f618da1e7ccc3198e3e0466042778c720f3c1008276902f28ec0068a528fef290c006880c8fcb00c401b8b0e8fb70e2481040bf817e164a3d1c40511111e1601a88c28eb700c401b8a288eaf0014822471f892e2b7a139c2730c711a0e02e8b9910762e6a2e6cf811d4517265cc8f8117390186018800500c2236c77545b990762b7a2bbc05d1a5a3e04694454f80ba2b747c08ae0899f03ac03a42c98676304a139c2c904e5102601a803115f10eb61d6840889530e2c4c1447b87164082230c40520f5115e018840506260594791810487ab003479b904700061a4432886170e6501be02e87d1059e01bc07783d488ab00d40188b00888f048c09087e48793243c74b43c788c22e2a1e1ccb7092e32c21ddcef70ca109f624d8c4484c7349424b8d2a83bf1e147214133845a31f202ec1330792169c02e4181918a40da099c05d1f8a01740a48263030201741dd813304fa077c1e18ad51d1e348474b90a7196d0f0e1e18a81166200243e343c3878e2e8c51b8b21214e2eb2099cdb91a16392c5bb8c9d1576004c0998f030c26153c42943bb84fa060402e833b07750e9e0098724868b0e9c1a28dd28777359c6c78d7f19be2a4c2cf8b448747126c6624345806e00c45ab4181893e01740a48180837700dc0188b3283030e8c02e81df0a4206ec1a2826304fa33540ec818084fb09f402e41d9860235020c0c1df0302219c223841b070e1c7c6bd418183be0e940ec8180868b01740ef852103760e8c179826321160c041a2426383be1f5c131418198c62a240c08d7c868b1d5c1a287c7000e1f6a1a2ca27167e2c342bb8b4284fb0d143d181d987860eec0ef852100ba0d1413e81d9083611dc47443f9806e00c45a541bb90a206ec357820b03ea205a1e3c0130f8d0e8e1e389268517085c6d841df80ba05240ef83c71aaa0e8c1e381df093e35520efc1df0b9a077c1458455042e0fe20efc28b08aa01742d383c30776214c10b834f078e1d6c0ef8d7f1b1e359c22b8d9520960bc4038850708f61a0a22bc03706223f3c54941df83c6125c0ef43f9880608b422b41df9b2235ec0ef8a8c851711541e386e307f20a2c11385cd042e115e42a803711690fe602e885305a2085c3ad8f7505160e1c11383f9165a197c33e82b5124111561e388c11a950a2e7af841d1eea035421d897c84fb0e5c02e841b04fa0a2c78c909687f3359c6c78d7f20662a4a1e3c33b00b90e9e01b802f1721077e003901a82cb0c4c761907a81631104787405d842e01740ef80b10b9230ca058c05d1229027e63b81c51ba101760ef809f00ba02c428c84551fb102c648d805c813f077c02e809f02ca22d204fc05d013e0f1c48d409f813e01740ef8fab1ff6133c486409f80ba077c04f88b480bb077c22b805d0b9235fa02ec5c900ba14842dc81e880bb0e9c2e481df08ae06746e98e9b057201742548d21059a0b3c1978ad50df20fe405880e500c22e4202ece0d15aa0034019822d10c63e9c32f805c874f115c0ef851d013e12fc8678f611afe38e47478d210c0a1fdc1d38dd315aa00cc2d089ac8e3f26b4544445783be115c81c85210b7215240f4c1e90e3d1fde428829088af077c442903908ae077c41883c91e820b343fb832f05e20fe405880e5092e2b3c0308b8a88af077c824819d03be244481f8456910b245c0ef8f610a3a433c25f85490c0a0e9c418800d11723dd41c38885092e2e2c1e98e8a9237077c45a491783be40e248ac1df209d177e10b85de9223125c748490f892e3a32486c49b1d21242e71c88b9892e38ca451c519091d22166d88b4f1f2e373a418c4971a3920b607880ad051a0a4a39bc49f11711c7660d84971829100e24f907e87f72bbc24b8ae885930cbc168883084c7148433b826283bf172420183fb0b92077a131c169039e12541b590b310b9077e201863d03be00d4201800f093e126c29086770f963aaa0efc5c903be100c31e8035001e17dc08d85cd0792098c16446478936127c75541df8b92100c45e8035001e077c82286470e6e1c742498fd7037a20b238ec737001e41143238035110a122c24d871c910b3f5c0de81df105b20b44604737806a215411384c30e6e057c0a54737893e221400780350986127c42a82270bf2186408d814b029e126c338873715cd221624d8eaa905b003c7fb471d806a003c24f8eab0f96392a26dc5af09b511965e184d7149908c6121846504621c723acc031006a00dc57b4403880614843ac81bb0b9216e40f44827806a00dc5f941e983d207d447a820b102f008c0e581b88faf148486782348f8f148447f453b830e155a201c5c90eb214ec20187c70fae14748678f61097e18141d3849717ba306c5ff8311006e)) (q (ReplayFast.packedGroup 6 0x1cc04b81030432148402e811b093e2bbc2078a9313d630a40b68b9084331e24075837b118d033602e8e2b16622e9c73040738a42376430a83870ade128402e8e250e1605a424a81cf072e1fb41ca885d0ca608641b585610abe1e1c43f886700461054066807301cd194e42e82270a420174329849b0ca2305c713470b80ba126c6d48e271fda1c2c6524e259c46328455f8d0f1ffe397270dc5210ced2e9e47687cb174d01ce19f80729bb3072c4074199870e1ec2039c17b033201ca6dcc8e912be116a6dbd0a510cd36a6250849b00ba10bc6528e731c4e1134385ce7100ba10bc250849b11ca040c01b83110e16344a672cead0e763aca195c6e314fd078602e8c731b6e36a41be81c500063f5c19881e10c5a33940ea8db913a202dc195498b801207144b68227131504ce02e80090bfa197c099885310d6017400485fd0cbe04cc2fb869d10a6101464f8e571f0a1eca6d6cf2f1d2d262e00480030c5a28041c6898a8feb14641e588c686cf0d24396883306ce1fd26d4c3f91b6123c62028f2090a738dc71d8c95045a3c02099ce451c8204cc64b434f80ba0d3c37ec8530b4e075c08086fc901700dc7d645919c0a37ec6ff877d1bf112d60f2831701be059c25a886c8803144478b435d863a0812158c31303b70e2c4058a7083af03ac429834f06b9070e02e8ea71f023aa208ec71b11e100a6004802f0bee1a74259838b06ea110c001862d01f219fc2fe86ed0cbe08b435a8029080206b42bc859103b6075c16e82e103860544306403f9902118463b402b842e31d2014c02f045a25b401785fd0cbe3c0c309822d0d6a3e9c2bc811d005600a4046803f056136566668cb5062629c2695c2d71a5535fe26088a293f727ec5364d7d80ba1cec5774d378942017469b8dbc9a9700dc0178b6e966300dc5984d4180ba02ec2174d3b80ba346439d8d149a6f128402e8779169a34ce28c88fe8a9b00d40188b08846f057411b854c9a5f005c0098cf69a5b085c7134d2b85b22a72690c01700122afa684c49b174122666d68da11132368c5a48cf3880a281a570c03715c2111e01b822d088e08b401b901b023e3e9a570c3131cde24dc0048ae099e33edc5c34ce99c76405460845d185c61efc2e8866c99bf059c38a42ed8cfa1a3c1764c7d9e5e395261dc4190a3a017441f90cf0f7610ba5d1c05d0a3a2fdc44f849b0f7a2dfc5d18dc0982f1a3c33e805d16fe0bb46e04bf780ba23925d1c0371722121c09085f6972300dc0f28603090d0bb618982ed04052e1610b8dfc96cb0e2400480bc873b126c1ce48dd801e23724d3c311062600024d1c03500622c0a470c2f311c2269a021c227008514e60a3853884cf33a40198bd2828b0514133437987620de24c4c9891345165e25f85dd0b2e07042744b579e5e22f25a2c037005e2e22598c02f171d2cbe0048aca95ff005c009907695f7415445a4af7801e002452348a5801e2292577c4a120d12a4e24f84a11cf1268e3ac89a317ed29c62028ec694df2ba45d28eb320020442437c21710dd29b6116883094a700c419c48a5802e2292514c0090ef9287e2508fc29437128482e4a178936284610b8dcc941b085c6d048b5916a085c2174a09893e128474048d589362352272c4bf09c9281e01890b88a8f21442a347bf800a1efa411c05d10452816839907086cf11f41b3445b80ba116a0ecc1bb03b12626019898892df00544b7445388a61082272c5170bae3cbc272826691b70e3446d45b1848e16c2500c9350d3a3c824fdcef10dad1d261fe874893e7023c797427f8a3609fa18fc347063d14d679784bf083212043dd85350b4527be5c08001102527b629089a493d70174716810319fd27a628384f30e7d279624e8d3a93bf12746f0492f861624ba4a5cedd12952756019802d16ad1fbe01987ee939f2c2424b8b02938b3114342901f185d270e22c80f08f77175c28e87bb07050ab619a8035002211e415649c1893a126472549bd8a3226924dcc31d15fd26d611c82e6855b0ab486149b1893239324d7c73b125526ae7978ae69133368c1c48da8858b0cd401a8898857f002c16c82c512d60afc86c49a780622bea4d2c48501c511fe113847e8923124428880e2934700b45a747bb8b4610e43dd49a1880a3ac24cdc1670085265e24c8c2e93272b5c16c8e3a8e53002c51e42f595d20b64726404387fa0014001861701ea188403c811100be0bd407287290085220644086b493230364068498f80661e5a4c5c3fd100120ae019882a931300dc817497d800a00b44be43d580660f524c2c005027925fe1898e28827b11e409e465b800a196a2e9c5170ba525f603c802892f707141c680a292ef125c56a4973898a107c7d9900301a925be0068007148925a648f8d1892b312744ac4967800e2afa4b0c0eb019d257625d87c4922b2454843495ba0f2367a4acc4991d5525563f28c76929f002c53e49498dde250624e84991c3524f624e8de692770c444b54939893227aa498c31300620412497ca970c0e3702496ce770c0e2b2a494c0150bf12496116888491370c74017889a8f2f17e432687968153001c05c80a892472a840038cf4924329b4736491f892e344a48dc49d19e1245e24e8a80922b127424c8e8e9223126472341a1869206240d0872c8c3b187406a490f85ae0b6456741a180e2) (ReplayFast.packedGroup 6 0x28e45d5887516f1084e2508213088e2b847224213888e2e72106c4a10096004c405820d154a2d7c7038c871bd6382c004835c841b004c0fd82031922320c64782871919080e00981eb040638846fb82152041080e00982b110fe37ca0fdc0131c2638445538ded042a160a0f5cb6116d62d9c4088b5a809707ec0258e651cb62dec6508abf0052388a00bc4a100ba07ac00b8d371b5d07ae02e84a1002607ac101804b1cca397c5bd8d211249012e106804b0ffe32b44fd8ca68097111c73f8e7b009638bc1c983d2841b111c5c342038a320174009880b154637e45ae8de9001223b20fdc01315462d74004859083d7128424f811b1c063a04549840f15de39f40cdc5af13f500e601185091219004e01c801302f7147c33b403f898a1aca01cc013054e004c1228038802f005c01f403980261b7c00981eb0912127c24d803903f6378201cc49b0026077401c88e5116a066c1128433185e1bfc1138fe08073126c0f584890072046c01b820302f61034323842f142a3e320bdc01303ba004c0bd86cc8407004c31e81fb8bae16c20e3caeb0aea2ae20bdc1c702f507ae7828012839317642f0417b886606c42e9401f839e42a40b484950a2a0dac18185cb08ea1c5a009c01303f608c411b817b098607247c4815b050a255c011801f03d6113a0bdc46b08b209440bd41fb8026090c40341ed880a1d120e4c243029505ee12180d4807f002454b4013807e004c10b8a1e81f31254071403f807e125407c801282d7096c23a80fe81f314540714055806600bc578403f8026085c01f876e8097005c597403f807e004c08d80f90a36015408b8843036e03b40f6804b02d600cc437416b8bee12843ec889e8097045c0dc81b704f2124c0258dd9004503e607c836702f622940b5417b806600bc46f416b898217dc25087d5114103e608d80f9005e103a07cc0ed098217dc34e80f907fa0c1c18584a1040a228207cc4b31e420de471540ed802e3db2025c4c110661cb41a4817b08621f9c27e403f8026085c388401380263fec025801301da03e4587895514ae00fc49a869081f3012c0768013071603e41c584051e7e1a5c345907b0e4504961898031126a250a07ccb59006202f40048a9e81db004c385404b8f26004e0fd80130096073c854822714be002458b8515110a19dc659404b83f6004c45781cf00960e2c0b490a903aa089c07690a10262356407c8af70392239a07cc02f07163c0c2fd80030af219143178ed91d7a05540a884a1024a03e40b58205056a0ddc1ba831b0632010416883a508860f740488095059a08344e5860c81db07ec00988af039e42a41138495029e03b401785790012113469040ed80263562025c039168a012c8508131007205a40ea81cf2152089c1098c2d159a00245a28fa70942059c2258e5a809700e45668009039e11fc854401383f6073c02580ed0c2a05a485481d5044e004c85081310426080c00b800914ba288c51d8a6b1f0a24c2101c3a70ca507263b084ce8027073c8548227006e053c0a0864d0bf200240098a6b006e073c8548227029e0504328868f02d209e4202906104062c740e48b0a8c2b00e47de40ed993e00e464b8a5b00120e9a025c1fb039e1454076868302d242a4113874b0fbe002430a822507f60e2c24a804b0b5a0daa30ac013001218541588a24839307240e047df871600dc24a83a7093e02f445d474b87161d2c00b8009145a0ac4565474b806e0e9c25080bd170d1a0e07681fb0e221a0c01c80090026237453c8225069d1a0e01b85250072127c49b831306221a0c5cb46e9802e3dba076c1fb01da073c24a85152152089c3748b79157a002444288131ca51ba60e790a9044e125428a8405074e002451585d510262ada1d3c405039e42a411380370bf216d437483871fe2164a0fdc74b03f6126c74641fb89360e9c3a587df03f6231c0179023116a17dc11280131a39113624f8ad5044a113447383d315a1231e24d874b17151f7e457874b83f60e9c01b87df118e1d2c58f8ccd1b2a1a44498903b074a169c5e2474b8712408459184050e96127c0008b1d089a2c82463c037118e238c1588d0891c700dc463838b20422eba463c38b093620448108ba4917728e45d88009089a15d45d547df874e1f7c45d849b1c9122ee24d8e4d10ff126c01b840514022ad23b7c4a11fa507ee1d388e5073a07ec3b7887f094232b243fc389080a281c47141fb871607ec43f8e7f175e005c1d0487f87160ac42da8017170507ee1c580370586127c24d887f170e3a0418980bd0d963e5400783a51a3607ec615487f806e0b0c1588b7e874f0e9c01c8a02874f00e47e483a70e211ee60048724874f00e40768fbd0072046c24d840d172a08941d38d2481db00e42bd406d81da01b23c4c31300123c6a388c039071d1c2e01c8fd48747127c1d146538936331a30ac00900262a0a2b7c44d081910561c687b90e210dee1c685b480e7101450040398a421f5c01c89ed00e5086677984d70d160e9445d82fc80e7386c03940cd805e2dea039c5211bb215bc250805d00e623a43d883fd019a36bc6de8b4d18ea37141c98a06819b01740668103085d0336290805d09423db46ec856f00e61ec4066849b11ca389c5bf8725194901ce250805d0a4201cc6d78dbd169a370c54b8031126a121a039c4a10a42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e06e849b02660e2c02180bd028a2e8205ec11f00870374099838b0002046c0218145017a052409181470ce1048e06e81330716010c0a2849b0082048a0a2c031204102f6009804301ba04cc1c58041000202f40e281450386057c25e80bb044e052a0e1cbab0292204401a8b04828b0c440474123973e268c10a40bd83d60524204404381ba04cc1c580410942126c24f80010026070c5bf8031062602f415b800f024619e433f867b0d16198476c82fb021a0cbc0218e031a5e300c313815f0289070e0e18b7f0626023a0e1cb5d03da3812099c0dd094201040008133173239ac47b8adc8267127c00983930266070c0e2814908aa23747eb85f70e4a2cac33f88bf1735070e5b087b9154d04ce1c984a116fa37ec18982b70e4a3f7433f40dd89360374724411f89423ec206ec001023e057c06480dd09362dcc72681331569047e0e180dd071a047c1ce849b00e618f455a81f307ea341208fc1c301ba07141c6849b000207ec08f88f10bfe1a745718b9f006224d208fc1c50936127c5d28ae9029200c400483f504fa0cc469a811f14dd07ee250849b1ce207141c685ff1435070e24d80131bdd0376020857a8177097c0d685ad0cbe27d431a408f838a0e4c15b86890cfe0ff43198fe4808703240214065871a07142fd896d093e21c43178ed90d5627443d9853307be110c41486a1077101060008bf7093e126c25080410097017473e8fed017501060e384a10026127c24d804b038a01040048123021a197c32c86310cfa19cc1c984b113a20adc2988211061a0f92020c49b09420174713872516fd000602082170001010650f8001042e1dbc04780dd073a09e40e18001011e12ec03280410dd2415c4524041805e128402085f70faa39aa032c39d04f2070c250800116fa2e1c0329015164e0d9c57e41c38002023c24981e0811f00040e181fb041a080c10b82f3116a128424d811b1cce3fb43de876f038a089450d8361011e21bc0ea800f12c50836250849b1a5a0002101c001042e1dbc00081c303f6128424d82f3116a399c7398e710e7207141c6876d143507ee0e184a10936000402e81c703f63fb43de8c3b0ede089450d41fb80ba07ec6bf905283f720fc02e8d7f0942127c5498a09044a39f20f0c2f31afe22d20e3c05d0739070e00980010942126c5c2416d9c2a051c70841259e5e0e8a039cf2f0c79010e7008dfb1c0a23c464240018086126c6e680430002127c24d8073028e3782039c0430002124c092849b16a600c463d8a9d1bae378c0398dde826700c4039412580ba1cec3bc40438002010c24d849f024a051c7474125892635f424d8125171632c424f8133050e00bc42980411d0e3a640148ad2808300bc001862d0bfa197c32881c507263c6c0868095023e01047be413389422bbc5bd8e611942396c55f8d21005e0714500896d07fa089c11682e71cc904960098e08808700042498037024a017424f8043028e04cc0b681c314d232746658b65197d070e0a3849b093e00dc24984cb038611ec24f803718fa262c55d41c380ba2b7c71e8789038505b602e8b9b046e28dc5d680090e0904ce0098b568087017415c8037038e084c22381e1008633343ed8c9e8087111c01b847b006e395c55e8133038a28040048c1d12da05b402141e196462de45d78a39071a002467841c78026017401b81eb038e32446478c8303da32220e3c01300ba00dc0f58203154e384c3dc8dec824b000406e801682433cbc21740dd828e10ba00bc49b0942096c2238a1a8003126c0008dcd0002126c009801700ba36941be812516a600c48108a950012078200bca1f0003126c24f8017041a000406e8b8b038e048465841c79dae3cbc7494121893e126c0e38121038a07ec143c00911ce2bdc7f38ad483f700bc31c811f0661071e76f8dac8243004c5528def00121c9c1e940dd91ca00061068017006e03740008121038e326c65e83732041071e18b80370936298c64c8cbb1986002423341219632288c5898b1d0012284c3564001806e126c24f811b000207ec0908373204e40847234121806e126c18b8159046216ec2b381e50242047c19881c5038e2b720fdc013006e07ec6f787272041000601b821500023cbc5d442379e5e2dda10aca33172a21d45b940dd8ede128424d8017042a027c13c80dd0f7a08da06ec0370942126c0ac82310b76159c0f28121023e037419842798942126c12dc0131bf908c601b84a10936002449a86910d7e08c211bcf2f152508c601b80030c2e0c5c0ac863911721a0419b8ec6842b1284453420d8942005c5d18fa881bb0714739409f862e25fa025c05d1bf9005e009801700960df41068215013e37546e88dcb169e373c6d889e1063a037210ac125042a00c41188405153e32046f288751b7508c60188871140e002454a421596b22d542388b4a824b36cc5a881251535083644c8d9c8097128424f804b041a08541188237005e09e4116901504b6215465b8bbd1fce314a13cce9915ae38ec74a838900120f4a12dc231046e00bc025822d10aa096c454802915a62b440e2870e84b738e46748fe71a0108de5b78b1717262e3c5c688a9100508c67188e871d123a146578225838a0e4c3b64215841a128402580370426111c10a822520420e2c1c48ccc844b394c55e8159026616ec60e42159646) (ReplayFast.packedGroup 6 0x1be47b4882285f3212c4288515039e0ba40ca853f07e210e41cd42e985f220541664291931a0a16428807f097e1814148418d82c60704128862b02520a140c688d882e7124c0af84bd050e05ca12bc84b02d204e40fa885a84372c0c0178bfa82ff0a4c1df40f3826e12e4249855703821eba03fc2e9092626bc174821b148a2eec03f8c2302fe0d84079813118420e344958c0f108a26cc5e8421b82fe0d840798493074e1cec300884509322f0461b8bd7082a07144258c0882ff0ba441d892a81e70ba425b849301e6036c49540f38926086c17482eb02fe0d84495873b10960e7c12b8c23182a03cc5fd4257893230846018a451776303c1c681c50fe1086e085807f896e124c1d380db00fe0e9c249821b02c21eaa10dc1190436212c0e9407f874e276c24984b702c60464247877500fe095c096894b019d0e9e174892a874701741d18c12873b01744e28c3686c70d8c16542e9842e01741748c37149230b44c38c1304ee2f542cf8b0085d3085c1ce83a7188a30bc174819d18862fec2aa8037077a0d844088c1485d312dc249869f01b60ba460443a7892e085c1ce83b9077a0e9c1e0cc1b0a8e30021d3c3a70a8e3034602845715f10e9e62583a718650ef625b849301b621a44a243b9842e0e7425b849305d2036c6258c3318360e9e22b8b0885d3069c25b8493091e085c02e839d06c2148c13b83a307123d0c33082e903aa07c40ff8563021a070416784af065e2f245de8bb500aa1892174c4b7092604b40978137030e0ba42ab81c1074a1b2c18584ed09d6170c28383bc874730745218c11179e1014470889c873b02f41d18217028e261c1d38497183630cc1ce814516110e9e1d18147017a261c10b8c15185e0e740a28b028747051c495439d87123e041b04319873a12545f0886f17ca402c18c8be706c20e8c1dc439d95ea2f844378be5073a0e9c46b43b985862f8a1d3cf2f17dd0e8e1b0831917ce0e240a28af4873b0c645f384050386115c5f1438f839e42a21c2c05d070a0c640a6892a870b0174441437d8a2605a40e7880f03f207d400f813910b50de60fb816886c3233c1aec35d12a631221aec905184e306402e827717b631041ae88ad183226b4527435d960e00bc0ce8bfc86932fd40058a3e866f0794510431b92de1ca45e840bd9f5201740c58495017a24aa101c4950926080a18cc05d10f90c3625f87bb11450a1e09b821b023109f67c089f8843b356c0a48be0816b0e2c80c40af983e396c72e838b0cb5019605780b51ec60874032421591ea42ac01181ef042909e63b0807484bf35b43448d72844307bc1104215a156155c096420f801608520cfc237033e083a12dc4ef1ead034646c82510b3a034211bc6270dc2083a118c9d517fd089628e83831192257c150422183fa070210ac00517c5084e0088478841b334c10b820d19c23344669805d19ae33542028b2520f63eec626420d841a333c669821720da084a106ccd3041a3344669805d19ae0bcc01b8213042a33741c490211649085610a8f8119c1085602e8cd7042a0c4c592421583b63132109ccd319aa334466d8213042a333a109ccd519a2334c02e8cd7042633741c481451649084e66d8495189a084c8208ce0842b017466b8f8307163132109c05d19ae1a64106421180ba1d3a106c21719a9080e20c851d00ba0e1424083e907b211ac22e41fb9ada07ae24c8d8083c300440068cd2838f14641c141c38062059415e888c826735cc7c08d76824b1dfc6ad41238d72136a090c4c120ad047e01b8033183d03ce5e08b0317d630da06eca131d69031e06382a3078215aa066c037019902f620e87ba80e717f42fb85f90ca21a4430c84b480530aac1e580eb01e5004e4ec8de88003004c10b8000802f125482c40018026000424a9059085d004e00b80130002125441e83a2802f004c7fe801700263f4402e8001092a3cc424d81251976298c5148cc6802f1dbc009c01300e6000424a8afa80270004371801700e6004c24d805d142e2e2c5678e831d2200a4719401380263eac039c01700e6037402e8001023602f48188671081a115c31e40bd81ba02f424d849f0002111c41d8de081bb00047c08495107a100a05ec001092a004c41e88bc80e7005c05e805d00e6037400084950236127c24d87370ce2191c206904100121df475940dd802e02f4000804100e7126c481805d0002125424f849b01ba047c004893510d63f6c20280731c99047e24d811b1bae409c1188b9481bb2a744d5844715d102f600988bd017a0374020800081bb004c7d740bd8026126c5b18e1704622aa204ec4430be5005e4728017000212540904017802e128444f88a70626000424a849b1a82286c04e8e66802f005c50f404189861b1a000c041042e0104000849b196202f402e8cba817b330c64c8b1b00970e240a240418ede00060208217093612840258e7300820004250849b0026057c26682271c4e010c6fe404b8942126c73980010082012c1c684a10936132408d8b7f1ce2389c35d8fef069221ba05dc31d011d012e1c784a10936127c00080410096126c250811b03c22dfc0e387bd0f3e0e4c7f7886e80cb088408c40438726071405d40418086126c74680430002010424f80130936128472e8287071a046c7048b8b159e05241fa88cb005a0192020c0411f92)) (q (ReplayFast.packedGroup 6 0x1fc0ff825b16f620d455f425b863e27c20ffc85708da1c6c078856883a7124c1dc8491083e27c40bd81d309720354117825b09d105062498401028107266d78dc119ce167c5a6414183fe124c7d4817b02c2058c0e4815f04be053c1e081d504420f341ec88630ca228140a0813f044e059c1f1828307950f665608ac714ba2b0c4308ac8879b34446898d1718a2218468c43cb8972001c4808947065e137c7bf8eea878304b429d812e8393073409681370392155a0ffc2f30771072628b81ff03910ee60bd84931f02074c249867711ea0a1c1dc82418972091c7ab84ed09d20ef406a85db0e360d9401180e101cd074e11c82410aae046414381d2877b124c25c82470bba3d5a1dcc5990fc1025659c818b1ada356c2c283b9012a02ea1dccd5b026735b40998c60874f176c7ab43a38b2e177427883e2873b125c1da81e30ffa298a1a0c0050bdd0a061468281052501b60c2806c851339d4689824d1949097e01b85e2848f13b4274836509a5057605d8133167102566308d771f66131418586b30129005e6308b39063a0e2c00b8483099a0ff40ae861d051104ce18980188127125436990551ae9005e1c582b70cfe198411380950032024c360848307fa005c09988330631005e6a881af0ab6005c6ba4133826619fa04ac01901260e2c1b780c504be023c1fe82b71aa219fc4198319012a04ce1218d3f0eba11e204ac63301aa036404a81bd1e4a420a00cc38b06de0064062825f07fa101415b8d770cfe18cc0478d510d9a091c0de88008033006418c838b006a1d744ce401996722a1c00c8d710a4a0e2c6798132803300c41c588770aea281c33c867f000e0ff430c863319a60064075899084e70c44265827300ba31946368c4d076a0bbc062834118ba0e742888c6f12622c321cec49500ba319424784c30dc6316c2aa8c6e86831b7c0e78515101e007a071c2b9012e09cc6368c6100ba31941888341126e29540028319161a068c1fe840518de038c07d824918b50d060188b0c84e70174188800118ca0bcc58680310682115c24a850f18de2954785821f04e624dc0038c4c8683317c0188c65018a27e4161814518c103b607680150da90c8e84883d8861b125c65542f980ba0a9682f8d768523126424e8d8e850b02ec1898b3c84f712fc27e422993ce356a10fcc5b0176076423d420b871605120fcc2272021038e3db8c4c818b35940fc89f71ae62a440718d85018a352401b8d8d05c631ac03484971b2e001400383191fce33720fcc1090175075e02e83d71f05044e20e830c818b044c08480bb018a0c640eb8d73152207e43d18d9883f3031418c8109017603240a7815f168620d418b8d9283af075c08480bb018a0c6401a8335058a12747758d990e92365a0ebc0c50632001454841b7857a17da062c1490189068e18981651e46152a0bcc4051035044e0718d848213085c06240e380ba03164fb8d72817702ec6ae809381260e2c63140939af612646b58a89109e19ec76c8375074a169c18c80930cb502ae0eb8318811b267c198808d015502ee05d8d7880d30e2c034407b82b23e3c15b86790c3219344368897027e20c403d83db04de1b62061c701109d02ee6bd805d093235aa049cb3b005a0c640ec8499029235aa042c0d51386033a033cd790622360a02cc06712ad00ee04986e300fe00ec05d88f51f6a024c27a898907460e740618387010a0162061c5450a8617a42be8561105a04bc13d80ce817700ec7834085818626b4042409380763c1c01d80e31312123c25f836100fe0e8c45680bb00b329345248f8d148d00ee24a803b00b2154c24a8361004206740878093025a30046098a43179e2ee40ea80b912e102c622080b1018a1d1a05dc0c30e0a02ec0038bd8818730dc4d68bd481771c147c680070415024e010849506c201fc087812b02ce024c5268a49148228ec05d8a208127024c342800705c62f2c5ec871515e5024e0498705042e2622049cc39186e2fe458082e3113502165ec8f8d17a5016601d8059095e10b4084815d039a0f3202cc03b1232008424a836100fe266402c86790cf6193435480850932086c1614085984a300c5fa8afd0b1a29b43898c2a80b30e2448e8664807712541b0807f130e24ac38e8389042e00ec24b8c47186615347c6403b871201fc61f8c2f13463e32010c021007607e485f402180422654010892b039e087c114812e807724ac010c03b091601640dc82a503ea07544288285109612542bf83610fa60a4403f839b01820e7c23a847d0b8a23d40bc8217033a021408982590646149c0d189890041016608b803b909621440d382f906c200ec0de81cb00b20d045ea8a3d179e2f7439780c317ad01661b08059187a29441e08bc7115a024a02cc361092e30dc60a8a151496024c5e0403b8076053c03f828505f20d84425829100b207dc0d18987071206dc5798cf30417085c5e941b7836e1d545848c470d7a22da0dbc38905de0ed41ba8695042e3af43b38ee71371068e10b83a280b3437c01dc851023204d401d848d00b206d44b285ea80b301fc09a835f050a212c0d18058807721444258119026a23f40db820b03710086456839b073e01fc1b08021074e00ec2d78b04874f22b401d885910be15445844021873e0d841d283eb119a242423288ad0b5e00ec0108a208737) (ReplayFast.packedGroup 6 0xc403940c1818e0302107c4a105210786147828081db0ae407640098012083a007c00f03c1096e00080ba80430e14010424585b201e42374241842e0a92071c49d0e76366a069c145168d022e10e81490115032663480e304e5022e0458319029e057c10b80bb006a06040698005106a2c347cf8b4081170c641208217017600d400285f70d3a1a4433f80c9048a0c4c04586071b210916586904d168d090609a8319006a034e069838b14a9087610b8125817634f402e82b9166e00c454281250ed61ed4124899b0439049615c805d1abe049454242398ed621aa114c97b182108961c68802840f202c29b41ff8342300a0ecc1a1186d06b60088348831b118c22f82ce8093012418d41738b5e05647778a6c82db33ec02e8cf682c3350c6eb884b1f9504d610b80ba824b222410e40d180ba049205ac9e7042e356a057c387018a27e41c98f75035a34f41168d6880930124008896f000a29d204ac011000a2aba049c217000208a2043cd77012a35dc018831305e635c404382fd007a0ff469f815901261af435f861b0c06011c7df883081270bcc01e8d3f00620c4c17e83fd0dae16b42d180fb1ae9021e6b88d7706261a1c34886171d7a1ae4301866d056e0f840438d3f02b220c40f2886d09b2059c137818f06ae140c25384270d861b2425f84fd0caa19a419781710e7a0b92043c3130d0e3af415b866d0d1a3b3435c8d711aee131c84185171ade129c2eb84d50b5a024c2d28245018a089c35b8d50807b02ec0188313007a021c6b6808b1aee145c8414087807a1464841403d8176021c7838d7100620c4c01e8d6d0cea19ec35586790d520bf41fe8383070e12540628d6f0da635d43dd8d770b5e1f74252852e810f02ec189803105fa14f43698d75010e35b404587491aed021e018831305f60cbc26e8be30ada0784476403d85fa0ff40458d770492207406a8ff904d100e604382b9007205ec0008147007a3552043c039010e000404a4087800200e40bd878d000200e40b98fb3083e0a442718738807305ec01c8491092604d40a3906d1f6602d420f811b010e05843f0818c810f09d47d9830b010e270424c907320ea127449c802f05863aba043c17b007a37ec67b8c851c061fec6f4403989263e0401c805d02d900e67d480d1007204dc42b90171f52046c057906d00fe24544e09073055a24e2036c0f108d6094201cc17b0072058c09a802300da141c4a3406d807205ec09a84b9010e01b4480894706a2137c20b83a682db05ec068803902c6405c09a816d0046061c0e9c107025505b60b189e301e60e6c23e88d900d61cfa068c17b026a12e40d4813701a2123c05a812b0b3627a427340d1a02e41b408d8585099602bc48a89c120e624e424c803705862fa41e740af82f602ba01ccfa901a200e415c901702da074c48a849d1272126415f8ae683a7405c06889c1007105b6836849d068900e60bd901720da046c25c84cb007a074c377833b131205b4143803882db0cec02e90ab06d207646fa816d1c3e2da43ed8e0c83b3017424b8e0f1c3233f41a58dee83a7046c01e817b016a1bba068c17b202e046c25c85bf09da02d406880af815e1bba068c17b052e04d425c85bf09da405c0688940831b3d5c25c85a9042a0a5c0b18597048213bc4f8417fa15a063408c4161835207bc85e413582c204d414c40d1a0da05fc4c4807f03a6008c1de85bd050203420e9c011092612e42df824721463d5c1b2832509e210fc13581bd10f604ba0bfc4930cde05ec25c806d004616fc12385a91eae1edc28b83a282e700f483681d902fe05cc7c081d300162a120e9cc5f018a071425c85fb12da18bc11381d31eea09f440041d3873e11dc28e82250b5105ce0b9906d03b200f40c581d3058607fa0e9c0bb04fa350c63281d303ff3e0406241d386261c9416088d082ff05cc83681d901760ff420e827d140e107413e83fd007a357c43883770d2e1a2c16082fe82e716ac01ec1470079050602e86fc807b02bc10b80af007a3e0405d80c507520174206804b0ce1034e5429021144d00f601e80b5892612e41b1835b016a058c2df823909d213bc10b84d31ead02d60a3821706c60d6c38d82f1042a208a01ec493219e12e401e828709da16fc117859b0b32034c1408038807b03cc02e8f81028e05cc01e80b507f205047258c99156a38f41268d0482833ca424b8abb193a395446d8d0a816b01740b1814702e63e042c280f3073611f439f8141065e07540bf80b50356197c330868f03a6125c2548ddb17360c4c7c841d380ba240c17d8313172a408c5d0417f80ba1f940b7817f1636331462b8cbb06260bba0bfc05d02de074c0bf8a69073a29820e9c05d16161cc40a28c5482ff26b42cf80dc82df299c6618b1f0b3e316205ac05d038a02d42a78b991a52167c74f40b5871602d45728d311d5e240c7b340b5828a05ba01ecfb3028e3e041e1803d038a0f2201ec1471f660f0c7d98147121601740b18f8102f60e7c7d98147016a03cc1cd83c708ea11f412888090282081c3bd87f3007a1caa0a0c73f025a04bc2ab84f3128d03ce0b18221025a04dc0bf40af812a05042498fa903a6053c0af8163080203cc7d98e231b7a396c6508e61115203340e2865d044e2afc3ca8d0f0ed202ba079c1d309c2058c0a78141061608544a380f310ae))) (q (q (ReplayFast.packedGroup 6 0x6b47d4873b150624ec69c41ad8b0a047c28c818101d2069c33b8244833f0604074808b093233b45078037062225ac53d4181937e03a20adc08b1de9047e10884a101d303a402e808b19ce12542498d1719fe3454188811f1a32044c68d8173164d03a6074811f80ba247a074c05d0116339c17988f91a76009468d8d1703362c9a06ac08b00ba06b2009c495023e0094289805d1f46056c10a8fa9052e074438385810a861fb4117830301aa0ff4074891500262704045805d08e62db471485d51b5d03a6012815b042a07442898297092a1c1c2c087ed045e150c7d48fa3060603541fe808b12c226241c3805d122a01747f487ad030200440744181940e2e020adc25b1f460c9c000802501160174175815b1a7a356c59b8d611ac62a14462815900160b6c41a86390f920c640b3819e82b70004012805d02b60c6407587f50481056e7d1800104b6009402e875d006a144c045805d048215b41888d47040e35c20a5c5791a79047e012810306f2010e000804280e301740008d5a804b047c012815b03c61f5c000803700ba05a41be81d50296334c59c8a8700e231820a5c3970a263764128816903aa1f5c1be8001006e03b40a5818110ca336c6348219151d052e3eb837d039e217411385130f0e12540a58dd902d2000402e883b0e2e082414d90a110ce053c1fe8643062616aa0f1c15b0fae0094000811f006e01740b481cf06fa075459b8a8510ba356c6688c5f09ae0ce411383b70ca220c411f415b823e00940ad81e3092a144c7d18fa9048a276408f802502b6078c24a85131f463ea412289fd006e1e5c726811f004a12640ad4245806e0914124831110ca25ac00a89b68493092400a894e849312643cb8eac848b27744328f3483c7047c012815b00021e3408f802502b6078c4f3423f9ac620ec6b341e3823e00940ad80ed0002144c37180d30932406c1038cd91076078c6c74207893221946c5415b892a3ea4000803700ba081c106815b150d081e289805d1f46081c67b8de91bfe091455142079f4600dc2898207049208b411f424980ba346c73d8acb048b001c432423f806e01740c180490bda07540d7865f0cc20bb42438b80840f022c02e8cff08e62abc003818283d700046a740e782be000469f4077811626a2038c31304310096045805d004a3bd467340258116017478a8495011601740128fa920b63722012c025023e022c02e81c8804b000404589a9002a047c0458fa303d600942f68070804b022c7d18015004a01c63ac85f90d1612645fd8db5088a3772012c3c5092a0e5c289808b10ae0624098810b0296039c19f807100ee0a5427f85cf0aca157c3a987ed07fa16b42c786e50dda184c4ba80250eb507ae045805d1409047e045805d023e3b146de411f8116017424a825b1f463ea41be8207009208fc0f584951f520914643811f1971091624a8fa91f4601741228e651d2a264c61a83f31725091602e811f1bf22a946028529048a2d7a08fc25b00ba08b40c1811f0066265a11fc25b19f2099c3cb8d22840f096c24a8fa906fa3e8c02e85ed10ae075409881eb040e33e45948d1f1ef6348a103c05d040e03346508abf1e8a3972103c90f002a081c11f8e9511362e4a103caa5040e321a11fc25b045a1264816818283d7388c6f58d0116de38d471d822d002a22120adc05d1ab6144c00387cb02b507260e48a96833b38bc73b8acb0b3e2e1a0c1c5fb1d9a0b1c7d3415f811612844d4400f801e2bfc18c415d80ba3e2a0adcfa11ae1049635e84da824701741c28c028117000400b40418016001c6884017833a005a01ec00511e5005e020815d0116005c05d81230632004419a812502b6022c00b80bb066a004401e8a8500c21f44124876a82b7005c05d808b02ba0104091831900220cd42828125966e222c51341238082057404580170176102c0c1861f01a6057c0ad8405046e03b404d812516490106091808b0572005c05d80310082103a0aec08b007a07aa0a4c679056604ee15e85f8824700f409181eb0115049600b80bb0062022c20580d3080a026c3be8cda8247048c0628017017600c404582c313ce022a091c5ab0117048c0458125007a052418c800515150496045803d002e04ec0928285017605247fa8318811704ec0454123827609a4630803d1ada005c0ae40198622006208ac55d01a900f608a805d002e02ec6ad8123063200d411f8d7106222ce401e80c50a2623fc007856d048108fe08a805d167212f411f803d80ba04546308d5b072600f211fc7c5018900f600b80bb0626045402e82b71d7e00f2091c05d022a356c30f814f022a01740af8d711672048c11f80d28247005c05d84c3022a017401e87c30d0e048c062411580ba090428c8f0704e60c6408a861e84e7126402e82410a32279c26180170176004401a87cb1f32362a021c05d0481005e00b819d0086090e10b81fa8297144c1ca854307da0e02021c48500ba067478485190481005e0ce80170486005c27c851b042e090200bc017042e35443c6801784e6132409d801702be052c04580b5044e318402182410f4a031200bc2730276022c05a80171ae109f659c831d1ae109ce05a879f0632083c24c8273018a0b0c0168b3e84e713243634269843a356a120c6d30ec9034e17c80c7854a35a46c48c6f0716090406980ba80e7) (ReplayFast.packedGroup 6 0x794418826f000212641ed86c30caa084c0b8415f82b200bc18e82b71f1e19e433f861910da000424c807b0253084c0d240e3811601dc67140af9c36017407180af01d1038e045805d01c604a46cf80770e0e2812094c12901c6017405786ee82530674071807702e60174383818b0252057c03f417f800a060a094c077092600e404580eb035a04a411081ef03fa04641828821082205fc4b0412981d6124c0948065030a058c12588d8835b041c13c8064833f215c0c484ce8317038c03b805d00721c1c0c5419d80ba00e407180770e0e068403f819b8302062e11684f6830300cc0afc183000a17d2071c1810316038c03b87071381038e0af8181031601dc0718033006e00bc03f849906422e2a071c4990302062c0718797001601dc383864081c701dc3838039033a0684071819b00160fea0cdc4990bee066a0cec07f042612640cdc67f00723e8c7588cc7139a2ba20c5c00109261cec14841818cee14644a0417381160174066883681d310bc12040e3805e00dc5c940df9c8e24945b94077830201da057c4930e7501f60f088d880ef02bc03e80e902e625d432880e30116037c03b84991b6a29b413a8e4c80ef02bc03b89c900f9037e488807c80ef02bc0b980e301d201f403b811b01160dbc4ff8911002a17e434580030c2e25d435e865114da056418b83d51062079406f86d7008a3b1c1158333084a063c0b884070d4a195a057c0af00fa03a400a81730932038c045818b093a37346f0851911d9062e0c080af00fa03a400a8173093225d432880e30316122c4768e8b14da0f4c2d08e9083170604057807d01d200540b9849900063af4071849d031614640cd8acf0a023a2a0cdc07d034e01dc7d48244830301f40b9849d030201dc03e849301d2005424c819b1f521e5c759419b80ee01f424984cb01d2005424c81470f2e33920c0c07d02bf124c24c808b093a1cec6f040af81c605cc0c0807d01d212644ba865102be02bc5718a6d04ea2ba2057c07d01d200540018ebd05b2126424e818b0a3202bc15a418b9d561404573415f830201f4074801502e6126403b815f0cee14743cb849d1d6506060b980e30302146403e8f9d01d2005424c80031d7a022c69590131bb9060603e81778932022c4ef417381c601f4045802f02e626f4839417381c600bc018808b1d8a01f2071c0e300fa022c66440e381c60bdc03e40e380fa12640b980e300fa03a400a8ba50a3a09d401c8b8b0f962e7a0b9c0e300ee01f407489750cbe08b400a888081c700dc019807700fa3b4c24c81a1160501f603b80e30342017403e8afd00ba01f40458b4d006603a400680e300ee09d40b940e380fa05dc071805d16d905de02e80cd011601745a640e380fa01745bd807d011601745a6807d00ba28b403b807d01d2001c02e80e30a3a05ce3cb8b8681c701743e589ee80fb01f40718fa8822b05dc0c2802281c7017408a807d0926038c0cf8e2281c7038c08a805d0f3601f403b80e9034e056c0b9411580ba045424987bd01c601f403b80e9034e067c0ad8e5d02e70f5405e411581c600bc03e851d00ee03a40d3805d0926067c08a815b017a00344768abe82b7124c2448189143218142eb83e2822b01744d68fcf0b3e0e1c18e84811cbd038e03e80e31f5201f2071c08b00ba12542498dc1092e044c6e3407d80ba022c071807d039236f203ec05d0116038c074807d000e2a5a03ec05d0116038c03b807d005a06845fa407d8116038c02e8daf00063af408a807d091a24bc268411588360bcc02e829d038e418c1c38a1c81c701740ad8e2f00ba03a4071815b02e600bc0018ebd022a39ec25d805d09a20c2c4964115805e000c30b8159063a15e4113841b022905ce0038aca823f2abc563811f1589056e02e8077005e03a40c0807700ba03a40718497090a02d46bf8ac8823f0c740b940e381c6047c017807701d201740ad85190302192c05ac02f0169060605a8ac282b703a402e815b1c4e23fc0038ac282b70174012867702b638ac0cd8e2882b719dc074805d0b3e0bb43288a6d1589047e074805d0339038e02e8e6500ba01dc074802f12ce1e5a05ac0070f2d02be20d8ef880ef000405a8077015d02d607480af002a047c24c80e3016a067c06940b589821f0c0628d8b016a2cfc234817281c713043e180c509320174249818b01c635fc116840f005e3c0463340af80ba022c69f811f01d22ce4017815b030208b42fe85790cbe05646b88a8718c22574057415f8976207a0adc05d035a03a208fc0e900ba047c0ad80010176057c0d6c007150d057e02e8b39006e17f432f815f01a608b45968d5b1a6635d20afc05d167200e46b883d500e60c620adc11f0116017469f808b00ba3f0a08fc15f094202ec074801513ce083c28c8677040d02be06281c5015e1e52074c1ad01d226ec02e870d0092056c0f18203023e01fc5ec892515e5080e0f1870d035a056c02e80490066126413a87971a69078e0d681e31df5056e0ad81ac83c712840d6c05d01d2343c0458ce7000208340d08bd1009200cc59381ad03161e5c68d41ad80ba03a468781a10092022c6738d15124a346c0cfcfa90a6a080a0c0c27501a5047e05e8bde81d303a40458181123606040cf811f01d200dc0d6800b0f2e3ea44f241ad8302245c0744181833e0604074815b006e)) (q (ReplayFast.packedGroup 6 0x3c0008d5e808f00e44b94043800a01e41a085b700bd00a615c8005000e0c647f3820c804b003c0fd4013802e3512008c00118b631ec24c849718ea31fc0cb8546801f003c01289e70052003c01280010932319c008802500020c6405d800f0932004c06280af008e362a014c9bd0085003e012801100020c640148033015e01746b88d5b18c2010c0078d5100ee230415583fd070e3fa405d84c10a6a1f0c06988030189003e0218519004a0044000805d18c2356c0578d71063200a40198103001e219405d85f7098214d433f86d10f8635bc08480d309620e4c2d784aa808f111475f8f2c80530174012808b01cd0046000801100ee009402e802901d1010e012804280230094008870d0175004601280af00ba00446ab8d71151e2d046b1800b0f8d004601280111a9e011c04580251a7a2cdc0388a85001623140dd810319a224a4442868b044e3d643f14011804a23141798013018a022c0dd80110a420134081804f01da1f2a027c2f30206009400980c5011606ec02e8a8719a6001c78d8c60809b1484012808b00ba014469f8b3902b20bb409280868023009459a801102b9011e0688025808e1c1c03b8099015e017402781a110ae17b40c49065004a015c357855713ba016c026844910161b740838075014e071c3a98477074a1594286807b09fd029e49980ca80f70cbc0534057808e1c1c03b809900ba015c6f4405b808e02bc447405780ba0264023870700ee2d740578dff009e06846fc831700f605640128e010a320bb419386510d7a20c426d82eb0892089c70284e50f91013e02380af01c6044c023870700ee026402d89d900b6011c3838077015e026479a805b008e1c1c03b8011009d0136023870700ee02640268056809f1264027405b808e1c1c03b809901c602bc045805d1c0a2d746cf8aa31c0237fc0918de9063a16bc340860f0b190136057808b169200446d34047808e0132028c01120e90136028804d00ba09d448a4051813201347d480af01160174179825f0dde01dc06a89a7140a03dc1c3899d11a2067c05e800500b601445168253158903de7ba804c81ab022c02e879b1c5a36bc07d8e22809b03dc20d8047013203dc05784c1087a03e4302811f025a155c08383070fd20cb421f826b044e035409b847500ba01341a3837f06460394197810f025e059c0d0808b022e04ec50283ff005e2bf208bc11707fe048a06ac09901ee068406a411f815e03dc26081a1023e1fa4183832d06fe02b4285411f883603de04c80f710ae062403a81e1033e0f8a06ac0e300ba011c37780d5015e017449584f7000a047c51640f78132017407b80d5008e1bbc0cd892a81ef026407b808b1312017409d894881ef043c096812b03aa059c07b40d581aa04a207bc09901ed04ee7d4808b00ba2814023879709ed045e045805d12b503e607c810b025903e608b81d50dba059c0c480f88253022c02e8a97000a2fd207cc0991f5203de023805d0dde022c02e8a0509ee18a44954047813241d44e080471281038e28980f900250266290814d0e4207a2044d06b1ce501ee045805d029a1c1c03b8d9e80af022c0a6870700ee3672027c00116c6053459f404780ee1c1c00880af12b1004602b8011093201ec1c88393008e07940278830808f0564017831d0ca2192430d86b910da011c2c684d907b616cc412404f80ae00bc18e80f704de004403d839307221264250805702b200bc18e886d008e063c12786f30c7618fc32a86090d8a05c41ed8681009e104a03dc4990942015c0ac802f063a0adc7c7807b0cf219fc30c812910d9015e04483fd0932070c02b40898112071c0bb40898022149418e8387056e19e434580890132038c1c288fb1b720c741c382b70cf21a2c044809901c60e1447d814d01da0e82071c31d070e0adc33c868b01120264018849d027615b40b280e28277022c6d58bff11f601da044c31d070e1274045808911f623041188a0b17fd022618e8387056e19ec3558011011601dc04480e3027600547cb8bf0811314944af847710ce116c6db82a1086e10ec044413b811620cc6d04089870e02bc0458235029a0fbc09d85af0a661d7c3c584a10112316a09dc08b00023532008c08b0022057c09d8dd1090a12746bf8de68277004418e813b070e0adc33c868b02be022c0a48099120a23ec6778165802a0e820afc15f05e6004a0afc5130022022c24c89a51b9904ee008831d02760acc33c868b02be425c1fe81650932015a0afc08b0292071c49e414981160ff420d907b1ba104ee16b80110116377c16b808b212e106c24e80250556378202bc08b08363732008c31d005e056400886fb008e186409d401182be00bc18e80110b1a1af433e893f056500460ac802f063a015c12a86f712d618240a482b30826226c33c80110c320d0c436414984aa1bdc3628609005e0c744b5815905a60b5c027877110da186c35e819109b1013e0ac802f009e194432483290d720d0c26c404f82b200bc0f2804f0bfa1af41ed84d880af0564017831d029221b402b841309b206dc35f4149805e0c7407bc6190291015e017831d02e60acc02b80f71061015e18e8173056600bc02b80f7927e194202bc5890b160c740b982b305aa1a8c0f2877706b2179421480f700ae014c1ed86c90c16084c15d845082e7064c33c867f0c9a) (ReplayFast.packedGroup 6 0x19340a1822d007e00e4565401d808e00a4020838b00ee0adc15a8015009221140b3809700f61524009888713a6275c16e82e1010e1a5c34a869d0c9a18b42fb8143000a00741138c23012203644b0408780520e2c00984b306ea108c04e4077802a0124422816713b604dc1008047005201041c5807b002619e433f867b0c9a18cc76c814306ea08b41d280b3016e0a8c06089d10612419a024c077008e00a4020838b0a92005408d8013010e012403487c1040a17ec17183d105ba0b842118ed913a6275c2518375075e182a043c08d0cbe01dc023802900820e2c03d8015034e004c2f6808703aa1ad473b89ad1a35023603b8047005201041c580130cfa218c1e882b480ef011c0148041071601ec00a81a7002629d403b8ac7038a028c52281a1010e2afc2158aca80ef004c0208047092a416455f8a2d002600a41c58015034e0e846798049010e2b2a020c00f00262b04007801300ee01ec00a804107321e5c7978e6e80ef003c0098e67008e005440289db184204c456084fb12fa2df2023c07b002a046c00b8013008e11cc5578183012a01da023c013155e069c00a8087181e00142fb869100f6046c00b80470305021e25f8517100a056c247407b8052005408d80170026370454b8daf001e046c00b8dbf0716196c4d68bf5100a339a026c00f0236005c6098bf3182214ac1b88c1c807f003c014801315822b145578a2d00570e2c7f94029801e005408d8017005200ac01f8c7918ee295c639833b176a00d4002803c807f003c015801500520cec01f8caf14be32545de8033000a1c1465a86e30f2e32e201fc00f007e2c64007802b007e298400a833b177e00144798c96807f00dc00a802b067600fc52d8bb9162622240028757080a17dc0018651193e1a4430b87330072326a01fc037067600f401f8007000a01fc5d98af1178609dc22b8bc701f62f2201fc8f5102e288c10a81a30096115c14b83fd14ce06cc535403d91e6407c49b870516460c44455402b8052004c65080150236005c63a803700562eec35788570bda062452e813703aa329424b8cab100a314400385f720361a4465681a90d4d00ae01580150236005c0098c75007a00a465080370f2e32b2015c0150052004c650802b0072329a015c11b002e004c63a8037007a17f432880030c2e11e43488733162900a600a811b002e004c10b81a1098200ac5dd803d0052324a01ec013000a2972014c00f002600a4654813d194500a60198013002a00fc52e8cad003300143cb4015800200260078009002a034c00c804d043a085c3b580bb0aaa2a146b380290f0100660048025001e006400a80d30012085c05d8301200a2a2c59e807b007a0c6203dc21701760d3c01488f2804b003c00b8d431666085c10f40198012006406481348033002409a800f18ca0054069801718b600242aa803718da204441d80c4802b002400a80bb0032009403d8145010e3e0c01c8b40810f005c599407b98be002410e80250032004c4938d670dc63cbc29c80c503e60c640e280a30419009600786e313f100660078d5f00321b8c1eb4019801e002400a80171a860c045458d5f0032361c0a380670052267200cc00f18ca005400b8d4306022a2c6af86e3018a07143b9865f0d9e0cf200ac2170013003c0098c611ada356c00480391ae2006405d8fb30616023c01f80c48013003c00980171a7e034c1168c611ada356c1c58b39005e0ac405d8009110a17dc8578d708013003c0098a87002e34fc63080d31ada356c59c82b10176001c00483670419004e250801709320094009801518f62fa46da4015804a1264250801518ce01ec4f340158932021c260808d10961b1c00a80a71bdd005600a8499010e130404686c7002600940058099014e326472488790926027c1118d04814f005400580130bee009424c8a1511dd027e06f8e4c8133009400a8499011a021c009800b0e721e5c17a8cc700d23932046c013004a126424e8cc517d22702043c013004a005424c808719620afc64c4087810e17b40ea8013004a12645f489c1100a34141d98906810f004c01284990572021c4898be91829021e24c8015011a0cd4009800b093a021c58d8cc50e7a212c6608c8b0926405c3cb8cc6810f126400a808d066a004c012800b17d23bac44983fd010e27047268d05136a0852046c013004a12646588be91c65021e00a8013004a2fa424c88791c9a1b8c72440138942005c24c82b9010e004c04689031b9902360d087ef17f5021e24c84a1005e2cfc017803709322e2c01984a1002e12640d0821a804b003c250801709320ae40128dd7010e00dc01981d91d05021e00784991c7a003c00a800b093232ec25082b9004a24e442585f70cfe383c00b8dd7139a25ac74f8bed20b21e5c7418ea3062200e474e4015801e126456c80870942005c24c849d14c62a74573884b1552026452581a1100a17b45678a7b03aa00dc00a83b30119026624c84a1002e2a74531803317d22ad2043c4a109322a3203dc4a117d200dc01980bb02420c6203bc007181e201467f40479b5e2db4017822708e6011c01c82e71c460ff404f82fc80e3061c358405780ae1fda02fc36904ee302c0028aac80bb23d40e683c080b704b4098812f02ce0444426897c80af001c406405186562a0a027c51f0a2a034c0f680c4809b)))) (q (q (q (ReplayFast.packedGroup 6 0x17f42fb8fa712da3c04376869d04e206fc062866b1f02198c6b4802d03cd00fe0078011017600bc4a68d5f14a6002c32f86ed0bee3e9c4b681af00721a446b4876b14e202fc2da401580120054049825a802b002400a81eb0002358c5428011001e000459b8159118a00dc1798d5f106a0c6401f8d690ed605e42ea806313f100fe007800118be1b7c366826113f206f43ca8cd08013013c0078001007e031c01c803f0096019c00880010012004c00a801718ba021e1c58f8280130004004404b801e004404380670002031c36f80c50026005c02581d71681021e007800102f6031a033c00f0002031c043800f000202ec00a8d5303ba147c8678067064e1b7c008808b001e360c59e815907ae0e7c4688f8f0f9a0cbc2818f3304f5021e00780010485018e113838e807f00fc027c02b04b500fe000803f009e2c34008803717d2401400b404f8022101400082b103da33cc83d802918ba03141c3868d009e073c3d886eb03f206e201fc00f000200fc007800100c627e4007800100c6031404384930add021e007800118ca0bcc6c180670b5e3cb433c867b0d521aac26a852f094a3602031c00f0022000401b81cf167a42a4189822710d2360c418801312f2005a018c02b1bd500b67c984050ab21652008c08b0021009660487a31c3900460318013002e00440008024802300b40098017010e018c0478497011a02441898031055e0e2c0088c70812305d44258b48811b004c00b808d10962832047c013002e021c0318c7b16a60e2c0a28a10805b004c00b808700c600a4016838b02ea05142ef408d8026005c10b8dd2810f003c6eb800f010e003c0464087810e368a046c00102c1021e0168fca80f706340f080f080ef07dc0e581b480c7000469e88b3109600b46ce4049800a11e2004c0091aad010600780ff0be205aa01fc0091aa500ae10b801f8026005e00b801f003a2d7200fc001002e2ce4425906e802f003c00e801f0092007c015884b002e0c34652402b810e005e01f801d002e018c18981db00560104702402b802e00fc031831303b6007c425802a80c7018c00fc00f007e007c0008133017500fe0008d5b003a01ec01f4063803e01da01fc00f011a007c6fd8df91bd20c4c020803f0d0e3af43038dfc808300e40208063003a37a4789800f16ba005c0ac80011aa237ec00f80cd010e0e2c2ba8aa31f8e20d4003832f1806210467b4063803e00746fc4041803a37fa015c23d09ed005e00080171a7e00746cf884b1409007e0008017008200ac69f801f00c500ae00e8041012a007c0488aa3011e00ac25d8b5d1bd200bc3ea81a10bee001403f402b803a010404a801f012e2d740208095003e00746ff8091011e00bc0018ebd005637a204bc01d0082025400f8aa3000a07fa04ac01d0122023c02080011f1614540e78d5b167242a41c582271f3a35c413e83bb1061024600e80410002318400f8c84811f003c0208001011d01060078041000235b400e8048811307d411d81b4808301040448017003a38046cf8aa31bd206846018033000a13040524041808202260448095109639f44258ac9002e371c0488e2c812b003c04482a700022a1c06280d31aea35bc28d8dd918c20e347ce8d710b8e16bc6ad82eb073e0b8c41740898da615240448549002e281424b8e27158602460d084c1130a0082047cd6d003e00746fd408d803a2a8a043c01d1909007e0e790a90a2a05a424a884b04ae04e4850836b04b21bc400f84c5087901ee42587a88083000402040499bf6212c0244077803a37e4425891480c700746cf4041803a354200bc017085e130c00e801704fe235201fcdf908c2381201ac079000a0b3416782d1065e0d043738062804f02e426b8f23004d00b600a801d04ee0cec007802d003a005408d8017007e00d46d9403f8236005c1454035806a00b400a801d00ba046c00b882717e6015c444901f07fa26d46dd4035805a005408d8017152900b6007801d042e0054014811b002e09dc01a802d15322a6c51f871920a100d60078029002a007408d80171b9a2fec6eb835320a100b60078015003a09dc10b80290236005c016838b19d6372c2cf8b50805b003c00a801d04ee085c08d8017005a33ac6e58bf9006a26b2016c00f00520b8c15a867b1db2005400e82770162085c08d801709660dd41d282cd09ea1be41cf83f7075615c405c89b3095a1d8a00ec029002a046c00b8013003a00fc0208dc1152e01dc5fa802d169901de007811b002e36fc42b88050262339c8428dae808300740178033006e00fc00a80290026010457e4047838a030a020c00f10ae20140d081311c462afc72d8e5d210a343a01fc01d002a046c00b8a05006e00cc48a81a1125500760148013003a00fc0208969009209340238e2c8093003c0098920808f00a400e803f002601044b480070bee19fc44382888083003c00e803f002a00a4009821511ea0a5c02084971cda38b41c5884f0cb619ec4958ed90bda12cc1fe80eb01ad01060098e270026007400a8b7f0082067c4954041801e004c73380290716005400e803f1cea275c4e9811b002e28140c08005045a01a43e082050e820e8416e82e108460eb201fc0130be9007601480150026152403d804700820e2c0248097108a059c03b82b5056e00741aa8891112a2b0c16f80870d2e) (ReplayFast.packedGroup 6 0x12dc10b80db030e01c417481c103a217042a0811d09d900b633b88b1025a04bc08585570382123401681b504ba428c00984f30a0e1cfc00b402d8116003c458812d0aae070424684930072148c0168305003e0c5410b82470b861082016c013002e09dc03d401b80221c543b8801b0c71008e01180008057004451981e515c500760148a58803300a4588401591520e241c5816e8017003c5958a31135a2e52004c7910021001e00780010016001c009801705920044007802b1c7e2acc01b80050eae11e42fc86510d2218643998b70800f00040058015000e00a464140078002002c003802d003a004401f802d005600dc179800904ee012c00c80fb00822dda00cc011005a00fc0158009009609dc01b82f316ea0064026875700b6197c0ea810d0dc6393a00cc011005609dc01b86af01d6050411b8587077e0cbc09380d700320ff43c78e4e8097004413b802b006e0bcc7298b790083056418b88350676013201fc02d0056004c00b800904ee012a016c015009d001e0088001001600540158037007e010467a80070bf218640088df1005a2d6c34080731801010601f8001001600ac02b80411a16341c00f8011001203ec6864041802200040058015005600dc05c8873008209343178e5911861b8c72a4057802200ac01b801d00120cec02e805710d60ff402c8011136a307472983d516f101664da8d0c807f0004005803f00b200540158aa1156e018455c801d00121b1c25f8abc80c300440e282250ffa2af40ea89f280b3004401582f3074a2adc53985730766005c167832f064e28ac0ac831711721b6c050816703a61d4201fc00100160054015803f0762005c55080090097012c55e403f8002002c015803f009723ac008403f957a0044000800b005600dc0828f930d2e00440158405002a00dc0168009045a005c1548910805b3c4c6f84015802200ac01b884b005a005401f8ab7157629cc07d83b5157a041418b8a2a807f004400a802d109600ac01f8c9b193a313c07d8007193e1df4589403f802a00b40118011109600ac01b802100ae012407a869d0c2618840098017203e00fc3d983a5006a05f201fc00f10962144174839b07e208f40ca8e56805b003c42581df00220de4425802b005a391c7248e4b156a326407d8e4d06f6001431b8020805b004442583790056125c72a8abb193a00b434e80490932008419d8016805b212c47886f51cb100ae016884b0056242a018c23300ed00b601f802d007e00c40258d011562001c008801d0dc60cec71d898f182100fe01884951bd641643cc4031807e00c2027c0130f3209dc00b403f805a00fc025ce33003a125c13b8e38807f003c008802d1c6238dc680801d00520cec114402d842e007200cc11501d621241328259019d002e000800b003e006410b8ab08033006410b884b12150066008808b0926085c6f58b6f1a9600e471d8797016a0014680807f01e61a4c075804b035a208408c4015801e212c0ef400b8002002c4b2808b002200e400a800b044e00dc24988210496058c08c803f00fe00640278df702fe2af2005c015007200b40de800b00b201fa025c0eb009501660858856805b004400a8039006e124c0168163023204c401f807f0032013c55e8b7900c225f4197833505a20b2c00b404f802200dc1628405002e14ac4448aa08033003c0088ded1c8a0064559404b8116003c18280cf0be210d422980fc807f00fc07581ac807f00fc2f640418022101401b809b002e407c2958007154100fe008803703aa0db403a80e5007e005c020804b009e14ac491404f801e325c55980a91a05012e008800f006e1e5c80f8dec80832af464f80a91a1900fe00889fd13621e5c4ec402d807e124c2ab88d90232053c0e0802d0ed204b40f8812b002203bc01b816700b201ac3c1806f0ca2005c4fe85fc805b0854016403f851a01f200ac01501120bcc00a88510926070408c85570466376403b848d0046021411780e109da42c485140238676007a00ac8510216072c00a8023108e07dc0d886af005b23640368084802b07d4096400b803e004401b800b1bee2af45bc80050662075402d400b801e004401b800b000a2acc2958aa0801700440078037203e20ac6f640098a5a0042000c009002a003c0088001012602ec59b802f0016089c01686970d3a3b6434580390ed60bfc1978011001e2a1459b802f009221cc18c8cd10f6e2584080829e805b003c0008227007e07ac1c780c5012602ec6af8c5f11e200b201fc011045a00b601c8d688017024c00581eb0072003c008800118be2a1405d8b37005e357c6b4876b005a194437681430b26059c2d6803f0d2e1a7476c868b009221cc17f83190cce334201fc00111e23cfc0cc80c4805b00440078d691abe2a1405d8b37005e3b6c3ab88631f260c6466883a50081002e008808b0002317c542809301762cdc0178493007e1a6c32e87eb0296194432781c50016001c0028edb018a005c6688319005a10046b4402d801e1bac6af802d1fce359a01fc011001e00046af8c5f150a024c05d8b37005e00fc00b804b000e09346b381470471012e0008b3701262a1401f80170176334402581af0cbe1d5c055404b800233440a78c5f150a124c0ea8065009600140758318809700440078001166e05440aa8d5f012602ec0178951129a)) (q (ReplayFast.packedGroup 5 0x4c4014812b1622337c64640178e0600741c5814512ed004e0088033000a0b8c034802916221744643400b8116008c0038001002604b40988137005a002c00f812f077e09dc0b380e5042e262400b801b005600c400282e3008601a400c4031811600444c4812f02ce00c409f8703002204bc0b381e5008e051456840318c06125c7ed8a68805704bc0b38031005628cc4698ace8063001402d85f71fb62c6a00dc00f0036125c56c805b1729006e0078adf00b62e6a00bc00f130e25140148fdb0716180c4e78011028a0794618400b803e00040038023025a00b40988013025e059c0058017006200dc00d838b0051006e0078c391492006c5804037801e00dc61b8bbf149226cc5ea4037802200c401b8a3b149a12a43288336806f00dc61f801b160500de24b884f0cf600a476c89b306ea2f741d284f48063003c5208bb7180e30248428bcc802f00440078001025e059c15c8007004604b40168131002600cc00b8369006203d43098037008e2c441c58e0f02da0d3455340378022001c00084790cfe1a74011802d1302010200bc12d0262005c02d8036802f003c0088013025a002c29280170262012c097816700622b6c0ac803680970044019812f02ce260c7a1865108f23cdc0a18005045a014200bc011002604b409781670066012c00b8047026200da025c00f001a001440b838b14f100de0088033006e17dc79b80051449011e008800f00b6056456d838b14c900de007867f007e011c01b82e31656271c5854047801e288c7ed8a30807f003c58d8fdb172900de7a280288017003c008802d002600dc01f804700160dcc0ac80dc80170044019812f02ce012c026800500b63d1c005404d801e0044019804d15b60564005404d802200cc38290230eaa3cdc40b86330c0619843678a7d038a04344e8814302a6055c298826d07cd012e0078011009629fc533900915b9012e008800f0066001432d84791e863a7a023c00f002200cc393836908f219fc0208705191e38644438aaa8083004400780331c1e196c553403f801e00dc016801306ba22b401f8041148230244d68bcc808300a400881c5008e05640204047949a1e545ec404194421e54579403f802200bc02a8a2115e62c0c0238af8806f003c008812d073e04bc0b3802d00620d744568037005e042c08380550e9a2be201bc011001e005c09f86850ca219f44c1884f149100c6008800f0066005c09f800d000a205c32884a914f100b6096802d025a04dc00f83bf00620a4a016c137002204bc0b380210066212c03881cb036a089c7d3800d0f4e206200bcf4f0021004e85e802d0026005c007812f0926) (ReplayFast.packedGroup 4 0x1cd4029879c802f003c52482e3186d00560048013001e28c41718b94802700240098017042e005200bc00f0012004c00b83110f0a28c200bc00f16010056004800f1711004e008800f005e1c540098159063a059c28182b30cf218643458045042e1d0c197830f0ff1002610b800880271f3c00840098022002403f8013187e2f040438c2e8027022c00489890042125c0098011001e002401081d52056017c7ed86610356043435a81bd06c20054100850f007500563718c4a802700a45db4009801e0024428884b03ee01ec1cd8217047a23d42f880d68013085c0098009002a0e2c01c81d51e8600441c5866100921ad456b81451471004e00480150072085c0098017092e017a00bcaa9004a382200ac02914b200440028039192200cc80f8217190d004e80380108013085c008800f00660024428884b03ee0ba41cd83f1047a06540098819142a1c1443889a11d19004e009849715022bb451b8a6915aa00343924013802200cc00a865a8013004401980090026080400b800505c601a4014803d190d005e0088017146a28bc0438a22802f00741c5814515a229dc0068f96801300245198acf0416298a004c011006600142fb80030bf21a743088623007e004401a83a506ea0e2c65880091981004e0088033002e0014171801300d2))) (q (q (ReplayFast.packedGroup 3 0x1401781d5000614941c9839f0f420ae400b800f109607dc2b9839b08fa020c38480b904c5000e008800f0012004c00a807f00f200bc00181f704ae34a474f82e308dd000e00880090026005403f800300f200bc15c8017801e383c171846f02da08042f340038022003c03c8005092600bc0ea87970662000c0de8611004e15dc110811902621efc2e68e9e802b003c0ea8adb14c2005456c801715ba125c2dc4017801e20e4553849710962b7a00ac00f05a20b342498ad9001e204c2b1871e8027003c00880090996004c16882cd059602b41978017002a056418e883515b2085c47a8acd064e02041af86db094e) (ReplayFast.packedGroup 2 0x80438f4015801e2c640ea800f002200cc5b08011001e17f432f810d0f2e1722009c00f0002001c011800b0006004c0048b96800700440078013001200bc00a8003187232f403c8e9d05c611bc69382011e4d000e0078003001232ec00b884b1f99005e00780291911000e008800f0012004c00a807f00f2)) (q (ReplayFast.packedGroup 1 0x240028851109600840fb82e900660e6c1f88195001e28c45ca8b2b01ba26b2002c00f0002001c011800b00060024009807f002a00340028a7915b2) (ReplayFast.packedGroup 0 0x7c008800f0002001c011800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27119 : (runProg 6 (evenMask 217) (s27119,get4 s27119 0) p27119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h77 h82 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s27119 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5674,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1406,Z6642,Z1406,Z1406⟩,⟨Z2301,(R Z7118 u98 98),Z2301,Z2301⟩,⟨Z3327,Z7702,Z3327,Z3327⟩⟩,⟨⟨(R (R Z400 u68 68) u70 70),(R (R Z5954 u68 68) u70 70),(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R u96 Z1604 96),(R Z6777 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R Z7237 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3651,Z7796,Z3651,Z3651⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6184 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R Z6894 u70 70),Z1899,Z1899⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7354 u98 98),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3885⟩,⟨⟨(R u119 Z1189 119),Z6468,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7004 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z3103 u116 116),(R Z7612 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z5148⟩⟩,⟨⟨⟨Z159,Z5750,Z159,Z159⟩,⟨(R u96 Z1456 96),(R (R Z6713 u68 68) u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2342,Z7138,Z2342,Z2342⟩,⟨Z3384,Z7731,Z3384,Z3384⟩⟩,⟨⟨Z521,(R Z6022 u68 68),Z521,Z521⟩,⟨(R u96 Z1653 96),(R (R Z6829 u68 68) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7257 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3718,(R Z7821 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u51 Z955 51),Z6244,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1958,(R (R Z6915 u70 70) u74 74),Z1958,Z1958⟩,⟨(R u113 Z2939 113),Z7375,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4803⟩,⟨⟨(R u96 Z1244 96),Z6514,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z7024 u70 70) u116 116),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3151,Z7635,Z3151,Z3151⟩,Z5362⟩⟩,⟨⟨⟨Z267,Z5801,Z267,Z267⟩,⟨(R u77 Z1508 77),(R Z6737 u68 68),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2390 112),(R Z7160 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3456,(R Z7751 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z6074 u70 70),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u51 Z1784 51),(R Z6849 u68 68),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7278 u74 74) u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3823⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6290,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2014,(R Z6966 u70 70),Z2014,Z2014⟩,⟨Z2995,Z7570,Z2995,Z2995⟩,Z4902⟩,⟨⟨Z1311,(R Z6562 u98 98),Z1311,Z1311⟩,⟨Z2225,(R (R Z7047 u74 74) u116 116),Z2225,Z2225⟩,⟨Z3202,(R Z7654 u116 116),Z3202,Z3202⟩,Z5455⟩⟩,⟨⟨⟨Z322,Z5857,Z322,Z322⟩,⟨(R u96 Z1557 96),(R (R Z6757 u68 68) u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),(R Z7218 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3561,Z7773,Z3561,Z3561⟩⟩,⟨⟨(R u77 Z707 77),Z6126,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1833,(R Z6868 u68 68),Z1833,Z1833⟩,⟨Z2776,Z7331,Z2776,Z2776⟩,Z3862⟩,⟨⟨(R u82 Z1134 82),(R Z6426 u116 116),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u112 Z2065 112),(R Z6985 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,(R (R Z7591 u98 98) u116 116),Z3035,Z3035⟩,Z5030⟩,⟨⟨Z1375,Z6596,Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R Z7097 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,(R Z7676 u116 116),Z3264,Z3264⟩,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5702,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1411,Z6652,Z1411,Z1411⟩,⟨(R Z2319 u13 13),(R Z7122 u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3335,(R Z7706 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z471,(R Z5978 u68 68),Z471,Z471⟩,⟨(R u96 Z1608 96),(R Z6810 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2507 113),(R Z7241 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3663,Z7802,Z3663,Z3663⟩⟩,⟨⟨(R u82 Z922 82),(R (R Z6194 u74 74) u98 98),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6899 u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 Z2870 119),(R Z7359 u98 98),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4744⟩,⟨⟨(R u119 Z1193 119),Z6482,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2144,(R Z7009 u70 70),Z2144,Z2144⟩,⟨Z3109,Z7617,Z3109,Z3109⟩,Z5160⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5759,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1471,(R (R Z6719 u68 68) u70 70),Z1471,Z1471⟩,⟨(R u48 Z2361 48),Z7143,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,(R Z7736 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z533 u9 9),(R Z6038 u70 70),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z6833 u68 68) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 Z2635 51),(R Z7262 u74 74),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3757,Z7830,Z3757,Z3757⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6254 u98 98),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1974 u70 70),(R Z6924 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2959,Z7380,Z2959,Z2959⟩,Z4817⟩,⟨⟨Z1255,Z6532,Z1255,Z1255⟩,⟨Z2193,(R Z7029 u70 70),Z2193,Z2193⟩,⟨Z3156,Z7640,Z3156,Z3156⟩,Z5373⟩⟩,⟨⟨⟨Z300,Z5811,Z300,Z300⟩,⟨(R u77 Z1512 77),(R Z6741 u68 68),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2405 48),Z7170,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3517,(R (R Z7756 u98 98) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z6079 u70 70) u116 116),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6854 u68 68),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2726 113),(R Z7284 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3831⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6406,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u119 Z2019 119),(R Z6971 u70 70),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2999,Z7575,Z2999,Z2999⟩,Z4928⟩,⟨⟨Z1337,Z6570,Z1337,Z1337⟩,⟨Z2230,(R Z7052 u74 74),Z2230,Z2230⟩,⟨Z3207,Z7659,Z3207,Z3207⟩,Z5464⟩⟩,⟨⟨⟨Z335,Z5864,Z335,Z335⟩,⟨(R u96 Z1561 96),(R (R Z6762 u68 68) u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R Z7222 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩,⟨⟨(R Z748 u13 13),Z6140,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z6873 u68 68) u116 116),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2782,Z7335,Z2782,Z2782⟩,Z3869⟩,⟨⟨Z1151,Z6442,Z1151,Z1151⟩,⟨(R u112 Z2073 112),(R Z6990 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3047 u115 115),(R Z7596 u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5056⟩,⟨⟨Z1388,(R Z6606 u116 116),Z1388,Z1388⟩,⟨(R u112 Z2269 112),(R Z7101 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7688 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5507⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5715,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1432 32),(R Z6666 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u77 Z2328 77),(R Z7129 u98 98),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3351,Z7713,Z3351,Z3351⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z5993 u68 68),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),(R Z6815 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2553 113),(R Z7247 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3670,(R Z7807 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u82 (R u66 Z926 66) 82),(R Z6206 u74 74),(R u82 (R u66 Z926 66) 82),(R u82 (R u66 Z926 66) 82)⟩,⟨Z1930,(R (R Z6906 u70 70) u74 74),Z1930,Z1930⟩,⟨(R u113 Z2924 113),Z7363,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4758⟩,⟨⟨(R u32 Z1210 32),(R Z6494 u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2153,(R Z7014 u70 70),Z2153,Z2153⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7622 u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5189⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5783,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1497,(R (R Z6724 u68 68) u70 70),Z1497,Z1497⟩,⟨(R u112 Z2376 112),Z7147,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3418,(R Z7741 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6056 u70 70),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6840 u68 68) u98 98),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2645,(R (R Z7266 u74 74) u116 116),Z2645,Z2645⟩,⟨Z3762,(R Z7841 u116 116),Z3762,Z3762⟩⟩,⟨⟨Z989,Z6266,Z989,Z989⟩,⟨Z1981,(R Z6930 u70 70),Z1981,Z1981⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7385 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4868⟩,⟨⟨Z1281,(R Z6542 u98 98),Z1281,Z1281⟩,⟨Z2203,(R Z7036 u70 70),Z2203,Z2203⟩,⟨Z3175,(R Z7644 u98 98),Z3175,Z3175⟩,Z5410⟩⟩,⟨⟨⟨Z307,Z5815,Z307,Z307⟩,⟨(R u32 Z1532 32),(R Z6746 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2427,(R Z7179 u74 74),Z2427,Z2427⟩,⟨Z3524,(R Z7761 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z6090 u70 70),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1818,(R Z6858 u68 68),Z1818,Z1818⟩,⟨Z2750,(R Z7322 u98 98),Z2750,Z2750⟩,Z3849⟩,⟨⟨Z1098,(R Z6411 u98 98),Z1098,Z1098⟩,⟨Z2025,(R Z6975 u70 70),Z2025,Z2025⟩,⟨(R u51 Z3007 51),Z7579,(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4957⟩,⟨⟨(R u82 Z1351 82),Z6576,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2236,Z7059,Z2236,Z2236⟩,⟨(R Z3232 u55 55),Z7664,(R Z3232 u55 55),(R Z3232 u55 55)⟩,Z5476⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5869,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1577 32),(R Z6768 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2475 112),(R Z7227 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3617,(R Z7782 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z775,Z6150,Z775,Z775⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R Z6884 u70 70) u74 74),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨(R u119 Z2822 119),Z7341,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3873⟩,⟨⟨(R Z1173 u55 55),Z6452,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2084,(R (R Z6994 u70 70) u98 98),Z2084,Z2084⟩,⟨Z3052,Z7600,Z3052,Z3052⟩,Z5067⟩,⟨⟨Z1395,Z6620,Z1395,Z1395⟩,⟨(R u112 Z2279 112),Z7107,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7692 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5610⟩⟩⟩,⟨⟨⟨⟨Z146,Z5743,Z146,Z146⟩,⟨(R u96 Z1446 96),Z6688,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2338,(R Z7134 u98 98),Z2338,Z2338⟩,⟨Z3375,(R Z7720 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z517,(R Z5998 u68 68),Z517,Z517⟩,⟨(R u96 Z1649 96),(R Z6821 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R (R (R Z7251 u74 74) u98 98) u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3703,Z7816,Z3703,Z3703⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z6224 u74 74),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1937,(R (R Z6910 u70 70) u74 74),Z1937,Z1937⟩,⟨(R u113 Z2933 113),Z7368,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4775⟩,⟨⟨(R u96 Z1235 96),Z6504,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2183 u98 98),(R Z7019 u70 70),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3137,Z7631,Z3137,Z3137⟩,Z5277⟩⟩,⟨⟨⟨Z249,Z5796,Z249,Z249⟩,⟨(R u77 Z1502 77),(R (R Z6730 u68 68) u70 70),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2386 112),Z7153,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R Z7746 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z567,(R Z6066 u70 70),Z567,Z567⟩,⟨Z1765,(R (R Z6845 u68 68) u98 98),Z1765,Z1765⟩,⟨(R u113 Z2712 113),(R Z7271 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3810⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z6274,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2004,(R Z6962 u70 70),Z2004,Z2004⟩,⟨Z2987,Z7391,Z2987,Z2987⟩,Z4875⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6550 u98 98),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2214,(R (R Z7043 u74 74) u98 98),Z2214,Z2214⟩,⟨Z3189,(R Z7650 u98 98),Z3189,Z3189⟩,Z5422⟩⟩,⟨⟨⟨Z318,Z5841,Z318,Z318⟩,⟨(R u96 Z1547 96),(R (R Z6753 u68 68) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R Z7185 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3553,(R Z7768 u98 98),Z3553,Z3553⟩⟩,⟨⟨Z671,(R Z6102 u74 74),Z671,Z671⟩,⟨Z1822,(R (R Z6863 u68 68) u116 116),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7326 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3855⟩,⟨⟨Z1105,Z6418,Z1105,Z1105⟩,⟨(R u48 Z2050 48),(R Z6981 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,Z7586,Z3018,Z3018⟩,Z5001⟩,⟨⟨Z1364,(R Z6580 u116 116),Z1364,Z1364⟩,⟨Z2240,Z7063,Z2240,Z2240⟩,⟨Z3250,Z7670,Z3250,Z3250⟩,Z5491⟩⟩,⟨⟨⟨Z354,Z5883,Z354,Z354⟩,⟨(R u96 Z1599 96),(R Z6772 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2479 112),(R Z7231 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3635,Z7789,Z3635,Z3635⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6164,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6890 u70 70),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7345,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3878⟩,⟨⟨(R u119 Z1181 119),Z6460,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7000 u70 70) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3078,Z7605,Z3078,Z3078⟩,Z5107⟩,⟨⟨Z1401,(R Z6629 u116 116),Z1401,Z1401⟩,⟨(R u112 Z2286 112),Z7111,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,Z7697,Z3321,Z3321⟩,Z5647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5677,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1407,Z6644,Z1407,Z1407⟩,⟨Z2306,Z7119,Z2306,Z2306⟩,⟨Z3328,Z7703,Z3328,Z3328⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z5956 u68 68) u70 70),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u96 Z1605 96),(R Z6778 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R (R Z7238 u74 74) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3656,(R Z7797 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6186 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6895 u70 70) u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2840,(R Z7355 u98 98),Z2840,Z2840⟩,Z4738⟩,⟨⟨(R u119 Z1190 119),(R Z6472 u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7006 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3104 u116 116),Z7613,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z5157⟩⟩,⟨⟨⟨Z161,Z5751,Z161,Z161⟩,⟨(R u96 Z1457 96),(R (R (R Z6714 u68 68) u70 70) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),(R Z7139 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,(R Z7733 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z522,(R Z6030 u70 70),Z522,Z522⟩,⟨(R u96 Z1654 96),(R Z6830 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u51 Z2600 51) u55 55),(R Z7258 u74 74),(R (R u51 Z2600 51) u55 55),(R (R u51 Z2600 51) u55 55)⟩,⟨Z3733,(R Z7822 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u51 Z956 51),Z6246,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1971 u98 98),(R (R Z6916 u70 70) u74 74),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2942,Z7376,Z2942,Z2942⟩,Z4804⟩,⟨⟨(R u96 Z1245 96),Z6522,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7025 u70 70) u116 116),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3152,Z7636,Z3152,Z3152⟩,Z5368⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5807,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u77 Z1509 77),(R (R Z6738 u68 68) u98 98),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2402 48),(R Z7161 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3465,(R Z7752 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z614 u74 74),(R Z6076 u70 70),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u51 Z1785 51),(R (R Z6850 u68 68) u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7280 u74 74) u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3826⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6292,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u119 Z2015 119),(R Z6968 u70 70),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2996,Z7571,Z2996,Z2996⟩,Z4903⟩,⟨⟨Z1313,(R Z6564 u98 98),Z1313,Z1313⟩,⟨Z2226,(R Z7048 u74 74),Z2226,Z2226⟩,⟨Z3204,Z7655,Z3204,Z3204⟩,Z5459⟩⟩,⟨⟨⟨Z323,Z5859,Z323,Z323⟩,⟨(R u96 Z1558 96),(R (R (R Z6758 u68 68) u74 74) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),(R Z7219 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3572,Z7774,Z3572,Z3572⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6130 u98 98),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1834,(R (R Z6869 u68 68) u116 116),Z1834,Z1834⟩,⟨Z2777,Z7332,Z2777,Z2777⟩,Z3866⟩,⟨⟨(R u82 Z1139 82),(R Z6428 u116 116),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u112 Z2067 112),(R (R Z6986 u70 70) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3041,(R Z7592 u98 98),Z3041,Z3041⟩,Z5039⟩,⟨⟨Z1376,Z6600,Z1376,Z1376⟩,⟨(R u48 Z2254 48),Z7098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7677 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5704,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1414 32),(R Z6656 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2320 u13 13),Z7126,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3337,Z7707,Z3337,Z3337⟩⟩,⟨⟨Z472,(R Z5986 u68 68),Z472,Z472⟩,⟨(R u32 Z1642 32),(R Z6811 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),(R (R Z7242 u74 74) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3665,(R Z7803 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u82 (R u66 Z923 66) 82),(R (R Z6196 u74 74) u98 98),(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,⟨Z1924,(R (R Z6901 u70 70) u74 74),Z1924,Z1924⟩,⟨(R u119 Z2876 119),(R Z7360 u98 98),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4745⟩,⟨⟨Z1195,Z6484,Z1195,Z1195⟩,⟨Z2145,(R (R Z7010 u70 70) u116 116),Z2145,Z2145⟩,⟨Z3115,(R Z7618 u116 116),Z3115,Z3115⟩,Z5163⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5770,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1477,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1477,Z1477⟩,⟨(R u48 Z2363 48),Z7144,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,(R Z7738 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R Z536 u9 9),(R Z6050 u70 70),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1658 96),(R Z6836 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 Z2636 51),(R Z7263 u74 74),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3758,(R Z7835 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6256 u98 98),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z6925 u70 70),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2962,Z7381,Z2962,Z2962⟩,Z4831⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6534 u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2200,(R Z7030 u70 70),Z2200,Z2200⟩,⟨Z3157,Z7641,Z3157,Z3157⟩,Z5375⟩⟩,⟨⟨⟨Z302,Z5812,Z302,Z302⟩,⟨Z1514,(R (R Z6742 u68 68) u116 116),Z1514,Z1514⟩,⟨(R u48 Z2407 48),Z7172,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3519,(R (R Z7757 u98 98) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z6080 u70 70) u116 116),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6855 u68 68),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2734,(R Z7290 u74 74),Z2734,Z2734⟩,Z3842⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6408,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u119 Z2020 119),(R (R Z6972 u70 70) u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u51 Z3004 51),Z7576,(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4930⟩,⟨⟨(R u82 Z1338 82),Z6571,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2231,Z7056,Z2231,Z2231⟩,⟨Z3208,Z7660,Z3208,Z3208⟩,Z5473⟩⟩,⟨⟨⟨Z346,Z5865,Z346,Z346⟩,⟨Z1570,(R (R Z6763 u68 68) u74 74),Z1570,Z1570⟩,⟨(R u112 Z2472 112),(R Z7224 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3614,Z7779,Z3614,Z3614⟩⟩,⟨⟨(R u77 Z761 77),Z6142,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),(R Z6875 u68 68),(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨Z2783,Z7336,Z2783,Z2783⟩,Z3870⟩,⟨⟨Z1159,Z6444,Z1159,Z1159⟩,⟨(R u112 Z2074 112),(R Z6991 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3049 u115 115),Z7597,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5058⟩,⟨⟨Z1389,(R Z6608 u116 116),Z1389,Z1389⟩,⟨(R u112 Z2273 112),Z7104,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7689 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5716,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1440 96),(R Z6668 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R Z7130 u98 98),Z2332,Z2332⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z5994 u68 68),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1646 96),(R Z6816 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R Z7248 u74 74) u98 98),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,⟨Z3680,Z7810,Z3680,Z3680⟩⟩,⟨⟨(R u82 Z927 82),(R Z6208 u74 74),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1931,(R (R (R Z6907 u70 70) u74 74) u98 98),Z1931,Z1931⟩,⟨(R u113 Z2927 113),(R Z7364 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4760⟩,⟨⟨(R u32 Z1221 32),Z6498,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2156,(R Z7015 u70 70),Z2156,Z2156⟩,⟨(R (R Z3130 u53 53) u57 57),Z7624,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5213⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5784,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u77 Z1498 77),(R (R (R Z6725 u68 68) u70 70) u116 116),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2377 112),Z7150,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,(R (R Z7742 u98 98) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6058 u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6841 u68 68) u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2646,(R Z7267 u74 74),Z2646,Z2646⟩,⟨Z3763,(R Z7842 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z999,Z6268,Z999,Z999⟩,⟨Z1988,(R Z6959 u70 70),Z1988,Z1988⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7386 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4869⟩,⟨⟨Z1287,(R Z6544 u98 98),Z1287,Z1287⟩,⟨Z2204,(R Z7037 u74 74),Z2204,Z2204⟩,⟨Z3176,(R Z7645 u98 98),Z3176,Z3176⟩,Z5411⟩⟩,⟨⟨⟨Z308,Z5816,Z308,Z308⟩,⟨(R u32 Z1534 32),(R (R Z6748 u68 68) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R Z7180 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3525,(R Z7762 u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z6094 u70 70),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1819,(R Z6860 u68 68),Z1819,Z1819⟩,⟨Z2754,Z7323,Z2754,Z2754⟩,Z3852⟩,⟨⟨Z1099,(R Z6412 u98 98),Z1099,Z1099⟩,⟨(R u48 Z2038 48),(R (R Z6976 u70 70) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u51 Z3008 51),Z7581,(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4970⟩,⟨⟨(R Z1356 u74 74),(R Z6577 u116 116),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2237,Z7060,Z2237,Z2237⟩,⟨(R Z3233 u55 55),Z7665,(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z5478⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5870,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1579 32),(R (R Z6769 u68 68) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2476 112),(R (R Z7228 u74 74) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3618,(R Z7784 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z777,Z6158,Z777,Z777⟩,⟨Z1871,(R Z6885 u70 70),Z1871,Z1871⟩,⟨(R u119 Z2823 119),Z7342,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3874⟩,⟨⟨Z1175,(R Z6454 u98 98),Z1175,Z1175⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z6995 u70 70) u98 98) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3054,Z7602,Z3054,Z3054⟩,Z5092⟩,⟨⟨Z1396,Z6622,Z1396,Z1396⟩,⟨(R u112 Z2280 112),(R Z7108 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3317,(R Z7694 u98 98),Z3317,Z3317⟩,Z5618⟩⟩⟩,⟨⟨⟨⟨Z148,Z5744,Z148,Z148⟩,⟨(R u96 Z1450 96),Z6704,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u77 Z2339 77),(R Z7135 u98 98),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3378,(R Z7721 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z518,(R Z6004 u68 68),Z518,Z518⟩,⟨(R u96 Z1650 96),(R Z6822 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7252 u74 74) u98 98),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3704,Z7817,Z3704,Z3704⟩⟩,⟨⟨Z936,(R Z6226 u74 74),Z936,Z936⟩,⟨Z1942,(R (R (R Z6911 u70 70) u74 74) u116 116),Z1942,Z1942⟩,⟨(R u113 Z2934 113),Z7369,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4777⟩,⟨⟨(R u96 Z1236 96),Z6506,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7020 u70 70),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3138,Z7632,Z3138,Z3138⟩,Z5278⟩⟩,⟨⟨⟨Z261,Z5798,Z261,Z261⟩,⟨(R u77 Z1504 77),(R (R Z6731 u68 68) u74 74),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2387 112),Z7155,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,(R Z7747 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z568,(R Z6068 u70 70),Z568,Z568⟩,⟨(R u51 Z1773 51),(R (R Z6846 u68 68) u98 98),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2713 113),(R (R Z7272 u74 74) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩,⟨⟨Z1042,Z6282,Z1042,Z1042⟩,⟨(R u119 Z2009 119),(R Z6963 u70 70),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2989,Z7397,Z2989,Z2989⟩,Z4876⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6552 u98 98),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2217,(R Z7044 u74 74),Z2217,Z2217⟩,⟨Z3191,(R Z7651 u98 98),Z3191,Z3191⟩,Z5436⟩⟩,⟨⟨⟨Z319,Z5847,Z319,Z319⟩,⟨(R u96 Z1548 96),(R (R (R Z6754 u68 68) u74 74) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),(R Z7215 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3557,Z7769,Z3557,Z3557⟩⟩,⟨⟨(R Z694 u13 13),Z6106,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1828,(R Z6864 u68 68),Z1828,Z1828⟩,⟨(R (R Z2759 u50 50) u53 53),Z7327,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3859⟩,⟨⟨(R u82 Z1122 82),Z6420,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u112 Z2058 112),(R (R Z6982 u70 70) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3019 51),(R Z7588 u98 98),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z5022⟩,⟨⟨Z1371,Z6584,Z1371,Z1371⟩,⟨Z2241,Z7065,Z2241,Z2241⟩,⟨(R u119 Z3251 119),Z7671,(R u119 Z3251 119),(R u119 Z3251 119)⟩,Z5492⟩⟩,⟨⟨⟨Z365,Z5923,Z365,Z365⟩,⟨(R u96 Z1600 96),(R (R Z6773 u68 68) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2480 112),(R (R Z7232 u74 74) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3637,Z7790,Z3637,Z3637⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6170 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6891 u70 70) u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7346,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3881⟩,⟨⟨(R u119 Z1184 119),Z6462,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2110,(R Z7001 u70 70),Z2110,Z2110⟩,⟨Z3081,(R Z7606 u116 116),Z3081,Z3081⟩,Z5120⟩,⟨⟨Z1402,(R Z6630 u116 116),Z1402,Z1402⟩,⟨(R u112 Z2287 112),(R Z7112 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,Z7698,Z3323,Z3323⟩,Z5649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5679,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1408,Z6646,Z1408,Z1408⟩,⟨Z2312,Z7120,Z2312,Z2312⟩,⟨Z3331,Z7704,Z3331,Z3331⟩⟩,⟨⟨(R Z403 u70 70),(R Z5958 u68 68),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1606 96),(R (R Z6808 u68 68) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z7239 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3658,Z7798,Z3658,Z3658⟩⟩,⟨⟨(R u82 Z920 82),(R Z6188 u74 74),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6896 u70 70),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2865 u55 55),(R (R Z7356 u98 98) u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4742⟩,⟨⟨Z1191,Z6474,Z1191,Z1191⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7007 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3105,Z7615,Z3105,Z3105⟩,Z5158⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5757,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u96 Z1458 96),(R (R Z6715 u68 68) u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),Z7140,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,(R Z7734 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z529,(R (R Z6034 u70 70) u74 74),Z529,Z529⟩,⟨(R u96 Z1655 96),(R Z6831 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 Z2633 51),(R (R Z7259 u74 74) u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3735,Z7824,Z3735,Z3735⟩⟩,⟨⟨(R Z957 u17 17),Z6250,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z6919 u70 70),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2946,(R Z7377 u116 116),Z2946,Z2946⟩,Z4805⟩,⟨⟨(R u96 Z1247 96),Z6526,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,(R (R Z7026 u70 70) u116 116),Z2189,Z2189⟩,⟨Z3153,(R Z7637 u116 116),Z3153,Z3153⟩,Z5371⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5808,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1510,(R Z6739 u68 68),Z1510,Z1510⟩,⟨(R u48 Z2403 48),(R Z7162 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R Z7753 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z6077 u70 70) u116 116),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1787 u33 33),(R Z6851 u68 68),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2724 113),(R (R Z7281 u74 74) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3829⟩,⟨⟨Z1070,Z6402,Z1070,Z1070⟩,⟨Z2016,(R Z6969 u70 70),Z2016,Z2016⟩,⟨Z2997,(R Z7572 u116 116),Z2997,Z2997⟩,Z4912⟩,⟨⟨Z1317,(R Z6566 u98 98),Z1317,Z1317⟩,⟨Z2227,(R Z7050 u74 74),Z2227,Z2227⟩,⟨Z3205,Z7657,Z3205,Z3205⟩,Z5460⟩⟩,⟨⟨⟨Z326,Z5860,Z326,Z326⟩,⟨(R u96 Z1559 96),(R (R Z6759 u68 68) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),(R Z7220 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3575,Z7775,Z3575,Z3575⟩⟩,⟨⟨Z724,Z6134,Z724,Z724⟩,⟨Z1843,(R (R Z6871 u68 68) u116 116),Z1843,Z1843⟩,⟨Z2778,(R Z7333 u98 98),Z2778,Z2778⟩,Z3867⟩,⟨⟨(R Z1145 u70 70),Z6432,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2070 112),(R Z6987 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3044,(R Z7594 u98 98),Z3044,Z3044⟩,Z5040⟩,⟨⟨Z1380,Z6602,Z1380,Z1380⟩,⟨(R u48 Z2259 48),Z7099,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7681,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5706,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1425 32),(R Z6661 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2326,Z7127,Z2326,Z2326⟩,⟨Z3339,Z7710,Z3339,Z3339⟩⟩,⟨⟨Z475,(R (R Z5990 u68 68) u98 98),Z475,Z475⟩,⟨(R u96 Z1643 96),(R (R Z6812 u68 68) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),(R Z7243 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3666,(R Z7805 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u82 Z924 82),(R Z6198 u74 74),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1925,(R (R Z6904 u70 70) u74 74),Z1925,Z1925⟩,⟨(R Z2892 u116 116),(R Z7361 u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4751⟩,⟨⟨(R u32 Z1203 32),Z6488,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2146,(R Z7011 u70 70),Z2146,Z2146⟩,⟨Z3121,(R Z7620 u116 116),Z3121,Z3121⟩,Z5164⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5771,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1484,(R (R Z6722 u68 68) u70 70),Z1484,Z1484⟩,⟨(R u48 Z2364 48),Z7145,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3412,(R Z7739 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z557,(R Z6052 u70 70),Z557,Z557⟩,⟨Z1723,(R Z6837 u68 68),Z1723,Z1723⟩,⟨(R u51 Z2637 51),(R Z7264 u74 74),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3759,(R Z7836 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6258,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6926 u70 70) u116 116),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨Z2965,Z7382,Z2965,Z2965⟩,Z4848⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6536 u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2201,(R Z7034 u70 70),Z2201,Z2201⟩,⟨Z3158,Z7642,Z3158,Z3158⟩,Z5388⟩⟩,⟨⟨⟨Z303,Z5813,Z303,Z303⟩,⟨Z1519,(R Z6743 u68 68),Z1519,Z1519⟩,⟨(R u48 Z2408 48),(R Z7175 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3521,(R (R Z7758 u98 98) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u77 Z660 77),(R Z6082 u70 70),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6856 u68 68),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2748,(R Z7291 u74 74),Z2748,Z2748⟩,Z3847⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6409 u98 98),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2021,(R Z6973 u70 70),Z2021,Z2021⟩,⟨Z3005,Z7577,Z3005,Z3005⟩,Z4931⟩,⟨⟨Z1340,Z6572,Z1340,Z1340⟩,⟨Z2232,Z7057,Z2232,Z2232⟩,⟨Z3210,(R Z7661 u116 116),Z3210,Z3210⟩,Z5474⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5866,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1573 32),(R Z6766 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),(R Z7225 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3615,Z7780,Z3615,Z3615⟩⟩,⟨⟨(R u77 Z764 77),(R Z6146 u116 116),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z6881 u68 68),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨Z2785,(R Z7337 u116 116),Z2785,Z2785⟩,Z3871⟩,⟨⟨Z1160,Z6448,Z1160,Z1160⟩,⟨(R u112 Z2076 112),(R (R Z6992 u70 70) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3050 u115 115),Z7598,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5064⟩,⟨⟨Z1390,Z6610,Z1390,Z1390⟩,⟨(R u112 Z2274 112),Z7105,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7690 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5720,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1444 96),(R Z6672 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u77 Z2334 77),(R (R Z7131 u98 98) u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3359,Z7716,Z3359,Z3359⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z5995 u68 68),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1647 96),(R (R Z6819 u68 68) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R Z7249 u74 74) u98 98),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3697,Z7811,Z3697,Z3697⟩⟩,⟨⟨(R u82 (R u66 Z928 66) 82),(R (R Z6212 u74 74) u116 116),(R u82 (R u66 Z928 66) 82),(R u82 (R u66 Z928 66) 82)⟩,⟨Z1932,(R (R Z6908 u70 70) u74 74),Z1932,Z1932⟩,⟨(R u113 Z2928 113),Z7365,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4761⟩,⟨⟨(R u96 Z1229 96),Z6500,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R (R Z7016 u70 70) u116 116),Z2165,Z2165⟩,⟨(R (R Z3131 u53 53) u57 57),Z7625,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5229⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5785,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1499,(R (R Z6726 u68 68) u70 70),Z1499,Z1499⟩,⟨(R u112 Z2378 112),Z7151,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3427,(R Z7743 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6062 u70 70) u98 98),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6842 u68 68) u98 98) u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2648,(R Z7269 u74 74),Z2648,Z2648⟩,Z3764⟩,⟨⟨(R u82 Z1016 82),(R Z6270 u116 116),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1990,(R Z6960 u70 70),Z1990,Z1990⟩,⟨Z2978,(R Z7387 u116 116),Z2978,Z2978⟩,Z4872⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6546 u98 98) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2205,(R Z7041 u74 74),Z2205,Z2205⟩,⟨Z3181,(R (R Z7646 u98 98) u116 116),Z3181,Z3181⟩,Z5412⟩⟩,⟨⟨⟨Z309,Z5832,Z309,Z309⟩,⟨(R u32 Z1535 32),(R (R Z6751 u68 68) u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R Z7181 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3536,(R Z7766 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R Z6096 u70 70),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1820,(R Z6861 u68 68),Z1820,Z1820⟩,⟨(R (R Z2755 u50 50) u53 53),Z7324,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3853⟩,⟨⟨Z1103,Z6414,Z1103,Z1103⟩,⟨(R u48 Z2041 48),(R Z6977 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z3016 51),(R Z7582 u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4982⟩,⟨⟨Z1360,(R Z6578 u116 116),Z1360,Z1360⟩,⟨Z2238,Z7061,Z2238,Z2238⟩,⟨(R Z3236 u55 55),Z7666,(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z5479⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5871,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1580 32),(R Z6770 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),(R Z7229 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3619,(R Z7785 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6160,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1873,(R Z6888 u70 70),Z1873,Z1873⟩,⟨(R u119 Z2827 119),(R Z7343 u98 98),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3875⟩,⟨⟨(R u119 Z1178 119),(R Z6456 u98 98),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6996 u70 70) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3056,Z7603,Z3056,Z3056⟩,Z5093⟩,⟨⟨Z1397,Z6624,Z1397,Z1397⟩,⟨(R u112 Z2281 112),Z7109,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3318,(R Z7695 u98 98),Z3318,Z3318⟩,Z5623⟩⟩⟩,⟨⟨⟨⟨Z150,Z5747,Z150,Z150⟩,⟨(R u96 Z1451 96),Z6708,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u77 Z2340 77),(R Z7136 u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3380,(R Z7722 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z519,(R (R Z6006 u68 68) u116 116),Z519,Z519⟩,⟨(R u96 Z1651 96),(R (R Z6823 u68 68) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7255 u74 74) u98 98),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3706,(R Z7818 u116 116),Z3706,Z3706⟩⟩,⟨⟨Z941,(R Z6232 u74 74),Z941,Z941⟩,⟨Z1943,(R (R Z6912 u70 70) u74 74),Z1943,Z1943⟩,⟨(R u113 Z2936 113),(R Z7371 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4778⟩,⟨⟨(R u96 Z1238 96),(R Z6509 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),(R Z7021 u70 70),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3141,(R Z7633 u98 98),Z3141,Z3141⟩,Z5281⟩⟩,⟨⟨⟨Z262,Z5799,Z262,Z262⟩,⟨Z1505,(R Z6732 u68 68),Z1505,Z1505⟩,⟨(R u112 Z2388 112),Z7156,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,(R (R Z7748 u98 98) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z590,(R Z6070 u70 70),Z590,Z590⟩,⟨(R u51 Z1775 51),(R (R Z6847 u68 68) u98 98),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2714 113),(R Z7273 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6286,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2010,(R Z6964 u70 70),Z2010,Z2010⟩,⟨Z2993,(R Z7568 u98 98),Z2993,Z2993⟩,Z4887⟩,⟨⟨Z1307,(R Z6558 u98 98),Z1307,Z1307⟩,⟨Z2223,(R Z7045 u74 74),Z2223,Z2223⟩,⟨Z3192,Z7652,Z3192,Z3192⟩,Z5440⟩⟩,⟨⟨⟨Z320,Z5849,Z320,Z320⟩,⟨(R u96 Z1549 96),(R (R Z6755 u68 68) u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R Z7216 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3559,(R Z7770 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R Z695 u13 13),Z6118,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1831,(R Z6866 u68 68),Z1831,Z1831⟩,⟨Z2773,Z7329,Z2773,Z2773⟩,Z3860⟩,⟨⟨(R u82 Z1126 82),Z6422,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u112 Z2061 112),(R Z6983 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3022 u57 57),(R Z7589 u98 98),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z5025⟩,⟨⟨Z1373,Z6592,Z1373,Z1373⟩,⟨(R u48 Z2247 48),Z7066,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3252 119),(R Z7673 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z5494⟩⟩,⟨⟨⟨Z366,Z5946,Z366,Z366⟩,⟨(R u96 Z1601 96),(R Z6774 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),(R Z7235 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3639,Z7794,Z3639,Z3639⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6172 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6892 u70 70),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7347 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3882⟩,⟨⟨Z1186,Z6464,Z1186,Z1186⟩,⟨Z2115,(R Z7002 u70 70),Z2115,Z2115⟩,⟨Z3082,Z7609,Z3082,Z3082⟩,Z5129⟩,⟨⟨Z1403,(R Z6632 u116 116),Z1403,Z1403⟩,⟨Z2295,Z7115,Z2295,Z2295⟩,⟨Z3325,(R Z7699 u116 116),Z3325,Z3325⟩,Z5671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5692,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,Z6648,Z1409,Z1409⟩,⟨(R Z2318 u13 13),Z7121,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3333,Z7705,Z3333,Z3333⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),(R Z5966 u68 68),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1607 96),(R Z6809 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R Z7240 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3661,Z7800,Z3661,Z3661⟩⟩,⟨⟨(R u82 (R u66 Z921 66) 82),(R Z6190 u74 74),(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6898 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 Z2869 119),(R Z7357 u98 98),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4743⟩,⟨⟨(R u119 Z1192 119),Z6476,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2136,(R Z7008 u70 70),Z2136,Z2136⟩,⟨Z3108,Z7616,Z3108,Z3108⟩,Z5159⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5758,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1466,(R (R Z6718 u68 68) u70 70),Z1466,Z1466⟩,⟨(R u48 Z2360 48),Z7142,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3392,(R (R Z7735 u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z531,(R (R Z6036 u70 70) u74 74),Z531,Z531⟩,⟨(R u96 Z1656 96),(R Z6832 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 Z2634 51),(R Z7260 u74 74),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3756,Z7825,Z3756,Z3756⟩⟩,⟨⟨Z967,Z6252,Z967,Z967⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z6923 u70 70),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2958,Z7378,Z2958,Z2958⟩,Z4806⟩,⟨⟨Z1254,Z6528,Z1254,Z1254⟩,⟨Z2192,(R Z7028 u70 70),Z2192,Z2192⟩,⟨Z3155,Z7638,Z3155,Z3155⟩,Z5372⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5809,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u77 Z1511 77),(R Z6740 u68 68),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2404 48),Z7165,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3505,(R (R Z7754 u98 98) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R (R Z6078 u70 70) u116 116),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1796,(R Z6853 u68 68),Z1796,Z1796⟩,⟨(R u113 Z2725 113),(R (R Z7282 u74 74) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3830⟩,⟨⟨Z1077,Z6404,Z1077,Z1077⟩,⟨(R u119 Z2017 119),(R Z6970 u70 70),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2998,Z7573,Z2998,Z2998⟩,Z4915⟩,⟨⟨(R u82 Z1335 82),(R Z6568 u98 98),(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2229,(R Z7051 u74 74),Z2229,Z2229⟩,⟨Z3206,Z7658,Z3206,Z3206⟩,Z5463⟩⟩,⟨⟨⟨Z334,Z5863,Z334,Z334⟩,⟨(R u96 Z1560 96),(R (R Z6761 u68 68) u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2458 48),(R (R Z7221 u74 74) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3589,(R Z7776 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z747 u13 13),Z6138,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6872 u68 68) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2781,Z7334,Z2781,Z2781⟩,Z3868⟩,⟨⟨Z1148,Z6440,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R Z6989 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3046 u115 115),(R Z7595 u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5053⟩,⟨⟨Z1385,Z6604,Z1385,Z1385⟩,⟨(R u48 Z2261 48),Z7100,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7685,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5707,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1426 32),(R Z6664 u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,(R Z7128 u98 98),Z2327,Z2327⟩,⟨Z3341,(R Z7712 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z478,(R (R Z5992 u68 68) u98 98),Z478,Z478⟩,⟨(R u96 Z1644 96),(R Z6813 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7245 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3668,(R Z7806 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u82 (R u66 Z925 66) 82),(R Z6202 u74 74),(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,⟨Z1927,(R (R Z6905 u70 70) u74 74),Z1927,Z1927⟩,⟨(R u113 Z2921 113),Z7362,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4754⟩,⟨⟨(R u32 Z1209 32),Z6492,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2151,(R Z7013 u70 70),Z2151,Z2151⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7621 u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z5187⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5772,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1489 u13 13),(R (R Z6723 u68 68) u70 70),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2375 112),(R Z7146 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3417,(R Z7740 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6054 u70 70),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6839 u68 68) u98 98),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u51 Z2638 51),(R Z7265 u74 74),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3760,(R Z7840 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6262,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R Z6927 u70 70),Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7383 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4859⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6538 u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2202,(R Z7035 u70 70),Z2202,Z2202⟩,⟨Z3163,(R Z7643 u98 98),Z3163,Z3163⟩,Z5389⟩⟩,⟨⟨⟨Z306,Z5814,Z306,Z306⟩,⟨(R u32 Z1522 32),(R Z6745 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R (R Z7178 u74 74) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3522,(R Z7760 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R Z6084 u70 70),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6857 u68 68) u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2749,Z7320,Z2749,Z2749⟩,Z3848⟩,⟨⟨Z1095,(R Z6410 u98 98),Z1095,Z1095⟩,⟨(R u119 Z2022 119),(R Z6974 u70 70),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3006,(R Z7578 u98 98),Z3006,Z3006⟩,Z4953⟩,⟨⟨(R u82 Z1342 82),Z6574,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2235,(R Z7058 u98 98),Z2235,Z2235⟩,⟨Z3211,Z7662,Z3211,Z3211⟩,Z5475⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5867,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R Z6767 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),(R Z7226 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3616,Z7781,Z3616,Z3616⟩⟩,⟨⟨(R u77 Z765 77),(R Z6148 u116 116),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z6883 u68 68),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u119 Z2821 119),Z7340,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3872⟩,⟨⟨Z1162,Z6450,Z1162,Z1162⟩,⟨Z2083,(R (R Z6993 u70 70) u98 98),Z2083,Z2083⟩,⟨(R Z3051 u115 115),(R Z7599 u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5065⟩,⟨⟨Z1394,Z6618,Z1394,Z1394⟩,⟨(R u112 Z2275 112),Z7106,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7691 u98 98) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5723,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1445 96),Z6684,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u77 Z2337 77),(R Z7132 u98 98),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3372,(R Z7718 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z512,(R Z5996 u68 68),Z512,Z512⟩,⟨(R u96 Z1648 96),(R Z6820 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7250 u74 74) u98 98),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3701,Z7815,Z3701,Z3701⟩⟩,⟨⟨(R u82 (R u66 Z929 66) 82),(R Z6222 u74 74),(R u82 (R u66 Z929 66) 82),(R u82 (R u66 Z929 66) 82)⟩,⟨Z1934,(R (R Z6909 u70 70) u74 74),Z1934,Z1934⟩,⟨(R u113 Z2930 113),Z7367,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4769⟩,⟨⟨(R u96 Z1232 96),Z6502,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2168,(R Z7017 u70 70),Z2168,Z2168⟩,⟨Z3132,Z7630,Z3132,Z3132⟩,Z5249⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5788,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u77 Z1500 77),(R (R Z6729 u68 68) u70 70),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2385 112),(R Z7152 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R Z7745 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z565,(R (R Z6064 u70 70) u98 98),Z565,Z565⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6843 u68 68) u98 98),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7270 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3791⟩,⟨⟨(R u82 Z1017 82),(R Z6272 u116 116),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z2002 u55 55),(R (R Z6961 u70 70) u98 98),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2982,Z7390,Z2982,Z2982⟩,Z4874⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6548 u98 98) u116 116),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2209,(R Z7042 u74 74),Z2209,Z2209⟩,⟨Z3184,(R Z7649 u98 98),Z3184,Z3184⟩,Z5414⟩⟩,⟨⟨⟨Z310,Z5834,Z310,Z310⟩,⟨(R u96 Z1546 96),(R (R Z6752 u68 68) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),(R (R Z7182 u74 74) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3538,(R Z7767 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z6100 u70 70),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1821,(R Z6862 u68 68),Z1821,Z1821⟩,⟨(R (R Z2756 u50 50) u53 53),Z7325,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3854⟩,⟨⟨Z1104,Z6416,Z1104,Z1104⟩,⟨(R u48 Z2048 48),(R Z6980 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3017 51),Z7583,(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4993⟩,⟨⟨Z1362,(R Z6579 u116 116),Z1362,Z1362⟩,⟨Z2239,(R Z7062 u116 116),Z2239,Z2239⟩,⟨(R u119 Z3248 119),(R Z7667 u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z5480⟩⟩,⟨⟨⟨Z353,Z5872,Z353,Z353⟩,⟨(R u32 Z1582 32),(R Z6771 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),(R Z7230 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3632,(R Z7786 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6162,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1880,(R Z6889 u70 70),Z1880,Z1880⟩,⟨(R u119 Z2833 119),Z7344,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3877⟩,⟨⟨Z1180,Z6458,Z1180,Z1180⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6999 u70 70) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3077,Z7604,Z3077,Z3077⟩,Z5106⟩,⟨⟨Z1400,Z6628,Z1400,Z1400⟩,⟨(R u112 Z2285 112),Z7110,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3319,(R Z7696 u98 98),Z3319,Z3319⟩,Z5624⟩⟩⟩,⟨⟨⟨⟨Z158,Z5748,Z158,Z158⟩,⟨(R u96 Z1452 96),Z6712,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u77 Z2341 77),Z7137,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3382,Z7730,Z3382,Z3382⟩⟩,⟨⟨Z520,(R (R Z6008 u68 68) u116 116),Z520,Z520⟩,⟨(R u96 Z1652 96),(R Z6828 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7256 u74 74) u98 98),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3716,(R Z7820 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u51 Z954 51),Z6242,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1953,(R (R Z6914 u70 70) u74 74),Z1953,Z1953⟩,⟨(R u113 Z2937 113),Z7372,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4799⟩,⟨⟨(R u96 Z1241 96),(R Z6512 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z7022 u70 70) u116 116),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3150,Z7634,Z3150,Z3150⟩,Z5309⟩⟩,⟨⟨⟨Z263,Z5800,Z263,Z263⟩,⟨(R u77 Z1506 77),(R Z6736 u68 68),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2389 112),(R Z7158 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,(R Z7749 u98 98),Z3455,Z3455⟩⟩,⟨⟨Z591,(R Z6072 u70 70),Z591,Z591⟩,⟨(R u51 Z1782 51),(R Z6848 u68 68),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7276 u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3817⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6288,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u119 Z2013 119),(R (R Z6965 u70 70) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2994,Z7569,Z2994,Z2994⟩,Z4900⟩,⟨⟨Z1310,(R Z6560 u98 98),Z1310,Z1310⟩,⟨Z2224,(R Z7046 u74 74),Z2224,Z2224⟩,⟨Z3193,Z7653,Z3193,Z3193⟩,Z5441⟩⟩,⟨⟨⟨Z321,Z5850,Z321,Z321⟩,⟨(R u96 Z1556 96),(R (R Z6756 u68 68) u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),(R (R Z7217 u74 74) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3560,Z7771,Z3560,Z3560⟩⟩,⟨⟨Z697,Z6122,Z697,Z697⟩,⟨Z1832,(R Z6867 u68 68),Z1832,Z1832⟩,⟨Z2775,Z7330,Z2775,Z2775⟩,Z3861⟩,⟨⟨(R u82 Z1128 82),Z6424,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u112 Z2064 112),(R Z6984 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,(R Z7590 u98 98),Z3032,Z3032⟩,Z5027⟩,⟨⟨Z1374,Z6594,Z1374,Z1374⟩,⟨(R u48 Z2249 48),Z7067,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3260,(R Z7675 u116 116),Z3260,Z3260⟩,Z5495⟩⟩,⟨⟨⟨Z378,Z5950,Z378,Z378⟩,⟨(R u96 Z1603 96),(R Z6776 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z7236 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3641,Z7795,Z3641,Z3641⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6182 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6893 u70 70),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7353 u98 98),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3883⟩,⟨⟨(R u119 Z1187 119),Z6466,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7003 u70 70) u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3100 u116 116),Z7610,(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z5137⟩,⟨⟨Z1404,Z6636,Z1404,Z1404⟩,⟨Z2300,Z7116,Z2300,Z2300⟩,⟨Z3326,Z7700,Z3326,Z3326⟩,Z5673⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27119 ok27119)
