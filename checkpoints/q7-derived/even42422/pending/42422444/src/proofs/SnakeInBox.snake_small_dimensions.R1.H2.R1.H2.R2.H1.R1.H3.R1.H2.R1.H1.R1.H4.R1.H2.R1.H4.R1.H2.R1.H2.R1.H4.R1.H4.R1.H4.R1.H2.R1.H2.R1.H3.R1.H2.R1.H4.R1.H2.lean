import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s16899 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7231871352502177021966) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 14564384967) (lf 8043537100045640073232)) (node (node (lf 112709673787531) (lf 15973564436) (lf 112709673787531) (lf 112709673787531)) (lf 8120639529) (lf 1810649) (lf 9372026947921477763116)) (node (node (lf 100066162573446) (lf 1071964474594328614) (lf 100066162573446) (lf 100066162573446)) (lf 1515697) (lf 113643749955258445950812216) (lf 141302814277652)) (node (lf 160532187676709) (lf 121509793849541) (lf 3211559) (lf 74770146295816))) (node (node (node (lf 11208351879) (lf 738675003700232212) (lf 11208351879) (lf 11208351879)) (lf 8781442908838841073806) (lf 14564368537) (lf 8043618171436002656284)) (node (node (lf 43432789811215) (lf 130853293473818) (lf 43432789811215) (lf 43432789811215)) (lf 105015911211163) (lf 1621361843598065704) (lf 9372080996614564446262)) (node (node (lf 50029859676187) (lf 1044943976610463814) (lf 50029859676187) (lf 50029859676187)) (lf 116561655931012) (lf 2072701) (lf 1157552658589745188)) (node (lf 95668787273862) (lf 114912858300615) (lf 3522881) (lf 93467615576072))) (node (node (node (lf 92918464454789) (lf 93469628743700) (lf 92918464454789) (lf 92918464454789)) (lf 11879686313) (lf 8389369885) (lf 9371765731446508404766)) (node (node (lf 7600842271574514024582) (lf 111062084255780) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12685058221) (lf 140203907735759) (lf 9150512912042392404040)) (node (node (lf 981886983818403978) (lf 111063962533938) (lf 981886983818403978) (lf 981886983818403978)) (lf 57729259986953) (lf 3416479) (lf 17248911530)) (node (lf 128104447385737) (lf 8781650092566125297806) (lf 3440993) (lf 8560181037701221892104))) (node (node (node (lf 11476770955) (lf 13556400148) (lf 11476770955) (lf 11476770955)) (lf 93091568025198314593222676) (lf 14967070879) (lf 9371765736944066543656)) (node (node (lf 7674638256168252833928) (lf 1062977066414964772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819292319) (lf 132507057856721) (lf 9372063014101892137072)) (node (node (lf 10671579279) (lf 129755526365252) (lf 10671579279) (lf 10671579279)) (lf 8560226109437932765320) (lf 3457297) (lf 17248927946)) (node (lf 11068316686594672459788) (lf 16174948553) (lf 3309941) (lf 882798994848776204)))) (node (node (node (node (lf 9463472261) (lf 93468018229262) (lf 9463472261) (lf 9463472261)) (lf 131403519221931) (lf 14967038151) (lf 9371864802941729341456)) (node (node (lf 95118293082253) (lf 15973842964) (lf 95118293082253) (lf 95118293082253)) (lf 12416639129) (lf 1777873) (lf 9371864822732938641460)) (node (node (lf 117659959279750) (lf 1071984265803923494) (lf 117659959279750) (lf 117659959279750)) (lf 2105521) (lf 140754200363192) (lf 1157516374034399258)) (node (lf 98967590600869) (lf 130305886871693) (lf 3375405) (lf 1044909887320129544))) (node (node (node (lf 13356032135) (lf 111061009383444) (lf 13356032135) (lf 13356032135)) (lf 3288719405) (lf 14832853195) (lf 8043699236229295472668)) (node (node (lf 96216999387271) (lf 111061009580058) (lf 96216999387271) (lf 96216999387271)) (lf 103366643761306) (lf 131957033337000) (lf 9371864826031473524794)) (node (node (lf 6107160603) (lf 127556906205288) (lf 6107160603) (lf 6107160603)) (lf 179226167279687) (lf 140754602934462) (lf 141298250989604)) (node (lf 22542605918217) (lf 114912858267791) (lf 3293509) (lf 1044928581165973512))) (node (node (node (lf 110512261111941) (lf 129753512460308) (lf 110512261111941) (lf 110512261111941)) (lf 16174686377) (lf 14832804045) (lf 8043681222930297585694)) (node (node (lf 44531361898509) (lf 882795691481907236) (lf 44531361898509) (lf 44531361898509)) (lf 16980091053) (lf 139654084812974) (lf 9372062992111659581512)) (node (node (lf 51129237069845) (lf 108859570569266) (lf 51129237069845) (lf 51129237069845)) (lf 128106595147973) (lf 3547567) (lf 13556400161)) (node (lf 8560081976655523119240) (lf 7583965261) (lf 3178857) (lf 129755929182216))) (node (node (node (lf 13624270987) (lf 891820483057057812) (lf 13624270987) (lf 13624270987)) (lf 12349513892) (lf 17114587343) (lf 7600959370658021179432)) (node (node (lf 1946361877) (lf 93469628842022) (lf 1946361877) (lf 1946361877)) (lf 17114325151) (lf 9445818463007429755056) (lf 1157502079175065608)) (node (node (lf 8191210140627843104910) (lf 129755660599366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 120410416455883) (lf 3473689) (lf 141303217979496)) (node (lf 130304007577771) (lf 1794261) (lf 3408249) (lf 891789696731332620)))) (node (node (node (node (lf 13221601413) (lf 882783596854001678) (lf 13221601413) (lf 13221601413)) (lf 131403384971431) (lf 8120901705) (lf 9371765728147973521432)) (node (node (lf 112711552835717) (lf 738675004639838234) (lf 112711552835717) (lf 112711552835717)) (lf 16711622837) (lf 1712289) (lf 9371864823832450269238)) (node (node (lf 84628054252200188107194376) (lf 13557383218) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 178125984563269) (lf 8523849787) (lf 129753177866266)) (node (lf 1368103) (lf 130305886822541) (lf 3391797) (lf 738665109035188232))) (node (node (node (lf 40134926016521) (lf 747687700647411732) (lf 40134926016521) (lf 40134926016521)) (lf 7583703085) (lf 14967070875) (lf 9298140883638609985564)) (node (node (lf 96217938911371) (lf 1071964473789022234) (lf 96217938911371) (lf 96217938911371)) (lf 8389107765) (lf 139104396091597) (lf 9371927876426256826426)) (node (node (lf 102814874558603) (lf 13557383286) (lf 102814874558603) (lf 102814874558603)) (lf 118210990497927) (lf 1056889) (lf 141303083221030)) (node (lf 89462576903014139050622984) (lf 131406606491851) (lf 3293511) (lf 93467616133128))) (node (node (node (lf 110512261243017) (lf 108863060230164) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 16980353181) (lf 8043708244528061857822)) (node (node (lf 82209907429036952849072140) (lf 129753378340900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228309039) (lf 1974385) (lf 9372081008709192351820)) (node (node (lf 846764701413228684) (lf 13556940850) (lf 846764701413228684) (lf 846764701413228684)) (lf 119310502125705) (lf 3293449) (lf 17248927794)) (node (lf 102816082665643) (lf 7583965201) (lf 3342697) (lf 747674506507747340))) (node (node (node (lf 7453250302387237781643) (lf 130855037599764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 65424633258023) (lf 778329) (lf 8855364989270316662824)) (node (node (lf 46731190542357) (lf 1044928583179239462) (lf 46731190542357) (lf 46731190542357)) (lf 1564857) (lf 1675407239156768820) (lf 1157552656979132428)) (node (lf 270353) (lf 113263389532298) (lf 3440925) (lf 17248911476)) (node (lf 130304812884139) (lf 64327135043605) (lf 3219847) (lf 7305793435686459179020)))) (node (node (node (node (lf 1122439) (lf 130851413573646) (lf 1122439) (lf 1122439)) (lf 131403384938639) (lf 14564384969) (lf 6862900449926877265948)) (node (node (lf 7527046286980976582794) (lf 93468823535642) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4228341811) (lf 66528037642281) (lf 9150566945342316298294)) (node (node (lf 972878685320454280) (lf 111063829135428) (lf 972878685320454280) (lf 972878685320454280)) (lf 112713432342661) (lf 1040475) (lf 1157516374705487908)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 3408193) (lf 747672308289945608))) (node (node (node (lf 1188989886728962057) (lf 891802890870751252) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 11879702701) (lf 6241820749) (lf 6862963501421172195358)) (node (node (lf 113811198828687) (lf 747687701452734500) (lf 113811198828687) (lf 113811198828687)) (lf 12685107381) (lf 138554573168844) (lf 9372062984415078187066)) (node (node (lf 120409073901723) (lf 111063828299826) (lf 120409073901723) (lf 120409073901723)) (lf 117661570228358) (lf 2105593) (lf 141300398899268)) (node (lf 128104447402149) (lf 131405532684431) (lf 3490125) (lf 1044909887320375304))) (node (node (node (lf 7379454317793767399558) (lf 15973302292) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 64324987412501) (lf 6375989279) (lf 9298140884738121613342)) (node (node (lf 6493974569610265067656) (lf 8560172045895129923620) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325103) (lf 132507192107241) (lf 9372026971011221946454)) (node (node (lf 10551816850933027127310) (lf 15973842994) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 128106595131529) (lf 3293453) (lf 141300801765444)) (node (lf 95669055742090) (lf 14027448465) (lf 3457393) (lf 7231871351402665394188))) (node (node (node (lf 42334217707533) (lf 129755660206100) (lf 42334217707533) (lf 42334217707533)) (lf 3825655833) (lf 1827033) (lf 9298275998224501112872)) (node (node (lf 14429708441) (lf 1044926379994791974) (lf 14429708441) (lf 14429708441)) (lf 1548473) (lf 69826975031351) (lf 141303083024398)) (node (lf 1319057) (lf 44535388872717) (lf 3195173) (lf 639585917232857096)) (node (lf 130303739076749) (lf 1761367) (lf 8043492064049366286352) (lf 882783596853755918))))) (node (node (node (node (node (lf 1138821) (lf 7305658328797149446158) (lf 1138821) (lf 1138821)) (lf 1433647) (lf 14967038151) (lf 9297915697060171284496)) (node (node (lf 86321394720901) (lf 13556940820) (lf 86321394720901) (lf 86321394720901)) (lf 8120639513) (lf 1810641) (lf 9371864819434403758126)) (node (node (lf 117658348617862) (lf 8560181054193896308774) (lf 117658348617862) (lf 117658348617862)) (lf 1515681) (lf 113643749955258445145505848) (lf 17248911380)) (node (lf 99517413531813) (lf 130305886871749) (lf 3309863) (lf 882780298318872584))) (node (node (node (lf 13355835527) (lf 93468823339028) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715651726) (lf 16711885001) (lf 9297996768450533867548)) (node (node (lf 43433863553039) (lf 93468824076314) (lf 43433863553039) (lf 43433863553039)) (lf 104466222637226) (lf 132506789159081) (lf 8855337977568157040698)) (node (node (lf 6107144219) (lf 130855172653126) (lf 6107144219) (lf 6107144219)) (lf 116561924366468) (lf 14020102025498824769596) (lf 141303083204644)) (node (lf 100066833784966) (lf 131405666967755) (lf 3178821) (lf 882798994580340744))) (node (node (node (lf 110510650499205) (lf 882796790993436692) (lf 110510650499205) (lf 110510650499205)) (lf 11879686289) (lf 14832853205) (lf 8043618172535514284062)) (node (node (lf 1187857) (lf 129753781927972) (lf 1187857) (lf 1187857)) (lf 12685058205) (lf 140203907735727) (lf 9298239987019668127816)) (node (node (lf 981886983952621706) (lf 1044943972181000242) (lf 981886983952621706) (lf 981886983952621706)) (lf 57729259970569) (lf 3449251) (lf 17248370804)) (node (lf 128105521160329) (lf 8781650092566125265038) (lf 3490145) (lf 1062958372837965832))) (node (node (node (lf 13624254603) (lf 15838101524) (lf 13624254603) (lf 13624254603)) (lf 103366442524836) (lf 14967038159) (lf 7379535391378320605224)) (node (node (lf 221205) (lf 1044925281423130660) (lf 221205) (lf 221205)) (lf 17114325175) (lf 9445818464107210014928) (lf 9372081028500401651824)) (node (node (lf 12819095707) (lf 129755526381636) (lf 12819095707) (lf 12819095707)) (lf 8560262138234951729288) (lf 3490065) (lf 17248632948)) (node (lf 1351112876781576204) (lf 14027399313) (lf 3211639) (lf 891806194103533580)))) (node (node (node (node (lf 11074084997) (lf 882798994982993934) (lf 11074084997) (lf 11074084997)) (lf 131403519221927) (lf 5973401685) (lf 9372026932528314974224)) (node (node (lf 112711552868493) (lf 15838642196) (lf 112711552868493) (lf 112711552868493)) (lf 16711622839) (lf 2105561) (lf 9372026952319524274228)) (node (node (lf 1253401) (lf 130857722757158) (lf 1253401) (lf 1253401)) (lf 2105505) (lf 140754200232120) (lf 93469294149658)) (node (lf 94569275629700) (lf 130306155323589) (lf 3391789) (lf 129751499046920))) (node (node (node (lf 1122313) (lf 129752707055636) (lf 1122313) (lf 1122313)) (lf 3288719377) (lf 14832853147) (lf 9371864809538799108124)) (node (node (lf 113809185431687) (lf 129752707252250) (lf 113809185431687) (lf 113809185431687)) (lf 104466155389082) (lf 136355079848104) (lf 9150548933142830039098)) (node (node (lf 50031738740763) (lf 15839346858) (lf 50031738740763) (lf 50031738740763)) (lf 179226167328839) (lf 1153061708313116862) (lf 141298384650278)) (node (lf 57727112241189) (lf 122609439695047) (lf 3162439) (lf 129753781698568))) (node (node (node (lf 92919001391241) (lf 130853024088084) (lf 92919001391241) (lf 92919001391241)) (lf 16174686353) (lf 16980353237) (lf 9150485867354883948574)) (node (node (lf 26939175854089) (lf 891802890870865956) (lf 26939175854089) (lf 26939175854089)) (lf 16980091037) (lf 131957436039342) (lf 9371927886321861476428)) (node (node (lf 85837127663781805736280076) (lf 127556905664562) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 110514274869385) (lf 3383707) (lf 13557047346)) (node (lf 8560118005452542083208) (lf 5436448785) (lf 3211625) (lf 130855440809992))) (node (node (node (lf 11476885643) (lf 111063828299796) (lf 11476885643) (lf 11476885643)) (lf 12617949348) (lf 14966972575) (lf 9298059825442386935848)) (node (node (lf 3556974613) (lf 882798996593606694) (lf 3556974613) (lf 3556974613)) (lf 516145) (lf 68727597867093) (lf 1157552656710696968)) (node (node (lf 1318945) (lf 15973843146) (lf 1318945) (lf 1318945)) (lf 113813212455051) (lf 3490073) (lf 141302814376040)) (node (lf 103915460059301) (lf 1794263) (lf 3424633) (lf 111060070055948)))) (node (node (node (node (lf 13221798021) (lf 891790796242960398) (lf 13221798021) (lf 13221798021)) (lf 131404458746027) (lf 5973286937) (lf 9371864807339775852568)) (node (node (lf 112711552966797) (lf 1062939682347974682) (lf 112711552966797) (lf 112711552966797)) (lf 12416524441) (lf 9445732885817342951584) (lf 9371873831031705026614)) (node (node (lf 12416393353) (lf 127554758180914) (lf 12416393353) (lf 12416393353)) (lf 178126521434181) (lf 1024091) (lf 141303217340442)) (node (lf 161631296618535) (lf 8117504253868195217548) (lf 3424565) (lf 7231862342004387381256))) (node (node (node (lf 40134926082057) (lf 93469494509588) (lf 40134926082057) (lf 40134926082057)) (lf 3288670225) (lf 122610245001371) (lf 9371927859933582409756)) (node (node (lf 113810124955787) (lf 1071965573300666394) (lf 113810124955787) (lf 113810124955787)) (lf 4094009373) (lf 139104396091565) (lf 9150666026733141884986)) (node (node (lf 120409073885339) (lf 130857454354536) (lf 120409073885339) (lf 120409073885339)) (lf 963883583378350214) (lf 1056881) (lf 141303217438758)) (node (lf 97318121824421) (lf 122609439694991) (lf 3342663) (lf 882780298319118344))) (node (node (node (lf 6198790635083801870468) (lf 13557383188) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 33538661834789) (lf 6376087639) (lf 8043735266125826129950)) (node (node (lf 82209907429036952849072136) (lf 130852889968676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228309023) (lf 1657395039200673840) (lf 9150666037728258162766)) (node (node (lf 990895282853224602) (lf 13556957234) (lf 990895282853224602) (lf 990895282853224602)) (lf 128106595147913) (lf 3326217) (lf 17247928370)) (node (lf 96218878664843) (lf 14027448525) (lf 3285391) (lf 882782497342128140))) (node (node (node (lf 1155085) (lf 107760058925076) (lf 1155085) (lf 1155085)) (lf 12416639143) (lf 761937) (lf 9150512894450206359592)) (node (node (lf 46732801155093) (lf 130853293572134) (lf 46732801155093) (lf 46732801155093)) (lf 1564849) (lf 1675405039931916340) (lf 141303083008012)) (node (lf 1319071) (lf 119860459298954) (lf 3359007) (lf 17248911478)) (node (lf 130303739125901) (lf 14564368581) (lf 3391869) (lf 891789699952721932)))) (node (node (node (node (lf 11208302727) (lf 882783600209592334) (lf 11208302727) (lf 11208302727)) (lf 131404458745999) (lf 14564384921) (lf 8043492070646436053020)) (node (node (lf 7527046286980775231620) (lf 891806195043057690) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228341787) (lf 62129453998121) (lf 9372026953419035902006)) (node (node (lf 1269787) (lf 130855038435396) (lf 1269787) (lf 1269787)) (lf 117111478853765) (lf 1040443) (lf 141298654019620)) (node (lf 96218610196615) (lf 1695823) (lf 3440961) (lf 7231871349203642138632))) (node (node (node (lf 92918464454791) (lf 111061680554004) (lf 92918464454791) (lf 92918464454791)) (lf 11879702697) (lf 6241820701) (lf 8043555122140730982430)) (node (node (lf 6420178585566483398790) (lf 7231871364596804927524) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685107373) (lf 138554573168812) (lf 9372080998813587701818)) (node (node (lf 837756402579759242) (lf 1044942872669356082) (lf 837756402579759242) (lf 837756402579759242)) (lf 1646665) (lf 2105585) (lf 141300533116998)) (node (lf 128105521160359) (lf 8781650092566125297862) (lf 3424599) (lf 129751499292680))) (node (node (node (lf 7379454317793767399556) (lf 11409457172) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 64324987297813) (lf 14967070935) (lf 9371927861033094037534)) (node (node (lf 7674566190327676371080) (lf 129755929411620) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819325087) (lf 132507192107217) (lf 9372026973210245202010)) (node (node (lf 10551960966121102983182) (lf 15838642226) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 128107668906121) (lf 3211535) (lf 141303083466820)) (node (lf 102266125508746) (lf 14027432137) (lf 3482023) (lf 7305658327697637818380))) (node (node (node (lf 1207006483456327693) (lf 130855171833876) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 8120639543) (lf 1827025) (lf 9372062974519473537064)) (node (node (lf 14429659271) (lf 129753512558630) (lf 14429659271) (lf 14429659271)) (lf 1548465) (lf 1684412239320891446) (lf 141303217242126)) (node (lf 1351717) (lf 12249052440094493409292) (lf 3309861) (lf 738665108095533064)) (node (lf 6936768500368374268044) (lf 1540295950055702615) (lf 6641584550441164013584) (lf 130851413327886))))) (node (node (node (node (node (lf 1138823) (lf 8560036925811680657422) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 1827031) (lf 9371765723749927010320)) (node (node (lf 95117487743109) (lf 13556957204) (lf 95117487743109) (lf 95117487743109)) (lf 12416639157) (lf 2105565) (lf 9372026949020989390894)) (node (node (lf 117659959279768) (lf 1071965574105972774) (lf 117659959279768) (lf 117659959279768)) (lf 2105529) (lf 113643749955257345633878072) (lf 17248927764)) (node (lf 95119098552453) (lf 112713566560397) (lf 3326247) (lf 891787497707831304))) (node (node (node (lf 1368199) (lf 882790193923571732) (lf 1368199) (lf 1368199)) (lf 8781505959783715618958) (lf 14564270233) (lf 9371783744745506291740)) (node (node (lf 1215997190170869775) (lf 882790193923768346) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 104466222637210) (lf 136355549880520) (lf 9150485882748046737466)) (node (node (lf 50031738724379) (lf 108863060607046) (lf 50031738724379) (lf 50031738724379)) (lf 1630279) (lf 140754468700348) (lf 141303217422372)) (node (lf 100067236438150) (lf 114912858300559) (lf 3195205) (lf 891806193835098120))) (node (node (node (lf 92919001325701) (lf 111061814788116) (lf 92919001325701) (lf 92919001325701)) (lf 16174686381) (lf 14832853197) (lf 9297996769550045495326)) (node (node (lf 9346855575561) (lf 130853293555748) (lf 9346855575561) (lf 9346855575561)) (lf 16980091061) (lf 132507191861423) (lf 9372026963314640552008)) (node (node (lf 1286173) (lf 129755660206130) (lf 1286173) (lf 1286173)) (lf 114912455614661) (lf 3482023) (lf 17248370806)) (node (lf 6789194545579406164104) (lf 8781650092016033906830) (lf 3514795) (lf 891787500795248648))) (node (node (node (lf 10403045515) (lf 15972319252) (lf 10403045515) (lf 10403045515)) (lf 103366442524836) (lf 17114587351) (lf 8855274917277769089064)) (node (node (lf 417813) (lf 130857722740772) (lf 417813) (lf 417813)) (lf 12819226783) (lf 9445818464107210014896) (lf 88520082333708)) (node (node (lf 14966579355) (lf 130855038009412) (lf 14966579355) (lf 14966579355)) (lf 8560262142083443769480) (lf 3408153) (lf 17248632950)) (node (lf 11068316686594672459788) (lf 16174948497) (lf 3252619) (lf 130853293359116)))) (node (node (node (node (lf 13221568645) (lf 891806194237751310) (lf 13221568645) (lf 13221568645)) (lf 105015105904807) (lf 8120901719) (lf 8043483061248158040088)) (node (node (lf 95118293049477) (lf 15838658580) (lf 95118293049477) (lf 95118293049477)) (lf 12416622761) (lf 1777825) (lf 9150422830154240180278)) (node (node (lf 10330573028833030774804) (lf 107763548586034) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 9445588753034933305504) (lf 1040509) (lf 1157533966220705818)) (node (lf 98967322140804) (lf 130306960629957) (lf 3457325) (lf 765696608175341576))) (node (node (node (lf 22541666230281) (lf 130852218683412) (lf 22541666230281) (lf 22541666230281)) (lf 7583703087) (lf 121510733373595) (lf 8855419025868775440412)) (node (node (lf 96217938927759) (lf 130852218880026) (lf 96217938927759) (lf 96217938927759)) (lf 4094124061) (lf 1117024664621220008) (lf 9150566947541339553850)) (node (node (lf 6107389979) (lf 15973564586) (lf 6107389979) (lf 6107389979)) (lf 118211393167559) (lf 2105473) (lf 1157532867514368038)) (node (lf 57727112241161) (lf 131405532717255) (lf 3211591) (lf 130853293326344))) (node (node (node (lf 110511187435657) (lf 11408916500) (lf 110511187435657) (lf 110511187435657)) (lf 3691421747) (lf 16980353229) (lf 8043699237328807100446)) (node (node (lf 82208726765350394861289480) (lf 111061680668708) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228341815) (lf 1144046262788145326) (lf 9372026965513663807564)) (node (node (lf 85837127663781805736230924) (lf 15839346738) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 128107132035271) (lf 3178761) (lf 141302814277682)) (node (lf 8560118009301034123400) (lf 7583965257) (lf 3260777) (lf 1071984263790657544))) (node (node (node (lf 13624369291) (lf 1044942872669356052) (lf 13624369291) (lf 13624369291)) (lf 103366442524836) (lf 17114587295) (lf 9371846801737359360040)) (node (node (lf 5704687637) (lf 891806195848364070) (lf 5704687637) (lf 5704687637)) (lf 96718788214909369626001440) (lf 68727597867061) (lf 141303082975240)) (node (lf 270365) (lf 120410282221707) (lf 3375389) (lf 141302814392424)) (node (lf 95119232770189) (lf 14631485652) (lf 3449251) (lf 129751767728140)))) (node (node (node (node (lf 882795696314450053) (lf 111060204273678) (lf 882795696314450053) (lf 882795696314450053)) (lf 131403384971407) (lf 8120901657) (lf 9372026936926361485336)) (node (node (lf 6346382602072256233604) (lf 738675009203240986) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16711622825) (lf 1908841) (lf 9371900852629469298742)) (node (node (lf 14563877001) (lf 15839084594) (lf 14563877001) (lf 14563877001)) (lf 178126521466949) (lf 1024059) (lf 141297579884570)) (node (lf 161631833489447) (lf 8707800064226900869260) (lf 3473717) (lf 1062939681140015112))) (node (node (node (lf 1188972293469110281) (lf 90163309215764) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 7583703081) (lf 14698504347) (lf 9372026939125384740892)) (node (node (lf 113811198697611) (lf 130857722658842) (lf 113811198697611) (lf 113811198697611)) (lf 8389107757) (lf 132507057627309) (lf 9372026955618059157562)) (node (node (lf 102815008776331) (lf 15973843114) (lf 102815008776331) (lf 102815008776331)) (lf 113263121064070) (lf 2105599) (lf 141298385190950)) (node (lf 101716168335525) (lf 131405532717199) (lf 3391821) (lf 891787497708077064))) (node (node (node (lf 7379454313395251101828) (lf 127554758180884) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 29140480991253) (lf 6376087583) (lf 8855419026968287068190)) (node (node (lf 82209907429036952849055752) (lf 90167738515492) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228243487) (lf 1657395039200477232) (lf 9372026966613175435342)) (node (node (lf 8117414157133615939724) (lf 129757942186034) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912455598217) (lf 3195149) (lf 17247944754)) (node (lf 837765199746654346) (lf 14027448521) (lf 3408241) (lf 111060069810188))) (node (node (node (lf 24740957921293) (lf 111063962533908) (lf 24740957921293) (lf 24740957921293)) (lf 12819292327) (lf 106390194915959185433296928) (lf 9298239969427482083368)) (node (node (lf 46732801187861) (lf 882796790993535014) (lf 46732801187861) (lf 46732801187861)) (lf 1564833) (lf 69827109511255) (lf 141296640360460)) (node (lf 1319069) (lf 119860593516682) (lf 3408159) (lf 17248927860)) (node (lf 130304007577765) (lf 14832804037) (lf 3416479) (lf 747675606019375118)))) (node (node (node (node (lf 13355786375) (lf 891790799464349710) (lf 13355786375) (lf 13355786375)) (lf 7010555477762724118670) (lf 14564368585) (lf 9371657643955939688476)) (node (node (lf 7527046286980976582788) (lf 111062084173850) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 3959840795) (lf 66527500509225) (lf 9298276005921082507318)) (node (node (lf 2080612379) (lf 107763548995652) (lf 2080612379) (lf 2080612379)) (lf 116561924391109) (lf 8523571259) (lf 141298250432548)) (node (lf 100617059360903) (lf 44535523106831) (lf 3473729) (lf 1062940780651659272))) (node (node (node (lf 110512261111943) (lf 1044925280483049492) (lf 110512261111943) (lf 110512261111943)) (lf 11879702673) (lf 8389369933) (lf 8043564129339985739806)) (node (node (lf 7600770206283894702214) (lf 1071947981785448484) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12685107357) (lf 131957301805228) (lf 9371864833728054919240)) (node (node (lf 981871590655615114) (lf 129755525972018) (lf 981871590655615114) (lf 981871590655615114)) (lf 57729259987013) (lf 3318163) (lf 17248633002)) (node (lf 128104447402121) (lf 8191291231262545068174) (lf 3318163) (lf 130851010920456))) (node (node (node (lf 9597722763) (lf 107756703334420) (lf 9597722763) (lf 9597722763)) (lf 93091568025198314593337380) (lf 14967070927) (lf 9372026940224896368670)) (node (node (lf 7674638256168252850316) (lf 130855441039396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 17114325179) (lf 132507192107185) (lf 9372081016405773746266)) (node (node (lf 10551960982613844549658) (lf 15972859954) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 8560262142083443769540) (lf 3408145) (lf 141303217684548)) (node (lf 102266259726474) (lf 16174948557) (lf 3506545) (lf 8560036924712169029644))) (node (node (node (lf 1207006484530069517) (lf 127556905664532) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8120639541) (lf 2105567) (lf 9371765739143089799212)) (node (node (lf 14429905049) (lf 130853024186406) (lf 14429905049) (lf 14429905049)) (lf 1548449) (lf 2039929) (lf 141296774578190)) (node (lf 160531650773029) (lf 114912724082885) (lf 3326245) (lf 747672307484491784)) (node (lf 8707709976289488486564) (lf 14564384967) (lf 6862945479326081286160) (lf 765703205647859726))))) (node (node (node (node (node (lf 9262121092) (lf 1071947980309053454) (lf 9262121092) (lf 9262121092)) (lf 97318524510351) (lf 1761479) (lf 9150485859658302554128)) (node (node (lf 112709673787525) (lf 129757942186004) (lf 112709673787525) (lf 112709673787525)) (lf 12416639145) (lf 1810593) (lf 9371765743541136310324)) (node (node (lf 117659959230598) (lf 130855441055782) (lf 117659959230598) (lf 117659959230598)) (lf 1450145) (lf 140754200363224) (lf 17247928340)) (node (lf 99517145063557) (lf 130306960629963) (lf 3457321) (lf 111059801374728))) (node (node (node (lf 1630343) (lf 891797393312530452) (lf 1630343) (lf 1630343)) (lf 8781505959233624260750) (lf 16711884953) (lf 7822320292945868685340)) (node (node (lf 96216999387275) (lf 891797393312727066) (lf 96216999387275) (lf 96216999387275)) (lf 855787295844155546) (lf 136355549880488) (lf 8043699252721969889338)) (node (node (lf 3959676955) (lf 108863060623430) (lf 3959676955) (lf 3959676955)) (lf 179225630408775) (lf 1153060608667254972) (lf 141298250973220)) (node (lf 1384489) (lf 131405666967751) (lf 3227973) (lf 111062084026376))) (node (node (node (lf 110511187370117) (lf 1044926379994693652) (lf 110511187370117) (lf 110511187370117)) (lf 11879653521) (lf 16980353243) (lf 9371783745845017919518)) (node (node (lf 26939175854093) (lf 93469495181348) (lf 26939175854093) (lf 26939175854093)) (lf 12684992669) (lf 139654084813006) (lf 9298276015816687157320)) (node (node (lf 15944730714125) (lf 130855171833906) (lf 15944730714125) (lf 15944730714125)) (lf 119310502125765) (lf 3514795) (lf 141300532297778)) (node (lf 8560118009301034123428) (lf 5436465169) (lf 3539297) (lf 891787500929466376))) (node (node (node (lf 11476787339) (lf 7785037844) (lf 11476787339) (lf 11476787339)) (lf 12617973941) (lf 14967038111) (lf 9150422822457658785832)) (node (node (lf 417819) (lf 129753378897956) (lf 417819) (lf 417819)) (lf 17114325167) (lf 9445818464106941382832) (lf 17248911393)) (node (node (lf 12819095695) (lf 129755660582982) (lf 12819095695) (lf 12819095695)) (lf 8560262142083443753096) (lf 3424537) (lf 141303083761768)) (node (lf 97318390292645) (lf 1761493) (lf 3277175) (lf 882782497342373900)))) (node (node (node (node (lf 11074117765) (lf 130853293375502) (lf 11074117765) (lf 11074117765)) (lf 96218744414351) (lf 8120901717) (lf 8043492068447412797464)) (node (node (lf 112710479093893) (lf 15972876308) (lf 112710479093893) (lf 112710479093893)) (lf 12416622745) (lf 2105553) (lf 9371846809433940754486)) (node (node (lf 10330573028833030774792) (lf 108863060230194) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1613893) (lf 8523849819) (lf 111061480194074)) (node (lf 98967590576260) (lf 121509793800333) (lf 3506477) (lf 1071941382836535304))) (node (node (node (lf 40133852274697) (lf 84670180179988) (lf 40133852274697) (lf 40133852274697)) (lf 3288702993) (lf 14967070923) (lf 9150566931048665137180)) (node (node (lf 113811198713999) (lf 84670180376602) (lf 113811198713999) (lf 113811198713999)) (lf 4094074925) (lf 1117024664621220008) (lf 9298140900131284402234)) (node (node (lf 102815008792731) (lf 13557383284) (lf 102815008792731) (lf 102815008792731)) (lf 113812943986823) (lf 1056893) (lf 1157552658723962918)) (node (lf 57727112224777) (lf 113813078204559) (lf 3260743) (lf 93467616116744))) (node (node (node (lf 110512261177481) (lf 107763548586004) (lf 110512261177481) (lf 110512261177481)) (lf 3959857203) (lf 14832738461) (lf 9371864810638310735902)) (node (node (lf 82209907356971112272592904) (lf 1044925280483164196) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4228341791) (lf 139654017433774) (lf 9372062994310682837068)) (node (node (lf 121508719730843) (lf 15973564466) (lf 121508719730843) (lf 121508719730843)) (lf 128107668906183) (lf 3211529) (lf 17248911410)) (node (lf 8560118009301034107016) (lf 5436416017) (lf 3309929) (lf 130857722511368))) (node (node (node (lf 13624500363) (lf 129755525971988) (lf 13624500363) (lf 13624500363)) (lf 1499191) (lf 778333) (lf 9371864816135868874792)) (node (node (lf 29139004497941) (lf 111062084272166) (lf 29139004497941) (lf 29139004497941)) (lf 1564861) (lf 66528305913909) (lf 141296371925000)) (node (lf 270361) (lf 119860593524939) (lf 3391773) (lf 17248927980)) (node (lf 130303739125925) (lf 1744981) (lf 3187075) (lf 130851279355916)))) (node (node (node (node (lf 9597689991) (lf 129751901945870) (lf 9597689991) (lf 9597689991)) (lf 131404458746023) (lf 14564384981) (lf 6346391615862070296604)) (node (node (lf 7527046280383705464964) (lf 1071947981114359834) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 16711622809) (lf 66528037642313) (lf 9371909859828724056118)) (node (node (lf 14564139161) (lf 15973302322) (lf 14564139161) (lf 14564139161)) (lf 117111747322053) (lf 8389353531) (lf 141297579900954)) (node (lf 161631833538599) (lf 8707854107422429315212) (lf 3350935) (lf 738665113598590984))) (node (node (node (lf 1188989886728896521) (lf 882795691481792532) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 7583703057) (lf 999920078253801626) (lf 8043537107742221467678)) (node (node (lf 113811198697607) (lf 129752707809306) (lf 113811198697607) (lf 113811198697607)) (lf 8389107741) (lf 139104127393965) (lf 9298276008120105762874)) (node (node (lf 120407194820747) (lf 891820483057057842) (lf 120407194820747) (lf 120407194820747)) (lf 117661167575174) (lf 2105597) (lf 141298385207334)) (node (lf 92919941079177) (lf 131406606491847) (lf 3457357) (lf 111059801620488))) (node (node (node (lf 7379454317793297612932) (lf 15839084564) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 64324987412517) (lf 6376054815) (lf 9150566932148176764958)) (node (node (lf 79724190736521) (lf 90167872733220) (lf 79724190736521) (lf 79724190736521)) (lf 12819325111) (lf 13577380161131920359472) (lf 9372026969911710318676)) (node (node (lf 990895282853224588) (lf 130857453813810) (lf 990895282853224588) (lf 990895282853224588)) (lf 128107668906181) (lf 3244301) (lf 1157533969039278148)) (node (lf 102266259734699) (lf 16174948559) (lf 3441009) (lf 747674507313201164))) (node (node (node (lf 42333143965709) (lf 1044943972181000212) (lf 42333143965709) (lf 42333143965709)) (lf 104465954168998) (lf 1827037) (lf 9372026945722454507560)) (node (node (lf 12282224793) (lf 111061814886438) (lf 12282224793) (lf 12282224793)) (lf 2105535) (lf 66528440148023) (lf 1157509776159227918)) (node (lf 1319065) (lf 1679437) (lf 3178789) (lf 909804099669688328)) (node (lf 130304812884133) (lf 120960776315076) (lf 3473789) (lf 78068681179150)))) (node (node (node (node (lf 1171591) (lf 111060204830734) (lf 1171591) (lf 1171591)) (lf 8781505959783715651750) (lf 16711885013) (lf 9371765730346996776988)) (node (node (lf 1171471) (lf 129753781846042) (lf 1171471) (lf 1171471)) (lf 103916399583387) (lf 1621357445551554600) (lf 9372062982216054931510)) (node (node (lf 32437673631771) (lf 111063963353158) (lf 32437673631771) (lf 32437673631771)) (lf 112163609419908) (lf 745531) (lf 1157533966891794468)) (node (lf 100067236446375) (lf 52232104501263) (lf 3506497) (lf 1071947979906400264))) (node (node (node (lf 84122371432581) (lf 130852889853972) (lf 84122371432581) (lf 84122371432581)) (lf 16174686383) (lf 6241755165) (lf 8043600158137004769310)) (node (node (lf 7600842263877932630150) (lf 93469494624292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16980091067) (lf 138554371571884) (lf 8855365006862502707272)) (node (node (lf 981886983952629915) (lf 130855037599794) (lf 981886983952629915) (lf 981886983952629915)) (lf 40136939708425) (lf 3350935) (lf 141302814818408)) (node (lf 128104984289445) (lf 8781587041621250719886) (lf 3408225) (lf 8560172030501967134728))) (node (node (node (lf 10403029131) (lf 108856349179924) (lf 10403029131) (lf 10403029131)) (lf 93091568025198314593337364) (lf 17114587355) (lf 7379472340983537303592)) (node (node (lf 7674638256168252850312) (lf 111061681225764) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819292335) (lf 132507192074417) (lf 9298276037806919712880)) (node (node (lf 10551960982613844549646) (lf 15972876338) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 7969930299079227113608) (lf 3440913) (lf 141302815080552)) (node (lf 1417261) (lf 14027432081) (lf 3277173) (lf 1071947980174835724))) (node (node (node (lf 95117487743115) (lf 15839346708) (lf 95117487743115) (lf 95117487743115)) (lf 3825541145) (lf 1826977) (lf 9371864818334892130348)) (node (node (lf 14429905055) (lf 8560172046994641551398) (lf 14429905055) (lf 14429905055)) (lf 2105533) (lf 66528440393833) (lf 141300532297748)) (node (lf 160532187643941) (lf 130306155323595) (lf 3162407) (lf 93467615330312)) (node (lf 8707709976289488486540) (lf 1777879) (lf 7379454313390888255504) (lf 747675606824828942))))))
set_option maxRecDepth 524288 in
private def p16899 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19fc07081450c11175629d85390372129a2dac5310a7214d436785370da213b43b8456f8a621d9a275c021000d11ce188876b02f911661368688887b15bc2fa8564881f15142ec43318232184a18dc5350a6e1b44242847d05fe0bdc15384370d52145c36541fd86120bfc100806103f905160a281df00ea0274379403b8076001a074c9c1000d02a605480ad08e614d429d869b01521a3c29c869f092e1d9a056c53b0a721292054c4730a6a14e434f85370d4202a434a84eb0ee102a629a853b0d360cc434883c90a6e1a8421e80e9005614b4247848b090a0c2c17f8611061e02b41b28495063602a4302823709ae17542a085b506f601cc03b89c4815314d429d80e9005611cc247830b0612037c05480ab099a1dba18dc48f01d200ac24580ad06ca1254308831b061e14d429d869b06621a441e485370d4210f4296830b0612187c039837b0b6a15042ea84d7046e181411ac97901bd02b6308831b061e11cc29a853b0d3614dc35083310d221b9c1e4843d01d200ac29c869f0a5a0c241828349004e1d9c24c8661039a069430f8073081e0dec11a85b50a8216fc2ea8475015a181411b84d4815b14d4247830b0612037c05780ad08b1187e29a83310d2203a4015848f06160c24070861f0c091846074802b0916123c1af802706160c1408c8407020d103e013853501d200ac239848f06160c2402f805d134e037c37c86410c0a0284349832d02110cc623987710a6a14e434f85370d42122c24284eb0d2a0c5c1fb42358a6a14e434f840d0d2e0cc400340e988e61bb429a853b0d3614e434f840f0932198411a872700a200f402780490c2218140b7841507a203a434886ef0c3f14d4239848506160c2417f86f300ee01e430f867d02aa26fc0ff40e98a6a14ec34d85390d3e103c24c8661009e181402886110e4e08d4239848f090a27241cc831701d1272e0368006939314d429d869b07a214e434f841502de1bbe03980d50abe150c269c567021d103e23985350a721a7c29d869b0a6e1a8429686ed046a134c2eb85430bd61c9c377869509d6103c28249c7862626662d185aa8e4f0a04141866100a21842377c4730dda1d9c1ac86ee89a714d429d869b0a5a134a11ac235046e198402786048ddf122c24283f68d0f159408644738a7614dc25c84bb0e4e14d429c869f0d361a84296848506160bfc3778661050208d434389990a0a17a42f585410a8617cc2eb84d708e60f442918605056e022c4e249998a6a14e434f840d081e1a5c1f386948d0f14dc29a85390d3e1a8418282ff09da099c3434977931a06523b5c57b0ea716f42d446ef8a6a1bbc29d853709760c1417f8753138e1a1a3a9c5350a721a7c29d85370e4e1a8437ac4ed094a1daa377c53b0a6e12ec29a85390d3e1a8418289990d0e13b43a1853b0a6e12ec184830512fe07cc4bb86f5007a1bbc01081c48e4f14d429c869f0a6e1a8429d869b0932198418284bb13321a1c27687530e4e25fc3a147278a6a14e434f85370d421a1c2768726937b13b43a98727937a1c9a074c5370a6a1a8429c869f0d2a13ac07449c7830609b24e2c1570c3d270e01e8049000d1c56032897088b31a4c22c86408dfb14ec29b84ba81d314d417f84850616055c30f86f50e0e051c38a86fd0e0e14d417f84850616055c30f89c101d218424e0c48b06160c1400c811892ef14d4242830b060a0bfc4e0806b000e1c1c0ab89770c3d270638a86f50a6a121417f830b02aa187c0a387068dfb14d4242830b060a0bfc38381570c3e1bf4003897792ee1c9c136868704aa1d4a4bbc53509160c2c182897700161a5408c80f10c2126fe03580068dfb01ac3a146ef8dfa14d4247830b06121bbc06f80c50c0926f612a8706937701940a149b982c204f24dbc53b0a6a131a4dac05f000d26ce247848b002200241b347558326153601b857f0bde15322c2c5850eaa0ca24d8c30905ee009400f821c935f101c19c49ad804e0ce24d5c065000d26a638280e50ea114c629d8537097104d616d813502d1114e298840d08a611d22e1c47d0a6a170a4d3c2f708fa05a2098c131000d268e1ea845d1346267c2498369134b107419144e98a7613a24d1c443088a0c8a4d0c59905d9267e1ea8493068e0ef22e3c32f000d170e26483c28a9315242e345b98bea162a2a3c5470b8611d22c7c43d03ca0dec2c785c50b7126762fa85909337073401483648b270904160818303f515c60a682610ae217b42c9499983060b0413249978bea15ba4cac2ed0bb2176c2ce49938bea1752333c48f06160c2404580dc8ccb14dc29a89930a2a146c28f86dc8cc714ec29c86670cc6125c33249938a6e14d435dc9930d62144e28986ba9327146428686ae932316f42d8498f832605fc4c6c5770afd25e602e89788a7f14fc2c2498b8b0a0cac3aac53f0b65156e2f8855a8e2f1c5c3aa4989880e009c084471781ce1c5a4c3c53b0a721294253833b034e0c9c0c985b10b7a160a4c2c00d063d1c36073870c8afb14fc2be49838a7614dc4bd497f8a7614dc4bf49818032001a4bfc1ef097525f61a484a492f70e0c25c49798022001a079c0f30e0d25de245848500260fda2bbc5ef0aed25d638980e70ea125ce02e8023000d168e2f785a292e3007c003496f802e001a2d6c5f10b5916062f8858092db14ec29a82110991) (q (ReplayFast.packedGroup 6 0xd7c002800108fa0c2418282f704c20ef42e183850336087404b81ed0389098606685350a76182c36a815d0d0a133405186fa82bb14ec29a830905ee066c2638224819b14d429d860b000a00040a5861502de01cc33b802d0466006401982610a86157c06a80cd078e027c36a85c702b9098601685350a7214ec3708283082a05bc269415d8a6a14ec24783090616037c305848b08fa0f1c1e783cb0daa1b1404483bd070a0d7a0a5c9c106da01cc29d853506160bfc17b800700c2017402f806304c2269c31a865d08aa02a407e86d908ae052c08f8560829714dc29a853b0dc60adc220816d05fe0bdc0a5856d0a9615cc0ae82cf0ac30a9c35a44558a6e14d429d86e3056e11040b6848508fa0b4c2b5814b0ada152c2b9815d08aa15822b5c5350a76121423e81210ac310dc36d454589da099c345436d89160c2c182800902310986242830b05fe09820aac53b0a6a123c242830b06120bfc1c9836d00d201b41b586db01ba05544d386d50c1618d432e80a102421bda29ec5c50ad513ae03484ea84bb0adc0a641fd8a7614d40fe849704b907f629d853503fa1b1222cc5450ac10f360378006866317c42f1431b836e0632158c05f134d01fe03f80068533018c00342658ed60c4a12ec49d0ced07f624c866c806714ec29c84af0a6a1b8430a86770d8a127401986ea83ab14ec29c848f09160d7c2524187854a0772079c4ed01e5022629a85370da2022429c86cf060a0bfc13289bd0d11051618282ff04c504c61ac831e825f0c54027c76b02fd00f629d8539037a129a018c031011214c429a848506160c2417f82010cfe1d0401e8609028a18ac0aa806b000e006401880890a6214d417f8309040219fc3a08485061600f430481450c56055403580070de61c8c18286ed018a1be401081c50e6206a4337403d8a620c243a08031091e0c2c07080dd00ce25ba018c031011214c429a853b0a721214185830905fe00f402782010cfe1bcc37681570c5601d4304808d8082010c257404f807a14c400486ec807b0224298853509160c2c18282ff0056013c08c8613007a1824041862b0e0603bc22c403d8a7214d4367830b060a00ac245804f0232184c1418415002201cc018803d092a14c429b86d10a761b3411b83d1005e04bc33f808d0c5604c434484ed01de1c1a098c2ff01120c14131412f8a5a04c426b875b0bae0c442a185a90bd614f4282857b09da05fa027c02b060a0c240448535007a19bc0e28003000214c4247848506160bfc10080e10cfe18243a086f300ea031431586f902aa083c0ea812f017500f629c81a70b6a00c604485310a7214d4367853b0d9a0c2417f803d0402013c3378499030e26cc00480850d7a1bac0188608830f14e429a86cf0a761b34027866f093202243908531007a07f400380250e5e06a400c86ea809f0224298803d03fa0bfc1848201060a073c0e3801b00930024003403d811214c429a85390d9e14ec366848506160c2418282ff0cfe1d9c24b84990d7a19bc01e81cf009e012430481450c56061c3a089bf02a9061e04b806100c6017c18d40898a7214d4367853b0d9a022433784990a621d9c29c853b094e02260c3807302f614d429c86cf0a6e1b4429d86cd0a5a022435e83cd092e04c433f81830dea1a22098c231056a079426b811b9326162a044c18700e605ec29a85370da214ec36680890056013c3048171046e0f4406a855d0a82162c08d8689030619fc15a81e4823714d404480510c26013c30485390d9e14dc36884ed026102260c3800f0a6a14e436785370da2123c242830b06120bfc04484ed0d12060c08d815300be025c003801f01bd046e247830b0612027404d805d01bd02260c3800f00e605ec29c85350d9e14dc368848f09160c2c184830504ba182406f805d011218ac04d8441056e060c344827d023603bc198411b82da15c2044c48f06120c2c06f809f030e01cc0bd85310a6a14dc368853b0d9a14b424282ff011219fc11882b50dce07942c4858d0a9615142b985f702a6148c08d846f02b60584327425d830e003c242830b05fe030c12e8183013a025c130c05f02a5097629a848b06160c143448331026314e429a86cf04fa14dc36882b10a761b3411b81710186061c007817b0a5a121418582ff082a0984077862b02a6017c04b81ed0bea15042c8825d02620bb42cd85430bd615ba098c5350262193c09782990d5104c629a82cf05aa1aa434189b1026117d629c85350d9e09f429685e90adf141424a803d000d098629c85350d9e105413e85370da20ac40b8817b04c216442a08686830f05ec29885390a6a1b3c29b86d10a761b34245848506160c2418282ff0ade125424b84990d7a19bc3028609030e05c42fa81ff03061a2415881570c5618440e681190c2625b407787048c2309f401580510c261054077811104c226742b2403d891e122c1848305007a266a2fac5350a721b3c29d86cd0ade125c35e84990cde18143048531090a0c2c17f867f0de601d42fa41878a6a14e4367853b0d9a15bc24b86bd093219bc30286090a6214dc368848506160bfc27686890306061c33f81450be91816247830b0612013c07045f582ae18aa2ecc5390b6b14ec253456f8ade14d429c853b090a0c2c17f81570c56129c29a85b50d1215bc298848f06160c240c181870382) (ReplayFast.packedGroup 6 0x13ec2d785d30bcd094600d8006846b123c245831906b9053629d8539029906c629c81b10cc508b608289c10211056e081815b017508a60e884ba83fb16042d2415b86da0c2c247830902b5055e1b6830b090a0bfc0ab41e18e1a1d1a0d8c4990d49060e00f8182829700c429d85390262144433186b3093a1a8a098c53b0a7214dc09840318a7214d401881fd0296126c364418382c204220b6c3690971057e2de833d0b520c420adc03f01c1056638480e70e5505560068980829b19c433984970cd1052e29c853503fa19ea0a2c01f02c2030209bc98b032d04c636f8675093a1b0a095c7310ee609c43a7410f867a0c4202dc0a1014618f202cc05b00020162086c24301b903f61f2824b01bd03ee1b0848906c503e61ed8445092503de1f180dc81eb08b426a40f388961492074c17502ad034e0068130819f106423183d50925033600f80ba819705b41598075029903262c28194818f083c0ee40c38a7614e44be40b18b8a158a04fc05f0091013602686330c4a04ac30e404d809a191c09086b081130ebc1ba407f932a135a026c125023e196a019c72f0eda09c43a640318a7614d4242830b05fe00cc01881570c6900c629d85350a6e1b8c29c86e1060a0bfc2a280308097019c00340318a7614d401885410be614dc37182b7088214b429140318a6e14d429d86e3056e05b401985390dc2123c245848506160c242b2807f0d1600c430a84150506043c086802b01e2038436b860b005a00bc33b86c5028a05ec0c1868100ea0fdc117830f062e02241e5858e806317a401985350a7214ec370852d091e0c2c18480c70db21034018860b01c2056c025804d0cee12bc14086f10e02140c0a380c8806314d429c853b0dc2031c36c807f0d16032c0188281013e19da018c5350a7601fc34580c70db216640b685370a6a14ec37182b70a5a032c17685bf09160c2c18282ff0232027c018800b04d900c64e0830b060a122c08c80c300aa001c29a85390a761b8420685370dc611040b680330a5a123c23e80b10cba115c16a84750d0a0f2c1e380310daa055405a836b06960ef2058c53b0a6a11f418580f701520b3416886b50d0a02c409a409f86160c1424581190056270429a85390a761b8420685bf0aba14dc371844102da14b402880450d8a0f3c23a845301a6115c36d809f0cba269c09b8006819700cc29d853509160c2c1828233045e08ac33b86810d0a164c0e98119008a03a2063c5350a76166429b86e3056e05b429c86e10a5a03e407e80fb0cba02a413d82d305da14d429d807f0d1615d40b680330a721b84247848b06160c241828119018e032c305804b01ba056c257809f0e021bc40a38158819700cc29d8535046608bc11586770d021a14022859303a6001a063c53b0a6a0134028860b046619da03fc5990aea159429b85350a761b8c15b816d006614e4370852d091e0c2c184827d00fe18540668471081a1b6407c80fd0cba02a416982ed02be027c06e860b019614ec29a82eb018e057c07c865c819714d429d85390dc2033420886c5081a1b64238856500fe185413e85990aea14dc37182b702da00cc29680f901fa197405482d305da057c11980cb0cee014437440cd8a6a14ec29c86e10aca01fc30a827d0a6e1b8c27682510bd215740b6852d09160c2c182850501e603d408c89c10dae00ac06680070296056c30581b1019e03520d8c0330a7614d41e583cf00621b1418b8154819f00ac019853b0a6a0c2417f82f7046608bc11586770d021a1402881d30d8a07ec1e7831b019e027c10e415b809601340fe414b861614d429d85390dc2159403f861501e609f429b86e309da14b42f485010b3215d415b816d0066123c184814701921b6407c80fd0cba02a4169815905da027c063814a819316fc2ba85370a6a14ec371844102da00cc29c86e10a5a123c185830909ee02a407b865d08ae11d40ad809f0192052e06e860a81e714d429c853b0dc214dc37184ed0e0d0336023804503f901fe13e816d082a03bc08640338a6e14d429d86e30a721b84039814b0c2a05bc20a828300661a2c12e848506160bfc0a980f3019a26d2019c53b0a720784253853b0a6a078403f80330cee05140bd82a70322033429a85390a761b840a58615050610540b782290c1600b4119810f036215a42ed85868453123c1858309046901fe0f080f3019a052c18282ff00a6098c0f080f3019a01fa019c1e1006603cc066814b091e122c18282ff06ce014c131807f80fe062a019c0f3019a052c02b803283c314d429d82b1019a052c18282ff04c605ec0c18681020214dc29a853b0dc60ad4158865d054e14e4370814b0c2a0a0c0b780730a5a066434282d504520bb42cc85410b16078221bc5ed0acd03ce29a853b01e50ac615880cd0a6a14ec00380f38022003c0a586150a6e1b8c29c86e10916121418282ff01e5097631a844101de097421e810c859f166c17642b18616017415842a7819a0b3c1538006859f14ec0a5853906120c140078009038a00cc25389b281e70fdc13686d701e61a2a153c5370a6a14ec371848508fa0bfc17b806100be018c15384370d6a145c36d42618a7614d426440cd819a007c247830b0612006406f40cd8032033429d848f06120c1401382cf003e02b40e6819b0b860982167c01f0a760334013848b091e))) (q (q (ReplayFast.packedGroup 6 0x88e27f86c70a1a1b220acc9830ada1d7429d85370976077c25c838906ee15ac130856d0ad20c2417f822303f61c940e8875104ae06042bd875306220564269422384c215b42b4830905ee25fc1118069075e0ce41f583748adb14ec29a83ad098d15ae2b5856d075a1dd22b6c0330e8515ae4db87748ad30c2417b8023005208922b3c1f300c20762041c0650276020c05d426184c226a22b2c97702f9158e01089788ac306dc2ab455f872612e22aec33d08e51566031838906e1155e00d81a08aa7260c019853b0a7214dc247848b06120bfc25284bb0972129c1af8389038207ea116c33d045915464cc8326845b08b4193454f80260c7a2a5c2c703fd152601481a485cb0b940b44545867612a22a1c23d01c113ee27e84fa8a83106c08c452d84e20652295c0e5105914a623581688a4f0bec18082668a4b23e407288468a470b0411c830c8a1706dc0c5450989fe1282278c4ff09e1141e408833f0ef114160dc81a08a070a340e6409d813a000c04c449d874e1272280c0e5128d13e61458226869b0e9c1a6833489eb234c072883e89e7039441e44ed9196039441c44e781ca20c2272c349063d138e203833689af070c11344d580220c7a269c33b066906ee0dd84af84e6068a256c025034112761a28334893306a40be447b86920cda23ac2770512040a238c33d0651115e27f84f288a3058406642cb88a20b2c074420b841606cc0d0438f871e0c8a22ac0c500f9114e0d7817c887b08640d04411857607fa136c013064508d6009818e836301b411a4171806606c20b7c06d04d903d629980f481ab05c406a40d182e20342088c16f0221103629984d4878f165c2a943c58b7a15621dfc5bd0aa10db62ed85b686d3176c2c643638bda16ea1b0c5d30bbd0c6e2f28556861717c42e542ed8be2153a175c5ef0b910b562e0847485a7167c17642d18b3a0bb2079c53701e504360bc810c81ef05e407b42cd80260c8215bc027135d04d60b9813481c305e407040db82f2036a06cc17901b1037e0bc80de82a705d40a940dd82f203720a8c17502a10ad629d84e6856714ec272429d8a76138a08cc1770231089e29c850a844314e428441e18a72141a0b4c17302d1075629a852a830f14d429441858a6e149a0aec5370a490536030814c81fb05e407e415b80de0dd20a2c2ed08ea15242d040bd82c202f2054c3b90143008c19c409180ca0512046c3c508f60efa022c22105e6089a019c47d091e00cc04683c3008a028417f82f703c201bc13682a503ba02440cc85d88123028402281e100de11f42478033011a0f0c1b883090baa0a7417f82f704da0a940ed8201070a02440ee80a902ba001a054c0a10a7614e4247848b095a068c00d835e807b00f40ea408d808a02840338021000e09f4107806702b603fc04640458066123c23e830905fe0bdc0f0806f008a0f0c112826d030d01160f0806f01520dd41f581e100de02a413682ff05ee0a940ed830504ee0284184801f0bb2041c0038045030a0712054c2f7060a09dc0f0806f05fe02a421a82a503ba02dc05c83eb021102a60f0806f014214ec29c80a885630c9c2d68578811b14ec29c830b091e0c240ec80cd010a0234070429d8a7614e4247848b0706129401e835e81530dcc00f85d9000e1294247848b138602a2063c067018d0a0603781dc846b0dd409c80c082b7083c0ee82ff05ee056c1524157801a0d920a6c1f303b502860ab8033091e11f417f82f70e6607840378281054a077410783c306ea0fac0ab80330e661da40f0806f05fe0bdc14082a503ba083c0ed847d091e0f0c1b88667061605a437d87510e260a740128109000e066411a86630296053424d80a0850301bc019848f08fa0c24182826d0786083c010827d02b607640d0800701fe061414042a793320ca2140c1cf008202ea0adc20f004205840ad800684fb083c01081a484c7271c193422d93320c420b6c49b0cc5056629d85370cca05b43b7415782b201ac0c88033091e11f418282f704ee078413684350786007c0b0800702ae04f20f0c0330ec105660198974825705844dd40a986320d7a019c5350a76132410a896d0066056424784c708fa0ef421a80a903a21992054c53b0a6e12ec39840338a6a14ec26384c904060e6c0198987015100ce01980a98e8e039437f403385fe1214019848f0a6a14ec263847d099208541de806f02b210d41b981d104c60502019c48f0a6a14ec263847d099208541de8159086a14ec29b84bb12da00cc3b982f7060a09dc29c8537025602a427a86990a1e1a72019c5350a76132410184c7073625b409b832b006609f4140415992da056411685350a76132410184c70736261c0f0422d92da0c1417b8277045a1cdc39787090e5614e429b853505fe0bdc152829d0e6a13fc35c868d0d6e13e428786ab07d61ab2116c1e1045a1c5a140c5350a761324101896d0b6216f42c18193035604ac4bf8728845b14d429d84c9042a25b417b830504ee0c2c4d3827d07f208b213ec5350a76132410184c7073625b409b832b04e200cc2d885bd0b06064c0d5812b12fe1c720abc157020106c639d873f067a1ce2050c14b006214e429b80a103621264288866a8143192c0508606829b14ec0a6827d093a126435f427d8a7614e4369849b0d8109b621a837484c7024c074425d8656) (ReplayFast.packedGroup 6 0x352077c02d046603bc0884127824e186a026c47f05ea061c02642d585aa0d8c1fd44418c5e047c32b4185823e110432c412182e605d40bb860f023e1832026c17302ea013424382fd030a143c09081730c8605d408e86208a1f05cc0ba851d0a22087a090c17302ea143c09086448c2b176c1554613851e108408c4611841e0682305c24301c118261c183728c0f08540ee4605866e0f5419c45f7859217d611c81fa8be70dcc1e983748be30dfc0b645ef861615e22f6c3d7056917ae00189b888db11b40c3438f80220e3a2f4c3470641179e1ff83ec886f126c22e8372859f084426540f18676069c25540ef886e0b3a027c0f101de013a146c28d050a068a2f2c2c1058a12fa2ecc34309fe0c4c2ec84a08bc7003c0fc818e8bc30a140c645df850e08ec0cc81cc8bb7107420b833683ef11dc24183c083eb07dc0fa82a88bb31d4c2e745a980d20ebc1b84419805216a419c841906cd10f6010843c8b870ed41b84593804a09d40d245918036002c0db80ad0ac2082c0c6821700a600c21f1c3e301bd03de1ec845d0785025e007838903f2025a02bc1a305be0a1401840538036002c029828f0319014e02980f700ad0a461ec80e0833f079c0cf41d383a608140e8859283a706e400180050316074c28241eb83720a4414585910319067e0f581b903a214140cf800105ae063414282a88b2706e40ec81db0b26062410682850b8517560f685d489d30f5c29d81d903ce07bc27445d783de12f22eac1d903b6121406145d385ce0b7414045cb85be0b5c14045bf802601bc2da818f0316076c15c85be85c711a417145c988d20b740c345c580de15cc1cb42cd88b60aac20c84170599033e0678463059a105c155457380260c8c1b9854f083a117422183d505550cd619a833908b615ca2ddc1ef097d119e23382e48187003c0f680c30b5e16ec0c745c385720aa22e0c20303b116f6002800103b607640c5818f0b6a0ae42de45bb857216ea2dfc14b03b216f616c85bb84760aa22dcc44f01d116de2d283108b6b063c146818a8b630d0c18845af83da003c061828d031d16a601483348b43031401b459f80d20dc425d837f056916761f082b48b2f002c0db85968b37008410c81a48b33250c19f893a8b2f062c160818c8b2706e40c585918002068a2c7c029067114de0f582fb05de075c0ed800300ce063c0c58225058a06e429b439780de0dc21cac39709060e522c6c33f0621162e14981008aeb019c10780210aea031a15dc1dd057607622c4c205049209142c3c1a1000a07622c2c21103b115ce20c80f8826700a40994153888a0e4a099c1a10ae6077204cc1f3029a026415e813302a515d60d0857383b20b5c143856c8ae307742b681d88adf0234014846b011a0f041ea80ff066d04d610885710ade0b6c09a81d9004a06940d082730ad915be10885710a460774170856e8ae311ac23684ce8adf01ac0b4456d84820aec154456b865a0ef22b4c17902ee006c00581b700a5157e0bc8173041e02ea2aac4bb097a0b142a9c44d02b914ee1eb84c5047e0ad229cc33d093e0c9c4c885ce8a6f12fc29ac4bb0a630f7415a45238422077400281a48a17118c15541c180fa00dc176855481b7038406d823d038113562dc81e2846308c420644d388ca0b8e171818689370e0c1b8424b8496038224bc1ad0942134c0ca449388321094083448f8422159a245c39109a9121603081d905b2076a23ec4d9099511ce26c84bc806300c429140f9806203e2067c031019d0d7e01889a2861b00c44cf42ab8062124a154c031061909ae15482ef055509a613582f904d10a7615a829d047e0c660f481d8861300c40ec81a1034a07a4143830c860b0ddc1cd8370843f087c32c41218242188a17fc7530bc1013e027831285ef0e6c19342618c52193408f86a6824b185c31d81250c7108a60d681928447004c0c540bd80ca02f210fc6af023e18c20e3c061012d070603381d883371d4c1894171802e26aa0b6c06d086a0dca0acc50f0c8d052e03781da806300c43a780e50e0504c60148336818707b4007818a80af006c00581b700ad02b6005850a807b008c19a4033804e0cd2018c53b0a6e123c242826102b200cc19d803d0ebe05c425c84bb03e607441c9819b006202b40a5851102d902de0d58192815b0cec29c85370262126c24b8678807b00cc19d80ac8067098429d85390a6e0c2417f82f7007a070406184a5006612ec25c8391063207ec2ea821f043a26dc05b80b5000d07060ac82230ebd00f611181c70e7e071c13082030a7614e429b848f09160c2417b84a7094a069c114803d06be087c0e089b70a6212ec1cd837703be0c142398719130e1c7a182c03d0eae261c39642298a620ddc0e382290baa14ec29c84a7034e056429b84bb03be1d64239871a838f056429d8537091e121437e84b903e60e4a0cdc97f00660564130848f08fa0c2418281c7039e25b4107819b06960f0419a450d835605f44c6819289a714fc2e8422984c214ec29a830905ee087c10e83b9098d088e111815904c214ec29b848f090a05c40198229029a1bf40e984d30abe0c6429844d38b8e001c4db85688453098429d85370451088e26981590a7214dc29a82230ec9134e0ac876282e31cf40acc5390a6e14d4247848b130615ac0ac80330aa60d740b8873f0e8a)) (q (ReplayFast.packedGroup 6 0x12fc122859c84f701a413f408b8116182a086c0dd021a09ea17ec16103060bde081828902310bd61a584e282ef0e0c24d8003063d047603485c2814b131425e407b8b4a169c2ad831b014a047403d417583de062a0b9c33b05ed00b60b9817505fa0bd40bb802d0a660a94035813c82ef0c0c0b982f502ee115c13b83eb0209115e0b9817708ad14ce17e82f5054600b2297c383063d14760c980c50a99125e27f849688af00941f5810285ff02c417f845689f3108c27c451b80d203021b0c3610b990d761ae8365001a0c8a277c24701c1103e170810687930b140ae439587a60e4c1ca844d097509ee11e81d884bf01ac4c040f58482152a074c2c301d103b60d5833d045a14e41938263079216ac2d9857705d614fc0bf84a1032a064c157827b09de0934076825f0b2a103c07a4217842e164a28cc1a9131d12ce10984b285cb1624264408d811a15bc23582e50a91145e30a83c28a27004c0c6451180060762287c06f03b1142e01382368a0b06cc0f382050b0d135626c84c3897a12e416480f28887110c20b845b0555121e47480e5108111b600d8486882701b42094239803608e2029c30100a50496035846c824704940108122898313a426444b384120aa2258c343035e1682254c1ab0ac90a6e0de829a894b01842ea449580de07bc0ed84bd09760e1c03a40a1875e0282248c4d9094912360f984be887f16b42c08327087e064a1ddc33d039626443a983ba890f165c2b481b7015a079c24340c9867a06ac0644487828a0aa223fc3b508f9066e19e819b0395026e04d8158839715ec2c181ca88df14fc0e5446d83e20a7c0ed40df848e037a22cc4d90951110615f84ba887f069c2a2443b83e60e2425e443783de161220ac4470971104e1d083ab05560e1c2168372851b0e1c216809c847315a411c4133842204ca0f6c1ed031d08e62cb8561036e02b40d1818d04720b7c14682a880af14140dc818d00ae062a018c28d00610c2e185849e881b0ae413343c7835e0f1a1fdc3b70671072e0d581ca87ef095c4b343d184b62182163c25b12b505460a882bd058e076a0d8c111042a0ed40d843cb84ae095442d434f84ae0d3a1e3c25502fd0da619f836887770c9c182810e839705f40e580b686f7069414381a086db06dc21e43698aa216320e7c1a1034a0a1c0e74363919e06b445c4353867e0c9a1a7c57b03010cde23b848307750cd619f826284c308440d2409b871209842ac409585860b0404d82fb05860b0406f809484c31174247826109060f0a183c2c10572052a04dc09b07be0252174c3750be6142a169c02504e6162c0d142d188ee11e41fb42ad890612241fb429b8036068a04fc01b013d0a0e11e80de84f3084415d426188ba123c04c83d90785092e10881a0846f0eb41ba833506e108ce20381ba845f009c1a7822b88020cda10fc44308920dca0f2c3c70ba1078e004898083ab06a424c81930397077c2e041c9803a0d4c19b41bb804e0cda041c001010500be117802e80a706dc02941858ad2164204cc0610131030e16c80c2826704cc2a441798ae60dc20b5c2870bc105261c18436828b08340d040db8c16036a09ac3d1046504b601086108253072c18081c8824f07bc2de409780c6025a092c5750b35048e033855e824305cc09a411f8422133a026c2dd00990446033860681ab0ba423640d187ca092a065c025037502c61a18312813b01bc1b9407f89b2129a03bc44702b901d615f815c80b7003c0fc818a809f08ec16f81990439013622f81d4805f01e40f1402d87f600b4096802d07f6048c1fd802d02e605d40948618805b05d4016862107f605cc093402d87f6121c017804d053600b2026c17902e60fec243811f0bf201340ba85330a5e110432c84b10966193404e80770dc900be0bc817307f6121c08f85f908fe0bd411582370c7a110401784c303a900be0bc817307f6121c08f85f9046e11040268175045e049425980b1043d00b61fd8487024200b420a80d5082500b60b983fb090e047c090802d04f20a0c31f8363082500b60bc817307f6121c08f85f9055a0484026848d02d605d424882d113420b4c1b4836d081e265c29e802f0c920f2c01680d1009e05140c2843f029210ec13081110ca612c4015831708820d9c24a807e809f0fec243811f02e618dc32481790bf21244183846f081a110425182b5009e087c05884c10986016c328404f82f205cc1fd8487023e17e41568121009a05d425984b1024a193403a81e50196013c1bd40d182d6121c15689a107960b44207845902f205cc1fd811f0bf201340ba80d100ea01dc0928261096a08cc22043cb82f205cc1fd8487023e17e4156804d02ea0f2c1e88261088212d4092807509a912de26283c0890f0fec0b9811d0c8501fe11b83d100fd11060b981750c5a047c32a441387f6104c356421f87f605cc0ba821e83af07bc0eb441382e605d422043fb82e605d409f870f02e605d409f847f05ea061c026870b00de052c1b984b707f61aec28a851b0db90fee28f85190a250f3e26c84c884ff0ed41ba4233846e10320acc06307120dca026c17302ea04fc026871081df06ac2ae40b18162145c288865a81630564321402f8a7a02c4209802e81ab12341818226805b09fc119802d05a603bc05880d486c7123427c402f805e0f3c08880d5828e) (ReplayFast.packedGroup 6 0x464144898887fb0ff4272440385f608921d9c36f074b0e8c2b4417787ae0f840bb431792f6182418b84bc84db0e941d942398a9e09b411c8557083a0d921c5c4bd09720c5e164807684ff0c5c13f42b38bda05dc159437d885202ec1b7434786e20dcc1d18548862f0fcc1a3831c84ff09fc208854907560e2a17bc2f70211091e0b883db062e0d1c1be83ec817b007c05e4171888a11241f64087801a05c2020c24707be021c02080e085830fcc2a441ff8a4e0b040ff42d185a20fb2128c00d04a10ff6000847a876f08d42da840c870b0e14036819c87430d7c0ec82bb05e60802196c3fd0806116c208840307fa116c1d0832d076e0c72208c27f0a920dba120c24108210a66007829888b70e0422e42e980da0ba41c3c06d08260dc2174c38706fe116c17445b3846e0e0c13f84430c120dbc001832d0a5d10c60fa85b30bb10e2e05d82aa86ab0e2c1aa8984881310c42de8409035e23fa1d6c3ad056d152621785488adf0e1c1bf82aa80670e1c0194409835216f2019c033135a10242b745d9836606d415441c1818a07022c3c2410b0d175610f841d05551736234818686330c6415445c589a60b8c19c41d58af6160c0ea458b85b2162a2dfc01f01810136265804c83330a1c0cc45a1871204722bec3430b4115ae2f98373070e0aaa1d9c3b3055508ae1a3822a8ad30ec4155446f8afa11ba2a6c21b03b5152621482aa89bf137c25344ef88c615aa0ccc23b03320712242c01f09dd05ee0bd854c8097008c025436d84f215a20c2c36d0309068e00c81a28473003411c42e5824e0f32102c20505c91186005823886970a1c1a5403d877200f2053c445014d01d622380748243048c090423d840a0c62022c045047a121411243e581ce20ba177c3e505dd1086210810685b7118416d813902d1146e00b851a8a7314e42df8548848b091415a445b888a116c15544318b7a1efc0d5879a86fb10c415540cf863e0df41c082cd019e056a2e1c0270c0905361c189a50a5d00ee031800f00b600ec04b40c3829a030c2b3408b842a019c0ec808b017d170601481a080af009402b45bf835206bc42345bd8f2623640d688ba8a731e2429c877a881f103c081454d8b7a15343cf45bd835206ac3e645b9800a041a110c5270311078611082f903c212040ae45578026015a22ec37d05550f4e0d5859084ff0e8413f43b788060fd4155432181c61e3217ac7a101ca1dfa00ec01d05e909961fc83ef07d9078e03181e283470ffc08a810683170edc13240af87b202ba016c1a3031a0684016818a85df0f7c25e40fd8ab20e240fc8097076a03f425e4055837a0152044c0690111089e212842101bb122424083210725029e22e83d305550206211822680ab155c00d8359001a034c02a83df04a2029c04080dc843b0bbc17d821c8877159c21d853b0ab10af621a838506fa0e0403683f305560674141c46b02dd06760a1813d057a16e2057c0af050500b60ce802c8adb01ac278c1ef02ea076c0ec818f0b6a08ec2b6436189fe13c41b084a08a8b00cc4d683470a890ac61a082b108a516ce2f2818e8b57039c41544ef819a13bc0604599834e16422cac1a904e2164224bc271092d16464bb817e894b095c441438f80d6076c0ec82a1053e0e3a23bc39b06ee08b2182c9910ea60c9c182831087c7039441b438f840a0aa2153c0e501ce2092087c33d054e043a051c193014600da19bc23d07c50b9e00c89ca85470ae416b82a481bb08f406e426b88ba0f0210dc2a504d60b640ec412b85ce061a05dc3f5063a0fb4241848108ee0cb41c7832302ae000c000800d06e60cdc1de858d0176085410d889d0ae204ac0a782a281a312e42fb84bc8177120c1968477066e0ef405d80d101c213241798186817702ec06a84a5079e24aa2c6c0e301ce21820abc32302ae0c721a5c2d70695162e15f82a88b0f0a5415442498492128c2ce4575880e0fb22b9c11905560a2423181088ae317ac38a456f87b60aaa045c3df0115109e2138297044d15b615c82d9055115a610881dd04c20b5c184402d85be00b2099c06b0265157e26c84c6861b126c304830d0a5d0cbe19783d506c913be1ec84ee8abb039c0718834894b019c0b381610172077415d82a488af17cc2038027094a0ebc1d583ed043e115a2adc42307aa0aaa2a6c909035e22f22a5c16102010d8e1b181a9035e23e22a4c831035a20f22a2c409055514fe3cc853d81ca1df229cc1ab0ef90e9e2cc8341068624da132c3a7055506061328180881f103c0b44533910609544a842c78a660954163453390c6095c44541fb85e607ea169c211024604840ee81d90342164c169834a8a2f039443f450b803e058408142fd803e0bf2271c84901ca23ea018c1ad0bb100b60168030896700b425942e9805a0ba2221c02d08851296016850a88af00b428b4057805a015a099c02d0265104e016841287d700b425241f5805a07d2093c02d024d067e016819e83a700b40e9435f805a15c21a5c02d0ad90b3601682cc869300b42de40c3805a030a067c02d019d0d1601685be863f00b42e24179805a05e2184c02d061103e601680f8861b00b41af4303805a0c32155c02d05550aa601682a884ff0df413f800306e109fe1a2837d063d08de016838306460c74001800106920d1c1a28149046e182415584470972)))) (q (q (q (ReplayFast.packedGroup 6 0x9144bd406981c6218a010c02109d5014621e821900ca158c043805080832144072890e804301a41da8219023a008405f804103410b060fa84bc817302e40ce42b7803a13b2144c06b003a09fa054c0a90121059e21a8158816b059c152408980de18240a48383016a10a404483f306ae0c7213fc43502de05b42f983c30506118c1c282d084d708f4025425188d60bda022c15903e60e242b3804501310926065806f0b260d7c256404b8196012a0e3c06b04a100460088391091607cc2b38337038d08ce24d8149043f0c5c0bb83c2841b05940ce408f811e01a421a8161033a05b2102c55d0bed023e21a808e83db039c44a41cd87c62322047c08f02d902f61cd837706d1029e1ef80a70179060e1c1849b0c12052418b81770a920f0c1608021063a0d5c124853b0341055e1c1816c8263232c09888cc826b01ac0aa413191a204c446488cf11aa20d419e83f104c60e6c0b7844882630e0c0b68448823712cc18c40e187121232060c56f068d02ee10f8156816b01bc18b81770539028e1a081ad01460c9a059c06f130102a62a180bc814301b40aa408980d209b4041c56f06e101c6000800509360534197852e805f06bc1a184530b6200dc24f802f023604d2028c1610909012e154820d0b25011e2f1818f03de01c200ec407003a028401180438b1a17e2011c023080e00742858051008604c201fc1cd0311008e00e8407008e00fc01185f9003a101c054804b0047101c00e8023075e022405d85a880a30074011840702c2019438a850b03060a2413b82f305be0b5c06080cd01060ea4070403f82c2019438a850b0306044c01f827705be0332023c4070262163c00e802300a2001c4e180470b8202e40814051880e04c42c7801d004602cc05a810300a217020ddc00f03d9063623e812b0abd00a606885530975007600e802900de009c10240f980de143c0a582d90806086a05dc333085e03e2014c029003a185421a806d077100a6073845c803b00740c680bb005218940dd82298a2e25320ddc3eb09b2049c0f785d7069a08a425d418d845600a43128233080e009c15b81bb0b860fec0c6894c846708ac0148625080e009c15b81bb0b860fec0c6851684570eac4a741c991ee06560728844811b039444240298052023400e8028811b09fc196802706720d9c119836b0b8d00a6115808d00520eb44a8840703760654135894c832b254c19d88f7119a252c0d583d1032900a611583ad011a244420381bb075a00a2046c22b075a0234099c0e51075023611583ad01ca2214072822b075a02344418257108a04cc2ca87868267101c0e48845110618a41e9887c811b0f5c115813301ca0eb44294029805202321ebc22b075a18c21d5c0e5110108ae11580bb06cf00040018205880e170c11982b707560ee421a82050a9108ae11583d7004e0d9a1ebc22b07ae039c01383cd11410f5e01389ca8783009c1e64367879a245a115c94f004e001c49681f780d618c2025c0e7129d007600e8407004e0fec025401d803a009c20385c3056e012c11581f708d615cc081418d87820634207853b084a05d40288366878301ac274818d83de030c1ca85d682eb07bc288817481eb063407a818e84d70adc117840709b2062c0b8847309aa12e416480770ae9012e15b8233004e101c00e822b0096103c206860702310816212840e811b0adc20385c3040a0f0413582d1056e08cc025808c87ab0e0c261431787060c5a1dcc457056d0ace2ce82b2870b10d41c2438187ae12da1bec383097d0c0e1c0837c85fb0f5427740fd807603f2123c6331225081601383fb037604cc125820500a2103a014c0290422092c13084a309f102ee20380bb1359012e0138407003a08ac123841108d6012a05dc5c308390216265812b098d012e181842b0175010e21282fc807b012c1dc803d00ce085401184cb017e07641f08043010a182a319c0e510a918c607385f88c5f136c1c9462d81c617e2315c0e310c918a613888848c4b214c07289108c470394429462181ca214230fc57f0325187602782588c37038c42f4619867600da2c3c4590b0e12422b8c1ad0ea9005e00b808a811f1c5404785708c2f226c30ac3ad11410d460d485648117007c1da808b023903e61a880f88c23078c3ca457d835a15f2307c33f0609183627083c28c0f0bc40b4460581c621722f7c0e30f010d4e0d48353067e028a2e4c0e701c61fda2c4c115081d1336006830c809b013426645238706005213ec3f5076509ce033821503b108160128211042e073c2c482050b9a0b3a046c02904560adc00e841102420232107c21105c611f41e785c90a4504b6096827d041e019c139827506bd17162c584fb89b212ea27cc5c509910c26012820f00ce164c15d830889af09c412b859088cf116426b84908663095c2ca40f1866203c2024c061009103c627d80f0889b0cf40ca43d384ae0f4a171c3cf05c611f217fc10108ce041a12cc45909f201fa114c44d072507f612c82fe832b14242f7817e81e316b42c0832901e20652058c0b103fa08a22fcc8a901ca20a22fbc89101ca208217fc3f105fd17b60a582db02b517ae45f85e181ca20ca2dec0e50ff515a607288228aaf262c0ca454f91521396071886088f7226422ec0e3109911262ae8890883b0f0413582d08823101c01382f6881b) (ReplayFast.packedGroup 6 0x62e013849d0316176c2f440f5831e144c07a82410281073648883ad122d06860f382a10551015600e8054808f000c023419d80260eda09ec2a70279029e24480a680a7014c024405180a20122079c3ad046e16cc1c183d507fa0acc04382fb01e505de0bb81978762136403f84590846156c2b784150ad505de0ad818d08be157a098c3b102b5027e27a8131013e079410241378706136426a831700060c8a098c133119902fe1a08496813f0adc0e6809f017e239c468813104e2230c46d806f09ea039c449843502de05b42f9839b06ee0da40bb839902e2113c1fc814104ba04dc2ab829f09fa080c0d384df0402143a0bbc61111b504c600e813111c2236c073820f112502fe05f88c711ae237c0bb81ed09ea04b410984d900de0a34092816f02da05741cd83b106ee12ec06083690b0e0d6c3cb417791c6083c0f640bf813e13d42f580bf04e205dc26c813300de04b41018213032e160c182833b0922116414a811b03e211040ed4177817e04cc102816f02da0e6c1bb822d09e502fe2f5801d0262233403780bf089104b623e83cf076204862e98186817f13d421a816f02da0e6c1d8837701820da41ff879107da0d6c20f8490813f012445c804909cd026e1b281770985024e30e82e2810f25ec0bb80868093012404988cd0126012427a809b117d024e02485e10092024c02484f50137009405f4093804a048427a406387d20eca02ac3550135012602a80630036024c024812d0432027c0ce823312210676049806300aa01240968219129e027e04f801b064a01b421a816f02da17c41cd8377033a0a0c1e18233034224341168912843304b42a7812d0432018c00d80bf113204b410c8063003602fc22e4219825a073e31588ac825b04b407380e50bf2073c031801b0466214a0e7c3ab025b01240498063025a073c07380e50342006c05f882310aa083e0b7847702d9073e031801b025a02fc02a81c781ca213a096c12d01ca2162096c28905350126096891500aa04b40498063064a253400d804905be01a603488aa827b1814452412d80c604b4495801b024225aa096c12d0126018c00d832500de02fc13f801b017e0a6a090c2330c6102fe03782d28137073c09e40558136018c00680bf00aa01ec0e3891080ab026c02a894c817f026c2a780558136018c02a800d01260c9405f812106aa073a090c09b00c6006c00683cd122902fe006832512b20d5409e409b8126018c02a800d00360c9405f812106aa026c31181cf8a5e05341c1835d0a9209f2090c0bf00c604840e781211255073e006801b1396039c44f4121801a006c04dc233013502fe049806300aa0c9400680bf06aa04f4090892c827b14bc0a68383010e0d74225815d07aa0bec159412180c6071c05f82190c6102fe03180bf001a006c09089cb0c45048607388b4817f018c0e38063001a006c04dc3cd0c6101ee036830c80c7024c031809b0ef201ec40a816f073602fc28381cf102102fe0908808813708f404d809300c601ec124826b027a02f44a8833f1222254c24787eb017e083c4a5413d927205b409e890c84d71edc0b6813d0f41092603d809b0126018c3de893f017a253a11ec09b00c601ec04987bb129a05bc1cd893d067e073e2a881ce846701ac169413d80d6161410884b503ba132416782a10b99026e03d809300c60c9409e809b122201ac125894e827b018c09e891483cb01b421a837506e60ec415e85e708b504f603d81211299026e036809a80c7018c072885300f6018c072806b04962202031c07b0126079419280e5027a018c119413d81ca04f4119c84f017a1dfa0e7c33f0622050e1bb816c827b10d419282df013a04942a9806d047a049421a85f302b60094135813d053a073c1e184bb050607440a140bd886a01b41ba80bd02d9079603d812101260c94036809b0259060e072888a824310d4144809d02420e1204dc09b0465032e25e84730c1901ee179807b113217e403788ad004a04f203dc5c900f60bcc27240bf835e12c40f2850880f701ec179845c81370c3424d83170002137426c84c5039d01ee03782f3012617bc0c183090632092c049833f00de0bcc1928959013608f43f7895f018a02fc4ab80cb049209ac10181f10296162c25f837700f60c4218cc06f004a0b4c49f430980de0094169895c83070c94034806f061a060c00082d285e7039c2b4802505360b4c037863085370394122c0e71059024e00e8093121e007404989410126007442f80e3114e018c12282888127024c072801d10e9092e01282d2827b08442c2826104960d2c14040938536007407380e5104e10d40ac887880c7018c13f816d086a04842c2809302790b7e03784350be605b413f83990242113c09e429b803a188400e829b048b0094122429b81ca039c1448826848b01bc108824b06da0dec1d0421980de13320dec61b114d062e0c58544834306f412c829a825b039442b4051825a01440d0812312210686096894f00a30684096801d048a0864091859b087a0b8c0d3813300a2247c497825712622464226892880a304b4028824583420c24496812d825a09140108916848b023c096824485af03940738826848b008407388a0834309140d0812312550b4607280e71045091601081a1825a24d205fc33d0c1e06bc2e7850880a30144318408786fa)) (q (ReplayFast.packedGroup 6 0xa4049800d00c2039c3d0406189b2078c0d1856f08e6034425c80ab059207ea006c081007600840c88031005206341d180d3012600340678061010200ec0108191006200a40c680cf0f621e343d087af00da09c412b8599032d01860d180c108ce15bc2a4806d067611cc4518617113201840ef834e81a7020413d812b086a227c0718856819f231404f812b11850206006808104ba05bc0b6839b06ee08b4123408181ee039413f400d8c4a00343d587a307061dfc0b68320801b0034031c1c712190036006803b8076215a014c12b09b210bc0f28159005100ee07289148043121c040803b126a008402484610f5600ee24380510102121c06783ad00760e0c009832302f2053400282390906018a01dc081019e0eb4243803b030a1e9424380810076033c0c287a10f4601543d4820f047901560dc8054819f121c23087ac817f05ac13a81f48103121c3d3846100a1015603f81eb01010036006838301a60152058c15f039502be27d855308e502ae0f28187079d026e1d8806d08660dd204cc3b50a350256037849b0292022410f40458ace03841c481590ab2111c04c804501ae02ba030c9910ea60ca4132831280830104434405d84121712020c7d310da1fe40f38782807f05840664031803a00c40208061001e2604018804100c2003c0dd85af04ce017404a40318062026c0588041032221e40f7803f0a1e02ac05c805a8137026c01880b1111600c44338041032207bc01f850f015602e41f2409b8162010404d800b0165026e0c88041006202c4067809b016202fc020803101be07bc055850f0172091206fc86f0f1602f42d5409b8322010401880cf006201040c8803f01361e2a067c863007e02ac43240bf80820c7c0378179019e00c443180e90b5502c60588031110502c6058800b0062010443080e704be17e2058c0b100622202058c03110ea0104058834901be00c4430887f0f0e221405f887d09b211cc1ca80f481bf02c406f819d008208d400985b504ce14dc018888881bf02c411a80130b6a099c16281910a4e088c281803109f621fa058c04103de00c443f409b910e02fc446403180820fac00e803080eb143c0a582d9044a08ec11040318062026c03a40a98526062204dc0410162026c0f780ab0a1e02e407280a880eb0104058819101be00fe0f7814b0a1e01bc01f80b900ea15342748440817301bc05c8288807f07bc03780fd018200fc240816f024a057427484ba81bf00c404dc0e512b500c6018809b008206fc05881ef0a1e06440a582d901560894101806f02f2037c1f880b90a9a0c1c15f81890b76069c1bb83150b46187a05cc43502da02e40b740df811e04f2055c4d90929026e04d80aa802f005c0d8409b813603944a2409b81ca02c407188ab017a026c3dd40ab81ca0104058893d019e0c7c07480de806300c405880f9015603944a1804100de13c400581910f7202f401f895681f30104058806f015605e4072893a815703944aa407582b607bc287814b01f201d4103859e806302ac05880310a020fc419e8263073605bc07280e3115900c60588041026e03941f8894500de13c408e800b00621ed209bc3f1008202c40378191067a098c1cd816f072e056c0a88429007e039409b403f80de07bc278850f0a9a002c10482f9060e00fa09bc3f1061e0e6415683db0c4e1fb40a388aa82630e7c16a40fd885e04c2055c041016202ac072806f126e05e44a240ab816202ac072804100de24fc0bc89588157039405540e9886a0af41f640ab808202c403780e90016055405540e980de022c074817903de1f9c3d988110a1e0314101828281d3022c3f6893d063e0d141bb81df102e1eec0d68341038102c6072895101d2253449c862d07e200744a08041024e07bc035856d03b2002c10187b7066a02c44a7839b01ea252a074c041002625342b6862c80830104312884d01d200ec42b404181ca245c020800b0c4a0b9c12440418c4a010407e8914823b00744a440df81c622aa055c2e70279016e16b81bc807700ec02d40978c260464113832280b7003c055809700b607e44b982ef01bd03d62af818d01aa119423c82f680bb0174007897081d30b44020800b05ce188a04dc00b05cd021e072878280830074020862501d22434043884d01ea0922043c013070605340bc852f01360c8c261800507ea021c27082ab0a920f9c128836e81d3010407280e7038e004c168826b060610d4036807b01d103d6009806d060610d4074c0f503fe03a40ce81408153038c45740a7876a047413d80a70151026e1c1814d026e14bc04d832282570ed413d847f0abe117c095428392760e9c2b84179870605e2135c715104508be0728784806708bc019404184d600740204033870e104c019427f90a20eb442c427d81ca1f52135c62505ea02f412ec2d108f509260718898848301b41b8837f015104162028165020908f6073878c834301ac25981a0846f155406dc2b50a62120c1e485ba819b019c2df80cd07b2036a0d0c1dd034207620e6c0e70f7903de0e6890e815703dc14c85590156025a040c459010201fa07bc0fd0ab2025c07b8158843b0c2c2d2421982c2007c08041e7835a0d0428e41bf83ce06fc11042058992133c1ee83bc83db12ac213805883cb11f423483ce805308742fa8028810f021c2ce82fb02b9) (ReplayFast.packedGroup 6 0x1ac0368005002e0034004802b005a16e408083f902ca058c0fa85d9031e0b1425f84bb06ee14c426d81a5070224a401d82ab071a106448c810f123d00ee249841701b900b6010805f00da00140018017001a00240158119044e106c08481630861008600280030059005e00b81b50041005e00b806b00da006e01888ee802f005c0da801b001a005c0da803102f20a1c149803b008e003410c812703de0a3408081070bda0ffc1d2403b801a05e400b8287052608640da830105e200c4112804703de143a00bc00d0062005c01d81790042011e47588f3007b00241d680bd11d900ee00b8031004223ba014c09105221142010c025095d005e17c8301001a049c0f7817503120a1414785550a96040400b801b086e012c06d401b8062072200bc00d03de00642f684c500e900360068229002e012401d401792b20394444400b80de084413c800b0502174c152400d801a005c034400d8306005c004800d04ae165407388b6802f002401d822900de00340ea80170c1e26440b7816d07360cac1fc80e9127a258c1988960802f0074006800912d225141fb8594801b00c4114803b001200ac472808b013d0026006800904510036006801b00120722006c0090062005c01080530052003401e81db03be07741018031013e14344a5403d807a0be41788053004200c400b809f008e00a4004800d00b20764101801d0e961d2440a894112960a9405b85830afe26442bb82eb010206ac0cd833d02fa03b40588471081610e424f839f073a151c2ee823080b30024018800d03e6077c01e82f905e2014c0108017013e011c014801d0e961d2440a894112960a943f58059010304d449c405988de17440e58991095206ac19e819b01de11c42508327081610e41bc84f7026100f60108031007a00a4004800d00c2016408d82a10a9d01660108009001a04942a74053806200f4014800d00b2018402981f1057e13ea029c4b300a501860ed81dd03e212ca02cc009006200f402381c308b20be405781df06b20cec0108017013e24e44a8886104b60fc40c040218062005c01e80470052006c004800d01ce17e4092805900a612cc0e1845900fe109c1458021020a0bf40c640598012039443e80090062005c04f805903be12a4138808c80b300c400b809f0052003400481ab01ca076410180b70afe15dc252817e80a701840ee404780121edc072878680530034014806b0012153a014c00903ee003200dc009001a014400d812703de02b43e58123042210dc130823303ae0a8c023401b801a0144004896b0422158400d806b0bf2039c3dd401b801a0024125896a801701442c2821103ba067c260811e80130034005800907d60142004c00b0012006c0f1879c8037002c00680c3008a005c04c40198a0a01bc21b81ef0a1e052c0e980190b1606d411b8188803307bc29a85ba80170034037801b00a6002c21b80288017002429f801b001a03f403780530182122400580170031002e00582e480a70024006801b009303f4271806f005216141088281033e0484024401b80120034040805912161f3c0db801b0b2e002c23689cb00a6031c0a282a480b30024040800d00de0b940f7800b0a1e052c05c82d9054a0c1c15f81890b7612ec1bf829d037214f447e4009801200c401e80590166003403780a1002e027c1d68945077625540438863058e256c1f880e3115605bc0b6839b07460ddc131810d012604ba059c0a101ca00c402c8009061e005c01e83ad010e027c006806f10f20eec445888704ae039c415888d02de05b413883a306ee0e642c8810d02e2069c0f683f9067603c42db4009810e0024059800c81430164043800d00de02840aa893c8143039c072882b014221ba02cc00d0062005c01e8099010e064403780fd0182122400cc10d03460ffc00c81150b9609dc143843500b217541f640b5842601bc08d81f100ba052a055c3a5072d02661d6843b0ab20e240f983b10195021e04c8031007a003407e8017013e01bc05581cb1322030405a83bb0192021c3d940c9893605cc1c183f3063902d6018803d075a1ed4018803d075a08ba055c031002e00f41d6809f001a01bc05587c30f8203f43e3818d032e1ed43e281a709ad02ae05587b901ca1e22055c099006200f426c8017013e0644006806f01fa04b40c6820304120e6c0cb843f034e07142bc817d05f2077c05740998f7603943c5401980320ffc2c440938676069c0f6403d807a038c01e80e710c90206028803d00cf038c425403d807a00341158017051214aa01ec00d0456005c14488ac802f005c01e822a80c30f3c16e80aa807b00341398067042a0aec088803d002e014400f8081054211440b082430552018410080cd026a044c285854b07f2134c13783cf012601440ca813301ca21f443a80c910d5024e466894b11ee2504064893880e709f43f5406180e6035c03040818102005c3164081802e18c44304017801a019c0408093002e044410a82bb016a0262049c093019e039c047882c819f0394049c08f039d0206006808b0102023c3c74081801a022c0e64061801a1ddc2b387c8809301bc26084ce8053048c02440218032040c08382e104b2070c13b400d8c4a0074006893500422284036843502de17c40b68159011e08341e1402181c62162006c021006202040c880d30076))) (q (q (ReplayFast.packedGroup 6 0x26c01a812500720a04150811b022e16b41cb809d073604e4158832b064e0fe419d81030b0e01c447f403d878a002440180290fb500e600180510036003c00281df0026007400681f3004e05f42bd802f075a01b401c803709360e0c30484c5071500e600e8213000a0744006812503be0024009802702fa15e417681f3003600ac0f480d90006014401c8129007718642c340398bfa147c28a860100ee180a01bc009006e183c40180c50fb500de40080c50fb100d62b780aa805f0f1400487df100e00a60a18454804f004c00481a90006014400281df001e006c00e800d03e606bc01380290066241401680bd120100b604a800c80530024015817a804f069c03683ad013600a440289030fba05b4006800900560ddc1c1845508120c6c19f85a706210076009800f00da00240018051003a026c01381a7035e06a44788029801a136422c84a7032e108c0414027800a077c004801302fa15ec007801d075a006c036800300a2003401387fd101a005c307826f0042202a013c00503be0024009817d0af6003c00e83ad00da000c028800d004e23b4307802e804f003c0068167001a003c00d801d000a077c009801704de0084004817d0af216042bd83c505da16b41d6802706ee11543f183530fc1009e0b6800e804301b424d83830c1201ec1d1842d00020e94249831d0886108200ec01b0026003c004800300a200140ef800d101e23cc24c85790b5a0bb42c0801d12460d4c010401d8012000c02888f30036203c00981a9000a077c24c857905da005c137800f001a00cc0138933003a042c083840105d10076004800d006a00e4062833b06861f94245891a8037023c007401786a20022009c00f0006027c00984f4801f000c00b88c1002e24440078009035200140ef8565002e09c44984017800a00340f980730456003400281e9024a01ac0078009002e06a40ef84990af216040c9820303ba0a840f9802b005203640ea83bf0aca000c028801b006e0cec2c38129001206a41df803504d217ec126802c80370024062881504e2207a00bc003013e005c46e400f800601440ca800e802f001400681f3001200ac10a803e801f000c02888f6800b005c00780050c45005e0068157000a005c00e891a802f01b400780050006003400483ad0136004c028809f0036005c0b7843501820e6c1ff83cb07da16541f78927066a247200dc3ad001a23b400d802f82ae23aa010c15712350076004801d017a248a007c00f000a03dc0048017017a243200bc1570019004e006800900561684053400f92220016001800d00d604940ec81db05420014180800f002602bc008c1d9042a027c1018051001a0024015812906c600441878017004202641d680fb074e197c01781d50ffe03143eb402f80121d4c307831100f21fa2010c00911ee14640ea8193077e1d4c2bf857705d61264157802f1295005e1878009002e23dc0ea83bf006e0d0c4a54017801a00240158099075a036407d83a70bfd004600481d90406008428c81d5077e005c0088035005a0eb400f8936805b03ac430401183b208540068009005600b440a80c5127200443f5401783b20854101800d001200ac00b8755005a24e40088815001203143f5402d83b2085400680090132007c40880c50fcd008647b801f11e9005e1928009074e0d0400f894a802701ac0ec81db0542001400780030026005c03581d9003e085418080090056003404c80d9075a014401080fb01ca009601581290fea1f444218539108e03141a185fe8043003409280ae802f01ac0ec81db054200140078013003e0eb410a800d0132000c04f8203024a002428c81d504aa094c05780090352064c2bf82eb0aee00ac00b8040803f00341c180a50935005e3a983bf0012183c01788768027000c002806b03b2076c150800f042a080c0098009013e146412b85328027000c0288194801f0c04101800300a20894007800300a2002404788dd120e146412a8880801f058400f800300a20034004802b129e23f4469828d008a09040d4826d07360ebc08b810304320fe41378557128d0016006812500d607640ed82a1055208fc00681250976154c25e4003801a005c002800303de0e3a001c005004a000c0038005004224b410b8017004a082c154800d03ea00240098919001e0ae415f8189097612fc27d81a709a20ddc4948343043a16c2007c021125a003400b8005042e07d4012820b055200b40078013000604ec0b2803b05820e54042403b80060084496800d002e001410b81f5004a082c154802d001e05040098919001200ac26d84d912520d0c0a984bf0bca14840f08189125e069c00e80fb1262244427f8361049e1a92016c00f00260034165814f097618bc25f4021800a003400c8003001a05e403180050036007400680091246214402a8925121e249c0fe8920803702f400440058006005c0068031000a05e400d8021007a23aa010c017003600c4479401b801a00c409281a11096039447e4005802e00c4006801b024a06844834003806201ac03688ef00be0194035806d000a000c00b800d001200ac02b8021036600b413a804f017e17640c785e5058a0b0c15c84bb0a62136c01d8047071a062c04b810301aa0594102404782e20e4a01dc05f00da03fc09f8445059a0e4a016c0210366000c02b805f00ca) (ReplayFast.packedGroup 5 0xc40338896800301bc001800d001200ac005808b001e172c07e80c102d20ffc002800108e90016002800f0026003403780090056022c04f83ad0006002c186800700b604f4307857b03aa00440d7852480270034004802b00260664096400f8006003c037801b002e0024015808b000a027c1d6800b00b6183c2bd8011034e06bc009852480370024015808b001a01bc0078001061a000c09e4017800601bc004802b0116001404f81d50c1e0eb402d4011801200ac0458005013e000c0be81df0021004e03781770019004600680090056022c04c806f03b2082406c81db00160004186809f075a086c17c80b501f6149400883c70049003e002800d001200ac0458099075a01bc00183cd001e0a0403082ff022e0a4c14b807f002a0e0c24d83a301760e92007c00d001e0f34004802b0116026400280130746005c04e82db0202042420d8548802f0034004802b0a45004e0e8839702b612d4026400f879a001400680090056022c04c806f03b2007c00a4005801200ac045806f0006003409381ef03b2076c109800f000a14a42f64005820204240028540801f00340f7800900560a8c0c4828700ba177a002c28f0151000e009800f000a006c00e8027000600d400b802100520394011887a805300140078013003600740138003006a005c010800903be05f42bc82ed001a07cc40c87ef128e15f40198956804300240ef817d0af216040c9820305020a84176800d03e604941d6802110261fa42be80c50076250a010c3ad03be05f42bc85810af600340f9852d0052008440e4029875a1fca010c009078a077c0144017806a00140ef80130006005c137801d0012009c0be857b078a00340f9801b001e00bc01b83ad004200a43f84037806a003c0068037128e03cc49f4037800a009c00181df002605f42bc85810a5a03944474035803a003c0138009000600140ef801302fa15e42c0857b001a01b4192860f006a00dc296809512c900de04a893e806b002400281df0026009c0be857b001e01b4307802f003a000c2bc85810326080c14082a1002e09bc17685ad001a07cc092801b004200d43f380a3018a00ec49d4035801a003c00d800503be004c001801704de0084004802702fa15ec036860f0af2160429680e510e500be0078027000600140ef801302fa15e42c0801704de006c006802f00422044296881a805f16f440c4003801e000c00281df00120144009801b003a00340f9802702fa15ec01783ad078a01b401e860f006a0ddc1c1803700fa1f6201ac009000a077c009802702fa15ec007806d0056000c028801b001a00740f98579005e0eb401e860f051a)) (q (ReplayFast.packedGroup 2 0xc32003c0010006004400580e3000e01bc004884b10e2003c307887a802300141e0400f801e0022005c00700de002444b800b001f00c40ea84f480170024459860f11610016002800d0002001c022800900560054079802c800b00340008007008a01bc00181790009001e006801900a10016004802b002a) (ReplayFast.packedGroup 0 0x10006010a000c00100060972000c00d00de000400280070112)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16899 : (runProg 6 (evenMask 217) (s16899,get4 s16899 0) p16899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h61 h74 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u54 := (R u61 (R u53 (R u49 Z2686 49) 53) 61)
  have u55 := (R u61 (R u53 (R u49 Z2692 49) 53) 61)
  have u37 := (R u61 (R u53 (R u49 Z2698 49) 53) 61)
  have u21 := (R u61 (R u53 (R u49 Z2699 49) 53) 61)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have good : Claims4 f s16899 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7097,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1147,(R u75 Z2224 75),Z4794⟩,⟨⟨Z277,(R (R (R Z7268 u37 37) u55 55) u74 74),Z277,Z277⟩,(R u32 Z1431 32),(R u112 Z2477 112),Z5505⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R Z7593 u55 55),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,(R u96 Z1652 96),Z3075,(R Z6212 u74 74)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1955,Z3500,(R (R Z6753 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7188 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1197,(R u112 Z2281 112),Z5143⟩,⟨⟨Z309,(R (R Z7430 u21 21) u55 55),Z309,Z309⟩,Z1506,(R (R Z2652 u50 50) u51 51),Z5707⟩,⟨⟨Z622,(R Z7654 u21 21),Z622,Z622⟩,(R (R Z1762 u97 97) u114 114),Z3158,Z6380⟩,⟨(R (R Z985 u81 81) u115 115),Z2004,Z3619,(R (R Z6818 u21 21) u89 89)⟩⟩,⟨⟨⟨Z179,(R (R Z7215 u21 21) u74 74),Z179,Z179⟩,(R u96 Z1238 96),(R u48 Z2364 48),Z5257⟩,⟨⟨Z352,(R (R Z7504 u21 21) u37 37),Z352,Z352⟩,(R u96 Z1556 96),Z2821,Z5765⟩,⟨⟨(R Z669 u73 73),(R (R Z7697 u37 37) u89 89),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1828,Z3331,(R (R Z6476 u21 21) u54 54)⟩,⟨Z1031,Z2027,Z3760,Z6850⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z7240 u37 37) u74 74) u89 89),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1333,(R u112 Z2431 112),Z5362⟩,⟨⟨Z405,(R Z7552 u54 54),Z405,Z405⟩,(R u96 Z1604 96),Z2878,Z5870⟩,⟨⟨(R u75 Z761 75),(R (R Z7760 u54 54) u122 122),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1867,Z3395,(R (R Z6616 u37 37) u55 55)⟩,⟨(R Z1116 u21 21),(R u112 Z2073 112),Z3848,(R Z6972 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7107 u21 21) u89 89),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1178,(R u75 Z2233 75),Z4875⟩,⟨⟨Z287,(R (R (R Z7283 u54 54) u55 55) u74 74),Z287,Z287⟩,(R u96 Z1445 96),(R u112 Z2481 112),Z5624⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R Z7619 u55 55),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,(R u96 Z1656 96),(R (R Z3100 u122 122) u123 123),Z6300⟩,⟨(R (R Z931 u81 81) u114 114),Z1960,Z3527,(R Z6758 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7194 u37 37) u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1203 32),(R u105 Z2326 105),Z5160⟩,⟨⟨Z332,(R (R Z7436 u37 37) u89 89),Z332,Z332⟩,(R (R Z1517 u89 89) u125 125),(R (R Z2677 u114 114) u115 115),Z5724⟩,⟨⟨(R u9 Z631 9),(R (R Z7661 u21 21) u37 37),(R u9 Z631 9),(R u9 Z631 9)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3260 u123 123) u125 125),(R Z6396 u123 123)⟩,⟨Z992,Z2010,Z3639,(R Z6823 u21 21)⟩⟩,⟨⟨⟨Z183,(R (R Z7222 u54 54) u74 74),Z183,Z183⟩,(R u96 Z1245 96),(R u112 Z2385 112),Z5272⟩,⟨⟨Z357,(R Z7512 u89 89),Z357,Z357⟩,(R u96 Z1560 96),(R (R Z2835 u115 115) u117 117),Z5787⟩,⟨⟨Z678,(R (R Z7703 u89 89) u123 123),Z678,Z678⟩,Z1847,Z3339,(R (R Z6501 u37 37) u89 89)⟩,⟨Z1038,(R u48 Z2044 48),Z3793,(R (R Z6858 u37 37) u54 54)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7248 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1357 u74 74) u89 89) u122 122),(R u112 Z2435 112),Z5374⟩,⟨⟨(R u9 Z460 9),(R (R Z7567 u21 21) u89 89),(R u9 Z460 9),(R u9 Z460 9)⟩,(R u96 Z1608 96),Z2892,Z5956⟩,⟨⟨Z774,(R (R Z7789 u54 54) u123 123),Z774,Z774⟩,Z1899,Z3436,(R Z6660 u55 55)⟩,⟨Z1125,(R u121 (R u105 Z2115 105) 121),Z3859,(R Z6983 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7118 u89 89),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1187,(R u48 Z2259 48),Z5001⟩,⟨⟨Z292,(R Z7400 u89 89),Z292,Z292⟩,(R u96 Z1452 96),(R u112 Z2485 112),Z5679⟩,⟨⟨Z591,(R (R (R Z7635 u21 21) u37 37) u89 89),Z591,Z591⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u61 Z3109 61),(R Z6330 u54 54)⟩,⟨Z936,Z1969,Z3564,(R Z6795 u89 89)⟩⟩,⟨⟨⟨Z160,(R Z7202 u74 74),Z160,Z160⟩,(R u32 Z1216 32),(R u105 Z2334 105),Z5185⟩,⟨⟨Z340,(R Z7449 u55 55),Z340,Z340⟩,(R u32 Z1532 32),Z2774,Z5746⟩,⟨⟨Z652,(R (R (R Z7665 u21 21) u37 37) u123 123),Z652,Z652⟩,Z1800,(R u48 (R u32 Z3283 32) 48),(R Z6432 u54 54)⟩,⟨Z1010,Z2017,Z3649,(R (R Z6827 u21 21) u123 123)⟩⟩,⟨⟨⟨Z187,(R (R Z7229 u21 21) u74 74),Z187,Z187⟩,Z1307,(R u112 Z2390 112),Z5287⟩,⟨⟨Z377,(R (R Z7517 u54 54) u89 89),Z377,Z377⟩,(R u32 Z1577 32),Z2840,Z5816⟩,⟨⟨(R Z718 u74 74),(R (R (R Z7709 u37 37) u89 89) u122 122),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1853,Z3357,(R (R Z6520 u55 55) u89 89)⟩,⟨Z1070,(R u48 Z2050 48),Z3800,(R Z6904 u74 74)⟩⟩,⟨⟨⟨Z244,(R (R Z7253 u55 55) u74 74),Z244,Z244⟩,Z1375,(R u48 Z2457 48),Z5393⟩,⟨⟨Z472,(R Z7572 u21 21),Z472,Z472⟩,(R u96 Z1644 96),(R (R Z2968 u50 50) u57 57),Z6080⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z1920 u97 97) u117 117),Z3454,(R (R Z6680 u54 54) u122 122)⟩,⟨Z1130,Z2156,Z3868,Z6992⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z7124 u55 55) u89 89),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1193,(R u112 Z2273 112),Z5062⟩,⟨⟨Z297,(R (R Z7423 u21 21) u89 89),Z297,Z297⟩,(R u61 Z1479 61),Z2646,Z5699⟩,⟨⟨(R Z617 u74 74),(R (R Z7644 u21 21) u37 37),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1751,(R u61 (R u53 Z3119 53) 61),Z6352⟩,⟨Z967,Z1976,Z3615,(R Z6807 u89 89)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7206 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1229 96),(R u48 Z2359 48),Z5211⟩,⟨⟨Z346,(R Z7490 u89 89),Z346,Z346⟩,(R u96 Z1546 96),(R (R Z2781 u114 114) u117 117),Z5751⟩,⟨⟨Z660,(R (R Z7689 u37 37) u89 89),Z660,Z660⟩,(R (R Z1817 u97 97) u115 115),(R u112 (R u96 Z3309 96) 112),(R Z6456 u21 21)⟩,⟨Z1019,Z2022,Z3677,(R Z6833 u89 89)⟩⟩,⟨⟨⟨Z192,(R (R (R Z7234 u21 21) u55 55) u74 74),Z192,Z192⟩,Z1317,(R u48 Z2410 48),Z5305⟩,⟨⟨Z400,Z7525,Z400,Z400⟩,(R u96 Z1600 96),Z2867,Z5859⟩,⟨⟨(R Z745 u11 11),(R (R (R Z7723 u54 54) u55 55) u89 89),(R Z745 u11 11),(R Z745 u11 11)⟩,Z1860,Z3378,(R Z6540 u37 37)⟩,⟨(R (R Z1091 u81 81) u117 117),(R u112 Z2065 112),Z3829,Z6961⟩⟩,⟨⟨⟨Z263,(R (R Z7260 u54 54) u74 74),Z263,Z263⟩,(R u32 Z1419 32),(R u112 Z2473 112),Z5415⟩,⟨⟨(R u75 Z545 75),(R Z7582 u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u96 Z1648 96),Z3018,(R Z6152 u54 54)⟩,⟨(R u112 (R u96 Z823 96) 112),Z1937,Z3489,(R Z6737 u89 89)⟩,⟨Z1140,Z2189,Z4779,(R Z7043 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7098,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1148,(R u105 Z2226 105),Z4797⟩,⟨⟨Z284,(R (R (R Z7269 u37 37) u74 74) u122 122),Z284,Z284⟩,(R u32 Z1432 32),(R u112 Z2478 112),Z5558⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z7599,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,(R u96 Z1653 96),Z3077,(R (R Z6216 u54 54) u74 74)⟩,⟨Z920,Z1956,Z3505,(R Z6754 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7190 u21 21) u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1198,(R u112 Z2285 112),Z5146⟩,⟨⟨Z310,(R (R Z7431 u21 21) u122 122),Z310,Z310⟩,(R (R Z1514 u89 89) u125 125),Z2673,Z5713⟩,⟨⟨(R u9 Z625 9),(R (R Z7656 u21 21) u55 55),(R u9 Z625 9),(R u9 Z625 9)⟩,(R (R Z1763 u97 97) u114 114),(R Z3184 u54 54),(R Z6384 u54 54)⟩,⟨(R (R Z986 u81 81) u115 115),Z2006,Z3632,(R Z6819 u21 21)⟩⟩,⟨⟨⟨Z180,(R Z7217 u74 74),Z180,Z180⟩,(R u96 Z1241 96),(R u112 Z2375 112),Z5263⟩,⟨⟨Z353,(R (R Z7507 u21 21) u54 54),Z353,Z353⟩,(R u96 Z1557 96),Z2822,Z5784⟩,⟨⟨(R Z670 u73 73),(R Z7699 u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1834,Z3333,(R (R Z6484 u21 21) u122 122)⟩,⟨Z1035,Z2028,Z3762,(R Z6851 u54 54)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7243 u54 54) u74 74) u89 89),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1354 u74 74) u89 89),(R u112 Z2432 112),Z5363⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7555 u123 123),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1605 96),Z2887,Z5871⟩,⟨⟨(R u75 Z762 75),(R (R Z7761 u54 54) u123 123),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1868,Z3397,(R (R Z6620 u37 37) u122 122)⟩,⟨(R (R Z1119 u21 21) u54 54),(R u112 Z2074 112),Z3852,(R Z6973 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7108 u21 21),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1181,(R u48 Z2243 48),Z4900⟩,⟨⟨Z289,(R (R (R Z7284 u54 54) u74 74) u122 122),Z289,Z289⟩,(R u96 Z1446 96),(R u112 Z2482 112),Z5649⟩,⟨⟨Z565,(R (R Z7623 u54 54) u55 55),Z565,Z565⟩,(R u96 Z1657 96),(R (R Z3101 u122 122) u123 123),(R Z6302 u21 21)⟩,⟨(R (R Z932 u81 81) u114 114),Z1962,Z3528,(R (R Z6759 u54 54) u74 74)⟩⟩,⟨⟨⟨Z141,(R (R Z7197 u54 54) u74 74),Z141,Z141⟩,(R u32 Z1209 32),(R u105 Z2328 105),Z5164⟩,⟨⟨Z333,(R (R Z7439 u54 54) u89 89),Z333,Z333⟩,(R (R Z1518 u89 89) u125 125),(R (R Z2678 u114 114) u115 115),Z5740⟩,⟨⟨Z634,(R (R (R Z7662 u21 21) u37 37) u54 54),Z634,Z634⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3261 u125 125),(R Z6408 u89 89)⟩,⟨Z993,Z2014,Z3642,(R (R Z6824 u21 21) u54 54)⟩⟩,⟨⟨⟨Z184,(R (R Z7223 u55 55) u74 74),Z184,Z184⟩,(R u96 Z1247 96),(R u112 Z2386 112),Z5274⟩,⟨⟨Z359,(R Z7513 u89 89),Z359,Z359⟩,(R u96 Z1561 96),(R (R Z2836 u115 115) u117 117),Z5810⟩,⟨⟨Z695,(R (R Z7706 u37 37) u89 89),Z695,Z695⟩,Z1848,Z3341,(R (R Z6503 u37 37) u89 89)⟩,⟨Z1039,(R u48 Z2045 48),Z3794,(R (R Z6859 u37 37) u55 55)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7249 u37 37) u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1358 u74 74) u89 89) u122 122),(R u112 Z2436 112),Z5380⟩,⟨⟨(R u9 Z462 9),(R Z7568 u21 21),(R u9 Z462 9),(R u9 Z462 9)⟩,(R u32 Z1629 32),Z2958,Z6008⟩,⟨⟨Z777,(R (R (R Z7808 u37 37) u54 54) u55 55),Z777,Z777⟩,Z1901,Z3437,(R Z6664 u122 122)⟩,⟨Z1126,(R u121 (R u105 Z2121 105) 121),Z3860,(R (R Z6984 u37 37) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7119 u89 89),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,(R u48 Z2260 48),Z5028⟩,⟨⟨Z293,(R Z7406 u54 54),Z293,Z293⟩,(R u96 Z1456 96),(R u112 Z2487 112),Z5686⟩,⟨⟨(R u75 Z599 75),(R (R Z7637 u21 21) u89 89),(R u75 Z599 75),(R u75 Z599 75)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u61 (R u53 Z3113 53) 61),(R Z6336 u55 55)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z1972,Z3566,Z6796⟩⟩,⟨⟨⟨Z161,(R (R Z7203 u21 21) u74 74),Z161,Z161⟩,(R u32 Z1218 32),Z2336,Z5186⟩,⟨⟨Z341,(R Z7457 u55 55),Z341,Z341⟩,(R u32 Z1533 32),Z2775,Z5747⟩,⟨⟨Z654,(R (R Z7674 u21 21) u55 55),Z654,Z654⟩,(R Z1813 u97 97),(R u48 (R u32 Z3284 32) 48),(R Z6436 u55 55)⟩,⟨Z1016,Z2018,Z3651,(R Z6829 u89 89)⟩⟩,⟨⟨⟨Z188,(R (R (R Z7230 u21 21) u37 37) u74 74),Z188,Z188⟩,Z1312,(R u48 Z2402 48),Z5293⟩,⟨⟨Z378,(R (R Z7518 u55 55) u89 89),Z378,Z378⟩,(R u32 Z1578 32),(R (R Z2862 u54 54) u55 55),Z5832⟩,⟨⟨(R Z720 u74 74),(R (R (R Z7710 u37 37) u89 89) u123 123),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1854,Z3359,(R (R Z6524 u89 89) u122 122)⟩,⟨Z1071,(R u112 Z2058 112),Z3823,(R Z6907 u74 74)⟩⟩,⟨⟨⟨Z247,(R (R Z7255 u74 74) u123 123),Z247,Z247⟩,(R u75 Z1394 75),(R u48 Z2462 48),Z5394⟩,⟨⟨Z475,(R (R Z7574 u21 21) u55 55),Z475,Z475⟩,(R u96 Z1645 96),(R (R Z2970 u50 50) u57 57),(R Z6084 u54 54)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z1922 u97 97) u117 117),Z3460,(R (R Z6684 u54 54) u123 123)⟩,⟨Z1131,(R u105 Z2164 105),Z3874,(R Z7007 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z7135 u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R u112 Z2275 112),Z5068⟩,⟨⟨Z298,(R Z7425 u21 21),Z298,Z298⟩,(R u61 Z1482 61),Z2647,Z5704⟩,⟨⟨Z618,(R (R Z7648 u21 21) u55 55),Z618,Z618⟩,Z1753,(R u61 (R u53 Z3120 53) 61),(R Z6356 u21 21)⟩,⟨Z968,Z1977,Z3616,Z6808⟩⟩,⟨⟨⟨Z173,(R (R Z7207 u37 37) u74 74),Z173,Z173⟩,(R u96 Z1232 96),(R u48 Z2361 48),Z5217⟩,⟨⟨Z347,Z7491,Z347,Z347⟩,(R u96 Z1547 96),(R (R Z2782 u114 114) u117 117),Z5752⟩,⟨⟨(R Z665 u73 73),(R Z7691 u89 89),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1818,(R u112 (R u96 Z3310 96) 112),(R Z6460 u21 21)⟩,⟨Z1024,Z2024,Z3719,(R (R Z6834 u54 54) u89 89)⟩⟩,⟨⟨⟨Z193,(R (R (R Z7235 u21 21) u74 74) u122 122),Z193,Z193⟩,Z1327,(R u112 Z2428 112),Z5306⟩,⟨⟨Z401,(R (R Z7541 u37 37) u54 54),Z401,Z401⟩,(R u96 Z1601 96),Z2869,Z5865⟩,⟨⟨(R Z746 u11 11),(R (R (R Z7724 u54 54) u89 89) u122 122),(R Z746 u11 11),(R Z746 u11 11)⟩,Z1864,Z3384,(R Z6552 u54 54)⟩,⟨(R (R Z1093 u81 81) u117 117),(R u112 Z2067 112),Z3830,Z6962⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z7261 u55 55) u74 74),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u32 Z1420 32),(R u112 Z2474 112),Z5416⟩,⟨⟨(R u75 Z547 75),(R (R Z7583 u54 54) u89 89),(R u75 Z547 75),(R u75 Z547 75)⟩,(R u96 Z1649 96),(R (R Z3023 u51 51) u57 57),(R Z6156 u55 55)⟩,⟨Z883,(R Z1950 u54 54),Z3495,(R Z6750 u74 74)⟩,⟨Z1142,(R (R Z2212 u11 11) u41 41),Z4786,(R (R Z7049 u55 55) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z7101,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1175,(R u105 (R u75 Z2228 75) 105),Z4848⟩,⟨⟨Z285,(R (R (R Z7270 u37 37) u74 74) u123 123),Z285,Z285⟩,(R u96 Z1440 96),(R u112 Z2479 112),Z5583⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R Z7601 u55 55),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,(R u96 Z1654 96),Z3078,(R (R Z6220 u55 55) u74 74)⟩,⟨Z921,Z1957,Z3506,(R Z6755 u74 74)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z7192 u74 74),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1199,(R u112 Z2286 112),Z5147⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z7434 u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R (R Z1515 u89 89) u125 125),(R (R Z2675 u114 114) u115 115),Z5714⟩,⟨⟨Z628,(R (R Z7657 u21 21) u122 122),Z628,Z628⟩,Z1765,(R (R Z3207 u122 122) u125 125),(R Z6388 u55 55)⟩,⟨(R (R Z988 u81 81) u115 115),Z2007,Z3633,(R Z6820 u21 21)⟩⟩,⟨⟨⟨Z181,(R (R Z7219 u37 37) u74 74),Z181,Z181⟩,(R u96 Z1242 96),(R u112 Z2376 112),Z5266⟩,⟨⟨Z354,(R (R Z7508 u21 21) u55 55),Z354,Z354⟩,(R u96 Z1558 96),Z2823,Z5785⟩,⟨⟨Z671,(R (R Z7700 u54 54) u89 89),Z671,Z671⟩,Z1845,Z3335,(R (R Z6488 u21 21) u123 123)⟩,⟨Z1036,Z2029,Z3763,(R Z6853 u122 122)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z7244 u55 55) u74 74) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1355 u89 89) u122 122),(R u112 Z2433 112),Z5369⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z7557 u54 54) u55 55),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,(R u96 Z1606 96),Z2888,Z5879⟩,⟨⟨(R u75 Z763 75),(R (R Z7764 u55 55) u123 123),(R u75 Z763 75),(R u75 Z763 75)⟩,Z1869,Z3433,(R (R Z6624 u37 37) u123 123)⟩,⟨(R Z1121 u54 54),(R u112 Z2076 112),Z3854,(R (R Z6978 u21 21) u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7109 u21 21),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1185,(R u48 Z2248 48),Z4916⟩,⟨⟨Z290,(R (R (R Z7285 u54 54) u74 74) u123 123),Z290,Z290⟩,(R u96 Z1450 96),(R u112 Z2483 112),Z5660⟩,⟨⟨(R Z588 u11 11),(R (R Z7633 u21 21) u89 89),(R Z588 u11 11),(R Z588 u11 11)⟩,(R u96 Z1658 96),(R u61 (R u53 Z3107 53) 61),Z6316⟩,⟨(R (R Z933 u81 81) u114 114),Z1967,Z3531,(R Z6781 u21 21)⟩⟩,⟨⟨⟨Z158,(R (R Z7198 u55 55) u74 74),Z158,Z158⟩,(R u32 Z1210 32),Z2330,Z5183⟩,⟨⟨Z334,(R (R Z7440 u55 55) u89 89),Z334,Z334⟩,(R u32 Z1522 32),(R Z2679 u115 115),Z5744⟩,⟨⟨(R u9 Z637 9),(R (R (R Z7663 u21 21) u37 37) u55 55),(R u9 Z637 9),(R u9 Z637 9)⟩,Z1796,Z3264,Z6412⟩,⟨Z999,Z2015,Z3644,(R (R Z6825 u21 21) u55 55)⟩⟩,⟨⟨⟨Z185,(R (R (R Z7227 u21 21) u74 74) u89 89),Z185,Z185⟩,(R u9 Z1257 9),(R u112 Z2388 112),Z5280⟩,⟨⟨Z374,(R (R Z7514 u37 37) u89 89),Z374,Z374⟩,(R u32 Z1573 32),(R Z2838 u115 115),Z5813⟩,⟨⟨Z697,(R (R (R Z7707 u37 37) u54 54) u89 89),Z697,Z697⟩,Z1850,Z3351,(R Z6512 u89 89)⟩,⟨Z1040,(R u48 Z2047 48),Z3797,(R Z6870 u55 55)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7251 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1359 u74 74) u122 122),(R u112 Z2437 112),Z5381⟩,⟨⟨(R u9 Z469 9),(R Z7569 u21 21),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u32 Z1642 32),Z2959,(R Z6012 u54 54)⟩,⟨(R u48 (R u32 Z793 32) 48),Z1906,Z3451,(R Z6668 u123 123)⟩,⟨Z1127,(R u105 (R (R Z2131 u73 73) u97 97) 105),Z3861,(R (R Z6987 u54 54) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R (R Z7120 u37 37) u89 89),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1190,(R u48 Z2261 48),Z5053⟩,⟨⟨Z294,(R Z7409 u123 123),Z294,Z294⟩,(R u96 Z1457 96),Z2628,Z5692⟩,⟨⟨(R u75 Z600 75),(R (R (R Z7638 u21 21) u54 54) u89 89),(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u61 (R u53 Z3114 53) 61),(R Z6340 u122 122)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z1973,Z3568,(R Z6801 u54 54)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z7204 u74 74) u89 89),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u32 Z1219 32),(R u105 Z2339 105),Z5189⟩,⟨⟨Z342,(R (R Z7479 u54 54) u55 55),Z342,Z342⟩,(R u32 Z1534 32),Z2776,Z5749⟩,⟨⟨Z658,(R (R (R Z7678 u21 21) u54 54) u55 55),Z658,Z658⟩,(R (R Z1814 u97 97) u115 115),(R u112 (R u96 Z3300 96) 112),(R Z6440 u122 122)⟩,⟨Z1017,Z2019,Z3672,(R Z6830 u89 89)⟩⟩,⟨⟨⟨Z190,(R (R Z7232 u21 21) u74 74),Z190,Z190⟩,Z1315,(R u48 Z2405 48),Z5303⟩,⟨⟨Z379,(R (R Z7519 u89 89) u122 122),Z379,Z379⟩,(R u32 Z1580 32),(R (R Z2864 u54 54) u55 55),Z5834⟩,⟨⟨Z721,(R (R Z7718 u54 54) u89 89),Z721,Z721⟩,Z1857,Z3373,(R (R Z6528 u89 89) u123 123)⟩,⟨(R Z1089 u81 81),(R u112 Z2061 112),Z3827,(R (R Z6909 u37 37) u74 74)⟩⟩,⟨⟨⟨Z261,(R (R Z7257 u37 37) u74 74),Z261,Z261⟩,(R u75 Z1403 75),(R u48 Z2471 48),Z5413⟩,⟨⟨Z478,(R Z7578 u89 89),Z478,Z478⟩,(R u96 Z1646 96),Z3005,(R Z6092 u122 122)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z1923 u97 97) u117 117),Z3462,(R (R Z6692 u55 55) u122 122)⟩,⟨Z1134,(R u105 Z2167 105),Z3875,(R Z7040 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z7143 u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1195,(R u112 Z2279 112),Z5072⟩,⟨⟨Z299,(R (R Z7426 u21 21) u37 37),Z299,Z299⟩,(R u61 Z1485 61),Z2648,Z5705⟩,⟨⟨(R u9 Z619 9),(R (R Z7650 u21 21) u123 123),(R u9 Z619 9),(R u9 Z619 9)⟩,(R (R Z1759 u97 97) u114 114),(R u61 Z3121 61),(R Z6360 u89 89)⟩,⟨Z979,Z1984,Z3617,(R Z6813 u54 54)⟩⟩,⟨⟨⟨Z177,(R Z7209 u74 74),Z177,Z177⟩,(R u96 Z1235 96),(R u48 Z2362 48),Z5230⟩,⟨⟨Z348,(R Z7497 u55 55),Z348,Z348⟩,(R u96 Z1548 96),(R (R Z2783 u114 114) u117 117),Z5760⟩,⟨⟨(R Z666 u73 73),(R (R Z7692 u54 54) u89 89),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1821,Z3326,(R (R Z6464 u21 21) u37 37)⟩,⟨Z1025,Z2025,Z3756,(R (R Z6835 u55 55) u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7238 u74 74) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1329,(R u112 Z2429 112),Z5309⟩,⟨⟨Z403,(R (R Z7542 u37 37) u55 55),Z403,Z403⟩,(R u96 Z1602 96),Z2870,Z5868⟩,⟨⟨(R Z747 u11 11),(R (R (R Z7727 u55 55) u89 89) u122 122),(R Z747 u11 11),(R Z747 u11 11)⟩,Z1865,Z3393,(R Z6556 u55 55)⟩,⟨(R (R Z1094 u81 81) u117 117),(R u112 Z2070 112),Z3831,Z6965⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7266 u37 37) u74 74),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1426 32),(R u112 Z2475 112),Z5453⟩,⟨⟨(R u75 Z548 75),(R (R Z7584 u55 55) u89 89),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1650 96),Z3052,(R Z6160 u122 122)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z1951,Z3496,(R Z6751 u74 74)⟩,⟨Z1143,(R u105 Z2217 105),Z4788,(R Z7095 u21 21)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z7103 u55 55),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z1177,(R u105 (R u75 Z2230 75) 105),Z4865⟩,⟨⟨Z286,(R (R Z7278 u54 54) u74 74),Z286,Z286⟩,(R u96 Z1444 96),(R u112 Z2480 112),Z5597⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R (R Z7608 u37 37) u55 55),(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,(R u96 Z1655 96),(R (R Z3099 u122 122) u123 123),(R (R Z6224 u74 74) u122 122)⟩,⟨Z923,Z1958,Z3512,(R (R Z6756 u37 37) u74 74)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z7193 u74 74),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1200,(R u112 Z2287 112),Z5150⟩,⟨⟨Z329,(R Z7435 u89 89),Z329,Z329⟩,(R Z1516 u125 125),(R (R Z2676 u114 114) u115 115),Z5720⟩,⟨⟨(R u9 Z630 9),(R (R Z7658 u21 21) u123 123),(R u9 Z630 9),(R u9 Z630 9)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3208 u125 125),(R Z6392 u122 122)⟩,⟨Z989,Z2009,Z3635,(R (R Z6821 u21 21) u37 37)⟩⟩,⟨⟨⟨Z182,(R Z7221 u74 74),Z182,Z182⟩,(R u96 Z1244 96),(R u112 Z2377 112),Z5267⟩,⟨⟨Z356,(R (R Z7510 u21 21) u123 123),Z356,Z356⟩,(R u96 Z1559 96),(R (R Z2834 u115 115) u117 117),Z5786⟩,⟨⟨Z676,(R (R Z7701 u55 55) u89 89),Z676,Z676⟩,Z1846,Z3337,(R Z6500 u89 89)⟩,⟨Z1037,(R u48 Z2039 48),Z3764,(R Z6854 u123 123)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z7245 u74 74) u89 89) u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1356 u74 74) u89 89) u122 122),(R u112 Z2434 112),Z5370⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z7559 u54 54) u123 123),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R u96 Z1607 96),Z2891,(R Z5934 u54 54)⟩,⟨⟨(R u75 Z767 75),(R (R Z7788 u54 54) u122 122),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1870,Z3434,(R Z6656 u54 54)⟩,⟨Z1122,(R u121 (R u105 Z2112 105) 121),Z3855,(R Z6982 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7114 u21 21) u55 55),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1186,(R u48 Z2254 48),Z4932⟩,⟨⟨Z291,(R (R (R Z7288 u55 55) u74 74) u123 123),Z291,Z291⟩,(R u96 Z1451 96),(R u112 Z2484 112),Z5671⟩,⟨⟨(R Z590 u11 11),(R (R Z7634 u21 21) u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,Z1712,(R u61 Z3108 61),(R Z6318 u37 37)⟩,⟨(R (R Z934 u81 81) u114 114),Z1968,Z3533,(R Z6789 u55 55)⟩⟩,⟨⟨⟨Z159,(R (R Z7199 u74 74) u122 122),Z159,Z159⟩,(R u32 Z1215 32),(R u105 Z2332 105),Z5184⟩,⟨⟨Z336,(R (R Z7441 u89 89) u122 122),Z336,Z336⟩,(R u32 Z1530 32),(R Z2680 u114 114),Z5745⟩,⟨⟨Z647,(R (R (R Z7664 u21 21) u37 37) u122 122),Z647,Z647⟩,Z1798,(R u48 (R u32 Z3280 32) 48),Z6428⟩,⟨Z1005,Z2016,Z3647,(R (R Z6826 u21 21) u122 122)⟩⟩,⟨⟨⟨Z186,(R (R Z7228 u21 21) u74 74),Z186,Z186⟩,(R u9 Z1260 9),(R u112 Z2389 112),Z5284⟩,⟨⟨Z375,(R Z7516 u89 89),Z375,Z375⟩,(R u32 Z1575 32),(R (R Z2839 u115 115) u117 117),Z5815⟩,⟨⟨Z707,(R (R (R Z7708 u37 37) u55 55) u89 89),Z707,Z707⟩,Z1852,Z3352,(R (R Z6516 u54 54) u89 89)⟩,⟨Z1041,(R u48 Z2048 48),Z3799,(R (R Z6874 u54 54) u55 55)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7252 u54 54) u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1360,(R u48 Z2456 48),Z5389⟩,⟨⟨Z471,(R (R Z7570 u21 21) u37 37),Z471,Z471⟩,(R u96 Z1643 96),Z2962,(R Z6020 u122 122)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z1918 u97 97) u117 117),Z3452,(R (R Z6676 u54 54) u55 55)⟩,⟨Z1128,Z2136,Z3866,(R (R Z6988 u55 55) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z7123 u54 54) u89 89),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1192,(R u112 Z2269 112),Z5058⟩,⟨⟨Z296,(R Z7419 u55 55),Z296,Z296⟩,(R u96 Z1458 96),Z2645,Z5697⟩,⟨⟨(R u75 Z601 75),(R (R (R Z7639 u21 21) u55 55) u89 89),(R u75 Z601 75),(R u75 Z601 75)⟩,Z1749,(R u61 Z3115 61),(R Z6344 u123 123)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z1975,Z3613,(R Z6804 u123 123)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7205 u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u32 Z1221 32),(R Z2345 u125 125),Z5203⟩,⟨⟨Z345,(R (R Z7481 u54 54) u123 123),Z345,Z345⟩,(R u32 Z1535 32),Z2780,Z5750⟩,⟨⟨Z659,(R Z7688 u89 89),Z659,Z659⟩,(R (R Z1815 u97 97) u115 115),(R u112 (R u96 Z3306 96) 112),(R Z6444 u123 123)⟩,⟨Z1018,Z2020,Z3675,(R (R Z6831 u37 37) u89 89)⟩⟩,⟨⟨⟨Z191,(R (R (R Z7233 u21 21) u54 54) u74 74),Z191,Z191⟩,Z1316,(R u48 Z2408 48),Z5304⟩,⟨⟨Z380,(R (R Z7520 u89 89) u123 123),Z380,Z380⟩,(R u96 Z1599 96),(R Z2866 u54 54),Z5849⟩,⟨⟨(R Z723 u74 74),(R (R Z7719 u55 55) u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1858,Z3375,Z6536⟩,⟨(R (R Z1090 u81 81) u117 117),(R u112 Z2064 112),Z3828,(R Z6960 u89 89)⟩⟩,⟨⟨⟨Z262,(R Z7259 u74 74),Z262,Z262⟩,(R (R Z1408 u89 89) u123 123),(R u112 Z2472 112),Z5414⟩,⟨⟨(R u75 Z544 75),(R (R Z7580 u37 37) u89 89),(R u75 Z544 75),(R u75 Z544 75)⟩,(R u96 Z1647 96),Z3009,Z6112⟩,⟨(R u112 (R u96 Z822 96) 112),Z1924,Z3488,(R Z6723 u37 37)⟩,⟨Z1139,(R (R Z2188 u74 74) u122 122),Z3877,(R (R Z7042 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z7150 u37 37) u123 123),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1196,(R u112 Z2280 112),Z5137⟩,⟨⟨Z300,(R (R Z7429 u21 21) u54 54),Z300,Z300⟩,Z1500,(R (R Z2651 u50 50) u51 51),Z5706⟩,⟨⟨Z621,(R (R Z7652 u21 21) u37 37),Z621,Z621⟩,(R (R Z1761 u97 97) u114 114),(R u61 (R u53 Z3125 53) 61),Z6368⟩,⟨(R (R Z984 u81 81) u115 115),Z1995,Z3618,(R Z6814 u55 55)⟩⟩,⟨⟨⟨Z178,(R (R Z7211 u55 55) u74 74),Z178,Z178⟩,(R u96 Z1236 96),(R u48 Z2363 48),Z5253⟩,⟨⟨Z349,(R (R Z7501 u21 21) u89 89),Z349,Z349⟩,(R u96 Z1549 96),(R (R Z2785 u114 114) u117 117),Z5764⟩,⟨⟨(R Z667 u73 73),(R (R Z7693 u55 55) u89 89),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1822,Z3328,(R Z6472 u21 21)⟩,⟨Z1028,Z2026,Z3759,Z6842⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7239 u74 74) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1330,(R u112 Z2430 112),Z5317⟩,⟨⟨Z404,(R (R Z7544 u37 37) u123 123),Z404,Z404⟩,(R u96 Z1603 96),Z2873,Z5869⟩,⟨⟨(R Z749 u11 11),(R (R (R Z7728 u55 55) u89 89) u123 123),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1866,Z3394,(R Z6608 u37 37)⟩,⟨Z1095,(R u112 Z2071 112),Z3847,(R Z6967 u55 55)⟩⟩,⟨⟨⟨Z276,(R (R (R Z7267 u37 37) u54 54) u74 74),Z276,Z276⟩,(R u32 Z1430 32),(R u112 Z2476 112),Z5480⟩,⟨⟨(R u75 Z557 75),Z7591,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u96 Z1651 96),Z3054,(R Z6200 u74 74)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z1953,Z3498,(R (R Z6752 u21 21) u74 74)⟩,⟨Z1145,(R u105 (R u75 Z2219 75) 105),Z4789,(R Z7096 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16899 ok16899)
