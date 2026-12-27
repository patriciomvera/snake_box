import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297942723055982067736) (lf 57349) (lf 57349)) (node (lf 97318524477583) (lf 141303619682337) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505596499) (lf 7231862342004387381256) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204578889919) (lf 91270471254038) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 25839664226315) (lf 6715326497336932417564) (lf 25839664226315) (lf 25839664226315)) (node (lf 12416639157) (lf 17248141326) (lf 12416639157) (lf 12416639157)) (node (lf 6241869909) (lf 909804095509004300) (lf 6241869909) (lf 6241869909)) (node (lf 3309861) (lf 882795692421578788) (lf 3309861) (lf 3309861))) (node (node (lf 84628054252200188107210772) (lf 9298140890235679752232) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516145) (lf 1157559255659610148) (lf 516145) (lf 516145)) (node (lf 16443547813) (lf 882783596853772302) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 882798990956462122) (lf 3514795) (lf 3514795))) (node (node (lf 12215238823) (lf 9372062982216054931510) (lf 12215238823) (lf 12215238823)) (node (lf 128657491853515) (lf 16510402721) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104933028053) (lf 91270471254036) (lf 139104933028053) (lf 139104933028053)) (node (lf 9298140877041540218896) (lf 13154009156) (lf 9298140877041540218896) (lf 9298140877041540218896)))) (node (node (node (lf 1543626759) (lf 8043600154838469885976) (lf 1543626759) (lf 1543626759)) (node (lf 7583703057) (lf 1157554855733985288) (lf 7583703057) (lf 7583703057)) (node (lf 134154915848388) (lf 108860778364936) (lf 134154915848388) (lf 134154915848388)) (node (lf 3227907) (lf 107756703334422) (lf 3227907) (lf 3227907))) (node (node (lf 113261375783055) (lf 8043744272225569259548) (lf 113261375783055) (lf 113261375783055)) (node (lf 11585104751533025091626) (lf 111061479538708) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353229) (lf 909818393589792780) (lf 16980353229) (lf 16980353229)) (node (lf 3277107) (lf 11006525476) (lf 3277107) (lf 3277107))) (node (node (lf 1794235) (lf 9150485875051465343020) (lf 1794235) (lf 1794235)) (node (lf 2105521) (lf 93469293297706) (lf 2105521) (lf 2105521)) (node (lf 15906726059) (lf 11141234702) (lf 15906726059) (lf 15906726059)) (node (lf 3408249) (lf 1062942977796227114) (lf 3408249) (lf 3408249))) (node (node (lf 1342104577880981547) (lf 9372062984415078187066) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724082829) (lf 134151224066130) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905775308983) (lf 134151559610388) (lf 136905775308983) (lf 136905775308983)) (node (lf 7895909108658213191704) (lf 1622098) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 109962438246537) (lf 8855337958876459368472) (lf 109962438246537) (lf 109962438246537)) (node (lf 31339638579237) (lf 1157518572118163468) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401625) (lf 13288669192) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 1622038) (lf 3326217) (lf 3326217))) (node (node (lf 7674566190327676371080) (lf 9297978755151535980574) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 141304022384660) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 1098955282677383180) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 13288914994) (lf 3522881) (lf 3522881))) (node (node (lf 10551960982613844549646) (lf 9298140893534214635566) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125358554316997) (lf 1157562554597195818) (lf 125358554316997) (lf 125358554316997)) (node (lf 139104127590573) (lf 1125977980355887118) (lf 139104127590573) (lf 139104127590573)) (node (lf 5756068777307456864272) (lf 13288226866) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 33538124898317) (lf 9371927886321861476428) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 630578715964833800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69827377979451) (lf 409620) (lf 69827377979451) (lf 69827377979451)) (node (lf 9297870665461944008728) (lf 1098989367538106442) (lf 9297870665461944008728) (lf 9297870665461944008728)))) (node (node (node (lf 42334217805837) (lf 8043735262827291246616) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 1125988426924900364) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51133398278219) (lf 639588114242846732) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227927) (lf 11141414948) (lf 3227927) (lf 3227927))) (node (node (lf 47830433718279) (lf 7379508369780556333096) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228309039) (lf 141303619682326) (lf 4228309039) (lf 4228309039)) (node (lf 2105565) (lf 1125976880844521484) (lf 2105565) (lf 2105565)) (node (lf 3227987) (lf 1359954) (lf 3227987) (lf 3227987))) (node (node (lf 1315075283132653572) (lf 9371900851529957670964) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 972891882211819656) (lf 909834887673495620) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846332147) (lf 1125977980356149262) (lf 16846332147) (lf 16846332147)) (node (lf 7895918111459421437968) (lf 16375513138) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 130303739125901) (lf 9298140915524447191126) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436416017) (lf 74768267247624) (lf 5436416017) (lf 5436416017)) (node (lf 68727329366077) (lf 16510402580) (lf 68727329366077) (lf 68727329366077)) (node (lf 9371702677753190219800) (lf 16779231354) (lf 9371702677753190219800) (lf 9371702677753190219800))))) (node (node (node (node (lf 872488965) (lf 7600869289869380583448) (lf 872488965) (lf 872488965)) (node (lf 105015105872015) (lf 1157502079175065608) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158341) (lf 882796795557085192) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105473) (lf 93469628776470) (lf 2105473) (lf 2105473))) (node (node (lf 25840603750411) (lf 8043492070646436053020) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622761) (lf 1157562552718147598) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 1098955282677137420) (lf 8389369941) (lf 8389369941)) (node (lf 3244331) (lf 108862657675300) (lf 3244331) (lf 3244331))) (node (node (lf 118757994471560) (lf 9372026945722454507560) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564857) (lf 11141390386) (lf 1564857) (lf 1564857)) (node (lf 925769) (lf 1125977980355657742) (lf 925769) (lf 925769)) (node (lf 3244397) (lf 1107993271881728042) (lf 3244397) (lf 3244397))) (node (node (lf 97318121824421) (lf 9371846811632964010042) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162635) (lf 141300800831562) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104664461525) (lf 909817289648668692) (lf 139104664461525) (lf 139104664461525)) (node (lf 9298275985030361579536) (lf 9003074065242245660740) (lf 9298275985030361579536) (lf 9298275985030361579536)))) (node (node (node (lf 22541129293829) (lf 9371765728147973521432) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686383) (lf 1125988426656464904) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 9127215112) (lf 48934106587159) (lf 48934106587159)) (node (lf 3318163) (lf 129749620244502) (lf 3318163) (lf 3318163))) (node (node (lf 26939175854093) (lf 7379454321087469649950) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845889723) (lf 141303082745876) (lf 16845889723) (lf 16845889723)) (node (lf 6376087639) (lf 1125991175703969804) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 1108015261711958052) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875768844) (lf 9371864818334892130348) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 46734412161093) (lf 108863060975658) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126029664986939562) (lf 765690007481827342) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3219847) (lf 9003074050948594499626) (lf 3219847) (lf 3219847))) (node (node (lf 102816082665643) (lf 9371864833728054919240) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306960629963) (lf 137449758998610) (lf 130306960629963) (lf 130306960629963)) (node (lf 1117028513516011702) (lf 882798990016725012) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 6420178589958019465240) (lf 15839314028) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 5033271307) (lf 7600977376260437671960) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 1157532865769537548) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 111059801817096) (lf 8120901657) (lf 8120901657)) (node (lf 3244303) (lf 13556596758) (lf 3244303) (lf 3244303))) (node (node (lf 29139004497941) (lf 9298077834343338311710) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 93469293232150) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 107761535320076) (lf 17114587343) (lf 17114587343)) (node (lf 3293509) (lf 16510140466) (lf 3293509) (lf 3293509))) (node (node (lf 999903581619609742) (lf 9298276001523035996206) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14362935495) (lf 111061479538738) (lf 14362935495) (lf 14362935495)) (node (lf 9298240007368016167084) (lf 107761669537806) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 6715299469142098378768) (lf 16510402610) (lf 6715299469142098378768) (lf 6715299469142098378768))) (node (node (lf 59926403915789) (lf 9298276018015710412876) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 630578717978099720) (lf 114912858267791) (lf 114912858267791)) (node (lf 1702428837122097210) (lf 909834881834975252) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 6641584554839210524696) (lf 134153975529546) (lf 6641584554839210524696) (lf 6641584554839210524696)))) (node (node (node (lf 95118293082253) (lf 9150548914451132366872) (lf 95118293082253) (lf 95118293082253)) (node (lf 1396149973103861782) (lf 738678859104550926) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 67626072694859) (lf 7231763265011608305676) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375389) (lf 891806195713916964) (lf 3375389) (lf 3375389))) (node (node (lf 47832447049751) (lf 8043618178033072422952) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 141298385584164) (lf 8523341871) (lf 8523341871)) (node (lf 1777825) (lf 738668406630416398) (lf 1777825) (lf 1777825)) (node (lf 3391829) (lf 135255769268332) (lf 3391829) (lf 3391829))) (node (node (lf 125905692598437) (lf 9371927873127721943092) (lf 125905692598437) (lf 125905692598437)) (node (lf 50032947060747) (lf 1157554859760517188) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727597867093) (lf 137448483930126) (lf 68727597867093) (lf 68727597867093)) (node (lf 7600833256674315042832) (lf 909835989533933636) (lf 7600833256674315042832) (lf 7600833256674315042832))) (node (node (lf 130304812884133) (lf 9372062999808240975958) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948559) (lf 882780298318872584) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792886373586534460) (lf 13556596756) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7895981166252251250712)))) (node (node (node (node (lf 1409392645) (lf 9150395792063801491480) (lf 1409392645) (lf 1409392645)) (node (lf 855780697969082510) (lf 738678858701897736) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 64327135043605) (lf 11141185544) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056881) (lf 134151559610390) (lf 1056881) (lf 1056881))) (node (node (lf 81605370723237347941498886) (lf 7895981168451274506268) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622825) (lf 11141390356) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 7231862344203410636812) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 135253219115044) (lf 3391789) (lf 3391789))) (node (node (lf 1302685) (lf 7822230229749414133804) (lf 1302685) (lf 1302685)) (node (lf 1548473) (lf 11141390418) (lf 1548473) (lf 1548473)) (node (lf 598057) (lf 891802895702589454) (lf 598057) (lf 598057)) (node (lf 3457393) (lf 1062958375119978538) (lf 3457393) (lf 3457393))) (node (node (lf 101716168335497) (lf 9371864826031473524794) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 1157559258209747018) (lf 59929625469003) (lf 59929625469003)) (node (lf 9298276040563618513076) (lf 1098968476816801812) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 6346382606463792283672) (lf 1108019661906018372) (lf 6346382606463792283672) (lf 6346382606463792283672)))) (node (node (node (lf 79790579942186610048679940) (lf 9150422813661565763608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879653521) (lf 76974471151628) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068487) (lf 7453367386077380771848) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 108864805044246) (lf 3449251) (lf 3449251))) (node (node (lf 26939175837705) (lf 7379481342685233922078) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124085) (lf 2105364) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 7453250294686092181516) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 108863061016618) (lf 3391803) (lf 3391803))) (node (node (lf 12684861581) (lf 9372026947921477763116) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463588810756) (lf 141298653347882) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129722466349) (lf 882783596854001678) (lf 62129722466349) (lf 62129722466349)) (node (lf 3416479) (lf 909834881834975282) (lf 3416479) (lf 3416479))) (node (node (lf 128654538801323) (lf 9372026963314640552008) (lf 128654538801323) (lf 128654538801323)) (node (lf 130306155323533) (lf 16375881844) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131065) (lf 1062942977795899412) (lf 8121131065) (lf 8121131065)) (node (lf 7379409281792660979736) (lf 16376184948) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 1155085) (lf 9371864807339775852568) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 88520081948684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384921) (lf 1062924286098554888) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 1099008059235991574) (lf 3457297) (lf 3457297))) (node (node (lf 10182836931263069331460) (lf 8855401012569777553438) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16980091061) (lf 141300398063638) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 13288701964) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260747) (lf 111063963320394) (lf 3260747) (lf 3260747))) (node (node (lf 270361) (lf 9150485879449511854132) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 129753177489458) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298240007367613317292) (lf 108861181280270) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 8043465042451602014224) (lf 13556596786) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 97318390292645) (lf 9150548947436481200212) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439662223) (lf 8707493781512778776584) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372081034555501134010) (lf 1098986069003108372) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 7527028270378879615000) (lf 1099008059235991634) (lf 7527028270378879615000) (lf 7527028270378879615000)))) (node (node (node (lf 94568470151309) (lf 9150566928849641881624) (lf 94568470151309) (lf 94568470151309)) (node (lf 135252682408119) (lf 882794047180668942) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832853195) (lf 8707502790911056789516) (lf 14832853195) (lf 14832853195)) (node (lf 3490077) (lf 93469494558756) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044238889312262) (lf 9371783751342576058408) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325087) (lf 882795697723179044) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 108861180772366) (lf 1925349) (lf 1925349)) (node (lf 3359067) (lf 1126034058402283636) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682631073957) (lf 8855355989767643299894) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1486237360156401674) (lf 1157562556342026308) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1675405039931916340) (lf 3355623444) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 7822230214356251344912) (lf 1098987173883838532) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 8707655931444491223180) (lf 9298276025712291807322) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432081) (lf 9126969352) (lf 14027432081) (lf 14027432081)) (node (lf 139105067180221) (lf 671764) (lf 139105067180221) (lf 139105067180221)) (lf 6715398552731947221016)))) (node (node (node (node (lf 4630683653) (lf 7527091320773662916632) (lf 4630683653) (lf 4630683653)) (node (lf 3288719377) (lf 882794046778015752) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206597) (lf 891806193834868744) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105585) (lf 108863060000790) (lf 2105585) (lf 2105585))) (node (node (lf 113811198713999) (lf 8855247889082935050268) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450035) (lf 17247387668) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853149) (lf 90169349013516) (lf 14832853149) (lf 14832853149)) (node (lf 3457327) (lf 111061680865316) (lf 3457327) (lf 3457327))) (node (node (lf 1794205) (lf 8855274919476792344620) (lf 1794205) (lf 1794205)) (node (lf 1515697) (lf 16510140577) (lf 1515697) (lf 1515697)) (node (lf 8120770601) (lf 1107975677816373262) (lf 8120770601) (lf 8120770601)) (node (lf 3277173) (lf 1126008769903280170) (lf 3277173) (lf 3277173))) (node (node (lf 828759099802173576) (lf 9150666026733141884986) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59929625468941) (lf 1157562556744679498) (lf 59929625468941) (lf 59929625468941)) (node (lf 9298276040562678857908) (lf 111061815083028) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 6862891440528599253016) (lf 1098989373041311818) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 110512261177481) (lf 7600959361861928157208) (lf 110512261177481) (lf 110512261177481)) (node (lf 168228903354419) (lf 1157515273583230988) (lf 168228903354419) (lf 168228903354419)) (node (lf 135254830145734) (lf 9224254817156718952456) (lf 135254830145734) (lf 135254830145734)) (node (lf 3383707) (lf 1126007667169984534) (lf 3383707) (lf 3383707))) (node (node (lf 79724190736521) (lf 7896017198347805163550) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 141303619682324) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 909804095509250060) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 11409866794) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 9297969756748374245422) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 17248370730) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639371844329504812) (lf 1062927584633176078) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3383707) (lf 1098986069003108402) (lf 3383707) (lf 3383707))) (node (node (lf 26941055131685) (lf 9150539935839179931724) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629901) (lf 1157562559563251828) (lf 130306960629901) (lf 130306960629901)) (node (lf 1153058410315055288) (lf 13287964692) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 7895918115857467949080) (lf 1126034060549767284) (lf 7895918115857467949080) (lf 7895918115857467949080)))) (node (node (node (lf 42333143932939) (lf 9150512885654113337368) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098981675520925860) (lf 17248124940) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885001) (lf 1108015259832909832) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 16778215446) (lf 3277077) (lf 3277077))) (node (node (lf 17044108140551) (lf 9150666011339979096094) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564735) (lf 141303082745878) (lf 1564735) (lf 1564735)) (node (lf 2105567) (lf 111060070252556) (lf 2105567) (lf 2105567)) (node (lf 3457357) (lf 134153707503732) (lf 3457357) (lf 3457357))) (node (node (lf 1319065) (lf 7822347327737772490804) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 141303619682354) (lf 119310502125705) (lf 119310502125705)) (node (lf 140753663525040) (lf 111060204470286) (lf 140753663525040) (lf 140753663525040)) (node (lf 6346391609265000529936) (lf 134148203888690) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 95119232770189) (lf 9298239993616737894484) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480378695822) (lf 891790800671850504) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372076526007534436538) (lf 13288226836) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 8043537104443686584344) (lf 1126034055449444434) (lf 8043537104443686584344) (lf 8043537104443686584344)))) (node (node (node (lf 112161730035853) (lf 9372026936926361485336) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655833) (lf 88520216166414) (lf 3825655833) (lf 3825655833)) (node (lf 16846151899) (lf 91268860510220) (lf 16846151899) (lf 16846151899)) (node (lf 3178789) (lf 90165456814116) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346069) (lf 9298059825442386935848) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325175) (lf 141298250694692) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1098956382188765198) (lf 16443613413) (lf 16443613413)) (node (lf 3408225) (lf 11408916522) (lf 3408225) (lf 3408225))) (node (node (lf 100617059377319) (lf 9298122883533751631926) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 129755660951660) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104664576213) (lf 180244) (lf 139104664576213) (lf 139104664576213)) (node (lf 7600977371862391160848) (lf 8707773037675025088580) (lf 7600977371862391160848) (lf 7600977371862391160848))) (node (node (lf 1433647) (lf 9372081028500401651824) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9126985736) (lf 50033618231379) (lf 50033618231379)) (node (lf 1720445434923532350) (lf 16375513108) (lf 1720445434923532350) (lf 1720445434923532350)) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 90117) (lf 9371729699350954491928) (lf 90117) (lf 90117)) (node (lf 105015105904807) (lf 17248993313) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 891802895299936264) (lf 1744981) (lf 1744981)) (node (lf 140204310257855) (lf 765702099425329174) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 25840603766799) (lf 7526983236581629083676) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 1098966829294845966) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 76971317035020) (lf 8389369947) (lf 8389369947)) (node (lf 3326245) (lf 107763145932836) (lf 3326245) (lf 3326245))) (node (node (lf 84628054252200188107210760) (lf 9371927866530652176424) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 135250937389092) (lf 499761) (lf 499761)) (node (lf 15369543845) (lf 108861180788750) (lf 15369543845) (lf 15369543845)) (node (lf 3539297) (lf 8707746001783609655338) (lf 3539297) (lf 3539297))) (node (node (lf 1384489) (lf 8043681238323460374586) (lf 1384489) (lf 1384489)) (node (lf 128657491869899) (lf 17248993478) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104933028021) (lf 90163309215764) (lf 139104933028021) (lf 139104933028021)) (node (lf 9371927853336512643088) (lf 1098986069003223108) (lf 9371927853336512643088) (lf 9371927853336512643088)))) (node (node (node (lf 1122313) (lf 8855256894083166552088) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 10805641224) (lf 11879702701) (lf 11879702701)) (node (lf 134155184283844) (lf 909801896485994504) (lf 134155184283844) (lf 134155184283844)) (node (lf 3252619) (lf 13287964694) (lf 3252619) (lf 3252619))) (node (node (lf 113261375897743) (lf 9372026939125384740892) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107371) (lf 141300800765972) (lf 12685107371) (lf 12685107371)) (node (lf 14832738461) (lf 91268861018124) (lf 14832738461) (lf 14832738461)) (node (lf 3309875) (lf 1098968476817178660) (lf 3309875) (lf 3309875))) (node (node (lf 119859250970780) (lf 7600977387255553949740) (lf 119859250970780) (lf 119859250970780)) (node (lf 2105505) (lf 141298653085738) (lf 2105505) (lf 2105505)) (node (lf 16846250187) (lf 765690005334343694) (lf 16846250187) (lf 16846250187)) (node (lf 3424633) (lf 11409178666) (lf 3424633) (lf 3424633))) (node (node (lf 1342097980676988938) (lf 8855355999663247949896) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 121509793849541) (lf 141303619682386) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805995245751) (lf 16510140436) (lf 135805995245751) (lf 135805995245751)) (node (lf 8043483061248158040088) (lf 134153707094098) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 109962438312073) (lf 9150485864056349065240) (lf 109962438312073) (lf 109962438312073)) (node (lf 33538661834789) (lf 88520081686540) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901717) (lf 1098987169857306632) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 134153707094038) (lf 3244301) (lf 3244301))) (node (node (lf 7674638256168252850316) (lf 7896044219945569435678) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 11141390358) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 891820487754678284) (lf 14967038159) (lf 14967038159)) (node (lf 3178821) (lf 111061815083058) (lf 3178821) (lf 3178821))) (node (node (lf 12819095695) (lf 9371927869829187059758) (lf 12819095695) (lf 12819095695)) (node (lf 118211393167559) (lf 107762944606258) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497500845) (lf 891820487888896014) (lf 130307497500845) (lf 130307497500845)) (node (lf 5829855753602429288464) (lf 129755660517426) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 59926403964941) (lf 9150666036628746534988) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 630578716099051528) (lf 1695823) (lf 1695823)) (node (lf 68727731871803) (lf 134148203626516) (lf 68727731871803) (lf 68727731871803)) (node (lf 9371657641756916432920) (lf 1126010965704982602) (lf 9371657641756916432920) (lf 9371657641756916432920)))) (node (node (node (lf 80999653353768227677749252) (lf 8855392002071987912728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 1157562552583929868) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 6051171644292049518604) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 135251071631396) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 7379517376979811090472) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 17248993302) (lf 4228309023) (lf 4228309023)) (node (lf 1810593) (lf 129751768203276) (lf 1810593) (lf 1810593)) (node (lf 3277139) (lf 134151559610450) (lf 3277139) (lf 3277139))) (node (node (lf 1315079681179164676) (lf 8043744285419708792884) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 972891882211803272) (lf 1157536168062566468) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16846348531) (lf 129751902421006) (lf 16846348531) (lf 16846348531)) (node (lf 8043492064049366286352) (lf 2015282) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 97318390243469) (lf 9150666042126304673878) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 738665108095533064) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792889672658419772) (lf 137452242026516) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 6420241640352802766872)))) (node (node (node (node (lf 1409359877) (lf 7896017195049270280216) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 725157614459142152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 909818393321357320) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056895) (lf 11140743190) (lf 1056895) (lf 1056895))) (node (node (lf 43433863536651) (lf 7379454319987958022172) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416622745) (lf 17247158292) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 135249325621260) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 1062958374717325348) (lf 3260715) (lf 3260715))) (node (node (lf 118759605141657) (lf 9298275998224501112872) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564849) (lf 13288915105) (lf 1564849) (lf 1564849)) (node (lf 925737) (lf 6272631653468280750094) (lf 925737) (lf 925737)) (node (lf 3309933) (lf 9224254835848416624682) (lf 3309933) (lf 3309933))) (node (node (lf 101716168335525) (lf 8855355991966666555450) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 13557309514) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104664330421) (lf 90165456699412) (lf 139104664330421) (lf 139104664330421)) (node (lf 9372080975723843518480) (lf 134153572876356) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 40133315338245) (lf 7379535382582227583000) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879686313) (lf 1157562552315494408) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470487) (lf 1098953083654127624) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 409622) (lf 3326211) (lf 3326211))) (node (node (lf 44531361898509) (lf 7895963155152276619294) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856939) (lf 270356) (lf 16845856939) (lf 16845856939)) (node (lf 6376087631) (lf 765688905822715916) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 134151425392676) (lf 3359031) (lf 3359031))) (node (node (lf 10478164998020239958036) (lf 8855392013067104190508) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1459212463857270853) (lf 909820594022334506) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1941613) (lf 8707628892800135020558) (lf 1941613) (lf 1941613)) (node (lf 3244411) (lf 134151828045866) (lf 3244411) (lf 3244411))) (node (node (lf 129205167038635) (lf 9298140907827865796680) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793849485) (lf 141304022384722) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144050661371592886) (lf 108863060000788) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 6641539518842936737816) (lf 1099008064738984044) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 2885804043) (lf 7822338305145354944536) (lf 2885804043) (lf 2885804043)) (node (lf 64324987297813) (lf 108862456823820) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 9002920909869565952008) (lf 14564384981) (lf 14564384981)) (node (lf 3375377) (lf 1098989367538040854) (lf 3375377) (lf 3375377))) (node (node (lf 46731190542357) (lf 9371864810638310735902) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 141298653020182) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 909835985775837196) (lf 14966972575) (lf 14966972575)) (node (lf 3342661) (lf 137450094542898) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 7896026217641687826484) (lf 1318945) (lf 1318945)) (node (lf 14362984647) (lf 141300800766002) (lf 14362984647) (lf 14362984647)) (node (lf 8855504637150434525356) (lf 9002893891570336563214) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 6862873421732043227152) (lf 137452242026546) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 90671650296583557193433100) (lf 9372062994310682837068) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439695047) (lf 7231754255613330292744) (lf 122609439695047) (lf 122609439695047)) (node (lf 139105067163835) (lf 107757643005972) (lf 139105067163835) (lf 139105067163835)) (node (lf 6715371531134182948888) (lf 16510435402) (lf 6715371531134182948888) (lf 6715371531134182948888)))) (node (node (node (lf 112710479126669) (lf 9298122867041077215256) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669479) (lf 91270270795790) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844770185298) (lf 891790800940285964) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3391773) (lf 7453250307880231714852) (lf 3391773) (lf 3391773))) (node (node (lf 47832446984199) (lf 8855274917277769089064) (lf 47832446984199) (lf 47832446984199)) (node (lf 8523341855) (lf 765702107411333156) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 91268994727950) (lf 2105553) (lf 2105553)) (node (lf 3424597) (lf 16375922804) (lf 3424597) (lf 3424597))) (node (node (lf 125906229469349) (lf 9372026952319524274228) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486237360290627659) (lf 13154656324) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867061) (lf 9224470993237368012814) (lf 68727597867061) (lf 68727597867061)) (node (lf 8855211853688846254096) (lf 108864805158980) (lf 8855211853688846254096) (lf 8855211853688846254096))) (node (node (lf 130303739076749) (lf 9150666044325327929434) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 108860778119176) (lf 14027448465) (lf 14027448465)) (node (lf 139105067245805) (lf 1098989367538040852) (lf 139105067245805) (lf 139105067245805)) (lf 8043555118842196099096)))) (node (node (node (node (lf 2483134469) (lf 9297969744653746339864) (lf 2483134469) (lf 2483134469)) (node (lf 855780697969049742) (lf 91270270746632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102762089264516544363790356) (lf 1125991175435534344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2105599) (lf 16510140438) (lf 2105599) (lf 2105599))) (node (node (lf 81605370723245044522893318) (lf 7527055294175667142684) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622809) (lf 93469293232148) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 891802895568371724) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 1126008769500626980) (lf 3440941) (lf 3440941))) (node (node (lf 12550660253) (lf 9297969755648862617644) (lf 12550660253) (lf 12550660253)) (node (lf 1548465) (lf 1360033) (lf 1548465) (lf 1548465)) (node (lf 8121098313) (lf 738668409717555214) (lf 8121098313) (lf 8121098313)) (node (lf 3482023) (lf 13288947754) (lf 3482023) (lf 3482023))) (node (node (lf 828759099802173604) (lf 8855419042361449857082) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 59928551710733) (lf 135253487525962) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298276040563618382004) (lf 135250936365076) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 6420169582758764707864) (lf 111063962632266) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 79791760533807327459983364) (lf 9297996766251510611992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16174686377) (lf 141296639574028) (lf 16174686377) (lf 16174686377)) (node (lf 122060287959238) (lf 8707745983091911983112) (lf 122060287959238) (lf 122060287959238)) (node (lf 3482023) (lf 1062957271447273494) (lf 3482023) (lf 3482023))) (node (node (lf 44531361882121) (lf 7895990176750040891422) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124077) (lf 134148203487252) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 93467883945996) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 909820594357878826) (lf 3506491) (lf 3506491))) (node (node (lf 14832345229) (lf 9298276000423524368428) (lf 14832345229) (lf 14832345229)) (node (lf 1459212463857246212) (lf 1062942981353209898) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 68726792233005) (lf 108861181018126) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506557) (lf 107757643006002) (lf 3506557) (lf 3506557))) (node (node (lf 128655344107691) (lf 9298276015816687157320) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306960629957) (lf 17248977012) (lf 130306960629957) (lf 130306960629957)) (node (lf 13872528070710125068344) (lf 11408850964) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 7526983234382605828120) (lf 2015430) (lf 7526983234382605828120) (lf 7526983234382605828120)))) (node (node (node (lf 15944059559947) (lf 7822347312344609701912) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025317) (lf 141296640081932) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 9127477256) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 1126029657402867734) (lf 3490065) (lf 3490065))) (node (node (lf 10182981046451145187332) (lf 9150548917749667250206) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12684992669) (lf 111061479538710) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 135253218918412) (lf 1827037) (lf 1827037)) (node (lf 3293515) (lf 13288915026) (lf 3293515) (lf 3293515))) (node (node (lf 270353) (lf 7822338320538517733428) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 1318962) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194641) (lf 1062958373240930318) (lf 7584194641) (lf 7584194641)) (node (lf 5829873768000938803216) (lf 1098989367538040882) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 97318390292621) (lf 8855419056655101018196) (lf 97318390292621) (lf 97318390292621)) (node (lf 999913480378728646) (lf 76974940848136) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9372081034555501002938) (lf 135253084110868) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 7600815246673852039192) (lf 16375513170) (lf 7600815246673852039192) (lf 7600815246673852039192)))) (node (node (node (lf 112160656195725) (lf 9298140881439586730008) (lf 112160656195725) (lf 112160656195725)) (node (lf 1107989974287311014) (lf 1157532865903755278) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846135515) (lf 78074720927756) (lf 16846135515) (lf 16846135515)) (node (lf 3359007) (lf 882795691481907236) (lf 3359007) (lf 3359007))) (node (node (lf 10256777044239291965446) (lf 7822320299542938452008) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325179) (lf 108862658322468) (lf 17114325179) (lf 17114325179)) (node (lf 1990885) (lf 78070828662798) (lf 1990885) (lf 1990885)) (node (lf 3293535) (lf 882798990016790570) (lf 3293535) (lf 3293535))) (node (node (lf 125355869667493) (lf 9298077847537477845046) (lf 125355869667493) (lf 125355869667493)) (node (lf 1486237360290619402) (lf 111063963279434) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1675407238955171892) (lf 13287735316) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 7896026197850478526480) (lf 135253219377220) (lf 7896026197850478526480) (lf 7896026197850478526480))) (node (node (lf 8707709976289488486540) (lf 9372063002007264231514) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948553) (lf 1098953083653881864) (lf 16174948553) (lf 16174948553)) (node (lf 9445872513900345000124) (lf 134148203888660) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6862972505321892069400)))) (node (node (node (node (lf 4630814725) (lf 7600878297068635340824) (lf 4630814725) (lf 4630814725)) (node (lf 7583703087) (lf 108862456791048) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269854716100) (lf 765686708946944008) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3162371) (lf 909820588183601174) (lf 3162371) (lf 3162371))) (node (node (lf 113811198828687) (lf 9297969746852769595420) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624193450027) (lf 107762944606228) (lf 67624193450027) (lf 67624193450027)) (node (lf 14832804045) (lf 1107975677682155532) (lf 14832804045) (lf 14832804045)) (node (lf 3162419) (lf 9002920925262728740900) (lf 3162419) (lf 3162419))) (node (node (lf 14698373277) (lf 9371783753541599313964) (lf 14698373277) (lf 14698373277)) (node (lf 1515681) (lf 17248993446) (lf 1515681) (lf 1515681)) (node (lf 1621361844067827752) (lf 9224110705267177717774) (lf 1621361844067827752) (lf 1621361844067827752)) (node (lf 3309941) (lf 909820588720734250) (lf 3309941) (lf 3309941))) (node (node (lf 828759099802157192) (lf 9298239979323086733370) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100344827939109294114947084) (lf 129753177489490) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905775538391) (lf 11140743188) (lf 136905775538391) (lf 136905775538391)) (node (lf 7379400274593406222360) (lf 135253487829066) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 110512261243017) (lf 7822320290746845429784) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171789875) (lf 91270270779404) (lf 168229171789875) (lf 168229171789875)) (node (lf 1777753) (lf 909835985507401736) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 111063962566678) (lf 3178761) (lf 3178761))) (node (node (lf 97316510998665) (lf 6863008537417445982238) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074909) (lf 16510099476) (lf 4094074909) (lf 4094074909)) (node (lf 105785658223678075989245982) (lf 76971317280780) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440961) (lf 1098971778707783722) (lf 3440961) (lf 3440961))) (node (node (lf 34636696838159) (lf 9371756733043346669614) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561924391109) (lf 1098971778372239402) (lf 116561924391109) (lf 116561924391109)) (node (lf 1639378441399271468) (lf 9529868302) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408255) (lf 135253084110898) (lf 3408255) (lf 3408255))) (node (node (lf 33538124898341) (lf 9371900864724097204300) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132676) (lf 137455463571578) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153058410180837560) (lf 111055640870932) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 8043492068447412797464) (lf 137455463874682) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 24740957921293) (lf 9298086838244058185752) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 1157559254048997388) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564270233) (lf 134149546344456) (lf 14564270233) (lf 14564270233)) (node (lf 3293461) (lf 765703207124287524) (lf 3293461) (lf 3293461))) (node (node (lf 30238650343447) (lf 9372026940224896368670) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 270358) (lf 4228341815) (lf 4228341815)) (node (lf 1826977) (lf 9002920912068589207564) (lf 1826977) (lf 1826977)) (node (lf 3490125) (lf 16510402726) (lf 3490125) (lf 3490125))) (node (node (lf 1319057) (lf 8043735278220454035508) (lf 1319057) (lf 1319057)) (node (lf 114912455598217) (lf 17248993330) (lf 114912455598217) (lf 114912455598217)) (node (lf 140753663295664) (lf 1107996568537612302) (lf 140753663295664) (lf 140753663295664)) (node (lf 6715326490739862650896) (lf 137447141425202) (lf 6715326490739862650896) (lf 6715326490739862650896))) (node (node (lf 130303739125925) (lf 9372026969911710318676) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465229) (lf 639585919380340744) (lf 5436465229) (lf 5436465229)) (node (lf 2072701) (lf 129755660517396) (lf 2072701) (lf 2072701)) (node (lf 8855193843688383250456) (lf 134156257230956) (lf 8855193843688383250456) (lf 8855193843688383250456)))) (node (node (node (lf 918828892453732493) (lf 9298275989428408090648) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639543) (lf 1062938032275816462) (lf 8120639543) (lf 8120639543)) (node (lf 16846119115) (lf 76969169551372) (lf 16846119115) (lf 16846119115)) (node (lf 3195173) (lf 11006263332) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346057) (lf 9371846801737359360040) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226783) (lf 1157554857613033508) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 135249459838990) (lf 15906676933) (lf 15906676933)) (node (lf 3440993) (lf 1098971775351799850) (lf 3440993) (lf 3440993))) (node (node (lf 100067236446375) (lf 9371909859828724056118) (lf 100067236446375) (lf 100067236446375)) (node (lf 1053962173398221003) (lf 1622177) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104664576181) (lf 134148203397140) (lf 139104664576181) (lf 139104664576181)) (node (lf 9371864802941729341456) (lf 111063828348996) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 1360121175547961358) (lf 9372081032898448162936) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1522266157846528083) (lf 1125974681820774408) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 14093889002893577273406) (lf 2015252) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7895990173451506008088))))) (node (node (node (node (node (lf 90119) (lf 6715425574329711493144) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 141304022384673) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 90169080578056) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153061709118423230) (lf 90165456699414) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 43432789811215) (lf 7600770212876601507868) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 135250735906830) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 1062926485121302540) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 9002893903664964468772) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252200188107194376) (lf 9150666016837537234984) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788214909369626001440) (lf 1125990077601628196) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1099008066820014244) (lf 78070828679182) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309929) (lf 107763548586026) (lf 3309929) (lf 3309929))) (node (node (lf 26940786647049) (lf 8855337977568157040698) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 137452242346106) (lf 1679437) (lf 1679437)) (node (lf 136905641205941) (lf 882795691481792532) (lf 136905641205941) (lf 136905641205941)) (node (lf 9150666003643397701648) (lf 135253084225604) (lf 9150666003643397701648) (lf 9150666003643397701648)))) (node (node (node (lf 13745036271623) (lf 9150404799263056248856) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879702697) (lf 17248092168) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716100) (lf 74772294025224) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3260675) (lf 111055640870934) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 6715371534432717832222) (lf 1187857) (lf 1187857)) (node (lf 16845873339) (lf 10805198868) (lf 16845873339) (lf 16845873339)) (node (lf 9298154428528259072156) (lf 1062940780920668172) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326259) (lf 1125990074984054820) (lf 3326259) (lf 3326259))) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 882798996258062378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16846250155) (lf 7231889366900686536718) (lf 16846250155) (lf 16846250155)) (node (lf 3449251) (lf 1098971775352061994) (lf 3449251) (lf 3449251))) (node (node (lf 1342104577746755594) (lf 9150503904843137646664) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 130305886871749) (lf 16510099538) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144050661371822294) (lf 137450094542868) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 6198817661073102192664) (lf 16510402642) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 1006739467) (lf 9298059816646293913624) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 141296639819788) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385241) (lf 135253218885640) (lf 5973385241) (lf 5973385241)) (node (lf 3260685) (lf 137452242026518) (lf 3260685) (lf 3260685))) (node (node (lf 7674638256168252850312) (lf 7600977379558972555294) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 11141128214) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 7453367388276404027404) (lf 17114587351) (lf 17114587351)) (node (lf 3227973) (lf 1359922) (lf 3227973) (lf 3227973))) (node (node (lf 14966579343) (lf 9150666020136072118318) (lf 14966579343) (lf 14966579343)) (node (lf 117661570236615) (lf 141300398063666) (lf 117661570236615) (lf 117661570236615)) (node (lf 139104127393965) (lf 7453367389375915655182) (lf 139104127393965) (lf 139104127393965)) (node (lf 6198790635077291409424) (lf 1622066) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 59926672416805) (lf 9298239989218691383372) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858300615) (lf 6051162634893771505672) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827243499579) (lf 16509190164) (lf 69827243499579) (lf 69827243499579)) (node (lf 6346436649659320827928) (lf 129755928952906) (lf 6346436649659320827928) (lf 6346436649659320827928)))) (node (node (node (lf 81000834017446539126980612) (lf 8043744270026546003992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796951) (lf 88520215658510) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626341195859) (lf 6272532573176966791180) (lf 67626341195859) (lf 67626341195859)) (node (lf 3408153) (lf 1125991177314582564) (lf 3408153) (lf 3408153))) (node (node (lf 30238650327047) (lf 7896026211044618059816) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341879) (lf 141304022384662) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 134149814779916) (lf 1777873) (lf 1777873)) (node (lf 3293523) (lf 137450094542930) (lf 3293523) (lf 3293523))) (node (node (lf 1315079681447600132) (lf 9150566944242804670516) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1663051) (lf 107762944720964) (lf 1663051) (lf 1663051)) (node (lf 137455464251635) (lf 134149948997646) (lf 137455464251635) (lf 137455464251635)) (node (lf 6420241635954756255760) (lf 16778215474) (lf 6420241635954756255760) (lf 6420241635954756255760))) (node (node (lf 130304007577765) (lf 9372026971011221946454) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 91268592074760) (lf 14027448525) (lf 14027448525)) (node (lf 114852675792889672658288700) (lf 111056177938452) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7379472332187444281368)))) (node (node (node (node (lf 2483101701) (lf 8043591147639215128600) (lf 2483101701) (lf 2483101701)) (node (lf 855780697969082534) (lf 88519813005320) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 64327135158293) (lf 91268592582664) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056893) (lf 129753513033750) (lf 1056893) (lf 1056893))) (node (node (lf 43433863667727) (lf 6715389547731715719196) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622837) (lf 90170758299668) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 91268860526604) (lf 8389369933) (lf 8389369933)) (node (lf 3309867) (lf 13288898596) (lf 3309867) (lf 3309867))) (node (node (lf 972878685320454280) (lf 9372062974519473537064) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564833) (lf 111061815795786) (lf 1564833) (lf 1564833)) (node (lf 991305) (lf 738668407570071566) (lf 991305) (lf 991305)) (node (lf 3285391) (lf 909835987789103146) (lf 3285391) (lf 3285391))) (node (node (lf 92919941079177) (lf 9150503897146556252218) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 17248632906) (lf 59928551710789) (lf 59928551710789)) (node (lf 134705544077493) (lf 1062939679260966932) (lf 134705544077493) (lf 134705544077493)) (node (lf 5829873772398985314328) (lf 16510386244) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 22541666230281) (lf 7600896311467144855576) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 725157614727577612) (lf 11879686289) (lf 11879686289)) (node (lf 1540282755513507862) (lf 135249057431560) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3350935) (lf 16509190166) (lf 3350935) (lf 3350935))) (node (node (lf 26939175854089) (lf 7527046288075924013086) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261226) (lf 1318932) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8523604059) (lf 7231889365801174908940) (lf 8523604059) (lf 8523604059)) (node (lf 3408183) (lf 16510124068) (lf 3408183) (lf 3408183))) (node (node (lf 10478164998020239958028) (lf 9150666019036560490540) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11953868503918762827780) (lf 1157536166317735978) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 68727060930637) (lf 93468018163726) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375485) (lf 16510173226) (lf 3375485) (lf 3375485))) (node (node (lf 129205167055019) (lf 9371927884122838220872) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871693) (lf 15839010924) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144050111280234678) (lf 909820588183601172) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 6715326495137909162008) (lf 135255769530476) (lf 6715326495137909162008) (lf 6715326495137909162008)))) (node (node (node (lf 5033287691) (lf 8855355973274968883224) (lf 5033287691) (lf 5033287691)) (node (lf 93089501971846011145191444) (lf 108861047447564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384969) (lf 1107996568134959112) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 671766) (lf 3408145) (lf 3408145))) (node (node (lf 46732801155093) (lf 8043735266125826129950) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 17247387670) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 108861047062540) (lf 17114587295) (lf 17114587295)) (node (lf 3162443) (lf 909834888009039940) (lf 3162443) (lf 3162443))) (node (node (lf 270367) (lf 7822257255745224917044) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 10805198898) (lf 1646665) (lf 1646665)) (node (lf 9298240007368015970476) (lf 9224254820455253835790) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 7526956208386795044880) (lf 111056177938482) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 90673421238059478307651596) (lf 9372081008709192351820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 891789701160206344) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204578791611) (lf 1062957271447273492) (lf 140204578791611) (lf 140204578791611)) (node (lf 6862945483724127797272) (lf 137452510462026) (lf 6862945483724127797272) (lf 6862945483724127797272)))) (node (node (node (lf 112711552868493) (lf 9371909843336049639448) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802505322663) (lf 765700456868823054) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770185290) (lf 7453124193896525578252) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3440925) (lf 765702102109732900) (lf 3440925) (lf 3440925))) (node (node (lf 10256632915856673923078) (lf 9150422822457658785832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325111) (lf 1157518573728776228) (lf 12819325111) (lf 12819325111)) (node (lf 1712289) (lf 78068681179150) (lf 1712289) (lf 1712289)) (node (lf 3359063) (lf 2015398) (lf 3359063) (lf 3359063))) (node (node (lf 125906229502117) (lf 8043618185729653817398) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256455500821782538) (lf 17248583748) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528305913909) (lf 90162369576980) (lf 66528305913909) (lf 66528305913909)) (node (lf 6715398548333900709904) (lf 1062958376864809028) (lf 6715398548333900709904) (lf 6715398548333900709904))) (node (node (lf 6936768500368374268044) (lf 9298239996915272777818) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432137) (lf 909801896485748744) (lf 14027432137) (lf 14027432137)) (node (lf 139105067245789) (lf 1126010965704917012) (lf 139105067245789) (lf 139105067245789)) (lf 8855211858086892765208)))) (node (node (node (node (lf 4630618117) (lf 6863008534118911098904) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 765700456466169864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 765686706799460360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105597) (lf 137450094542870) (lf 2105597) (lf 2105597))) (node (node (lf 96217938927759) (lf 7600842270470639566876) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 141298653020180) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 7453223273088327909388) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 909817290185850916) (lf 3457325) (lf 3457325))) (node (node (lf 14698143901) (lf 7527109346167288709164) (lf 14698143901) (lf 14698143901)) (node (lf 1548449) (lf 2105510) (lf 1548449) (lf 1548449)) (node (lf 8121098281) (lf 8707601871202370748430) (lf 8121098281) (lf 8121098281)) (node (lf 3506545) (lf 1098987172139008042) (lf 3506545) (lf 3506545))) (node (node (lf 792726454291169416) (lf 9150566947541339553850) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928820162629) (lf 141303754604618) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150688575524852891828) (lf 93469628776468) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 6641530511643681980440) (lf 1062960576022282314) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 79791760605864921497911300) (lf 9371783742546483036184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686353) (lf 141296639590412) (lf 16174686353) (lf 16174686353)) (node (lf 135254830153943) (lf 107761266884616) (lf 135254830153943) (lf 135254830153943)) (node (lf 3514795) (lf 13153894422) (lf 3514795) (lf 3514795))) (node (node (lf 82209907429036952849072140) (lf 6715425577628246376478) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 134151224066068) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 882782497342373900) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 93469629104170) (lf 3350935) (lf 3350935))) (node (node (lf 14832607389) (lf 9372080991117006307372) (lf 14832607389) (lf 14832607389)) (node (lf 117111747322053) (lf 1157554858015686698) (lf 117111747322053) (lf 117111747322053)) (node (lf 1639378441600868428) (lf 909805195020877838) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3539325) (lf 1062957271447273522) (lf 3539325) (lf 3539325))) (node (node (lf 128655344124075) (lf 9372062992111659581512) (lf 128655344124075) (lf 128655344124075)) (node (lf 121509793800333) (lf 2105590) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905775554777) (lf 1098971775351734292) (lf 136905775554777) (lf 136905775554777)) (node (lf 7600770210677578252312) (lf 16778838138) (lf 7600770210677578252312) (lf 7600770210677578252312)))) (node (node (node (lf 24740152582155) (lf 7896134288639582126104) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702859460773) (lf 1157554856002420748) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 1125974681821265928) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 16375513110) (lf 3178773) (lf 3178773))) (node (node (lf 10182981059645284720644) (lf 9298122870339612098590) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980091053) (lf 8657715222) (lf 16980091053) (lf 16980091053)) (node (lf 1827033) (lf 1126008767890014220) (lf 1827033) (lf 1827033)) (node (lf 3342667) (lf 129755660992620) (lf 3342667) (lf 3342667))) (node (node (lf 1319071) (lf 8855355988668131672116) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 2105394) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132188794928) (lf 13288718350) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 6420169578360718196752) (lf 129749620506674) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 130304007577771) (lf 9150566961834990714964) (lf 130304007577771) (lf 130304007577771)) (node (lf 8191291231262545068174) (lf 639585917232857096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372081034554964132026) (lf 1126007667169984532) (lf 9372081034554964132026) (lf 9372081034554964132026)) (node (lf 7822176175558769311768) (lf 2015314) (lf 7822176175558769311768) (lf 7822176175558769311768)))) (node (node (node (lf 112161729937549) (lf 9371927857734559154200) (lf 112161729937549) (lf 112161729937549)) (node (lf 1515577) (lf 108862456840206) (lf 1515577) (lf 1515577)) (node (lf 138003676356811) (lf 76967290503180) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490079) (lf 108862657413156) (lf 3490079) (lf 3490079))) (node (node (lf 1253401) (lf 7896107275837910876200) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 909817295487451172) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1062927584632930318) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 909820588183666730) (lf 3318163) (lf 3318163))) (node (node (lf 125356406538405) (lf 8043744286519220420662) (lf 125356406538405) (lf 125356406538405)) (node (lf 120410416455883) (lf 111063963017290) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905641320661) (lf 111055640641556) (lf 136905641320661) (lf 136905641320661)) (node (lf 9297996761853464100880) (lf 1126008771648110660) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 8707709974640019669132) (lf 9298276037806919712880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399313) (lf 74770146312200) (lf 14027399313) (lf 14027399313)) (node (lf 9445872513899808129212) (lf 15838576660) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 7379481339386699038744)))) (node (node (node (node (lf 1006706695) (lf 7822239225953552613400) (lf 1006706695) (lf 1006706695)) (node (lf 3288703017) (lf 909815644542287880) (lf 3288703017) (lf 3288703017)) (node (lf 120960776315076) (lf 93467615510536) (lf 120960776315076) (lf 120960776315076)) (node (lf 3187075) (lf 1062942977795899414) (lf 3187075) (lf 3187075))) (node (node (lf 95668115996815) (lf 7896026204447548293148) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924949035) (lf 141300398063636) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353237) (lf 765703205513674764) (lf 16980353237) (lf 16980353237)) (node (lf 3195187) (lf 1107996570014007332) (lf 3195187) (lf 3195187))) (node (node (lf 1532063) (lf 7527172396562072010796) (lf 1532063) (lf 1532063)) (node (lf 2105529) (lf 137450094862458) (lf 2105529) (lf 2105529)) (node (lf 16846266603) (lf 765703205647892494) (lf 16846266603) (lf 16846266603)) (node (lf 3342709) (lf 111062083518506) (lf 3342709) (lf 3342709))) (node (node (lf 1400875) (lf 9372026955618059157562) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1318994) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905775538359) (lf 129753513033748) (lf 136905775538359) (lf 136905775538359)) (node (lf 7526974227183351070744) (lf 1126010970805583946) (lf 7526974227183351070744) (lf 7526974227183351070744)))) (node (node (node (lf 92369178460297) (lf 7896107267041817853976) (lf 92369178460297) (lf 92369178460297)) (node (lf 168229171806259) (lf 141298385387532) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401685) (lf 108860778627080) (lf 5973401685) (lf 5973401685)) (node (lf 3211529) (lf 13288226838) (lf 3211529) (lf 3211529))) (node (node (lf 114908697043081) (lf 7527091324072197799966) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 17248993300) (lf 8389107765) (lf 8389107765)) (node (lf 14967070935) (lf 1062926485121548300) (lf 14967070935) (lf 14967070935)) (node (lf 3473729) (lf 135251340083242) (lf 3473729) (lf 3473729))) (node (node (lf 52228882882575) (lf 7600878309163263246382) (lf 52228882882575) (lf 52228882882575)) (node (lf 125358017413317) (lf 1157559256062263338) (lf 125358017413317) (lf 125358017413317)) (node (lf 132507057823949) (lf 1098956382189010958) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473791) (lf 1126007667169984562) (lf 3473791) (lf 3473791))) (node (node (lf 24741897609229) (lf 8855401037858544992332) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 141304023400570) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056315) (lf 5503336468) (lf 2056315) (lf 2056315)) (node (lf 8855148807692109463576) (lf 1062960569982271562) (lf 8855148807692109463576) (lf 8855148807692109463576)))) (node (node (node (lf 42333143965709) (lf 9371873814539030609944) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152768102564) (lf 135250735890444) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711884953) (lf 16509894664) (lf 16711884953) (lf 16711884953)) (node (lf 3326229) (lf 108862792564772) (lf 3326229) (lf 3326229))) (node (node (lf 47830836387863) (lf 9298275992726942973982) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341791) (lf 1318934) (lf 4228341791) (lf 4228341791)) (node (lf 1810649) (lf 9395912716) (lf 1810649) (lf 1810649)) (node (lf 3162451) (lf 111061815148618) (lf 3162451) (lf 3162451))) (node (node (lf 1351717) (lf 8855392017465150701620) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 137449758998578) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153054011597390000) (lf 9530130446) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 7526983229984559317008) (lf 15838576690) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 103915460059277) (lf 9298276022413756923988) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448841) (lf 78074452492296) (lf 5436448841) (lf 5436448841)) (node (lf 68727732084845) (lf 1622036) (lf 68727732084845) (lf 68727732084845)) (node (lf 9150341748868272947224) (lf 137454792163436) (lf 9150341748868272947224) (lf 9150341748868272947224)))) (node (node (node (lf 1171471) (lf 9372062965723380514840) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 1157554856136638478) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051466) (lf 882782497342128140) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227941) (lf 891820489365291044) (lf 3227941) (lf 3227941))) (node (node (lf 31337759285257) (lf 9371864816135868874792) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325167) (lf 11007172644) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1125977980355641358) (lf 15906676901) (lf 15906676901)) (node (lf 3473761) (lf 891820489767944234) (lf 3473761) (lf 3473761))) (node (node (lf 11678318759) (lf 9298140897932261146678) (lf 11678318759) (lf 11678318759)) (node (lf 119860593524939) (lf 2105542) (lf 119860593524939) (lf 119860593524939)) (node (lf 134706483601589) (lf 16508960788) (lf 134706483601589) (lf 134706483601589)) (node (lf 8855419019271705673744) (lf 9224281871739832057924) (lf 8855419019271705673744) (lf 8855419019271705673744))) (node (node (lf 97318524510375) (lf 88520216551438) (lf 97318524510375) (lf 97318524510375)) (node (lf 185823237144659) (lf 747687707224080392) (lf 185823237144659) (lf 185823237144659)) (node (lf 14093889002893577273406) (lf 16778215444) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 8043564126041450856472))))) (node (node (node (node (node (lf 141837671120900) (lf 7379508360984463310872) (lf 141837671120900) (lf 141837671120900)) (node (lf 105015105904783) (lf 725156514947497992) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132995625029) (lf 765703205245239304) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153061708849987774) (lf 11006148630) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 43433863553039) (lf 7895918118056491204636) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 1125988427059118094) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 9395404812) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 909835987386449956) (lf 3195179) (lf 3195179))) (node (node (lf 101165808427144) (lf 9298239969427482083368) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564861) (lf 1157562554194542628) (lf 1564861) (lf 1564861)) (node (lf 991345) (lf 9529638926) (lf 991345) (lf 991345)) (node (lf 3178861) (lf 9002893906963499352106) (lf 3178861) (lf 3178861))) (node (node (lf 2751766537) (lf 9298059835337991585850) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921925) (lf 111061479604298) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905641074869) (lf 108862657298452) (lf 136905641074869) (lf 136905641074869)) (node (lf 9372026932528314974224) (lf 129755526299716) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 13745036271621) (lf 9297978751853001097240) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879702673) (lf 1157559253780561928) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1062924286098292744) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 5503336470) (lf 3293443) (lf 3293443))) (node (node (lf 9346855575561) (lf 6862945487022662680606) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325099) (lf 17247649812) (lf 12819325099) (lf 12819325099)) (node (lf 1826911) (lf 11141218316) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 129753378816036) (lf 3391797) (lf 3391797))) (node (node (lf 10478020867438799912972) (lf 9298077842039919706156) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1613893) (lf 1157532867782803498) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 7453250295785603809294) (lf 15772246187) (lf 15772246187)) (node (lf 3187075) (lf 129753781469226) (lf 3187075) (lf 3187075))) (node (node (lf 1342104577880973322) (lf 9298077857433082495048) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 112713566560397) (lf 17248993362) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144050661371822262) (lf 93461844148244) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 6346391613663047041048) (lf 137452242026578) (lf 6346391613663047041048) (lf 6346391613663047041048)))) (node (node (node (lf 2885787659) (lf 9371846792941266337816) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 882794047046451212) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 1126008767621578760) (lf 5973286937) (lf 5973286937)) (node (lf 3211535) (lf 111056177938454) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252833928) (lf 8855355976573503766558) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 17248337942) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 8707745985290935238668) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 134151559610418) (lf 3260741) (lf 3260741))) (node (node (lf 14966841503) (lf 9372026949020989390894) (lf 14966841503) (lf 14966841503)) (node (lf 13826064583) (lf 13288874034) (lf 13826064583) (lf 13826064583)) (node (lf 9298240007368016167116) (lf 882783597793673230) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 6346364587667236257808) (lf 134153707094066) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 59927477723173) (lf 9372026965513663807564) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300559) (lf 747674513084350472) (lf 114912858300559) (lf 114912858300559)) (node (lf 1702429936701104186) (lf 108864805044244) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 6420223625954293252120) (lf 9003074068540780544074) (lf 6420223625954293252120) (lf 6420223625954293252120)))) (node (node (node (lf 81000834017453136196747268) (lf 8855401009271242670104) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638307680279) (lf 88520215674894) (lf 34638307680279) (lf 34638307680279)) (node (lf 67626341195851) (lf 639588116256112652) (lf 67626341195851) (lf 67626341195851)) (node (lf 3490073) (lf 765702099962249252) (lf 3490073) (lf 3490073))) (node (node (lf 47830836371463) (lf 7379535391378320605224) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228243487) (lf 91270472278052) (lf 4228243487) (lf 4228243487)) (node (lf 2105561) (lf 16509927436) (lf 2105561) (lf 2105561)) (node (lf 3342675) (lf 15839051884) (lf 3342675) (lf 3342675))) (node (node (lf 99517413531813) (lf 9298140896832749518900) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 141300398178372) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007157) (lf 16509943822) (lf 2007157) (lf 2007157)) (node (lf 7527046280379342618640) (lf 135256305729586) (lf 7527046280379342618640) (lf 7527046280379342618640))) (node (node (lf 103915460010125) (lf 9298276023513268551766) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 74770146295816) (lf 14027448521) (lf 14027448521)) (node (lf 114852675792889672121417788) (lf 1062960569982205972) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7527046284777389129752)))) (node (node (node (node (lf 4630585349) (lf 8855247886883911794712) (lf 4630585349) (lf 4630585349)) (node (lf 792729753094504590) (lf 141296371138568) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 51132995510293) (lf 1062940780652232712) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056889) (lf 1359894) (lf 1056889) (lf 1056889))) (node (node (lf 81604190059559036492267526) (lf 7527046286976412385308) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416524441) (lf 141298250317844) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 9395421196) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 1098987171736354852) (lf 3326251) (lf 3326251))) (node (node (lf 972878685320454280) (lf 7527055302971760164908) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 141300801519690) (lf 2105535) (lf 2105535)) (node (lf 991273) (lf 7231862345302922264590) (lf 991273) (lf 991273)) (node (lf 3375473) (lf 108863060328490) (lf 3375473) (lf 3375473))) (node (node (lf 97318121824393) (lf 9298077849736501100602) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 1098989370558283850) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298276040563618513108) (lf 11006148628) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 6198808653873847435288) (lf 137452107808836) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 40133852274697) (lf 7896044216647034552344) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686381) (lf 88520081440780) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 891820487486242824) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 137447141163030) (lf 3416479) (lf 3416479))) (node (node (lf 44531361898505) (lf 6715398556030482104350) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 1056788) (lf 1548349) (lf 1548349)) (node (lf 6376087583) (lf 891806194103304204) (lf 6376087583) (lf 6376087583)) (node (lf 3359035) (lf 137449960325156) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736230924) (lf 9298239971626505338924) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459208065542299652) (lf 93469293559850) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 68727060930605) (lf 1107978976351305742) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391869) (lf 108864805044274) (lf 3391869) (lf 3391869))) (node (node (lf 102266259734699) (lf 9298239987019668127816) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724033677) (lf 17248911468) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 93463991631892) (lf 2039929) (lf 2039929)) (node (lf 6862900447727854010392) (lf 1126029662503256172) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 5033517067) (lf 9150503878454858579992) (lf 5033517067) (lf 5033517067)) (node (lf 93091568025198314593337380) (lf 909815644810723340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885015) (lf 9224281838754483224584) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 15838576662) (lf 3440913) (lf 3440913))) (node (node (lf 46732801187861) (lf 8043744273325080887326) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 107762944606230) (lf 12685058205) (lf 12685058205)) (node (lf 1056861) (lf 1062958373106712588) (lf 1056861) (lf 1056861)) (node (lf 3244363) (lf 13154697284) (lf 3244363) (lf 3244363))) (node (node (lf 270365) (lf 8855337974269622157364) (lf 270365) (lf 270365)) (node (lf 4899512329) (lf 17247649842) (lf 4899512329) (lf 4899512329)) (node (lf 9298226494919463764140) (lf 909835985910054926) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 7895891089861657165840) (lf 1062960569982206002) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 90673421238059478307602444) (lf 9372026966613175435342) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439694991) (lf 7453115184498247565320) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372081034555501134042) (lf 13153894420) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 7379454317788934766616) (lf 15838576722) (lf 7379454317788934766616) (lf 7379454317788934766616)))) (node (node (node (lf 112711552966797) (lf 8855419023669752184856) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465954168998) (lf 88520215904270) (lf 104465954168998) (lf 104465954168998)) (node (lf 138003542139083) (lf 639588118403596300) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473693) (lf 8707628904894762926116) (lf 3473693) (lf 3473693))) (node (node (lf 10256777031044749778950) (lf 9297996775047603634216) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325103) (lf 90170758414372) (lf 12819325103) (lf 12819325103)) (node (lf 9445732885817342951584) (lf 882783596853755918) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490135) (lf 16778575994) (lf 3490135) (lf 3490135))) (node (node (lf 98967590600869) (lf 9297996782744185028662) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486230763086635018) (lf 1157559257807093828) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727329169461) (lf 11140251668) (lf 68727329169461) (lf 68727329169461)) (node (lf 7527055287578597376016) (lf 13289160772) (lf 7527055287578597376016) (lf 7527055287578597376016))) (node (node (lf 8707709976289488486564) (lf 9372026973210245202010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948557) (lf 1062924286098046984) (lf 16174948557) (lf 16174948557)) (node (lf 139105067245757) (lf 129749620506644) (lf 139105067245757) (lf 139105067245757)) (lf 6641611576436974796824)))) (node (node (node (node (lf 2483200005) (lf 7379517368183718068248) (lf 2483200005) (lf 2483200005)) (node (lf 3288719405) (lf 88519813251080) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771141) (lf 7231889363602151653384) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105593) (lf 93461844148246) (lf 2105593) (lf 2105593))) (node (node (lf 113810124972175) (lf 7822230220953321111580) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638576115755) (lf 10804936724) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353243) (lf 738667310205927436) (lf 16980353243) (lf 16980353243)) (node (lf 3506477) (lf 8707773020082839044132) (lf 3506477) (lf 3506477))) (node (node (lf 1532061) (lf 8043618180232095678508) (lf 1532061) (lf 1532061)) (node (lf 2105533) (lf 141303620092020) (lf 2105533) (lf 2105533)) (node (lf 7583899689) (lf 90169483231246) (lf 7583899689) (lf 7583899689)) (node (lf 3178869) (lf 135253219164202) (lf 3178869) (lf 3178869))) (node (node (lf 828755251310133384) (lf 9298140900131284402234) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 1126010968322555978) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298262528114529304756) (lf 13288914964) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 6715317487938654404632) (lf 13557612618) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 79791760605869319544422404) (lf 7527172385566955733016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32439284441139) (lf 738678858970333196) (lf 32439284441139) (lf 32439284441139)) (node (lf 135254427492550) (lf 1107993269600026632) (lf 135254427492550) (lf 135254427492550)) (node (lf 3547567) (lf 135253084110870) (lf 3547567) (lf 3547567))) (node (node (lf 82209907429036952849055752) (lf 7822230222052832739358) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 134149076582420) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 108861046800396) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 1062942981688754218) (lf 3375425) (lf 3375425))) (node (node (lf 990895282853224588) (lf 8043591159733843034158) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840344261) (lf 11409825834) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441600868396) (lf 78070828908558) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3359103) (lf 13153894450) (lf 3359103) (lf 3359103))) (node (node (lf 1417261) (lf 8855392030659290234956) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 17249026170) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775554745) (lf 107756703334420) (lf 136905775554745) (lf 136905775554745)) (node (lf 7822131139562495524888) (lf 135256306401396) (lf 7822131139562495524888) (lf 7822131139562495524888)))) (node (node (node (lf 24740957888523) (lf 8043708241229526974488) (lf 24740957888523) (lf 24740957888523)) (node (lf 103366442524836) (lf 10805673996) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564368537) (lf 129751499767816) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 2015254) (lf 3195157) (lf 3195157))) (node (node (lf 10182981059645553156100) (lf 9371909846634584522782) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091037) (lf 17247649814) (lf 16980091037) (lf 16980091037)) (node (lf 1827025) (lf 909804096046317580) (lf 1827025) (lf 1827025)) (node (lf 3391821) (lf 1622182) (lf 3391821) (lf 3391821))) (node (node (lf 1319069) (lf 9371864822732938641460) (lf 1319069) (lf 1319069)) (node (lf 114912455614601) (lf 134151224066098) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753663525072) (lf 1098987170259959822) (lf 140753663525072) (lf 140753663525072)) (node (lf 7600761199080276983824) (lf 671794) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 103915460059301) (lf 9150666041026793046100) (lf 103915460059301) (lf 103915460059301)) (node (lf 999913480378728590) (lf 7231763262812585050120) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298289549712696230074) (lf 111063962566676) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 7895963151853741735960) (lf 16778215506) (lf 7895963151853741735960) (lf 7895963151853741735960)))) (node (node (node (lf 918828892453732493) (lf 9150666008041444212760) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655861) (lf 909815644944941070) (lf 3825655861) (lf 3825655861)) (node (lf 14967070923) (lf 738667307118788620) (lf 14967070923) (lf 14967070923)) (node (lf 3522847) (lf 909817289648783396) (lf 3522847) (lf 3522847))) (node (node (lf 13745439023113) (lf 9150485872852442087464) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 90170758676516) (lf 12819292319) (lf 12819292319)) (node (lf 16242262244) (lf 9529622542) (lf 16242262244) (lf 16242262244)) (node (lf 3375457) (lf 93463991697450) (lf 3375457) (lf 3375457))) (node (node (lf 125356406571173) (lf 8855401025763917086774) (lf 125356406571173) (lf 125356406571173)) (node (lf 129207314784459) (lf 13288874066) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905641320629) (lf 129749620015124) (lf 136905641320629) (lf 136905641320629)) (node (lf 9371783738148436525072) (lf 909834882371895364) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 8707709976289488437388) (lf 9372063014101892137072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 108860778135560) (lf 16174948497) (lf 16174948497)) (node (lf 1720445434923532382) (lf 1099008059235991572) (lf 1720445434923532382) (lf 1720445434923532382)) (lf 7600842268271616311320)))) (node (node (node (node (lf 1543577607) (lf 7896026202248525037592) (lf 1543577607) (lf 1543577607)) (node (lf 3288702993) (lf 88519813513224) (lf 3288702993) (lf 3288702993)) (node (lf 134155184308437) (lf 882780298319118344) (lf 134155184308437) (lf 134155184308437)) (node (lf 3195139) (lf 11408850966) (lf 3195139) (lf 3195139))) (node (node (lf 113260302041231) (lf 9371864809538799108124) (lf 113260302041231) (lf 113260302041231)) (node (lf 11585104751533025091634) (lf 13288874004) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832803997) (lf 108862792368140) (lf 14832803997) (lf 14832803997)) (node (lf 3227955) (lf 1062939679261343780) (lf 3227955) (lf 3227955))) (node (node (lf 1794207) (lf 8855337969871575646252) (lf 1794207) (lf 1794207)) (node (lf 1450145) (lf 141304022745210) (lf 1450145) (lf 1450145)) (node (lf 15906726091) (lf 91268995235854) (lf 15906726091) (lf 15906726091)) (node (lf 3252619) (lf 1107996570416660522) (lf 3252619) (lf 3252619))) (node (node (lf 32438613270539) (lf 9298276008120105762874) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912724082885) (lf 2105426) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204444672183) (lf 1359892) (lf 140204444672183) (lf 140204444672183)) (node (lf 7600761203478323494936) (lf 129755660517458) (lf 7600761203478323494936) (lf 7600761203478323494936)))) (node (node (node (lf 109961364504713) (lf 8043681219631762702360) (lf 109961364504713) (lf 109961364504713)) (node (lf 1482805) (lf 765700456734605324) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1062958372838277128) (lf 8120901719) (lf 8120901719)) (node (lf 3260681) (lf 129755660517398) (lf 3260681) (lf 3260681))) (node (node (lf 6493974569610265067656) (lf 8855256897381701435422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094009373) (lf 137449758998548) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 9395650572) (lf 14967070927) (lf 14967070927)) (node (lf 3506497) (lf 1125993376472055850) (lf 3506497) (lf 3506497))) (node (node (lf 10551960982613844549654) (lf 9150566940944269787182) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 125358554284229) (lf 135251340042282) (lf 125358554284229) (lf 125358554284229)) (node (lf 132507057823917) (lf 135249460084750) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506559) (lf 111063962566706) (lf 3506559) (lf 3506559))) (node (node (lf 59926403964965) (lf 9298122895628379537484) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132620) (lf 5239505895649074839560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69827377979483) (lf 129749620244500) (lf 69827377979483) (lf 69827377979483)) (node (lf 9150296712871999160344) (lf 13556662346) (lf 9150296712871999160344) (lf 9150296712871999160344)))) (node (node (node (lf 42334217707533) (lf 7896161310237346398232) (lf 42334217707533) (lf 42334217707533)) (node (lf 134153036538020) (lf 141303754096652) (lf 134153036538020) (lf 134153036538020)) (node (lf 1794139) (lf 137448081276936) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 91270471630884) (lf 3211543) (lf 3211543))) (node (node (lf 30238247673863) (lf 9297933724652820332584) (lf 30238247673863) (lf 30238247673863)) (node (lf 8523341883) (lf 1056790) (lf 8523341883) (lf 8523341883)) (node (lf 1810641) (lf 1098955282677645324) (lf 1810641) (lf 1810641)) (node (lf 3195219) (lf 13557350474) (lf 3195219) (lf 3195219))) (node (node (lf 10773132750418941878276) (lf 9298113875234985246772) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 972891882211819716) (lf 141304022384690) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577896691) (lf 1098956382189273102) (lf 16577896691) (lf 16577896691)) (node (lf 7600770206279531741200) (lf 1099008059235991602) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 130304812884139) (lf 9372062998708729348180) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436448785) (lf 1107963582785634312) (lf 5436448785) (lf 5436448785)) (node (lf 68727329366109) (lf 134153707094036) (lf 68727329366109) (lf 68727329366109)) (node (lf 9297915701458217795608) (lf 137455329034356) (lf 9297915701458217795608) (lf 9297915701458217795608)))) (node (node (node (lf 17043571204107) (lf 6346391615862070296604) (lf 17043571204107) (lf 17043571204107)) (node (lf 8120639513) (lf 10805690382) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 108861046554636) (lf 1810525) (lf 1810525)) (node (lf 3260709) (lf 7453367401470543560740) (lf 3260709) (lf 3260709))) (node (node (lf 48929945329673) (lf 9298113868637915480104) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325151) (lf 17248321572) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 78068681195534) (lf 16443547845) (lf 16443547845)) (node (lf 3490145) (lf 7453367404769078444074) (lf 3490145) (lf 3490145))) (node (node (lf 12215189671) (lf 9372026953419035902006) (lf 12215189671) (lf 12215189671)) (node (lf 128656686547147) (lf 134153707462772) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104933028069) (lf 137447140933652) (lf 139104933028069) (lf 139104933028069)) (node (lf 9150566924451595370512) (lf 1062957271447388228) (lf 9150566924451595370512) (lf 9150566924451595370512))) (node (node (lf 97318524510351) (lf 2105377) (lf 97318524510351) (lf 97318524510351)) (node (lf 185823505580115) (lf 738665109035188232) (lf 185823505580115) (lf 185823505580115)) (node (lf 1720445434923302974) (lf 1126034055449444372) (lf 1720445434923302974) (lf 1720445434923302974)) (lf 9150368770466037219352))))))
set_option maxRecDepth 524288 in
private def p30347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f42df90a90fbd419e03e81550612052426684cb098e135c26a815305120a0c84f811d20a90a7e088829e9917416c3f246af893e128c099833b18f90bc66c98c8b05bf059c03a429f85be0bfc17d82f705e20c3c16c909502aa00ac0138029015a054c005800920ce1f3c3c787e10f9a1f2c3e3860b056a021c09387d30cd219ac26583e70c7218bc35786b9060a09ec13287dd053e11642e285c109de1f6424b87dea0ef1e6c423882b102e182c15a81270cd219ac31c862f0d5e1ae4182827b04ca210c14f85bd0b8a170441f88450b06125c2f9506f8abe169a833c2df05f60bdc1858794a0ab4294423502586a60f52418c37500e631dc63e816906811e560119052899f09dc26742df822201f40aa8149099a131c26084d909a6129c84a8027005202bc0a9800b001e00243ca82df0f1e1f843ec87d70c16121420981290faa19a433586390c5e1bc437c84d1205e10fc23587dd0b7a17142df85870f9a1f7c16285f285bf01f40aa8149099a132c26384d709aa4254015802700460b7c305909f108d0b7e03e815502921e5426684c1094e4254015802702a6002c004802310620b7c011807d02aa052426584c709ae135484f487d8a420efa2bbc5bb0b7215dc2d642df8f3620fc423882b090a0b7c2e281290bf64204334483180fa05540a484cb098e136426b84d5058a0c9411288309067158c2d2479580fa05540a484cd098e130425390950056009c01480ad015e054c005800f0012003401190a7106a1e543e4878f0fba1f643eb82bb21551e56013909500fa05540a484cd00460034004800f001602bc05680290056429c41a84c7098213642538153014a04744198794906b182c307887c906701f40aa81490996131c26b84d5212a00ac0138023214620c684f90768f330a7411e479590224154157879505aa1e641268829104a1e5c41382df20dd1e663cc8831102a20d4419827d05ca4092408c07120ce31da3cac80d0f2a202c40890ab890a049c21f90968e0718dc38150a780fa05540a484cd098e130426c84d3094e054c85387c90f1e1f843ec87d70576049c30584850cd219ac20986390c5e1f5437886f9205e11ac2de85c50b7e1f343ef82cb215316042f950a780fa05540a484cd0996131c26b84d502a6047484f9077108e428c852c60b2141428e0bc826ea143205c403824d1055427e1a58360a12b055403e8023212a0c240a484d5021142760bf820aa13718c439150998252425e268866b0e621be284ac155020d104e2408412a0934124093509388fe126424f87bb0f6e104e2548412a1230cd403a424d85b60932839c60f04a241cc3534413887a0fe42688413211f1be439886e88dff18d437f84d0a11b0bbc3d782d905ea0bf43d687c30e4b182c1264697890e14c434b46938c2a185c30c87c10f7e1ef424482c10ad2110c2978415039e1bac3928692a11708ac82d508982ee140c2808dd0a10f0cd46c284250a0205da36dc48d0a661a5e0e7839d0d2e1c0436d5085860a409c841c6b721031ce439b465f8e52197a83fc6090c26185430b87c30f821efc174907d857a09f483cc56b20f141de3fa8087107109361588277046e0c1483b824ca0f71cc4353507984a20c1483bc6a70e621ae283ac60f082a1ba4839c62f0e4216ca838c4590b7141be13e9024a0db13741b1506b87e61572834c51d0a9d419e0bb850318f940ae8158694a0cb14742a5506384560b340b38a37947228dc192506184560b340b381ec899f0aec267505f83de0edc6c24b05960a2c1c192505d82b240ec2738324a0b7059c0cd46a9825e094433687250d5141662b184f6a0af059c1668258899f08dc16d84cf049941561158324a0a706040cc505189fa140c1dd504f82b2041a826c33506c5412e28e84f6914f229c14787aea09319c418286350d7d23e63ef810d11f1411e0aa81590f4941165918b21064922c6458810d0f51410e386868a952b2a4c54a8324a083000c81fc36f1feb3fd40d2503d89f613da086c15908b6043281dc159021940e636786e0a06f149427b50358a4e13da819c71f0c9140c62938382a05f10ac21484d0a05b1ce4357502b8e2619ba814c38506e117fe30584b50bfd409e30585fea04b18342488305025e1ae4811c7310cd514de30686110a6d1cae37087078e3e1caa376c1d900e11b9639c86ec8d0b0ffc314c6e50ae618a438d461d8d0a1874383853a899f1a9c354862f0c621ae43368305099e04ba331c70d0cc523b62758323064201b406148e78c32185c47688e70a2623aa310c621000d1a3e7fa81a68c5b18b434750218d1a189e00386290c4d191e39486468d9f1c7c36746c38d861c9c34d501f80361a2634481610c4619f2341c62d0d05402e30c8615201540761d38340a03719e434250199fe21b72806c6190c2a40327f6c0071fda059232ac7270ca9405e2b58569202b08ec809d00707fd404637a86e4a01f1c34371500d83b61522805c3a50a8d4026200823d200f1b9437a86a2a00b033455c50038d3619e63938678a003091c11d4fff8e1a1a827fec371000e1b3c38f86209ff7013c1b84ff9803605827fbcff3065d3fd634686d38dea1b4a7f9c6cd1fe31c9c3614fef800e3fb633c87270c353fae0df8afe9fd3005c0b24fe78e3e1a227f2c321063a05e40c94fe389d6139c1afc34306bd) (ReplayFast.packedGroup 6 0x1fec27f80e90fbe13043fe859f1006182c20987f90b0223cc400446b80460034007800b015e02b4013802b0252049c083815300fa1eac25381f9044a423482087ad08d61efc22c88b088d7049c0ab8129004e02b40a9800b001a000c000860f04fa093423587af01260b2432483250c46185433087c101de0af42b5843f20e5410611285ff82f2084a235c27d0c1e055c12687af05920c9430986150f861f0417282bd08d617fa458c1570c2e16ec192819b0a020b4c0bb44a782a601f484188b1094e23de226845908a61ee43df87b70c1e1e3e20981190f75129e3d5907f07ce055c14587b90f1e23dc3df860f094d23de1f385bb06c616e42b384ff0b3e1f7c3e187bb0c1612b417484130f6e16043e088f3857a120c2df888b8bf617943cdc7370e721cb23c7c7ab0f5a1e3c3df860f049a045c3d7478f8b76159c8298181045642240cb44a7894e424c27744a784fa183c25384bf09921eec3e182e90f1e1e4c3d7848585621714242479382ae0b2417683248f1f0ba413e860f04561e9c14fc2b921090a2e1f3829e820f055c0834127825200ac0138029015a054c0058009024e09d43c787930f9e22a4445828b052604ec47088f311ed1e4e13a8289051e0a4440387b10f364104421478f824e0c6418482750252009c01480ad02a601f4005800900461e4c82f87a50f1e020c09d80850f8e1f4c8319049056a0aec15f87cd0f921f1414081a92139418e1f3831d063218442ad87daa0bf0c6c3cfc45b02111e4e093831d06360c6418482750252009c056815300fa002c0078009001a0a24141828f05221e4c82f8c7d18ee140c0c58177041606a4091879f2149417e147828305120c7418d8153014a01f4038807320be1bb40d48d850246429419b879f810a1f7c3cf505f86320c44184820b0316417a3c9c15309821e4c04182e10f1a1eac47987be8f271ea43c987ef0ffe410609d88f38576183c82444cf810e02143d44127825200ac0138029015e054c00580090046049c26787cf1152222c81d813d0876115c22e88f311ee122c3079098899f049c0948027005202b40a980a500fa002c0078009001a008c08687a5010602143e387d3099e28cc63e8c77145e140c0ba81730fbe0b34111812314630bbc19244cf804604343d287d307ce01cc26787c914620c3418782ef05ea048c3e584bf092a03a4277844d0fad28c603882cd0446002c006902f0dda08423cac56109ed133e3c7800b001200343ca82ef05ea1f3426787ca8f2b01c4111807320821f4a34ac22303e50a7e1a18360824f04a40158027015a054c052807d00160024006829f0f2a1ec43cd808302761fd483b8a33146231dc5178127060e1a52093c225024e418c19287e503ae0b1c1058179214141de005800d00e241dc8599024a0ef1e6c0058009001a42a483b90a3100e20ac2678816a0c7049c83187e48f2b1e5405290ad2166002c0048c86a1670c1c038816704ad42c625f84eea15b1e5414f81290056009c052800b0012003401190ad215201c45198a2f210642c41128324a163008c09490ad0f2a0034004800b014a42a40388c7702d6003c63e82c504aa048c82a8a2f146642bc1a083ed21620d4c63f50b189de0d8425e834aa15f114c20f5083a1061fda854c22b215142b63ca8129014a01f4005800f00120034856822b00e231dc0c48c78a15b42a40388a3318fa31dc517816b064a0b1409187df87ce12fc82a87df09de0dd4855c453068142a60b382cd205d429e25e84eea0d718648354a49948e2924192506789b2136c1924811866a126c1de4795853e04a401380ad02a6029403e800b001e0024006879510220c3418782ef05ea048c85280850f3e0f9c25f883100e631f463b8503068241548334831897e0f9c84a48118f2a0034004800f0016029414f8811045604a401380ad02a601f485190a7146631f463b8a2f0a060c941638123214a4154042879f07ce20c2853c027015a054c052807d00160024006807307da41dc09190a5010a427c3cfc79f101220b4267881aa14b1e343d687af099e1eaa83bc22b035208422aec6190ab91e56011800d0012003c00580a5053e2044094802b004e01f484187f707ce429c186830f0f2a31f463b90770a0642a2418c4bf10611e5603e80a502520a7c01180270056420c3fb83e700e64294052807d02520a7c011800d0012003c0058811004e00ac84187f7214e08ac1768794a14f0f9c115800b001e002400690a7146631f463b8a2f0a060c9416390a9824612fc82a883190621f7a853c3e7045601cc820d041214b048c84fc4bf212b0dd41eb5041870a06dc005800f001a0a54163902f0dda2a548209095064a2a8c1d38a9ca12b2a6c1d38aa0a107021c04288b0a0ef0bb40c08c78906320c4833c45309dd41562498495068140be5478a8d0649409617e82ef05ea41523fbc7b501061fda3f8c6b906091a5617e82ef05ea41dc82a41cb81d2206a093c225057e049c33786330d2a072c0ce82108fbf0f9c81284ee89831eb404187f0853f008c82741298056009c01480ad015e002c0078009001a008c84a829f022204a2242c5fb08d7420c182412980fa05541848149099a131c26084d3094e0c74188815320ce1e3c3f087d90fae182c242841302521f54334866b0c7218bc37886f909a240bc21f846b0fba)) (q (ReplayFast.packedGroup 6 0x3a4330881b100a2094221856d20ea0f9c30784870aee427c40c424d85220a0c14482af0566188c40f880b10d2183c1268117105d0ace14882830512202440d88590c1e093408b882c855f114c24f829105060a2418e815701d2206c402882507ce16142778821099220a42428117102909ee14882830512054c3d5827b0f590a7e14181cb00fa133c26087f7053e020c07487f50c461fea14fc1cb05061304148828902a61eac13dc7bf0c1e093408b88a68397055c147828504f6072c47180e911ea1144084427b851e055c3cf88a88397055c3cf4107824e04a40158027005202b40578153014a01f4005800f0012003401181cb020e1e943e78083027604f404287c70fa609ec14f86090c2a185c47c87dd055e11ac3ea42af8c321f6c5198a8f153a140c19a81730fa207ac2968aa8853f0a7c157828b8faa0a2c22687d7082604643ec42af859e0f9c0ab849f08a613bc09b84c30fae03a43e582f5064a088c826807484f71f2413d86090c2a185c47c907d0fb909ee3e487cf07ce0a7c13d87d5051610ec26a844d08b21f5c3ee841304fa15b43ec9075090e42543e8428b8faa0f9c2c2828b0fb2104c3eb427b8f9e114c13d429f87ce18443ed82290ab509ee3e783e702ae127c27784c30fae03a43e582f504f60c94111849f02ae421c03a813684f7127c3e782af05a60b5c3e288f90db6421c3e841cb824e055c094802b004e02b40578153014a01f4005800f00120034011810703961ec4041813b027a02143fa8839044a09ec16782b3064a0a7c17e82ef05ea10ec423882b102e03a441e844b1076120408c883e856718644208615108a0c3c5198a9d21521f9403a852f076e2aa214fc2cf044a055c19282fd05de0bd4423882b102e03a441e84c3053e210c16c883b0886120441f82b30b090b661678157093e13bc09b83e500ea059c1308d850b1a0cf214fc82b02ae0a7c41d86af09de0ace1f483e5108220dc64582b30d2d0a7e167858704b509ee1128157100e409413d83250c12185430b884520fa210a13dd025044a0b2416b88450c1a17fc85041cb80460034004800f001602bc0568027005604a4093810702ae054c052807d053e0b3c13d813b027a021416c843b09ce113422c8453093208940e5832505fa0bbc17a85ab0cc2129c436882f09020bc443244a785fa0bd42d588350aee0bc641882f08933020c0a984a685b3021409e813b02a6029403e82d90932182430a8617096a1a4c311885910b6214c235c44308d51a4e3f1861711e5198640e80e910bd12d61878a33153a42a48484499844a0b3c0ab832505fa0bbc17a84b5106a1984311885d105a216439288530886120442b8499097a13bc1f687ef109119861678157044a0c9417e82ef05ea12d441a81cb07ce1614392857710d221b4417885f10ca110c240457781d220742098820896b16ec2c385770ace160c311885b10ba20b4429860d10050b6609e808302a6029403e90830c461fec39287f9087a0b6430486150c2e20043ff846b8ad21224268908f08290b661f385850ffa104c306860f10021ffc2c185ba84f7054c052807d0cc223dc3f1827b0f6a188c23588f30f721efc30783e7044a0b3c0ab83250b0a0bf43dd85ab08261a4c3db427b8fc61eb411282d90c12184c30a86170f861f043df84b505ca09ec81387370c721adc18282c120b61e9a16cc225059e055c19282d905fa0bbc3e187af096a1e3c42a87bf0e4a1edc22187f309021eec24c90a68903182c24085c50bf713443c985fa90ab182c2dd85870ace160c3db87c110070adc2e0848911151e3e1678157044a0c9417e87c30c161f8c3dc85770b561a4c3c787b68fe712d430583ed0f661fbe24384d1204e1e4e84086f68d27374c19a82f08cc3054c052807d210623dc1f386230f7219843df860f0e4a1edc20987bb0b0a1a4c84587a68e4b0b3c0ab849f026e095c20e8167212119861f386170b76161c2c285830f6e1eec3e0860d082516160ab880288d70f9c0ab86170b7615dc2c3858506c613241a084a309dd0a7e011800d001e002c05780ad004e00ac0948127020e054c03e846b027604f4042829f0cc210ec273844d08b2114c3f781cb0fc608940ab8725103e21a442f82770c1e15b41269073105e0abc518472581d2209440e860f04fa15b420990751042121c4188818839721543f181ca8cc308943f9872507ce198431187e302ae1e4c40f88690c1e093441782c905de23cc192479381d220943c988b111e7184c2d58abc9163055c19282fd05de20a440a84851042200e24c90b08f2709f430782af05ae0c1441386b90ad618bc35382508e4b08940ab87e3103609dc39288b110b2183c126882d05920c9430a879310b51c9617e82ef10ba1c9441647f39012188c3f7c80b01d220143f1c2f52081198611286170b7622c414585b90abe0bf417a85ac853f020c0a990830fde0a7c226845908a6129e3fd87ff0ff2183c20981190ff90a7e1f38083027a04ec0a9807d094e1ffc307827d0c461fec07484c10cc20a7c30a88010f270af483c429f82ae0a7c27746618932127c3fe84130ff10a7e13e860f097e13243fe8803090a1fcc3c9822b053e1f8a324c6390e6e409a242c27d0c1e1212311c3e709860d0c1ec44a787ce020c09e813b02ae054c03e86170b760a2c2dc83630ace) (ReplayFast.packedGroup 6 0x279426784348d77186430b86150c2625ac35d850104e6164235dc6150c2618644fc861713ee15ac58b463b8c26186430a89f90c2e27dc31d896b0ad62c5c3338ac70c26186443c863b0c2e185427384e1098209cc2c884ff083909ce30c861309ce136418e830f0abe09cc21a86ba84a3276c128896a891b123426846bb93ca038c16c46ab8e721aaa333c323063a139c0854651a12e04b22c6c7010ccd04be161812e890b15ac24244998c32184c24c85130b19126630c8613093226c2319c6330ca118d62f487330c6a19c409546af8e7219ca354c4fb06811a9e0c685768d23185c30a86130abe16942d38591084e098c11f864f87fa401c11c464d87ae0d2a178c5010b210a6630c86150c260a6417889f88c47031c3c3458d8a3224222bbc50102e9126628a88fa85e314c449a42df8c32185419083170a9a13e405681ec8533186430982988537186430b861313ee242428c89b0853314b4299893084a315ac802424f8666044e1788162816f08140be403b8c2e184c4e58619138e1abc08986170c26272c30c89c704a20c8418e819b049e0a6c18b8321022607dc30980510046188c30b89cb0c32271c304803900761dec428815304420f8c05b844904fe0a64327425182260a6c3098617139618544e68619138e0c8418e89290a2614544d488fd033600e43bd8577113e01d415741138c26185c4e58619138e1abc3098617139618644e38113049f144c4d441cf883a1302089c6bd00a205743098615139a18644e3824f004600e43bd815304420f8c05b864d0c5e1a44089895702ce24a429782c1039d044e309824f0076214401c877b0c2e272c30a89cd0ad6044a127c6130c2e272c30a89cd09ce138412785670ad2107c4dd424f8d7a01440ae86170c26272c30a89cd09ce0c8c18e824f0ef6094444f807909220b0c0b3895704fa0b7c064858c85bf053c354425186461af414d86130c2a273430c89c709ce0c7403489290a5e28840878aa909322142127c6bd014a0b7c30984e706460c744ab858d0227185c30989cb04fa18544e682bd0c32271c110815302ba182422482510192227c364862f0d4e1cbc12781130d2f0c1435d82998c621c8c2d941138c2618544e686090d2e232c08981151322270414c84830bc91a5e30982dd0d2d1b2630b8613139609f430a89cd057a18644e3822102a6182435c8305022e264408882dd1195094630b86131396112413e8615139a0af430c89c707c608840a986bd00a2057430484d906460c3c12886a70c5e193433286b9016a0404182807d0276052446546bd82ba185c30989cb0c2a273430c89c709ce1384191831d062e144c28a89a911fa1a4c3bd86c902a61af40b38957057a04dc44f86e3021e21440648ab08dc709f4011803b10a21124064810504a241ec33246bd8c26185c4e58619138e144c4d4851511fa1a4c3bd829b0c2a27342708323062e24a42978a5500b61af2364c6130c2e272c30c89c70a2626a428a88fd0d261dec14d8615139a138419183170ad6255c0b389290aee1af609b889e8d2713ac19183210072031a330c4e709c2107214dc6170c26272c30c89c70c2a153414d86930cc213e405690610d5d198614d86150c32153430986171396273427384e106420c5c330856913761af40f680ad09f6106a35ec6130c2e272c30a86930c32153435e89c68cc31a4c14d86150c32153430986171396271c33086bd82ce1abe28a88fc8d2718543098617139627344ab86930ad62eca330ca5b0c2a18642a681b706420c5c0f68b01015a004c27d8b6f0a2614542f1c32f0b330bc40b0429b8c2a18642a6852b0c26185c4e589cd138e182402881eb03c2166401186230cc2255c15e827d0d262cf450085130a2a26a447e80390ef608841f180b70c9a194431786330e5e1af42f485e3060a124414d889f0d2f045c4c846938c32185c30a84f90b2213d42a346618c2a18642a681eb0c770c7418b825684c30c7418b82608c47185c30989cb0c2a273418e83170ace15ac13089568bff19ac39886648b33185430c854d03d6184c190831d033623f430c86170c26272c28a89c68b2718cc388458d821e21422c2c31d062e15462b382608a9b1544278854c8aef04940db852f00b601ec52a44cf8c2e184c2d344c18b3213cc2c944b589ce138420f44a782ce098224cc0f715b1121e08286650c5e19ac0954485857a17a2240c72108d71cc4397443b89d60c8c190806d018d104e341816485e31a04170c6f50d910b66309861713021864283897e85af0c5c18e825a85732ee459e829d16b10ace811872085632cd452a81bd15f50abe2708323062e04da14fc29d20110a2e200827b800e1b8c3868624849b03dc0e5c007006e186c094c7270c75049e1258fe8820f11a41ff40af8a220cc2056c6190c2a14842a3402b8c261324277402985c209dc18240278056009c01480ad015e054c005800f001a008c0948127020e0c740e5824d0f4a1f3c09d813d010a1f4c831828b07ce0c740ab849f08a613bc2c284c909861f643f087d701d21f2c14382810fba1f2424281170f9909360e5815300fa0a241418291053e09ec09d813d010a0934421860f022e4282126c29105060a2413a824d055e0acc3118661101621a4221856d20e60ae43f482d7056206a441742d786320c2410842af884e))) (q (q (ReplayFast.packedGroup 6 0x107446d84ff01b6037416c89e504e2168c27b851f0a4e0de41bb81f3139e027c01d8299010a29f2082c6130c2e18644fb8321061e0c5c18e905d10f209fc22484eb064604fc06387870c2a27e41618491029e139c2b480cb039e04ac317866d0cca18c408286eb005e10544d8832706c502ce309861909ce1364191830f016612ac25784a9139e236c4f28149079a10ca059c6150c2618644fc80b3133a170c1ef40b385820c5c18782ad0a4e109409f86190c26139c191831d021628cc0598878884b186430984e706460c7418b810b10f20324065896b13b6095c12d85010afa13da1efc3650c2a184c30c89f90586124430b89f70c120c7418b846d0de218e439685e50ace15ac12d896a8583117c08086150c26186427384d906460c7418785230b9e158c138843505b227940718261821621e2059c6130c2e18644fb827f089218544fc82c30922053c09f860909d60c8c190812b0cd618bc33286f9020a134401180b30c45087e16184910bca043e24085b282031854309861913f20b0c248861713ee182418e8317020218bc397810f043e14ac24285e90aa225aa10fc3df04c2184c30c813f062e0c8408781f712621384275821f077e0c8c02d81c303921e1c57680c30a4e06c41028ae884c3184c30c810f020218bc397861513f20b0c248861713ee182424285e90b0a25aa10fc10f027e18643098321062e00ec10f81f712620a640308a54843f043c080862f0e5e1854309861913f2124409f861713ee182429582df090a09844b5410f820218bc39786150c2618644fc82c30922185c4fb860909ce1384087852b0bd2159c2b4841f13b5043e08781010c5e1ba430a86130c3227e4248813f0c2e27dc27584e105820f04193833513b615a4221821f08290f7e09f8a34873b159c20f42c1820218bc33582c10c2a184c30c89f90586124416bc14f02590b0630986190076043c09f861713ee01743c386930a1e2422159c5030681087e06582b2825f140c19f410f8c261864097829b021e25ac06482b2821f043c080862f0e5e1854309861913f20b0c248813f0c1213ac27384e106460c740b3818d1262087c16b85670bd214ac14c803b077e0b0429381b1036604840858383013200fa160c1010c5e19ac30a86130c3227e41618491029e04b40e18aca843f184c30c813f09d60c8c19080c30f0e016c51e412f820218bc335848c821f040431786150c2618644fc861713ee17fc2b3856b12d6043c09782c1136104be09f86130c3213ac1908323018e1e1c30a89f90922053c080862f0cd617fc2b3861713ee15ac4b5810f025e017401d81cf13b6139c826410f8c32184c0e789db09d60c84191813f018e1e1c36b861513f2124427384e1063a087c087842510f20c9c19a803b00ba0f7c25b839c8bff186430981010c5e073c4ed84eb06420c8c09f80c70f0e1cbc335861513f20b0c248860909ce0c742f4848d021e21e4064896b043e0d8c19a803b00ba12de14c8a0902ce00b4484421f8c261864191831d09ce043c43c80c912d613ac190813f018e1e1c4d8829b043e059c02d8930891b184c30c861513f20b0c24883db829e04aa160c6130c3213ac1908323027e031c3c384e7063a043c507802f10f1073e309861909d60c84191813f018e1e1c39786e90cd618544fc82c30922053c30b89f70c1213842b484430bd214ac0e7812f082a017419383c10075073e30c861309ce0c8c18e80cb039d087e309861909d60c84191813f018e1e1c273831d141200bc0e7c10f10f1040630a86130c3227e4161814f027e185c4fb84eb09ce0c8c1908665039e25ac3338879089209fc08181010046032c06389db0f0e00b4017890913620b040ae81671262016c1b1821f064e0cd401d83df0db50b06190831d0335073e30986170c3227dc33281cf0567199c43c41cf84fa053c22480c9020104fe30a86130c3227e430b89f700a2199c43c8151089209fc160896b039e17fc0e786130c320acc46d866710f2054408b83db133a1cb408c82dd0c7227bc33984af027d0f6e30a86130c3227e430b89f7058225ac2b582bd0c12045c4ce811913de120c2e185e4839f185430986190c2e0b0415988db0cce21e418e830f01ba036c4f282d904e2168c12881cf09fe1642160c31d062e096c31d86190c260b04275829b09ce1af41b0817f0d760acc46d861713ee199c43c827f0892054430a89f90c120c74187856709fe09c42af85a50b66163c1a18723066a273c318803b096e0f6c37d848c8d7b1aec1608667063a0c5c01e82d70172095c27f82c102e6076431d8321061e08440be46bb85820a6c31d866709d6139c190831d062e0c3c1b1803d017205f416b82570a0205cc0ec82108583184c30c82b311b6199c43c831d062e095c12d81670ace24c416082d901b62b8c34bc6170c2641ba160c6150c2618644fc82c10566236c31d861713ee199c43c827f089205443048179128e0b9c10b8696839f185c30a84e709c2073c12842b38c26186430b89f70cce21e413f844902a2014430a89f90c120444451825109220b0c2b3812d056616ca128c6150c2618644fc861713ee139c270831d062e096c20f82508bff228c24880c9025e17fc080463b8c2618643338879063a0c5c563863b0d76096c139c6190c26139c26c831d061e09cc13782d901c6) (ReplayFast.packedGroup 6 0x1f3611f823a8e1b0e34205870c8f8f061c00681608f7f098c0c047b986e61ed621383c306951ec681c8ffa8f3f007c3134793a0221a023c7c347069a0cba3c3c245002e1cc2327c40d0492193a3bdc2630d1306040bf81f903061a223bcc73102ca098c33e81811fce07e40d1476f869a0f0c1a346898d12068a39cc40b0e111cde00e80a70012188432180648e6b091c398c2390e5f400c0b2472983461c9e0c181f902f909462b082508e4b08ec0d2871f847e06dc0bb4719858e07ca38bc6ff0e7d1c4e20685708e1b0064199470980321c061fe901906651bf61c9836e8deb15542c984d0825b053c096421f8c1a087a160c14f0581086e308821a8907183424146ef8506428a2fec60b0bf917de30585f68bf3182c2fc45b38c1e16ca05ac1530169040e0a881028bcb18342f245e78c1a179a2aac6110aa91ad638086ee8ceb1c0433a462b8d6a18aa352c6b50d49197635a865c8c831ad432044bb8dea12ea32dc6f50cb51b6638986d88d331c4c34c46b18e621ac237dc70d0e31196638686588df31c7c38446438e3e190a31ec7290c791bde393871689a31bf426846f38df6134235fc6f909a1186e37b84d089771bcc25d43058d7e0c12003c61b000d18ae31580068c3f187c0034141829a050235dc5230d75162e30a858a8e47185c838430382b60c0a2a8c1590aa112be16384ae88db054c23647218512415a063c15b018d03060ad80c0817f056c05f40c582b60312061c15b018505260aa81488ab718642ad45598c3215622abc6190aad04260ac81088217056408547158a3e402a2ddc6170b75181e30986068b73185c2dc46058c2618122fac6150be917ce30a85f28bff05642ff4711847a1a840d247038bb6175a360c30509a21c0c36046b78d6e0c12378c23d034e1a8682186a08dd702e403a421581720272107c20f06160852374c26304791b8e29081e10365189631280068db708140c046d78a2e239a364c2ab096f185430984b68d7b029c04846bb8c2a184c23d85630b9d1ae67f58b388cef11ec2e746738c2e184c01789f30a2a240a338c4e109b211f2329c6530c96185416c86530b8225f2336c6190c2a00bc4f685c1132519ae0d485488ccf126430c86170cca170447389990a322612332c6190c2e185433244998c2e184c01784990cce145c4da46678c2e184c24c890c8ccb27d44838519135d194e30a82d912da16fc4b7464b8b8a170c212463b80e6044404e4639809e40fa31ac4eb06ca13841df8635124518de52c81c3175d18d652c8393175d18c63b78779011a1d72317cb15031a28922c4c5790b1213da181c22d018504b60a086730e72192c33480b5060604b2311c3ed092a13ba10dc21b0aa9162e2c5849d0be504de0ab8136895f06a434a44838586179a09fc4830c1a12bc0a682b70b860b7409f85e68bff0a142a8459989f60cf215ec4d309ae0efa130c44d09860f9c2774029857a183410b8533005209842cc45e980de0b4c34a45998c1a12242b785e88b0b091c1258db88aa3114408544b78ac6174225ac33b067e13ec1df44ab840a06d2253c355033512362cc8330890f148427e900c890b0e9c03944818e2a1c04329446d84420f8c05a44258c2e185430989fb082b141c01743df8c2a185c27384e1063a0c5c20e825709810e761aa833c8647157c34884030b1d0b0624882c30c690a6e38086708533157c27b427386aa010a130c46b0d71094627f84f6839f073c0d584f6839f0c8418b850109f207da01dc6150c2600ea09fc735028218dc33b412b8c32185427c8548821f186430a84f90a421522082c02f0c2e184c4d0851511e104061eb8346805f186430984e106460c5c09f802f026e228a059c355007d00ee28e85d4805f04fc309861909d60c8c190831d062e0c3c0808105018e41743c38879005e00ec02e8a0901ee28ca017c6130c2e18644fb8321061e0c5c18e810520ba21e42758323027e031c3c380b30c2a27e4087812b0ad215ac4ed896b102226c414d802f1412016c25389308257043c309861906420c3c18b831d0202041482e8879144e03dc55c410f89d604fc05984e1077e14ac30986170c3227dc190830f062e0c74082905d10f209fc224861513f20b0c24886090ace043a082c0b30c2a184c30c89f90586124409f861713ee182427584e10cce21e4224827f020a159c095803b04a20efa095c105029e1854309861913f212441618023039e04b433388790c2e27dc224827f025603244b58101027e13ac1918321062e017403087871262030c13081f303ee059c05b827284c3184c30c861513f21244161866710f2185c4fb844904fe04142b3860904a314ac087c10f0bd1041630986190046041425a89da839f184c30c8023020a276c27384e1073a19ac31787210c26186433388790c2e27dc224827f0c1216ca095c14f090d041630986170c3227dc30a89f9058612442738323063a04aa059c6150c2618644fc82c30922185c4fb84e706460c7408280230166276c095c2610886053c13f80cb090d02ce08286190c2602cc4f781010c32184c27384e109b20c8c18e830f023e042c20e841f11b621e427f80db01ba0b644f282710866168c27b835506ee0cf2082c6190c2602cc4f78101027e13ac27384e106460c8418e8317061e031c82e878710f204144ed811f04a2)) (q (ReplayFast.packedGroup 6 0x117c2e78a59173e2d545db80150875205e5cf900916a9164e59c8a5915fe2d5400a81bd0e69104e0e78321062e0c3c20984fd0b2608440f683cd12fd164e30b8613082613cc5da85a704c6150c27e81b703c2296457f859316a9168e2b18bb48827147c30a86190a8e0eb40db81cf0c7613ac27384d906420c5c1878413042208340f683cd09ee0d1c1a58363031a05fc2d184348827147c30a86190a8e0eb42a18487082519ae1028b1488270e1452c8aff002a0cbc5aa86cb048e104a2a1cbb316fa19ac2a1855f09ce136421a834a8cd718ec335848707bd19ae0e78321061e19ac1e682108cd7150c2af8b828a87147c267c4f909ed00ee0e786190c2a184c2e7803b09e619aa10dc8170d8d073e49b81cf09f22eca0e7c1cf099e18ec10d86170c26150c5b68b39176a26042d28b9f084e10241fe86dd0cf23fc47fc8543099e18ec5b6801b0c321854190831d062e0c3c0db81bd0a9a0e141d68333081223ca49bc4cf0a3e086c27b45438436133c28f8940839f133c28f8b7d043613dc0d885430702117c0db81b5126e073c243863b16da2bfc5d9801b1302058434082e120222e7c204833111160fea267c21b0c32185427584e1099e148424384f709f613e449b83bd0a9a06dc52c8b8d16da2bfc5d98015071e26040b0868105c21dfc19949378a4207840d844cf899e24dc10d86150c262e3459c8bb716da14742e885cf052a117c49d894195fe24fe27e84f69277013c4c0893b036e407c0d2493b8036186430b86150a9a04ac1c28bb306e21b3433c8ff102c60ccc197856d0ade14244fa4939971a11a45cf4937843613ec27b851d099e2eda476c385117f100c15944cf976a2ce45c6821b099e184c30b85a5084e098c5cf8469053e2d52411c46908011f46027836e8f070dd423e47819046037445f477f88121044553473782fa09ba387c93b126e16fc49c4649808a1f422c9c0150e690b660228736843713cc30a861909ea151c10d8b8d0c762db41d68a59002a0b645aa8385176a158c2af8b9f176e2ecc21dc40906661b2c36386a5201e08f432583fe8437086c16cc26303022c5210dc3650a56186430b84e109b22ed42b1855f173e2edc23e8b55176611a449f82d908760ba410d85c1133a40244f584b107c6164c813421b85d2186430a897d13da168c1f189e1043612c4324870e8877185c309842513e615ac2b4901304710b665be8bb5173e158c5db846909c20d9426c847d0c32185427984f50a92151c30984eb0efe1e0c21d82d88eff2df427986150c3213d42a3854906ca2ed45cf8563176e11a43c08b550abe2ecc27084d908fa0e1430b85c1133a08f43bf86a311da1b4c4c983c306d51e0627084d90ac611f430a84eb0f0225f421dc43b00da168c42183bc927f185c30a8613128624fc4a0899d8b82405a4c9cb7d0c32185427984f50a92151c1a38b1502fa028401c843a932311a43d845938436164c39e4985831a05f24c0c18302fa2c524bfc51f075a0dfa4b6c04703451c56023829d0e2118ee27d8714860702e431d40ad89ce0c740c18187162e289c0be80ad06060264085803c860705f40bf86190c2a0e142a684eb06420c3c4b68b910a3e151c10884f303c20c0c30b8613063a0c3c02083430b4a09c24b6c4eb09b20d941eb40ad8306057458b817d0c3218541c2854d06420c3c1a3896d12de2e440568a5b03c208424b6c38512da2e444b7c51f06fd25b6273832709d60d8c0ae8385015a296c05c80730222027a056c6190c2a0e142a68321062e01441c781ed16de13ec056496b81860304118804292af0b4c0f9420f841e0844112817e928f0d4c19f493594e229cc27749318146027c494c227018d248e0fc87be921b0d8c26b843492130d341a449078286082405147f18bca11ac3f8490384c605fa47ed021034923ee0fc82630de11f4e00f87d291f308ac0f948f78042216247ac2cd04460c92479ca5314a20c92451c4090ae520de45186c50d9e0dbc1e1883706951a860ba8173047e06dc11c86a1034523c622b810a91cf08fc0ba48e387d20d1a46dc4c70869232e14481989163109c1a548a98032202438648a788be0ffa451c32b069a0d2441bc427106d01960e18064913f0ff4445c34d084e0d2243cc3e507ad217e1c28340903b207436a46e98dd2060242ec00f003e188242dc38d0665216631088310d9e1dba42ac23d10a73ffc312485190a2003c0058d8490a3300400c8be2909305e4344484784c61cd2422c1a50d4208ea421c35506912106039822305a607ba41ec809066520ee34682e10da60cbc3b7c76f06dd20e627f833c906f0ff437086dd0d9e3fc41b7876f065520d61a683468f631ec4200483190120cba417c01f00161892416c37320720ffa415c40d07f9207631681a28bab0d441a345d38baa13d42e9481b8f9e2f1a3cfc00d0f3d205e80784009023006c0068c0890133fc40034807837e0592401c2631003060c0bf47ff831a05ba353c6a7031a09540be817f05ea0c923fcc0f70016007c3fbc0f10cc618923fac01d0c4d1fce31386a304711fbe2ed853a85530a0c13842a5854a0aa22bbc253031615da3f4c24904711f9628181768fc70fc406242a985520c923f0c29503491f760c4817c8fb7140c3ecc3b506811f5617b81488fa7002c31347d1814e01923e7c1bf0f8d) (ReplayFast.packedGroup 6 0x194646188bb01c61eba325c3a706fd18ee298852f131d18d601d8321062e07cc31a8a5903862ce22d1c321062e00ec0f98b390c6e1d9c043890e896f186430a89a30a5e269a0fdcb7d015b02b40fd8bb6843307640b941fb83f6168c81b41fb971a164c28680ad069a186430b861309d613641878347176a0f5c2b185a700fa098c0fd86ef0a12144448241fb869a2ce40278b150692109c01d86190c2e0c8418b817d0c76142401782e90bf21cf434c81fb042e0864496878503de07cc036833d096e18ba31dc6190c2e18544a489450a5a14bc1a383c306dd178e22f85d28b2700ec5d74237870a0e7411b44998ac610d2158c2b109322bb40e18a38893306fc0e48a40882713ac26c820507ad08de5cc838d16e1073e0a782bf00c21942095d02305ad02b628486190c2e1854056850d13e902b6284802f0b7a16fc0564101884e1002056c6190c2e138426c850d08fa27aa01dc6190c2a13ac27081cf082602b41a682370256148401d8b990b26151c2a481e103520ef40808499094e199c2e086d68b2708dc209803b173202b430b86150c26139c27084fb09f22d8c5c88b89083610242c985e30a2627742df89de8bc7186430a802f0b7e27622c9c237082613ec5b184f917222e2420484e109ce106c01d84d908fa02b430c861713aa144c4e9403b882608dc0958521007606845ca448780360cca11bc487046d15be34787d0890f2df42758487082613641eb866b039d12de1a78ad10ff22a72253c34d0c2e185433285170a26242a243c83501590cb60c6817285bf092c0b142b98036178a087c7d30d1902b620981cf0c32185c30a861309d613845da812b0a42121c0d0803b015a1b8c08782b9077a151c27985a50b4e109c7f2810517322c1c5d58b7114c6006c204838f065e40641fe42b9821e159c09580ad0dc614842098bb5034200ec5be84870c32185427d8549036e04040828b9916be2c1c531824711c20124009835502ca28ac340879f15c904062438b7d0826073c27584d906420c740c9819b040a0d54080410f825602b4371852108262ed40d0803b16fa121c27584e106420c7408783bd09f613dc2af8bb90b26129c082410f839e186430b86150c26151c16f84f31772169c7f28104815b2ed430986170c3218540958521039e06a42a484f30b4a109c2a684fb021e0e140568b4f168a2d6454c877f0e1102b62098bb502562df40e781a9021e184c30b86190c2a14842a484f30b4a109c2d382630a9a13ec15c8385052a068401d8487033a08f4351869b05c219e4196863b015a2dba196c4b715f22d9c00d877f065912de804864f08d22b0215ccb4b17222e243278aa28343138426c86c908f904ae5da841309c2136409588e716aa23bc25b823717322cb45c8881d08262e2425b841317320a740e781f90c32185c30a86130572169c2d584f3084e15240db81a10d1a1a2c8088fff07fa08ec2b7856d133d0ae620981cf02f22c3a11bcbb511ce2d5447784b7039e07e4190830f120208dc15c864b020a05e4106464b84c623a45a042b991de12dc09586190c2e185430985a70b5613cc21385490a8e0e145db81050e420ae45d1899116790ae65cf86170c2a11a449789950ad6265a11bc901176a239c5aa88ef096e04ac30c86170c2a184c15c86a10b4e13cc2a48bb7053a192c3298b31046e24bc3908104925f185c30a861312ca259c4ce89688d43073c18782630dde2d545da88e711de12dc09582b9120204145a0804f0d4224bc56086130c2e1694213864f175524be25b8b070c321854190831709e615242a381b703da1cd43c383b700362a72350cb41039e07e427e86a091c3186430b831d062e0964583824712a2238428a894e92032ed44738b5511de12dc209867091df104c0e781f90c2e18543098317061e0a5415685630b9e16942d3845f084e098c8048b89166223a602786f091cf2ed420981cf0c2e184c27084d906420c5c18784f50a3a169c1068179055a2edc40ec47d020904ae20981cf0c2e18541908317061e13e42af86970b1e100c095851d041a05e4156867111dd04ae30b84f90c2a157c2c784030b221a5c20981cf03f2186427084d90256151c1c288e711d2240422f847d096e0a5440e86911696013c3478ffa903b104c40e8b889203185c30a855f0b1e100c3098317061e173c15688ef820a2eac3488b5e91d3059c7f248e78c2e18542af858f08062cc43488b2286df013c1b7481d8a3a073c0fc86190c2a184c27c85610256151c2e885cf036e06a41c2845f16623fec027881c8ce7060c473436f903a0dba082c8e9020a192c33948df8c32185446f8515125d23a630c86170c2a23a432585bf1336267c28a88ee91d31854336893b0a2a24042e088e89277185c30a89f10b82265249bc317061e0ab22c9c4fb039e186430a8521126e15240d48592926f13ec2de8413039e186430a84e109b214842a481a908fa24da056c6190c2a006c1978385015a15340db81608b27192c30a86130b2524de30a8613130626b42e089aa8c772c042438b3c8b2726242df89868a8706dc0d0441388262df221dd021034d104e31d8b6d0a86159c31d86190c2e139c2708413083614342848b9f0812275a209c5430a3e186430b86150c26104c2a68549070a0eb427984fd176a16942d3842704c6164c0d98295102e)))) (q (q (q (ReplayFast.packedGroup 6 0xc74187827116fa13642738435055d03665be811b09ce136418e830f01b205ac158d0370ac610d413882af86962c6c209818082d700ec27584e1077e06845c68a63009201a433886c903421ba40918bab16be2b0414a873d0d4608ec11e856b04c62ef434b8bb881b301a436480d9021f19c449b812281b30c8418b803b03e601a427584e1077e068408d831d02d6043c06c82b10ac207ee12d817682d700ec27584e1077e164c5c6811b072605ac5298a4506820cf4857832314bd036608d8b7d00d200ec27584e1077e1b24190831703e6164c0d086190c2e1854273831d021e0ac40b9817704b6163c20e833d073a1a4c0cc80d9013a027c0bc834303f614bc4b988c901d226fa0fdc8c712e203a44de410f89ce0c74085861509c20c5c44789270fce09fc224821f0ace15a42b5841f04b6244206cc32109d6136418783d704222a0401d84eb09c20efc2c98b8d0b4618d2034c0690c2a184c08c81170ba501a60d08b8d022e01a40db80d9009e01345a08a890cc206ba06cc6e90b2601a42978533036e06843648bab1582139c18e810b055e2df45c6811b0c32043c03588c701b22132087c1a11582139c18e810b16fa046c01d84eb09c201d41dd80b3145607ec00f800b01ee187c31e850f006d01a60d086e90d922d7c5d58ac1055e0494190831d062e0c3c195806f00d21c243908b0503b22d04087873d0d4608e42b58bb906462ef239ec59303422df45c6811b05c21f4c515839d0e1a2dc2087c1a104c62c7c0c0817f03f206340d1810f14551c8600b82450f0e0594340865b0c4e037c068470983422e34027804d16822a2404e8661840a2c7a195c1a1022e2e3430b86130cc2013c0268b41151206bc0d9820509ea0cac2d28bbc8cc31ba4273831d0d92042c0d08ac10cc22eac1578b7d0076186427584e10e120eec03580b3145603dc28387ec8cc3164c0d08b7d0236186429682370cc21fb2384c59303422df45c6811b115a1f9c06cc0d901ee22a4515839d16e11ba60d0861509ce138418e831715822eac5af8bbd06462ee412d841f0daf0924206895e8d9319ac34c46a1817200fa34cc1a1176d1a3e29282ab036519de27384e1083e2ee42b4856b112d19ae30a8613023e04742e9466792a614b44ae466181ee28aa236c2d708da18cc337465384fe112410f45d183f21ba20d0c03b175e13842de84d908fa24e45cf8bb5034217745d9832316a9068630c86170c2a0682191c11b0c2e1854191424d8016007c126410186e60f0c080834a87f71ed41fd4531914a239406e87ca87bf0b8419841a193e2141c4f6416b86420c7418b830f07be0e4c524838d07bd046e27584e70342046c0b5850306c6063458a43df80762da41c78a548657185c30984e709b20c74187843504de169a0b5c11b063a0684190819b16fa0d5401d83df0a09046e08d816b1719096633c816282d700ec5d7816b09fe2db40b5850109d6046c270803b09fe0eec1c686170c2a0964260823f065512360db8538865706840c186190c2e2bfc00d81630d020b8425b85090a1a270a12cc16b09fe19820b5c1a104b205ac275811b09c241440b4850300762ecc5d78b6d071a12342988513065514c630b8615139214bc492448d8c32185c30a89c5138615ac4aa4259863a046c01d861509c2136418b8bb504b22bfc5d78bb3091a2d545db8247173e1774234847d12cd0b7e00b82de896f006c19744a79ffe08e220dc04f1fea3fea0d0c4a7176a12345db86170c2613cc2d382630b4a109c08d8b8d09e206845cf810508d2106a253cbb5091a2edc08d84e109b224dc40e448d8c2e184c27985a704c6169421384f10c2a173c2e8845f08370a5440b432b896e247208dc11b06562ed208dc48d0ca62edc01d8baf173e139c27085030a02106c08d432b89e6185c30985a704c60cac0db8aff16aa1e1c558448d865606dc27986170c2605a457f8bb51562169c131878716a9046e30c86170c2a2db45d984090bba27644ee851511fd01de08d8076865712345b6832b167213c40d98117094e2e7c2468b6d09e6185c3098ab10cce1ce2253c03b175e0e141cb807914b112365da848d09fe2ecc281832b167213c40d8803b175e13cc30c86170c2a184c2d386531fca2edc2ee89f51266129c29889b3066e2722246c4ff1766140c57f832b167213c40d881b300762ebc27986170c262ed42d38fe50ca62edc2ee88df039229641d3812107010cae5da866b065600ec5d786190c2e18542468933125a14b44928677066e1424490467780762ebc2468b9f0cd60cac30b8619125a1854499852d16da1ce4558448d973e2df4335832b0c32123428184ff15fe2ecc33b83fd0dba19e43e385070a1a28941aa891e8cef185418e83170ad215b412c8912891b2e7c5b6848d08162ac2246cb6d173e19ac19586770a022bfc00d848d0a1a13c45b68b9f09e6184c30b85a50cd60cac01d8baf0c32247c1988fe30d8a1b1c37c900f0a720fec1c2845f06f5123600d85130a2a123233bcb6d0c32139c270841b17661024283892a865700ec5d78b9f0c32185427384e1037e2bfc281850116da106c5d984090cee0ff436e8ff10a0e14344ec8533065519de30c86170c2a277429789d68cd713cc30b86130ccf109c2d28bb48ccb1be429c4425805e14b4212465389e613c430a86130ced) (ReplayFast.packedGroup 6 0xdfa0d0c1a1098604bc225812a8d23140c1598381067a114c25f849307ce04aa33bc52706fe40c433ac3470696177e25e85de8ca7076c27e854e8c6b076410c86350ca605da338c469105919b60fc81b08cc306cc0d8817302ee18dc16286608ca70b14329466b8a4e13bc0d8866185de194e112811a8c83128c09b463b893e04da31bc177051205ca31ac1d904320a240bb463387e6156a317c18d0c31188e24d812a8c3305cc1668174884b13f429081d7062605dc16884248c2f1bb403c816f07e2063406246158b4e16b422785ba8c27132430246098c821b2a2fdc2910335154e07b80368957154c25545f985aa046a2fbc1fd046605f22f0c37f068e177e22681d48b470dcc2c9d039080101de0f080770dc5163e1d18353025515ae2938569836a154e0be81b105da0a0c275454585ee14be263814889df149c0d944eb84560b1c08d44e782b605640c6803c89c3056c0aa84d889a3134419944d9840a0272244c04b0c5511ae0db848914de011452181d903c211aa268d01907fd11ae5778b5102b6055c0268b49008a290c2428b43000601cc54b8b4d070a102c23586c50d961be434185390a16058224cc31b02b6055c18a831f061a07b482281ef009e2d241d68072891312241028b088913056c0aa809c88d7056c0ab8b4314860ccc1c2807288bb15242a582d1094217ca222c3e90452156a212c54f082b15241f7c3ef0ab5104e1f98556864b0e343e843238a460e02143c2870b750c8622785b8863b0a442dd43178b86124423590230d62179c16b81c305410c3e1d2896e86030b542a285f485d3117408540ab8cea1bfc055814085630edc19e42af83620bbc0d942a580f201cc11680c484c309ac0bf402f805e23d212fc02f0d4d097601782a483ab00bc31141a1805e09820b5c02f0fbd04ae01784ee823700bc192410f84be0c4412e4069859e096a01dc55b0aae08a40ea81b0805f01a401786bb176900be5da8593005e157c01d8bb70bba2eca01dc03b021d044e4af88130196226a087c02f0abe2eca01dc02f0abe2e7c18e831704b62d5427384e1083e185436b8ab0805f01a408d9035007600bc5d7410582ca1e4c1ff402f823613dc5db8317061e0ab4017811b0076186430b861506422d5459c829d021e17745d98591020a266448c81ef02ce143c475410580d22edc08785dd17662ce45aa829d062e0c3c156802f0c2614b4082891b122a16fc1bb8916820b185c08d86150b2201a459c8bb7053a00ec190831703de059c08283770a0e2632087cb39176e2d5414e8317061e0ab430c86170c2a266c283899e805f01a408d803b0c32185427584e7036e044c0878b5516720a7431b8173005e266c31d83a716da2c54196862f06c60d3c4c3402f80d218642978533005e262c2df83770cd9044e08d84f6821f01a429386b881f7006c089833081b306340bf406980d21a62056c1c312d901a60348acd00d2185c3098ad715162b8c2b185a701b20c8c13184270c9e2b82034c59303422e3408d86170c2a182427384e109b20c7403480ad084a0e241c8810f01f6279c0b588dd029a10d4085812b046e111407c89dd15322a9c348841e81f72e342c980ad071a0e145be811b01f60e745b640fb80d202b42c984e7063a40ec0958a2502a2185c0348619015a164c2968b8d07220e2421281a10c1203ec0b5823711b105ae335816a846f12e417585fa82d702b4034859303422df408d84e7063a08dc81d8a2b025603dc560412b8c32185c30a88770a5a21ea087c4270342043c2148bab01b22e9a087c1a1084e043c5be834b0b2602b421284b1171a0e441c9838900d2185c30a860909d6136437f84d10e7e18cc2fe830105d60ba41eb807d016a04ac296894901321e22095c6190c2e236404b8784821f281406c8a02815b1a640568427176a036630b8613106502b634c86170c26139c26c80ad01b210d42d38263025502b64ff8699007613ac27080ad077619ac034859303422df430c86170c2a184c30484e7063a0d244f188d313d2279c1aa83350aa612e4175903b13a217f44348489088a1c5a06cc4e709b21262056cb7d0c2e01a4273831d023602b41ce903b109e289407b8ab0815b01a434c80d9015a185c1908317171a139c270831d061e013c5938b31083a2a5420589b8815b2db403486170d3203645be811b021e02b44d2410f8b26186430b89c30c2a2724297834d021e0064558410f971a2df430a861310760cbc36286cf06e2117c2e987e1167103b6417866301d903665be811b09ce136418e830f056101a6364806902d6043c30b861301b2158c2d385a504c6109c095cb9f15622d54191864f17650366273831d02161054364806901b201440d0861509b20c3c21a8ba704e22d6c55e82af05ca04ac256841310d6036c46a44ad910e036c3d0441383420b0c24882d70cd242042fc412b85ca12c407480e30bfa1f043c6873b0586124409542af81b2014403486c9082a068430a82af096212b420988c101ba209a256c88101ba1e5a209c1a10586124416b8669210217da157c979113a207c327865282d7046c0b582af0657158c81b42af82d6036402880690d9210542c981a109ce138418e83170ce22eac374812315822d7c14a83231772096c20f8677081a09242f090170bbe0b5c45b84ad0cd20bac84085fc82d7)) (q (ReplayFast.packedGroup 6 0x1922aac3e50aa902d611080b485c70b8c3ba48eb802623aa0b7c28302dd057e1d2815e8c930024324456b8ad60602471c1fd0fb90b0630682c0832f147c4714195832e0c640ca4285850a042a241c49109051bbe17a86ee8fc3149c1c0477789fa1dda037c2d300dd10e627e8438863b0bfc3f042e988b20c72158c4fb05610a4e14982e88603128418049178a060cf248ac00f069e0cc2364c17f0302062c0c486c8922700fc46ac28f02151e2e16a849d0be9155626f84e507ce0cf419d84ff083d12061d3848502320e0205ac3e3016a12042aa477783d605ca314c2470c520ff23bac0db04f209a22aac2210aa91bd611083e30de9171628f83ad070116fe2e285c30b7e1dda2e2c7750b8a1e2a3b9c0dd01b61dca460d02112d9164e2c983708f8305540ac87c11182038c46a491182aa055c091490b8a4a175a482c6ab04d124061d3864b07021dfc0b5833c91ff1f7c09548f5868e0d2c1a684270f4123be4778d9108163a12477c409081a3612475c1bd02c11bfe47086fe91d3149c1bf406f80de1902473c22d018d239620b84190255238e1d283808e5f06fc39781a491c30d241f3834a91bf406c0b248dd859a095a103c55f099d07fe10381ff0235236608b807891af0e9c1be48d38d961b9c001840b10da0da419948c3848a221e0b2823b036e0a540d9486d88160ffa427c6590cfd1cae23483ff0e5617220afc30f097e0e02082c45f09c605540ad84db109e057c23e8887020a213426c8a3b00922c32082c15702aa136c0ad84ed020a01cc0388385036e126423584d90a4a1bb404f886d07860f4c1b586d1201e10042138349066e0cac58c44999716013c59b410582b6055c03884e309da055c0ad88c3118e06dc0f5849911a62bd45b081051541234e0278b2515d62a4c082c40b0209231e27684e3077621a2461c68f03c20eec039488789c6136c0af847d02b6055c276886b0d1e212c03981e10776057c43584e309b6213c23e868f1096056c0ab86ed08d606dc292845f10da01345328a69020a10341288a8290db2a8457a8105081a09445c7484b909601140268a4e909729dc0248a2c906b083404e415f9186231c46481f502be22ec443837510da0acc41a84e709d2136c27684e302b2048427781db14ae011449a8a0b14ce29ec07b8397109521b646188c71192221c1bc84e909c6107c20e84ff09ee157c4368a5c82bf230c46388c902be22ea41dc19b02fd057e46388c31192234442781f510ee221c1ba845f048a057c2018835062a0c7c354812103ee13ba41ac83b008a20d20afc00307fe405436e86e7052a19e435284ef047206dc131880102bd234618d8315063e0c3451b804514d123260ad8155112e1364452410580060412463c88706ea21a2082c2450209230e443837506f2056c0ab8b7b0efe29ac0228073147522ee517804514c9221e0ad8155013e221a452cb29008e292a443c887109e29fc022837f070a056c0ab8a5716f612141a58b6b084e1ce4556489d852a08ea443c15b02ae149c1bb889d00e607d60fa8a3f009628b2436c0451509219e0aa815912ee234406d88668ebf05540ac897b11ae036c436469980061a62342c5dd0d0907d6023804514d9022e0ad815502ae05640fa40899496011453a408182b60554044808b01021d7a43bca43095b011453741f5895a014c0fa484f909e21dc44b8b7690ef21dc0228a7890ef21dc443489d82b6055404f489b82b6056401e489782b6055443dc3cd013d21de0ab815b112e01c40db8073070a21ec43b86ed02b2000c57b8b4d1136059434082e1065e0d3401f489b848a2a9244bc84f02b6055c2428b77112e0dd4039489789da1cfa447c5dd0822092c2b9487b909e056c0ab848516c921de427815b02aa055c43b8a79165e011c43d888786360c5418f830d11e521ee0398375013d21de0258b2e90d721ac027804d14d921ae595804b14ed213e4278b868e5f000c397823a909f213c0268a7890d3056c0ab8072909f21a4435484d909e2132435cb87009e2cba434c4e11621213e0278047149d213651f8049165520ee27484db09da138c49a840b14f120d618d8315063e0c34479840b148d01de0ad83ad00ed207e00f81ca903b3fc433c8331019a058a40bc0cb07f91a9e1f586a690270a24140817e8ec313cc27a82cd05a2153a21cc1eb02ed07d63b080db0e9d07c60f8831303e905be18c8311050205d40b784fd03e5010e021803d089a0fd409544378872135421b46f3870e0e2c37947e1899a05223efc45308960d223e5c5ad0b4e10bc2dd47b589a6137c1eb47af83d2079408d41e383c6079c08d47a187fa4064198478987920f440d0812b06a60d222c5c2d10b151e16104809d05ee06023bfc3cd06fd06861a181a1067a126c09747678c66238c2ad455da0d6238c2ae473f868e0d2c2268362845308a42228633068d1cf629190588e77197436543e987d2155a390c50302e91c5e142817e8e1307640d946ff86c60d22374c3ed20da0f0236bc7ff050203620e8c1b3036a075c0e886c98406046a31ac1d90c691aee1f48445036207440ed855c8d73076c27e854a8d63140414c4635836206cc15786348d4f089c04c80c28d33102426842f38a4e0bf417981b48d2f116422a812e8cd7140c293863702ee05cc0d982c50cd51a4e29386918d22) (ReplayFast.packedGroup 6 0x3f9c39449df93be363a541c4f1150529f6010848893bf14ac19385051bba178653e847b08e211dc55684f309e237ec2f083c5025610bc2da89df0b520be617c861294fb37742788381070a0e0c29583270a0a14e45568dfb036e06fc0e48db3190e06cc157811d14f919d61ba8674951310bc1a44a8583920b62541c92711fd0d662178358923713c449387df08391dfe3bf83cd12352a0653e847b08e21814095842f13bd29f61e584f107020e8421789df0c261a3c155806f024529ee27c8f5494e710341ff4a7184922602533c3850dd5298e31389d694bf1dec3c34a5d938633da52dcfc509f23f2252cc13901dd17de2fb85588e5b24143964a5594aa13f42808fc694ab3a5c27c8e9a94a70a740d341518a321a6a068c14f02a203424acc94312b129264e88eb287bf10441ef4a47a02224da522c92b139a234c3134a419bd613e46f34a3f83b2236438448b98036102c4ea88b8947b28146484a01802a280251cc1c3034928d67368e5f1386344a519ca331d4613f47e84a338a0213e474f4a3194623a8c2818f829463140427f8e80945737cc2808d8a944f337c2808c96944b37cc27c8dee939f005c4e74a218026011c0de8fec941f283c6d740598036092c20880d700b20cca507ccf31386366a504cd5f1dc6270c7924a05802600446c24a0384963d7a500c01918ed27fe77d8d3d13863b1a4fdc6550d3527e602588a693cf102c4f349f7881610246fb49f5808a229e278883d0c560e1437388a7070127ce801823a93e3091c1228db493df31844e18c7893db36844e18cf893d73adc0e48c9c87bf0f7c4eb49e9881613c44ea892d0d9621b448c848693cf10246da47e399fa270c6d246d788f6175a30bc6ed044e076410987e30c2e1b5c4c4825a93af091c4eb49e5870a20724f1c47b0705278600b824502c502f605e83d893bf13cc2da85a4935b00344d649dd848a3fb24edc1bf0d021a34394c7291ff1276634681a493af1a0435189be8e07117c381857293ab005c495c4f10d0624aa4d1c3ad1345274e00b82450e5d274600b8245126d273e1258fec900f005c1228806939b1a8c34084f11397005c46149c983020a0c0be48fb82fe23ec0be49c7881237e2079c6470cbe024c49180f28cdb19b404849c581ea03524e1c4e109e212ae10284ab0db5270634186a5137d260e0be81810506066a332c3270a561412299c4090a650ae61a78187057114e629c82b9096e142c33245398a2214247fc89830a7126ee1c0837f13760fac08c82a4937f13c444349a589e2355405c89a51375213e00b824b081a213a4dec24901a926ee1c0811900e526d648f8d469367005c07b824b081a061c427c0d5109e0b7a46ac0b911a926c62088fd091ab1a8446a8040908302e442086ea935f005c125841101aa1cec24346658cca1b124d6c01f13573fbc3e749a9844e046a304c01b030e00de00f80f7069e24543048036934f003400b8be880eb029403a49a5874e0eb428249a3881a005c1c0845f07fe1b7432a867910392686204840b1bbd267e48a801f10111346205845b89e20e0c1bf845f070a1342085d04f0216116c020499d889610724cdc11b20ce13a421943b9877204aa4ccc69b0471265e0b286810edf0b84369876f096d26561709011113f227c1984993842206024c8c3a102560f141bf498f871a21624c6c3cb07411f8e03887e300f10a3614685ba81f70d3c0c380fa9317055c0ad807084b3060c12c4979837e1a22166c2cf059a25e418982cf059a0314038451980361462342c4690d09262616682c509dd261e0b2853b13071be433e4933823201e248fc91f12652606429823a92fb355c2048d5092f70bf42d3497980f20fc403843ab85da046a1d0c3a107550aa60c082a902f924862d485a504da181248fc91f124125c6176897090770c1c189831104e220ea1acc359069125de1eb873e92e7137c3da873e92e30bbc0c0496f8472038c06a4969823609ac4a5c19102fd22e63658330900b252c45a80dd1009202e3d588b901b6202a3d5c0e901c61eaa4b3c2fb029125960b18955894e19fa4a9c2fd0c0924ce6908d55126635724a2c1b7052a13ba4a0c6830d4a18a2499c9411ac9093e00d885b071a1b2c499824e92830c9c2828d17003625044a286cb0d8e1a0c37d894982c6143c2b849459282006c2438331070a0d341a48347084e250c36e83fc928719e437b816302ca15cc0c181b70bb605f4222854c9283091c1258cec9277091c31449338d4a24ca49cc2950dc5146633c8ff10dee058c19885190ae124de34089358d4618a649981628a67091c00d83fd0c521b7433c8ff102ca14cc24340af803619e47f880af05bd24ce0c1890304712076125881c925f049403c492d89e21b74373867912571a9446149278926126c1c048df8d96237a484c6790d36400246fc9090661108e1b483fe84b3096434d442188461374210472f853a06fc46f872e924b0eb437181e111b10eae1d5812a924333cc2088d5e923f10242058cf89233117c48c491d86fe246e33a838280ef01dc2e24919870a0e0240ec0d7024e04940db80788157054c05547898a061e222f0c5e10695185e0ec86168deb054c37a423785da09c20a6c14d046d073e24781ce8eeb006c40e41a18a06068218bc2b5062d163e1a8858e8ad315a40c04065808e))) (q (q (ReplayFast.packedGroup 6 0x36ec4df82471481116e7a7892b1bcd101e054813b89a210242058a4081531f8c0548407124a04ec010889f0c56011464c440789a23a9a09dc4d101570c9c2058d8d09f223ba054c0210fc602a4055892509f20c9c278845b152a227c1e286810e3618ac01d8045027627a448d810f1982092c16f8571027b14544ae413b98f6275c64440ab89a23d7426889e91be902a63f188a709f224942038405081610246e180211b422acc55a8ab7191215ac33b804503f20f0c3108627206624dc04980910482090c09e813b015202ac18248a788161fbe2688df48fc713443f187ef003600540078e871d16324c60184f913491fbe3f78e871e7e13447ca84f91f32102412385190d361b7411c83fd1da2038c49b865b01aa375a3f7cf450fde13447d484f91f623a342788a95048e1a0438d89488fc71f8c00d80191b0d1f8e01087e309a2229c7ca8e871e1a3cfc27c804b1f32001c20482470a31229e3f7893909f2008427888a713f201147348f151b56268c657493989a227e478847ef89a225f23f1c4d115a21f8c49c87ee92fb102c4d084f91bb524e67a2893913d234444e18e5c927325f47a28a9d09f2361c2788a9513ae24e46ab4a9d89a2242a4bec40909a2242c27c897d1273270c76c490b9aa6270c76a40af815e001a3f1c02109a22b443f18f951e7e3a1c27c8f990812091c5318519008a1a6c665893920011f8e01084d1153a1f8c4854a9d88162a7427c892515462b2c73a8cb70496011428c80068fc713443f14ad1803600547438e8b124a324a485c4f112162b4427c8ed895a313446ed494b8e3a252a565c40b13d2229c0228c9295473a3c4f48f46953b3a2c4f48f42921710246c38db9152a275a3f1cdb91b0e376c27c8ddf1342091c37444d19216102c26887e3153a3be4027838d106e3d1254ec4d1153a3d42454c04719710fee1fd836a8fc722a454e890b09a21f8a3f7cd4f13863b423f1c7e3071a1c3436286c70df2403c436845f08d21fbc6a089c31d951f8e3f18d3492d3080c4b448a99216008454e84d11ea201344544a9d89a22a7455c8d3b15462a7448584d10042102c00c8aa91df12a8e54e890b00322b2c205856709a22a8c55c84f1055e34ec0108ac1197d2b36521846b13152b2e54e890b081613445518ab90032140427882af1a7a3304563c02115812a8e54e8ab909a234ec295832715461412560c397008a20f2551c02109a2242c54e840b003223d444f862b008a3b141e58ab909e23d8c5a98cbf154615a255ec40b152a1c6c4474ab989e21dfa54ec4d11e8927be05c8072921713446e0431d863a048a3f1c9c31d851346268838d0fc60064205870d0ffe1b14363824504921be4807886d08be11a448589ef0a023ec441b8a5d809e3caa4f7ce8d13bf20dc0278e7092170e343f7890b0a023ee430b8d6b13863bc2485ce930c2e346c4e18e648fdf13cc155868f121606dc3f747e39bba13441c687e313de36cc02788370812277a4fac04f106d27be6c784d10fc60e346d988b9837e14e23f1c4d111723774280838d13ea27b4204883700921a644f7846903b21a3c3f149f58a020e3402689c7106d22e645c88f78036363a45ccddd09a20e3430b8a5d1b3d185e02688f689a313c426884090c2e09243ff8385131a117c1c088b9049213cc2788f97132a1a8c38d8f1d0476228c14a829d0bb6175c7e648b989a222e430b840904921ffc1c28397131a117c2788381147e33624c6c4090492006443686dd1fe225be37b894b866214342b847ff80321ce419986cb0cba1a944b746179bd2185c6cf4709870626341c046178e12003c00a84f11bba1dfc45c861709a2159c5568bf1190e37ec0c6898502fe0bd4135821103c60c4c12d87fe8e1313c46ee877f0c2e13442048db313f233da30bc8b909a2159c6ee8ab10c2e1c2400a84f1055e31e2384c4d1081213c445c8ddd1562159c1578cf713ea321a30bc8b91bba13442b3894b002a2ac42788c87055f076438482af0c2e06c24fac02113e9252e2688409117237742b38ab109e22ab467b85690042080c4538045190e185c384491992320cca374c4f1152a24da268c8b90a023f2428089df003213444a583cd0dd23cac54e8d648dd3277c4a585011dd6006426883cd0a0213c43748bb119ca15ac0ec8709055e185e08b86168eff225c3bf4ab1879a225c33b49df8a0237e24a5c5011f6122e64ef894b11723a62554c489113f1b9c365889e9173277c4a5840b003222e45548f0d149329244cac40b00322652554c245037e201c3c386810cb64044496c0d501c60ff245cc245081600644e688b9125a196c170834d07fa035c06a8487084e10a421580e3072a0d24553c78715332dd40e7494b8032134454c894b154e0f347388a9d1a2d2a9e54c8e8c953b102c00c89f892972a647308a991d1a14ac19385050dd2006454e84d08dd3006426883cb078a270c205852b064e13c402883970e720ccc21386cb0d8e0d24352900f10da117c1c086e90782138c251856b040607f40a48123052a0a8c11e811b04c6252a551c20302922a0254ec3cb13862bf464c856b040605247568a8187960f145404a998816006427889e9152a1a044e888071d7127e601089f8952b0b848088a8f890e246648c83fe951706fc39449df93be37a2394c01b0042012c00386210cf2) (ReplayFast.packedGroup 6 0x8453180450ace0574054810f064e159c210801b08b61c74123815d0a0a24945288c83194615ac1ef8411045215c4289895c8a7f02d42f080a90036116c38e82470ace057419384f11f3e043c2108dd907be104428c85710d36144c11d895d052a14fc0d945e1816a159c0ae86648a8310446d7453980963c3a29ac34f0aa514460c389e088470e343b7440f9312204c12b4367870a24ba181c62713a1093e1e883c90255071621883d1069504fe694877f1e3502d609d80a9016a13e47e940b5816a04f409f80a9060607147aa8d37071a270c45c8ef6838b02a47e789d10cb6006c12280d10da60b841c6824f096e14e4207834d0a2214240e381c5068e27841e1867d0cfe0dac37c8fff0a6a08e411d860d0b86099c13287f0860737bc507838d117104fe00d80a900420134313813f144a274453d8f58827f006c1c68616827b02a47d040b5816a04ee0548ee0816b02a405a813b027a3e8209dc0a900fa012c0228fa1027613e47e08f25124a337a09dc15d064e141405484f11f7e33745ce8f23123a15a41e5820302922a047ea40b5803602a405a8021027604f62788d5d0efe3efa09dcfa31bb23d046a884f913863e7c787810b837e297a05ac01b0152189c05a852b09f228944e88f58816b02a40ae83270a0a3d5c054801b0c4e02d40ae89d11bde17846f240b59bb227447a040a9815202d408584fd1cc102a6054813b081204fc09e804f016a102400d8303113e3ae422d8ec486073b044eb8eb0827f04ec05a8ec50223102400d82470a321a6c36e8111000d04ee05a810b09f202a409d804f1db236847638ebb132a273209dc13b0816006c05a810b09f23b64763889f113a091432e86a5108104ee05a810b09f23682088c3fd01d608e205ac10b09f213f405480b5009e01340888d17138639c2088c04f009a04440028003027604f434086a31276247c4e18ef8827b000c170901108460cca09dc11113fe04ec44f853d06ce36d209dc3031e290446204840b13da279a05ac10b09fa04ec08584fd016a04f40888e7b021613e427e832711de227c315801f00421a9432e88f5015204fc1c2838f114e2a346748be318ee02e41e483d11b2601cc1ac84d1826604aa09fc10b09f213f419388ef0fdd044609e810b09f213f419380b511de043c21080a909a2361c73a8249133e1ffc6018385071e324c3f180211a2e02e437580730a82046408b811112be256c4a6813f116d1f8e31586e98d96252a09ec10b09f213f475580b5827a042c27c80a90dd202d444f88f50cba1a0c35287e312761fbc1c28dc10496035406b894301c21b7440b47ef906e02a23f1cf611bf214f64ca89d086cf06744f689d513fd02d6054810b027a1ba400f87e309fa13e40878327084213443f7858512160e141c783671a6632dc61080b90dd61dc429f80b512b90d9e1c28585126e40441ff83fd06ce03ac29e899892171614199870105c2038449b89af1b711fbe6ef8f47048a274432d90110c4e035407083fc8fc704f408580a900421ba63158627000e1ba441e404192260102374c3850dce0c9c27c8421113e0ffc1b3853d1bbe27447a3453d89fa13e4087858512b10c0e6ef8a451e8d042e08580190fdd042e085853d09a202a444f83030dd21f8c352865d1e4e013c3158df51eba229e12488408fc713443f18d6313863b9a374c5011fb5042e2688f43060614f43748f110152013c4cf8c3f1f5a14047d587e31aa6376c12487ff071e3b54667818d017205fc01e826b02151ba626887e3121514f618185010dd10c0e29e87e301521344453889f0cba1a9448d819d009e20dc3158385071e007c1818f5d10820914753484181aa037c11c430399ea32145f788410605246e29e88a7113e1f8c268891b132a3d744958e6f13a23ada495c9d51d4d246e67a8db11386367229ec4d11d163d0c2688ddb12fa1f8c6a980a9048a1ffc1c2838f199e14f400f8ed5187e24dc05c865b00e6049406b453d89a2376c054853d148a189c0278f10913b18ac44f47e38fc602a4026802109a218ac44f840b1be91f8e05484d10fc614047d58409009a00846ed8f430c56189c31282490dce1a8c32c892d04711f8e26880a9009a008474586270a7b13446ed8f4313a23b52054c0a909a214f427e8fc48a7b14f400c84fd0fdd14f629e8ab909fa13446b1853d0fc6227c0108aa90c56011427e84d1113a3c9a47bc47b0701227655c850109fa13c41578ce28fc7140427e86e989a227da29ec4fd09a23ea2054c13b0151101e0fe89688277006447b40a98fc602a42038e990fc602a4203813b113e1a0c352853d1ea2091c0b182390306098c0bf8ede8a7b134452d445b848e2702203c40709f22ae448f440789a202ae55c8d6281531f8c2688021015202ac2038a551cd610245544407827600845548ef5149236b2055c0a90fc6101c268802101562aa4738440781521f8c09e80211552227c32e862b008a134479384f909e23cac2038cab1346369a203c4f909e22a5434089f10dd2365464e83ad103904f6268840b1bea13e420589c6815302a4268813d14aa10243f1889f0d4a3a5c0108e770c56011464a8d890dc6092444e413d880e02a401087e309a20c9c44f865d0d061a94315804508b613e448d899513aa1084087871b1ea632e412582df103a15c429e813c9237)) (q (ReplayFast.packedGroup 6 0x178681b8eae8b1b006420588f48aa72b7431a8c8e8a8704cc15240b5838a0d6405a453f84921ffa29cc7d30d1a1a8c3924535868e0be42114519a0660242289c5950f1616420ffc11b03fe0a9c0d744e1874204ac238837c89a30a8c0ee81ae895718bc4c2818d065a05fc0ba822305ea204c08d42f987da1cfa15bc813005d097e00f8c0a827f16a42d282f9069504ee6f8813f003201647708ea1173a39347ea8f5709563c8c15b8d5d004204ec0258fd30c3e15dc2af863d04be13dc6298523069e12ec7eb8183053a23ea15bcf5700b20f343bf85231fae0a7415b86c50d963f9c352823d0476098c11f818102ee07e42a142b7868e0d345ce801900b20c9c1978331070a0e5c2088cdd1fa60adc21144ab8a4e12aa25dc01f0aa504fe2958059064e3a8409f8ee107be06347918fbf1c9a314c027838d027904fe77080191f7e39347ea838d1eae04fc36d86171ab904fe5ce88e300b2098c136826b027e046c7e981d704aa05da255cb9d0032016427b84830c6a157c6ae8cdd1fa600842088ac0890f007c29a43df82ea05cc30c817f02fa204c11181f305ea231c0f143259d6a3b74192838d07bd120e27084aa88cf008468f445b9c0a00846894449803e03dc1a781ca888f176c11f859688470df41a3873f02320fd403942b78aee097e19689850446097a13fce650656398a058c2491d1d016602c80b11c8109e60db868e816302c402c8e2a816301646bc80b1048a108c15786a5047608e416d868313c200640b2821d0816197406a827901ae0ad4068853d00b22b1448286b682db0e143f040b182da0164211840b003223d422385670492265438d88a3064e1084157865d01ae035406886a5047615c413f87e905b6112405884f309e20adc21184470492265438d801908160abc35287e9047615c402c88a30cba035c06a827f05b605b414e872d09050ade70e893f1c0505b621182af0d4a111c3f4824904760b6c4ca871b1146102c00c865d01ae124415b88f5078617740b6838d05c620dc15080490d660a6c16b416d888e108c12489950e360abc352823b052a016412488a30bba176c27984f11c921b5c72c40b1852a124415b860d09e206740da81b302da02c415085bd0b822584081c2fd0c2502c6359902d0b1a0a6c35b810305ae02c402886a70ee105b60b6810e888f016470385011ca9108e02c8e4c86cf006437181e1052a08ec351865b05c2035c1b3833287730a5411e42af8032102c44f409981320d2a09fc01908221fa4361885a827b003c05440f386920ba42d440a9869e007c4184059815204f4079813f1dc202a423384fd1f9e0ee42338059009e02a41578423003210444c782e310b60f0c36286cb06963f9c32e86a5114e34dc629818d130a05fc0fc85ff015a00f405c8cba884702a46f843df87861e3a157c00f003e263a02cc0a908ce13f402c82af1eaa04ec6f742af8042013c0548487131d0166010804f00b202a45198423131d04fe079813d01523efc054845b077202a47ab80a91be204ee00c8411049229f437440f3815203cc09f804d027605462238f22827f03cc09e8059015213c409f8e5f1dba3ad42808ab91a3e01141578ca2827f03cc02c80a91e46270c09f8d5d008a05442b38fbf138613c41578cdc82a301142b3832702a104fe4e184f107be01145138ea10a020abc7e040f3827603cc0548f2281e7270c09f813d0152357405480f3090f00646f840f381e6119e02c80a91d4104fe09f813d00b202a41ef80a900b228cc1c6861708470064515413f81520ee409f80150032366c2b3805901520c9c27881511b5e270c64182af1bc905467368e9502a2325a09fc0a91dc20ee409e80a909e2108c09f844793863572211c0a9088e3c8c079c4fd0042001c7f886550c4e1a8c30f80a909e237c4208883d06620e141a68a3f06920d1c21383c301e6119c2118f5488cf2b0466e44478042001c32a86212066189c3518059015213c473c8af71cda3a5433b8569078607e40498d8b0822108e124823901b603521efca350a0228221dcc0a900b23a842808fd287630ec41dc439b8846276a1abc1bf03450b8e1928ff310b50546492850480b302a402c8f56816b02e446a807306ae134202cc0b507be05442b3815d01520c9c289853900b226d475a8ab9009e3b7202cc01b016a146438e8247126e0b8432d80a90bc20f7c0a885130a72159c0ae8327136a2ae429f86650822034402c80d701aa121c1988573091e111c1c2834d07ba18341618349068e0b5c21383c3128619a4337829b20461a6c35586d90e661afc11d823905c60e6c2f384670b8212ea332cde5009e283a29fcfbd009e3c8229cc04b1e45144e0548ee1016a144c123801b015224dc32d86651be1146634186a51275144e123801b0152189c00389371b36104428c41518a2605442b3815d01523c3c023804f1bb233347c98411134a182461e4151848e006c0548ed3126e376432d81510c4d144e123801b0152008429c8627126e3b4a22dcab91ab90f7e29f80b50bc2144c00d80b513ae196c22d86cb033a091c2b3815d01520c9c50783df08220d3406a80f501ee19945318059136a270c60686a11945199600d824702a310440a888408a27006c0108a63009a011422d86cb0152144c6f28fbd19ae104437181e1090e0e1446c45138036) (ReplayFast.packedGroup 6 0x80c3f0811b092e077c2a742db875211c43f042a180b2110427b855f05b600dc1508e0b1c1a35bc7008e111c2a0abc12486a504760a5414e8e0903b606ca150c05909ee157c2548e4d0efe01641508d79055e1a947038add1caa1fa41fd82630776109436444a980b213dc2af8e4d0952163402c82a11c0e108c35d81db096f11740bb44a980b235fc6ba8d6d1af611a41fd840917c2111e1ff90191229110622382db0881111e28f82a08883393415085210847387c6bc8e491cb2013c205858d066711a41e1882c85b701642b184f70a3a0a8601b8e4e82db102c1ff816d066504ee34186a5110d00de01b82a11ead00de01b813a827b1a0c3528165128a08ea09dc2a11dc100de1508fd5006e006c09d824512821c7409e805905b640d4150832b0abe3f4c4478fd685b70a8416d8fd48737148c3bf42db806e006c09d8245027a0a8402c873d1e461cbc7eb42a1827a0a8416d8f63006e04ec2938059206a0cac2af8f65157a3d8216dc2a10276163415782db079a00dc00d8ef914fa34ea16dce2b054304ec15786a50d06197420580370036091421188070476059406b8295036e072409284ef1c3e1ffc1c28079193904f61508f5705423efc150813d07360b6c770803702760cbe6ae8325848a02dc36d818304c60b8e4aa89e085b704ec01b801b05c60b6c36a86cb06490b8e01b829f1e450b6e34188071d690a8609e82a11d8a04f415082db1ea20e6c1978d3b090614947b242db85423d4401b813b0b1a0f0c205801b05c63be2150c13b081600dc00d824508461ffc1c28397071a0abc0e3c2450cba1a0c06b8165024a06dc03c8ca0827b393402c813d038e38941978e2f065638b20e3c4231c1d04f609d840b027a38941c68837009e385a09ec03702760914205801b055e197434186a501aa201c0b282390476386c0e382db071a0cbc09e82a10e7212a435984410d6a10b2211c0370a7a04ee09d8dc087370e3401b801b0c2d04ee09d8df084370f341a5413b827637ec02c84f70abe158c01b839b065e086c2118409048e177454a871b1145108e02c84f70abe37e210dcd991bd6102410d439b9bfe102410d8da4865f11a409e429f809e0e6a09dc13b1bf5086e01b801b048e14cc4a0842711bd04ee09d821b1b66149c6f4421b80b204f423484f51b6640dc6fe413d871a00dc00d813d07860dac36686d11fe2403c197888b080104f61a3834b069a109c10d84b6827700dc00d819d027623d41e182e3027a36641e68423113d04f601b8d791bd22a2c1e68cf68277100c204813b1b3e00dc0df8d791bd22a2c2918cf7079a0d2c09e845f06fa0e1445c413d884e102420184f50036016420086dd0cf23fe40b28183047e05fc13185a1053e16547ef413b806e06fc27a801b00b20e34027839b0ede3684340870b02ca111c29d4037806e04ec02c8553206a14d409e8e071cf61784755855f1d5917864c6853f02db117c0b64553827600dc09e85350aa60064157855d9c0e39c453e8d168aa70f342c645359b1e04f601b813d02750a9624f82a48957387c13f8c1c827b12ac2058019027a16341e685350a4e01646908b130c6a383c5638ca68a6b12ac157858d079a006409e8eb91a4229f470744ab827a367a211cd6f1b2a29f4675427f89561cec48a413d827a01641fd858d079a108c293827f055e1974205801900b212ac5118bdd0c6a00845608bd284ff01642c68527079a102c00c83fb00b2341c2a9827f1581108e09e82af0b1a0f3402c83fb0846197420580190956307453e8bdc8957006402c85e088470abc2c683cd00320eee70f8d07091209fe00e8bf8827b35e413f8ab10a4e01641fd8059155a33dc5f88635190e0e5c022813c84ff37046bc805907f62fc402c83fb064e09fc295800f003e0d3c48a832f1b66100c2048385072e37e46438423078a0f341528cf7137604c4099804b09ea148c3138dfd0bea1a8c14e87cd0b2d09fe19386cb1b662fc4007801f14fa18ac67b8047079a14d46434037827609fc01b84ab0bce35e402c83fb071a14ac193840b0aba0f7c0c483ba8abb0e34205805907f614ac19388e307771ce421388e1069215741dd45e7827609fc255838d006e179c6b7840b106e013c70445e7827609fc255838d006e01646b7840b0e1a163441b86c507860124367836b08d22b0c6468e150a4a18d2255ce49006f00dc25585e71b3e0e342ff800f003e2164317c04f1b6517fe02c83fb17e1179e25580371b3e01641fd88e3071a14ac2ae85ff0812238c5568bf11bf204f42bb804d009233dc2f38c868bff0e342958327106e000c3808427069223841ddc6ff09ba1f7c22c83bb136e141c4dc45e7840a076426881fe895700dc6f443fb89ce12aa01bc52b00b20c9c20585e7071a1c3436286c70d9e403c1fd84690bfe18bc1ef8183031a0e342058837009e00dc60e462f871a102c38686c50d9e1b1c80783fb08d2016441b80490c5e08fc3ff8f6506563d8a317c05902ea05dc0c1818d03b200dc5e945ff8bfe102c3174665809e013468e462f93ea3ae22ffc0591dde40dc2b08eeb1d8a14fe205853e8bcf3b7c205801900b22e2c25582af189219742f0c0f7006e19cc06a4037803200da13fcd8f0276102c74c838d0e1a1b1436386cf201e0fec23489df081601642f084f5106e013413f84831a2d))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec0578037005202a429e821d0906006401b8ea91a320084254804d008a3a744928c9a843b148475441cd875a152a01dc03b015207320cfc0a90052087405782591d7a102c00c8e63048a0abc32e86830d4a059411d8841033d096629e8eac843b00ec05480291c26073629e8e06838f136c27484350dfd02a605480291dd904a60148da2816b016419385210752076c0fd84f709c613b40bb898b077a15ec2a740a9805202a4057805907f6102c13f8c5c815f00a46fd40a98052395a01dcd7d005300ec770803b00b202a439e81290a3e081c3bf82a1005202d46ae80af1e46147c10380591d422e747e982db0822182462940af809602ba094c03b066502d601480a9007601641fd82a1006e3f3c28f82071fa60b5c629403b807602a41508029038e02d428f82af0d4a1a0c3bf80190252230c73041c78076016405482a1005202d428f820703f61dfc094ceb900320abc53e8d20816b10b401dc02901520a8419380b50a3e081c21081290a3e081c0e380590e7a16341e2810f0a7a102c00c81cd1d5639c41248497007614244ae41c780b20fec205827f095504a628f853d02521dfc157819d00321572094c51f0efe01641fd8019055e29f4205827f17b902d6014853d054200dc1338ea68153071c7df80a9038e0a840148019043a04a412c8e5f048a0cbc05a80491d6a14841038ca31dc610441b3432f865e148475a40b58032189c3b787d300420e141c78c0d1622328c05a8d1e865f1a043518165047606dc14a81b31d690966094821d0152071c72f82a10052006402c8425009e091412c8ee5053a2c44651823b0d461f4c1dd855318190ad629082068253071c10e8129015200a4197804d056a39b41c38d12865f071c09480a9054200a400c8ea113a2189c01082b5865e3c8a094c04f0152071c0148019056a04a475042b580b2087421281c71fad096602781bd071e265a057c019015e0a7412c8129848a04a212ccea308b629c2057c0191d4a3f646b08411004202ba10ec1c7066504a614e88fb04b208ea054c1c71f7e071c77081c7054200a401b821d1f9e02a402c83fb064e3c8c29083a9090613b426d89768153013c02c83fb01520ad462940a98032315400f834f0152001c1c7812919c214ec25d438b84761a8c34d82e112dd0b5e208827e856b0164027829d0a71087602c83fb00320c9c2b19037084a0f7c7908c510306013c22441cd8a7a3aba0e3c029054211040e6821d1d32102c00c8245055e1ffc32e8683070a035c0b28061038d08760e68441005214f474c41cd8882111c01482a10a6a17242058019006e185c02780491cc2091446987ff0cba1a0c352838b01ae27840b2823b056a0b5c10e902b039917fe808886c8b9300a429e85c9009e013473883871a2d1726205801903aa3aba29ac441085a14d40144441888e00a422085c90bfe3b7c30b804f009a01242558ca71a422c4c2a94617881600640ea8eee8bff00a4205827f0541179e0238c6c83f70ea40ed8315063607ea2e4c44100520a8402c83fb0b92179c624805907f6013c255c40b00b212ac51183a88bcf0a8401485c9088e01641fd8c490052102c00c81d518bd1726205827e888300a422082a0888f00a422385c88bc33f140278f268b93172402c84250859172602c84250a6b00dc29e8ea6895318ac157446793f60352223c2a100520164212844184ce10b601b8ee684cf102c02c83fb04fe099a1ddc4670c4d0b6e1ac867707960f1416d43a98a4211021c3c52109050cce01b8fce805300a46f842db8ad60eec188840684cf00dc62b402984ce00a20eac33311e90446088834706960e0c1bf843103a904461e283cb02560ea4238838080530a840148387006e0444223877f17e237d45568cf7085a0d6402282db0cee321c1e58990888f00dc6fa84471bd2013467b444797e22ab46f485530092321a088c05909ee157c5f88df91b3e04441fd8d8e883711a4132c62b04c90e1e0118059005213dc2af82a10ac600dc6fe83870efe106c6fa8cf7008a321c1d689ba885b36cc0258cf68837271c4cf43879bf237a42048469088d00a601482678036003c216426585161b543dc402980520a8421684a90a3e148402c842517e236cc5578aab155a37f46f4829d08d2013c6cf841b190e154c67b80210e5214d41458859037206ec1338265085610a41c583870d81106e1c781bd0835154e0e28359076202d2216c0591b1e2fc41fd8d9e805300dc014842c8a77060c3bb45359bd236cc299c04f053a2152014c4a90542148428f8de91b662aac2348028895300dc6fa4029803e013c14e885d0c4e267c42c8fe70e0e1a8c0d381a50b9208ec014823c885b37f428e8df485430a8400d8019001e35b45f0805907f635ba150c2a11c99108e372842c8543016421184f70abe158c25482a0833f067c31544a98a6612a429d8245055e1a944a0813d0a6914ee6b78d7b0812091c54a89410d461c6c373823b1146170c1ff4533895214cc12282af0d4a250409d85358a6a08ea299cd6f1aea35ec2348409048e291c1ff44a99c2a35fc1228941055d108e15084a90a42147c29984228a6b0a7470445338a3a12a601b8d77048a0abc4a08e0c892f102c12482af06621a94363823b201e1bec43685c3114511060ed8660884b158c82543bb8a3e04ac2b483a903fa) (ReplayFast.packedGroup 6 0x59c2dc81c706de07542b0859503e60cd4039436f89b613a421a830d063609c40aa84e302b2107c1a083850ca6116c59f836f0ce72d245508249171d19be28181c68cd3287407b8aa08cc32c4c18d831f061a09c44c9465395a60dbc56446359676193c54946238c7a187a30bc0e301d21ea2309c15502ae225404188848c1b0c5418f88c703e5182e49e876d010a22ba304c51d127d17fe0c98315063e24fc27b81f30a06231a0f6c4db062a138c18682ad08fa24420c9c193063e0c5443481ec8b9300747f787c6832717fc18f831503de07b41db8b61164a013c57881b71686172450c81931536181e00b8a5e83270c6c0ad831f02b2064c01e45c98bfe0c7c18a81ef03da0edc578800d0bfe06dc1c28315063e07bc0f683b7159e2d84592801f009e18ac31386d50d1a17222ffc077169a01dc0148b768bfb29ac16c8a3a8bf3061c57345e592220c5418682ac8bb3056c0aa831f061a20d21e9c4db02b6055427683d3013d17267fd81a508be0a544884101a0221b4c08045c784560662146c69705d20a34390458d851e15422b2c49b083d157626f83608aa71c840bb81890bf1150626184348a7f14ec0c082fb023514ee0bf8225030108060c7820102f90d7e226835e8a7308c4063453582ce05a42cb44cf85a217ca258c4b10b8217f43cd85e4883b107441c841e897b13f40b944bb85ea26a2255c50302e512a60ec81ae890f0b4c08d822b090d12761158956892f127c20f4487845a00f209bc2cf026d050617381408757011c008861e85030a041d54467881a092423387e888cb08043ee445b90162012225c5250bb1112647f83d8888f149c0e844418a42194a21bc527036110b621b8435089a0d1a0dac1f70a4206d21fbc3f70ab510ae07b800b01a90f7e2a5854707bb0b541ddc49d0be50ea6249844b097a04aa1cbc049071e0dc21cac18312c90e2e19f833d0896188a1b4c3a706790d9e2048540866740cc35e43319ac6011467141fb89fa07ea197c6110de90536305814c865b002c25d42ff89fa0ea216dc0151409057e28f815e84ff09fc23b870884ff1c24238899083ab158428e84ce816b102429380b4827b1b9c3658918816b006c123813d03a901de03b80b51c8108de2f5906883bf006c3d040b5846e02d2088c52311ed03e629189e2816b01dc7a280b500ee3eca05ac0b500b2077c2058077022102d602c80b503be102c13f8077048a1ffc21280f913a20b6a07cc40b048a1ffc13f80770cb60b8480880d501ae0cc41fe83ff01f20f7421580e101c6189c3c3836915310b6e768838d1da909fe13f82db016a016439e42db80ee3d2213fc27f016a148c23d8381070a01dc02c84f70e7a14fc2b08fb684ff02d403b80590e7a3782133c62713b502d603b80b51f6909667f38fff0e4902d605a8237801e006400d807700b2361c5f583fb1b2d02d605a80771c8102d612c81df081601dc02c80b502233a3413f811107f6310210ec17502ee062c0f141cf84da08240c040b5816a077c20582450ffe073c14e823b202a1a8c34d869f08ca196c17086790e0e035406b833102ca087411b41cf881609143ff838500ee099c1ca838d072e0b6c4e8865b2022035406b886d07fa03e4071812508ca1e1c0e781b700f2293216dceb10a4e3b42133c2db00ee3c4476a852713a2099c7ca42db80ee148428f8eb11e1a2744133c4690bfd02d605a825980ee3d1205ac1df081601dc02c80b5053a09641338e911db609fc1fd8c4484cf0a74205807700b20a641338249071509662058077048a1ffc11d90150d461a6c23484650cb60b8454a867901aa035c1988b7502ca08de07c83dd039d02d60ef840b00ee016405a825905b63a4413f82ff0aee3c5c5c08c45075218d40e8818d065a08dc257817a85ff01642b284f685b701dc76d425980ee091412c813b1e2d096620580770dce075443684691f3502d60ef805904b20a64205807700b2099c29f8385016a0b6c13f83fb183228fc0fd8bcd072e30fa16dc0771d19099e02c8ed91d1e09fc1fd8c42816b0e1402c8eb11cba02d451f8397193d09662058077048a1ffc12c894113a21b9c36581d50cb621b41fe833101ae0354234846508520f740718aa684b3091420580771d6204ec37381d510da11a4768421d8c1618342e341df80ee37720eac6cb0dce2a3a088c0771dad02d676a8b0b0752397203bc07700523d8a03bc1110032006c00a8267005208746c18059075202d403b8a42822300a4762802904ce0b5c6e0805903aa096416d84a903be148402c8483065616347a88d3b008a2b340888569085e080c0fe83490c26046c22c826b0b55077e29081df054606ca16dc5210906008400f8d3514de0b6c5ea41d584ce0b5c0148ec500b214841038dc103f6102c19584831c560bfc234886d0dba195433c81d5009a012469e8d0d18ce279434c42ff9a82008402684a885af00a410e42678052099c77c42a18b8a0eb40f5893284cf099c12c802905410abe11880c48543370400c858d055e29f469d83cd1ea1099e0148ef90052013c02c821d1b82102c7b1801903aa10947b24259805238aa10ec0371eb9067e0108129809a189a057c04b0fe900ee00c8486805300ec0148fd481530bfc303403b815200a401b819f007602bc00c8e63048a0abc09d85211dd102be094803b833e)) (q (ReplayFast.packedGroup 6 0x139c0458105011223241378974800b18e40ad8159000a1ba40598738810b18e456e815b02b2023434f80850923008436b80b314e90216046808505562444082820b15ba149432986390636056c18a81590c3e139c31e80b30d4e0f84128834d0ff2096c196826303061c840bf85f8811b194c0ad8155011a1cb442684910c561b5404f83c305160dcc5c344e78ca60a2c5bb44918c722b740ad815502b2007c04f83c3092202cc1e94491943e168c50e420b8c722b740ad8159153e1244059801f141902360468a9f10d6194c31c815b02b202cc36b820a8923194c105c28b154902365bd886b0ca618e40ad815901661b5c3a08b3702b218e40ad80b30dae21ac0c9808d052a262c105408d8ca62b7430f865f07c203dc077808d05162e1a046c62b0daa02341b9420b8ca621ac56e81590c72056c05986d70c3e18f431586d503260c7c186891107c203dc3fc826309222e1c528862d014e082c25cc80100611246329828a87c3194c1458a1e825b016c51640858c7213a426d831b02b605540ab831509da138c18f830d02b211f4488829509ce10cc39d87bb0f461d44042807d03da027c04e83430352181441f80710fd621d41f084b500b60bac25c812d0806293c53088f309221caa042c73b02b218e40ad84db09d2139c21980b309c611f418d81570dae021453b874710d601244258acd0dda262c46e85cd101902160ad81590ea205543dd84db09da02141eb88568e8f194c3a0c28b14f11cee0ac863902b6136c27484e7086602cc271847d12220a5456e815502ae0c5418682ad0dd219a439d80f70dfa287c50b888901b6402239dc65302b60554552828b009a2a4426c8a648dfb2b7407b80c901961bf2273c4db09c611f4488829515ba0c6c0aa8157062a0c340ac8865119e228406d897504de1cec07b80c90196258c37e84e704ad1cee5529009152d1ce631c815702b61214525865315ba05540108b0b0e0e29d426c84e711362ca4579809d037a2122399ca3916f11cb634f819313151c3611f87e48a6314c43868adc8e5317e4509453195ba05540ac85308e1b1c3407480e3208d1c3656e815502b21f5c06d88aa8db32b740aa81590e1a1e04433461795ba05540ac86170db11c9656e815502b21d7c07480e30f851c3656e815502b2219c07480e30f79185e56e815502b2185a384c3a50a3e151a359c6390a060c6c0ad831f02b21acc0cd470795ba007c50d46538ca6056c31c81590d6702cc5bd46538ca61acc508801714191ace329831b062a0c7c186800d001640ba329c63902ae056c32984850dda1aca380c4e909c6157c20f46538ca6295c0088009141a139c54846fd943e405450b46f98ac618e428184ed09c61cf430483be8ca718e40ad81590df2004c0068653140d1be631c831b02b60c5418f830d02b228dc0048a110ca702cc329463996d601dc31c8b768deb2aec14c8ab48c732dac01486388dd32b740ad8155003e1b5c26c8a128daf1b5c56e46d99166036c3fd406180c21d1a02fc15b02ae0564372879100be1d0202ec6d900b91b960ab81590f3a056c0ac87e700b61d3236cc15b02aa055c36c888300b61d7236cc15b02aa055c030805f0ea508de27c82368daf007c0108a0a8d9b06a404e405d82b605540ab88ad10fe01743ac408d811a10ea365cadd0042011c21d46c795ba00840238622810f056c0aa8159011a021c3a14213863e0c3444b82128d8b09241228ba10d622bda361cb5d06e211a45a6433386661882208c411129918e631c8b428d7f248c3cc46bd8f3e276235dc51d20791ad60098fec8d67064c038412f869a04ba0fbc15b02ae0c5418f84fb090a07da2bfc57f0b751a9e1a3869f09b613b435083d68bfb17f450946a1855611ec488469f82b6055426c8b12897b076c25e469980921bf2337ca2f014e2992330c6230069077e20581de8ca7292c0098af28c7301dc5a6436f87ae0dba31aca6108d22942305c15b02aa182a318c45f05150dbe0ad815502ae0dbc3188635121e016c44946358106021c462462d820a117c7fd837307860dba309c4fb0a9d18361ec903085c7091417145ff94ca29a42e682e28b9706b40d585ca8b330e942cc45cd94ca091453445cb82b6055c27684e300e221f40d845b9a002003442943b98516189c22f86a3077224422cac4d907b10dbe0ad815506de16542dc80610eb202343b245b982b605540ab8755011a1d4a2cac15502ae017c042805d10fd0dbe1b7805d0c250dbe0ad81570ed201843ab419383262dea0e3c5630c11064e0e38193036e056c0aa8315063e0c341b78b8b0b2a0a54156860903e621a41c285b9013e0f0c31c8b368b7316e42ca8315061a0ab40e3836f1626064c18f860903e617fc2e5860d10d2136c27683d704220d1c0be83350a6916e658981c7062a0c342ca819306de0ab4304860d0a0617fc2e6829509ce06dc274831b02b6055412d87cb0b7605d4131883302f2109c04e886b173a2b742dc81a50d1a2ab43e98a228b7318d4590459592222cdc0e3836f062a0c7c0c981ed0c1207cc22f81051716056c0ab8073070a0dc436a862d036e136c0aa84ed034607e404e83d7173a0d2c21387b086df158c0f641c7962619840c984e7036e13a426d831b02b605540ab8315063e0c340f683d3013a027c0fc83c304e210d4337817f0692) (ReplayFast.packedGroup 6 0x98c1388737030617fc30286b3009a020414c86730e1d033e0aa831b062a095c26d84e900fe10cc56e815908b6173404086170c15015e06684db09d201fc2198add02b61dcc0ad815502ae1d4c02b8758819b136c0aa84e900fe10cc56e815b02b203343a7874901d21d0a066c15702b20154029879081930f4c03fc15502ae0414091815b09da138c03f809f013a0f3404684990b7a081404581a9035a01c404283bf0c7213ec0ac815b016613a426d831b062a13b4271831f0ab606642a484bd0be6095c14582b5086902160ac863902b602cc274831b062a13b4271831f033212ac12b828b0686107425a407f820a01fc434884b0fc207d203fc0cd000a02140ac863902b602cc0aa8157020a048c18d8315063e0c340648193109607640d4846b04ae066c39b81810e521f243d2874500fe1732064c0c90c720e9c52b40cd8192055c0ad807114ad03260228a7e811b12641558b97009a01240ad815502ae0aac5308a870d9a01c2042c1590c72056c059845f12222b74016808501ee02343348469009e2afc1558a92811b18e40ad8157090a225c45d408582b218e40ad80b302ae021450e8485112e281c0228a0a810b117c4888469009e28a41558a14805b2b740668aa4800b0014016810512220a5404280c9047a0232066c0f7143d023601680050c722b740ad8159168e2a5c059808d01ee285a064c005005a04140aa815712220a54213863915ba056c0ac86a30da62dec059808d01ba22243b180530dfa28bc1a5848500e60f0c334838506d50236082808502aa055c18d815b061a05643a887bb0f46208403f805304de023406484d90e5a2132064c15b02b204143a881550f7601fc0ab87a300a6084c046c63902b6055c24288971459021656e815502b203a407187ba805b0014042802d168e0214329862b000a021401686e7153e03345b986d5011a2ddc20680c8811b0014042802d011903360028085005a2ddc1ff8403000a02140168add16ee2e0406686530c720c6c0aa831502b22a7c2068b7f09fe033c3f980e90f561eec12b829906ee0aca067c005010a00b45bb8b81081a2dfc2af863909fe100c066815702b208fc06782450b2e1e8c579847b02ee0c0415940cd800a0214016865315ba038c5a38b770c561fcc37383ff019a2a7a064cb7f205218e427f8341080602361ff8b76810706dc4ee402d884e2b7404180dd01c6023431c815b15ba038c06e81590166109c18d815b02aa0c7c186819904de1d6c298802d142502360ac863902b602cc276831f06920d2c04688970ab604b431c815702b612140aa80c906ea0cd44448763119a032c3378a0c8193149c31c8381024213bc0fb863915ba0c6c0aa815709c60c3481a8341215e1c042b385790afa09c445a86d911021f0445e80c90a5a0b02096c89702b218e40ad80b306360c54271831f061a08440c089830a0609c439e82ad12220dd41bc83410d6242ba046c34b0786056431c815b0166194c56e84db02aa13b41eb84d903261cb431586d5011a01741c2836d0cd1020e26d84ed0416020c1eb88b08107088410584db063e0c34108812d010611ec30288b10c72109c0ac815b01660c6c18a831f061a0de41ba821f09fe140c12d898304de0a2a096c22104160c7c18682110242020e31c815702b612140aa8315063e05640cb87510f761e8c3fe81f3010604b43f542218416056431c815b084e194c56e84db063605540a58157062a13b4271831f061a084c35085270ab618141a482bb052a04843f081970ea21eec3d1886f10ea0cd419b85f507c6088407484b30c4e1844175886109ee21cc41086a3087a122c16182710b3a08f4360829910e216c45ab42bb884e0d2c2938639122213bc1ba821f03ef140c0fb421f884e0d2431c8add063605540ab84e3061a056427b8341215e1c042b385790afa15d4138845b05761e5c40a88251052209c21f827d0b82087a15dc42715ba05540ab815901d21c943c687b30ca21f0417282bb091e12c2145c63906360c7c0cc85310e421ca2109c42709b613b4326420b82b6055404f83c3112e194c31586d506e62e2a046c373149d016e0aa815900b61ef2045c31b02b6055418684d904dd016e0ad815502b21d0c0ab878d0c72064c3d3834900b60afc236848b091e1edc19a87b2810b001431c8add02b605540ac801f01ce03ac07087ad010a02cc511408595ba00840ad81550e0e29d444d86ef0139001631c815b02ae02142428005011a229439c8085011602360028085011a18e40ab815b090a225c0fa815901661b5c2d1408d8c72055c0ad8485112e07d40ac80b30dae194c56e828b07c22cbc53c8a51154a029c07b875108f604845d4829d0e950016042863902b62b740ac8005011a02cc10983e109ce17e407b820a8bf3194c3fb8adc8b47194c1458b4c89cf098c042808d112e0014109874702b218e40ad80b307c2055c242865315ba0a2c5288b11014e05fc0c184e701ee188c01844e7810a02341058213912e18e40ab815b090a041443b8911052a22ec10984e72012100413186e7030205fc35281a90d6608ec11f824502ee2342273c63902ae056c2428a79008a2942109c8970c72055c0ad8485020a1f841c281590166149c10981b1036e17f2046c085000a022e31c815702b6121456e831b062a0c7c186899b1496))) (q (q (ReplayFast.packedGroup 6 0x101a0adc005049d05660028a8282af00141d04155800a23920a5c0050d9105060028900825b00143c4412b800a078a08dc00503a1041600287ae8087001402140e5800a177a06dc0050341033e00284ea819b001433540c9800a1a4a046c0050b1d022e0028676811300142b54087800a15a2042c0050d2100be002802e8103001412e407f800a05aa015c005005501b6002812a80c3001408d405f800a0d141d4838280bb0e94354405b845e18ca02ac4690b25014e03688e6805b0514498400580b618e40ab815b005a1214038819300e60e1402986530c561b54002805f0556244422f83711691001631c815702b600b424280710326076402e8055000a2a441228ae680ab014c329805b0c4e1a8c11e829500a9001631c815702b600b4242807103260554131800508be06040d4812280bb18e40ab815b005a1214038819300a6194c02d86270d462e7418d81d911ba2b740aa81590fe608ec3d5805c80b718e40ab815b005a1214038819302aa023426c805a80bb0a5402e405f80a6018202ec6311221015e27f8298805b015c1c28add02b605540ab800508be048c14a802d003e023402d809f013a0f0c0fc805d10f62dea02ec15b02aa1364029863902b20f4c0598a1d0ade2852016c00500ae18e427684e3005a0efc27d805d16e62ddc2348b85084a2e0202ec65300a605540ab845f0c561b5431386a30c7213ec0918295070a056c0ac80b300ba017c155851d032601fc11d823f02ee020412290010de9020682c8b0280ff194c029815502ae18ac36a8123052a2b740ad8b4916422a5c03f8a170fa207e407b809d010e29ba02fc05300be01863618b4880bf05540ab845f02460a5411d823d04c6017c5c984691775017e0f681590c72056c059831b063e0ad433981fb08d2066c0bf8b1c80bb18e427d815502ae048c14a8b4d154a2e9421281ed0b961b1411d402d82aa295c02b838500a6194c31c815b02b20e9402e8b77173602cc43d8a1f005a29e4053861f05b22a1431e81b715ee00c40c184aa80bb05540ab800508be048c52b8057070a014c329863909b6056c18681590c4e18ac31086a30dce190c819805d0bca40c429383c300be02cc43d860500c2285c5378649014e06dc3364061852a18e427484db063608f411d8263047e01842138343086a0ff4201833f09e613fc3e5406182b218e40ad80b306360c7c145817f03021acc0cd81a902ed017e0aa84db02b613b42ca8b0a80bb014c32986270d1a18e402b83a502aa055c002845f02460a5452b82ab00ba1ccc594405d8c72015c1d28a57070a056c0aa8159016621ec02e8b33142a29b45428b3f0df22baa02ec0530ca6189c34681a503862eb202bc00500ba015c0aa815708be048c3f082ab0c6a293a02ec05702b605540ab805d09b2022c002845f02461f8402f809f013a06a4042405f8fc20f4a02ec05d14f200140aa815708be048c3f082ab14ee11a4543405d80b6014c329863915ba056c0aa815702b20174313861f0d4618f4002845f02460a54155805f08d22d7455f8b85016608f45148b1d04c6029c07b84b880bf05540ab800508be048c14a8639064e056c0ac8b77169a2a940598a1f005a08ec5d280a7048a092402f8ba1146206ac14c405580aa244202ec05b00a618e4329815502ae001422f81230fc20a545a486270d4608ec11e8673161a098c5c984ff053206b40c0405796f6015c02d80530c72194c0ad815502ae0564059800508be048c14a808100c2295c064843b08be02240c9805d00a6194c56e8a15014e017c06e80db07722c82064c00508be02240c984db09da0332030ca510102015c064405f82b60564372806100bd03360fc836e8193001422f815502ae048c14a81590c72056c059805b0ca62cbc50f80a70d8e1b2c0fc8b1102fa060c01680308103001422f808900ae28b40408a78811304442f2408180b6014c32986270d461a344fe8a6d02aa055c22f8123052a052c53b819308c6017421d81a5042e0b9c0a081c114de1abc35b823b04ee08f202dc63915ba056c0ac849080af014c329863915ba056c0aa815702b201540918295013a07e402b8b2f0876007c5bb80b3143d015e0ad815502ae015404e81f900ae048c14a807d00a6194c56e84ed063e0224313807f01021a8c213823d07a603a4071855b00b5022602b863915ba056c0ac801f07a602cc0448a16811b2b7400f863902b6056458580b31425022656e801f02b605540ab8055013a07e4091829500ae064c029863902b20f4c0598a07142a017407286f0810305540ab805502b602740fc8123052a014c32986390c561b9c2ec807f07fa0ee4201826306821acc0bf407f80a6194c21d8b2080af04442f2805588be0012029c15502ae0c5418681050246014c4348055109a0c8c1564055820a014c434807f0fc20f4c425405389b605540ab810509d201fc21981230c722b740ad8081013a03240cb83a7095e0224045808d019a015c02a80531122038c446408d810205540ad809d0112081431c80c9074e28ea044c639010203241d3807f1149020631c808110d60e9c0fa4081810212b4566408180fe055c08284db02b613b404080710c1a212a040c07f0c7202041d38088810305540ab810502460aac18081a9035601fc26d831b062a13b4186808d07aa212c0ec8257019e) (ReplayFast.packedGroup 6 0x30d47c7816b03ae1a3a002c05908f60c0c278808703fa00042b484f3078a0f2c0ac82ab1f1e0bcc7c68005022633240ee81d1095e0982089c04500221892002c4f1010e080c0fe84f31ffe403c11d8239052a098c0d9811b02fe16b42d38005084e1634217829109d617ec20081e30b86044a181c249048a143a06cc3c3010700042b48059092215b4010808300963dbc1a5842708f615040788e830a1e1034124864f063a098c06c8c3481e3005c18140838ad60d1c1a5837f069a109c00085690ade013401080591e0a11ec2a080f108020ff4234840d1f1e143c3478017010503c600085690042016427886df0dba1b9c07886790d4a30d44e58e830a1e0634481864e8adb016471a4499848a27cc4f04099800e189c33c8934800301647b784f9138600042b6805908f615047828e83093238d4287804f049210347c6831d186a26140c6835902fe098c142864f007a109c04c450f9d0614047c54001800215020d6c1ad0a990006000857489f30164767400180b23b3c23d856d0922005c12289410e3a013c02c8e350a1e1a0433f865b0c4e3ffc0008239081a098c4bc84f88a1f091440389e109f2143c389457580b23c1402c89c31d9d15be02c8f7a8adb01642b58ab91ef515ae02c8f6e89f33e2c27c8f868ad301646a4455582c61e7c340455382c6123c340454180b23cda29fc04f063911ee02c8dce88971efc3cc43838042012c24486250fe61b9c32c892c863b20bc32c842a84c310bc2d64169895e052a08dc4f109de046c0b4826085e70bcc30242ab822211ec155868f089601bc18e437f868e13c41a5838301ca0dfa298c04f14a514be123816287b7210c1aa852d07b60d1a296c5550ba913de1ba85ac82c7061c00681628577011c15d42b782ba0ada1b7c45906dd017e1e6805e805b135c016420b8a06082a270c4e10fc90d5e0278356855f140c15744ed8512422a275c2910afd13a627d8708899b148435c435f87ce0d7a054c4cd01510006000884089cf005c40e44c58b5213142d342af85620edc0f5877708720c9c83284e080730fd401c82ae89c708a40be44e189561aa448b858b064e153225dc6e70d4a1b7433c8d7907a6381a211c0a3013e12ec211892889b7047c46b44bd808a321a25dc455126103c607b863d0cbe0cb440180f089730e4c02484691ff912560cd8195050606021e0c495097e1e0a035c06b0781124e24981bd037e31c225ac1bd039234aa00cc017003228f2259c043007d11e61248478818310bc036404380da114406180c10462010a258c0b11e8e161473a4479848a3aaa211c3f1067902c60588245048e377a058c0b11b0d0ef6211861a81d7137427283bc81cf11e403640e181d6039c07087ac88df12fc23783c500d912be136826b00c1124e63181c31a290d161d284fb21561662187c3db069107d61a2838082bf2ac4243819702be0c3c02e849303e912b60aa834080a7014c29c83f506791266281849180b23e020eec31103ba06c211bc47711ad016e2f584ff067a08dc02d8546891f00343fa43f785f614ba15fc82901d21f0a11ac23507ed0ade15f8c1085370adc14d8f248917135c2728432873f0e7c0364487878a1752242c15f02aa0f1c187446b858a25c429d846a88db0e8c1cf83cb011a2a24036446b9026018222dc35100d911561f383f5013d113e1e3837e88930d242a083468137132c04d8966888f18f432b444389e610fe0bf817502fa0bfc0b9443d839e14ec030440780060a7442243eb801e00645f843e387c6006400a800f17810f8e1f18be9001231f21f1c01100162f2a173c34b0baa0b9a1f0c34b11c212fc24987df00d9033e17780ce83ef0b140fb43db8986084a1eac50307f50f4e00b82450c510efe2918250877308e41d4869d080618f419f83b1869a0cb21d4c23913f610aa097c50302ee05cc11f818308560cb4201812e874317144bf84bf075a166427d85550d52114c82a806c8717091c00981bd0e6102fe11880be86ef0d1c1a483e501b50a9e2918794836306cc0d882a7054607f4030437586962384015436f89ca113c1a483d886db0c1c189821086cf1a5411183070421089e11380c2868b13c41a0433585960182193c2330c650c7e22a831e86473dd414e8efc863f16042dd427d888609f2029c3f100a50c6e37582d300e50c5618a830d1e22072465743159d16324c0e18e68861b06fc0de8cce860b0b141778060860305f40bf872109560bfe17a800485d70c3c27d819700fe16620ffc8e300c20a9c0ff42e7a03a07ec46b42e587d614e2161ceeb048e3b12160c43106950afe0c38e60843b0874602427d8ada09f42d942bb837a004c46042b786ce3c042068da88537279c783428b9b9a27dc6f742818502091450142819b7e091c6fb420d8446083213fc1bd194908be117855a84ef0c1414d83da84af0c4c18c825684bb0c4c18c825a805f0bd4017424f8696238425f806c8443013c0238ca0843f149430241d383a607f40d74191831e0644030421d843a30ac1258be6843b091c1228bf2800b001415b4217800a12ea109c0050715082e002855283ff001422341fb800a0ea20fbc005050107d6002844883db001429f41e3800a121a0e8c00504fd0706002821c835b00141d841ab800a13820d4c00505fd068600281fe8327001433a416b800a)) (q (ReplayFast.packedGroup 6 0x636000901d06d2192c493845302d70f3c036400581c600041a382c1011a01b482a837c8003020c00280010a06381a041c0010a0600140418e7a82b3070c16c412780163012041c0830002140c0028e8c818b02ac8274087809e11a4080868d0d461afc29840838002140c27f80051d56031427d808309e6363c124810f1d421034756808704c605fc079842710561b7432a86f7085615c460283550a1a141c4a74087881a092432783a9010d031600080050a063982043c42710863012002c005010e3d12057c67b0c7a0cb204cc0f7030e207a043c005000213fc27d80871ebe36fc7148f55013226cc6134099802e03144214087800a37040028f57015e02640028001024e021a09dc0ab0aa1021e0438000824f06fc0938681202220ac21388431851026604c8005000213fc77d8da7182a005c4218ef7018b109c09d40af8132001400084ff015e3bec6d38e17030e03dc4278ef6815f003400280c51ae21f3c34080af1b76013c4d640c5801a001400084ff030e1f3c34080af02b2013c7a68e25018a3d4a0acc0050f3e38aa057cab9015e34ea0a8c00d00262f2209dc40d049620ac08d86dd030619544e2827282370b7c3c9882a813302640028ec481c70d4c54440ab851e1c5a04cc4f10002140c27f810f138613ec04180050132038c00b824b1eba38ac69d80211eae02ac02680451ea232fc0e883a706a6046a071c0051b81031607b884e8157189c315871b0dce04ea04cc001000a021e27f8f6080b306044e48983061609c2021c01d013100ae27984f10e060ffa002c00109f6016401580051f52000427d80050086270c79340438086000400284f1010e031424383cb01560d2419b83530702032e238806c8157000427d84ff0156121c1e5815901060a04281810f0686046c23683a70746064c113806d06de11441fb803f107619040658123052a08ec34d867913c2145c28a8950818b021c0718001000a13ec02180c518ae02cc6b140e380020d54421811b098621e2062c001000a13ec7e240878086000427f84fb000a0a04000834706aa13ec0438c568167013400e80f0810f0d1c1a6800109f6061c0b1867b0d0218f41968d6301c6123a021c005000213ec6fa4005800a010c123800109fe37e2021c0051b6600040a8852d000a13c44e1808703fa03141aa8843068e046c26183d707460e9c036804308a202ca062ccf71af200042788bf1018a155425e804d090237a20a8c0051bb9046e00084f106760d1c3ef841d124e1ed208bc3090335032e4ae88990196203a041c41307d20d1a002c245002e000427f84f1000a045c7898fb1138635544a0804d008a1b9c7cb8cd1074e3e840418380822f091400b80010a0613fc087811713863cac4a080ab0dce1c74114813b1e45045e0028245002e000428184ff021e13ec278811b009a011429681510aae2504373871d02763f2408b8ce482a300042788fbf19ba045e1bf83cb02b2045a08dc245002e000427f84fb1aca34b42fb89410dce1c7409d8d5c81c7341c00084ff0a0601347268e490976038c72a4005800213fc00280010a0613fc0878245002e2504373871d023602ac114813b01e239340108150827710344158573084e0d2419b83390ccd046e78989c31aaa03c4085c0211c81038e00084f114e620ac22f842707020cdc1a440ab848a005c0c0817d04c60e52002cf2b000213fc4e18d65000a3952015c0590156038c07a80e30056000427f8df91bba091c1bf81131bf637f4236811081c7000427d8df50056038c55c800109f6358c0028e4e81c7000427d8fa88057000427d802b1f52000427f8503005602c40718ddc81eb0914071c017100e25e433f8263094d00ae07180170216000427f84fb1fb6091400b800109f62504373871d1f8a14b47e7802b081a041c7ee40e3800213ec6fa800109fe37e400080e300fa03d40068bf106aa210c1a384c30a5a0f5a071c00109fe038c0de80130d12098c1c58df881c7000427d8d791bea33dc64389ad17e237ec1aa835911a902ae027804b0156038a08bc3a703a20d4c19d40e39bd2377455c8cf68157013c001819d00b2000427d8245022e2504373871d015617847cb872f1f9a3efc296802a815702ac0df80e28157012c00084fb01563ea2071c2450006016408b89410e3a1b9c025873504c605fc0c180e31aba2ae47d040e384c613cc206882b109e15c421380e30b5e16a472b41178096045c00084ff1aca2ae47d84117809e000427f8fc881eb06fc07a402b800213cc278840d105629cc2b9842708be176c1a4834b0b9e175c19b8353067200ac08b84a4822706fc203872e81eb211c4bc40d9858e048a02ccd9f0002140c27f810f09f60164773408388be29ca02cc00109fe3bac76b80830696109c770882b081a016437340839dae0914041800109f60fa4770840d00b2257438e83390ae214344a74083810610347704083848a016438e85070ae101661228017000213c432e8683027603544f0880701ea060c0c38273180d001601080f0800313e42a0856b00b215b40028f81000215a4025819d0042016423d830301e23a0c287840d063a3e3461a818d130a0d640bf836d050a09ac10b803c800b01647c084f10ad63c1404380010ad215b4010808301b211ec18180051ef601340788e830a1e10347c6831d0ce2) (ReplayFast.packedGroup 6 0xfc413a800d0c4e0f4a1f8c01f1c6909d601e80d104ea30421b8c85f06e10e3e776838f082e11441f8804f1bf609142aa8e5688a3028c6b343f187e234ba20bc38f001a01340218dfa87e3028c7964397837a21121c7c03d18b902a605485d2871711a424240b9837a02e21b5c0291f1909d661a853d17e103460688ea08377007409440d181a23b820cdc525090503460cd804d01a1066e0cd80d19aba034401e81b9816e08144c1822b046206bc08ec11d09b1066e1b5800d008637c2068cea1007a03440cd804f181a382c3cf86810a22366a0cdceb501a30dac7918187001a013c01e8df1048a144430382e30aaa1a0433f81b90376098c32d8fff0a7605fc068823b03360a5c13a82690d562b5435b4373837a181a1b5c03d18a50a4e15181ae80870914021420188b20a4c03b82011e6d0a4e7ab82018082128c020815d007a0004014839680831164020803d1dbe3a647bd853d1bd1010601e8fbe807f00fc020419186aa105c02083f101860c6411888f104e501561aa884300aa0d1a09dc355069214b4020813b12d502e6009877b071500f622c802900790156261844909ca114201ececf005200f200ac04908d20e3c00a888b00a900f60a280011f1a00f41fd8e82807b00f402780b907a63e3c23481008173013c2128dcf01ea3e1a01ec3fb1d0612a47c7803d08d20f4c36990111046109c1a583c306e60124664403d9f1e11a41e986d320220404411804d084e0d2c1e1836b070a00f40c88201017106466778a731a9500f62af813f052600f46a480b9839e02e40c843d38d021a8c1e98dce89530cac782414580523e0204fc34b013e0514216445188a21374259445980020f6a1cbcecd07f639fa184c459050e0c242dd4191895e06440bf42e5809e012464e422184423aca0dac04f009232b200ac015072d028e24181b509e2081405b86db07f62724138897105ee12a405182e5013915160db812e822b011c2a2407b822a01ea2acc51f0efd0e5e1c78ff7072d0c2618486048aaf02ac81d428988720a243bb455188761a8c35f4549848a37422a2c1bd0d12098c38a420f9ef600dc7e241178a7605fc08b820e894f129c005801117a515062a4854087d70fac6e7800b1869143e2878be7001a360a287c0170a1d129e643800917e1113e63c800917c90b6625382d9001a005c5e043758292151418381ec85b7113c428401985b600641ba8c7c801f154400d800f17fd1546739800d183d0b361668c6900122f5a2a4c00b00222f0a2a0cbe1001231d2299cc13001232a2298c1750b8e05da24ec175093a05da28bc049009a013c632403b830e00ea251c50307b50a26144876104b500d6284850b00690696351868d053a069411d81b70e19108e09280d286af06fc1ab43c7803a0f1a018c01f0061063e000818e866b0cd419e4345874a0d121dcc00108450a4627d8290867718cc19d406b894601aa1b7c4d506dd0dd600d8a0084ef0e941ba422980021092112c2250451020e04183b8829f053c13b444b83f23ffc22545158a2a2f540108bf48a2b007400f8cfe87930f242ea450f80162ffa018c0f70061016e28e805a8817091420580fa8a1b37640148dca89f33c3c0148f0089e7005c0068bec82cb091c0b244eb809a011466244bd80020caa25dcdd71b920ea45f644b58ac61aea187c07f06d103e608880f9079602341f282ef80020c3a10ac21505dd129e16c8bc5001631da177c2f305dd113e00d89a6883b102c20e813c831b0e9c227818c82cb24240b244758d021a8c4e5428380363cca10ac3cb08ea40c202dc3b700b506d605b86db040a0a0c02c827105ee08540da44a5809a154a1abc6810d1a0584393835688670a7400684328927007c1324491809e03d2242c01d009a0992240c247001a010a23dc129126d11be060813e8867007c0278533124610ea20ec6830d4a272a209c2ed04dd101e1db86a887ef091c204901484f7013c13d810687e7109c07943e98a06041422e87e486ef0ddc48b43c7853a012c2dc43c5895e01844bd818087530d540c7c3490a5a10c410940bb9012245201fc45708a600fa01ec0bb031e00f20a1c14301450e7e0de8714873b130c036439589920f5a1bfc1bf037a32f21bdc04f034d0a1e2d282870b590de627d906509c10dd628f861286c30fcc2cc434589f60d0e28f83de82d70f1c0b542b3922e0acc1ea845306c10cee2cc85588673134c26a841e866f000419e433591d201fc3f042198a06086218dcfb51f5217747d8430b84561c62182ce4b189603dc6f540c188620302072c34101ca0cfa181c001067d0bce1d1839e85df23a423787e085cf147c02e83a5090e07ec1bd83430b310b66008801300122f8a166c015001e2efa145c28b059a3dfc2068f88859b102c4d841cb803a072a163c49318ca12d468541c18002018416681c08577013c00689aa836b0bd4176830b060e06d40d742ab8312062c03042a58312062c28081c104aa01820f1c0471fde078a05cc0b906350a461d28345032e0d0482a8485083d06b627284d703590a3e2b085ef0b210a1619f8565067909861ba85a48497091c089423985de0cd2114c2890609089e2268432842f242429741e385761c9c47541938be215220a0c001074e40741b4814106fa0e743ef8351079a0f2c152806c828300040a0837905cd)))) (q (q (q (ReplayFast.packedGroup 6 0x13e477b403b8032016404b84510132156410080a31e9a30940278e270506007c30f863d1e6600ec6de40a381a200a47bb409985ae3e0204bc0191e46006474480970132013c7c940999f4e3d0414e88fb030612646ec409780323d0400c80591d12025c04c8047053a3e947b58dd908f6333412282070b8a3e8c210810f0242104204ccf41053a23ec0c184990a19025e00c8fa680b30064791801900d607bc02c8087809e3efa02cc30300020f6c02c818f069a150c612850f1b7a026471340598ac20c0c02c81f91eae034472384f306e501ae7d08019812e00645588201040a272405b838701aa01dc74182db00d6073c04380a31c423cc479a8c1f003e12e465a84d100c208c408e81d2814701dc7418ab100060c946e4408782ca3cf2035c0a30033035404b80770032080416d8e8300d6021c7108ef31e620ccc60f408780ee01ac26c820100ee0a740438dc9186209140b1406b84023df47858f3d1baa38e461c804f0951006606a809700ee15641e6821b068e109c226834d1f1e3a0c03581c5023e06ac00c81b9022a3cda0dcc1df1b51045608a8c7d13a6331a08fc45507da046e08f837c80d701dc04b80d51d060f341a3821b089a109c483877f09ea156400082a9013e10d404a83f509a611dc4ce837d00d6048c15682c506220b2c138859702fe060c2418db702363ce206ac09700020f6c0dc8291012e0dc406a8469000600041ed850f1c563be4614804f092503561b88291012e07bc7e581ef1ea23c7407183c9038a01b40f7800107b601dc14e80d50976138c10b8191083237aa06ac29d09e6038c1e481c500da091413e823b03220ed4351869b0806106432d867909ce0c1406a4373853a10ec00f8c4c86e30a4404b81ef00020f6c74c8e711c0e363c6028469009e007c00582648523025c0f78eaf1f9a000c7b24237871e3d8a0f7c3c9079a086c22b8347000a113446d4165864a375204bcf451d1a025c1928ddc812f025c03b816503de3cbc03b8efd1ed2013c7ba84690646371c122884504760e5c0db86a319861b4c2198a671ff507be0b280771cf905967898165012e3a347a2829d03de013c234822d048a3772116c0010476405435184030da60dc20f7c29d0002375c71d801713a609147ca83970476332c35183b70cb60d04201842b01ae30ec09289ee82cb025c7468f4b1e323e7402780011c8a378c122837319aa03d47d783b70682100c18e8c470dd606dc30340d98026005c63f409788163c4c0b28e8d1f6a025c03b8f3700ee000414e8dc713a609147b6823b0b8a147c351845f202229cc7b982991ee1025e0b2800106d2407422983a7052208dc23e8497083e01e403984df08e208b40d581ef012e036223ec23700020da480e8453083205540b584db08a90596789847d1d1a01dc2b284ff0032330c79b8047037a15a4103829d108a05942a445699b8e3cbc4e98f6c89ff1594746829109fe31fc65b89d3199d13fe28d8f4488fb3c5c2b48e8d00ee11f466180771e76374c14e84fe88fb3a34148847c8ad33c642b2ce8d19aa011c0de8f650c0e37f2278c4f11f7d15867e180d11eb5150e0688fbe86070c0c73c451b80260452219cefd1ed23dd47188433185d069e3108fe7034d03b600f80f701d913fe122839689e303447ab4397808e0e5a199c04f0665138e6f68bed1aea320414e8047037a1af226cc1531dfd12ce0018f1c8953007c078416384761a6c33c816284fb091414e823b0d3619e40b18115179d077e03e81df04fa3bca251c9d31f51120e7c78dcf1e0a274c7c341139dfa3dd40898f6c88fb3c5c7a48fbb1bc2274c7d6447b9e823e9c7878dd913a63e7a230c4df09ca107a22dc2550b2d115e1e6845902820ee2228ce7900523a02225c4e304661d9a1f0c24906390d5620689bc8607034474a405f807e0d54243805f06050cfe00f84b8866711a424942e7895e10bc2d54285803a0cca046c3cb090e1f8404682ee84e707e41e183328323000419f89470fb2071422d40c385b60b640a08d870016300a01fc48706aa05041818337000200fc0c880c3050a08c422b8272832f0b9c0cb83e100b9105e27f90348817149c24143d389ba135423e4333808a0cca103c51f040d0cce0048332879f1a340d3c29d034e112c312432f808e28e213ac047002209d211bc3cf046d09d681080ac807b0a4417540318b76185426a8952800709d41e9838f007a038c197804f009201340018187081607141e4806d082e1444192867b1c3e32cc31e83b5026600c40528072882f06e4317440b830e33dc288867b1a0e0fc631e832d069a063a197c04f007a0cbc5f8832518390f4e1f880d1071e09d42058417003e0e3c1e480e3038a01b42288e1f1af2181c0db81bd07a6323a228c3251af1102e2058417801a0994234800d0c4e03c434087c7036e37f425a868f1bea1f3c6d9440b803e00746834405876a150a1f8c38f007a09d4071832f038a0f240368bf1064a307430381bd036e2f4c1e9c3b5026601e2197c32917e22f7400b824508f50ca65ee802117f109d613a80d102a63b3c2058d9e82a700a40a9804f009a09f66a48dcf064a3c120a9c27501a20f4c29e8153003e35e20a9c00d0c4e18ac13288590d021a8c382889f08c2118c1c683290c5210140c3866102a60cbc28d860f04fa426c37943d384ea) (ReplayFast.packedGroup 6 0x7404740af80063dea035c05900d600a4782408f808a0592035c059001e01ac01480451b9e03c40108e34811b0074047406b8052022c044810303fa149c66481d103ba0dbc1738f8c80b301640358003030e37a4288867b1f960fc4724406b8082045a02cc05908b20504629801d1e46023c66e4059801e016422c844b00b605040358013001a2f42035c44b00b60504046806a811f0224139808a811b00747938ce30662022404580a70c4207e41e1851880d7112c62b805b8a3e13ec1d2805d09d216241a1405988b20164009800d00b501660a0805900b632cc29380890116080c0c383cb018a05246478c87081e0234122847505c6117c80887ab0801018e04680e30195016e0a08bd280b301140e48059003a010c0538a85091e18847f683990d021a8c38586432066090412181610a6e018c0c1818502fe05f413181f9047a023c16e814e80b3016460e852700ae317202cc1c9043a0ca435a400f801e016473d400f801e01647a2400f80b234ec02d81d500b202bc00782d71e65003e02d81d500b202bc05980b706ca0804007851502521a0403b806a816f075405b80771e6902de02580b70402308c798800f003a099a05bc001054d02be059845900b6075402c8f5d009638ac4d68c2880b70164059805b015e02dc698829f1a72147448f90591a7d02de1b2820117aa00340278d3f096a34e43e786790a2a001a057c05b06ca080402c80b3015e02dc28a83650402003c094868106ae0d94100800f009e08a40358c27051602ea05bc0af00b602cc02c84b5009e02dc00681bb06ae0a042a940b786ca02c61008c28815f016c02c836504023d9c616800d0376061c34082df1b89016e02d805904523d8a04bc4890279016e02c8f5100b61cf407c850480b73d8c02cc05901da3a3202cc0ed1aaa043c07680b300b23e8402580b7012e016c08540598096016471e8dd91f4600844e781bf1f4a08a47cf4059809602bc05880b7012e016415883b706ba1aa420f8497067211cc03c8073036e00e4422817d052a259c091405980b2334204bc0970042012c0788ddc815f012c0578fa3090230f2057c0b1009602bc06a8017081a0e0c2a98bf682173344009810b03c501660de8013009601647d8410f81da02cc291810f1a220634090811c831b31ac023811d007a354c07a8cf0821f03b4087852300024164748410f8a4600043ca80ed021e148c000905902420632087c0ed021e148c0009059031b0634291800120b23e920c6c0771ee5043e17580ed0166148c0009059021e0c3402580b10ef102ee00e80ba82cb029c3304153874a0442076c0ed1a2e05940b140ed816605940c68303009601040ce8c0501b200741318e99024e363c7038627000e121407b87f901da054c32a845f07f204e414a8423024506360b280410006012c624800d008637a20b2c0010e7a03e41b54163800635620a9c6a30d1a17441bd41178006312206cc117030102ce0598f450166036479b80771ead036600080b301f20f6c06c8e671a463bd460a8187009a003400e861f0c7a385c6d3832d0a5a0d34177834681b302cc25e8f62816702cc06c8e70824f049c6c740d980020cac75640b381b202cc78941218002192c1d3830f070102ce01481211e02054c02080b31b51054e01480010e7a3c22090c0f90965047e03b8f70823b354403b8d428037006c0068c2e822b3dcc03b8fa481b30364000832b1f65043e0098cd281b30004195836b00020cac1c78fcb090e022c10a835305dd02ce29e80d91a4a02cc77f40d9982e14f460d40d59bae12945f540af8aa6310a04cc021003e2f62035cf350f9e307a00cc01900d60e6c2788077013200640358037015e035425a81531e6d03560358099046e02be00c806b073600dc05784b51ef5026603b8019006e3ab425a8e82806f035400c806b073600dc7de80d11ea900de03580190736026406a80371eee034479940d580d6006404c839b0336035406c80771e0638cc03b8f79009e080479a8c33003e03c46e640d981320064035819b00ee043c1cd80d501b2083a087c01900d60e6c04c80d5041e0804027807705b6000c1ab8e211b6e1f4c60f40d980063bca06ac09900ee3a0a057c01900d60e6c7e5409980d600640cd8099015e000c77c801900d6066c04c80af00063d74057801900d6066c04c800300020f6c614804f135a38aa057c01900d6066c1cd8f1d003201ac0cd8099073603547e2806b00020f6c00c839b189201ac00c839b031e0d340c387cf1c9202bc6f440d580d600640cd8099073608dc7e540999cf601ac1e480190736010404c8ead038a038c0c8806d080610646c784791d3239c4602853f1c0d0266035809903f200641cd80411b1e3a9c7388c051932381c04ec01f04e9026600c806b073601040be818104c61254118809d0272381c6c78e991ce2301402780ec80d700640cd8fa11e8a3c4c00c8e8d00d6026205bc0770002371c05b84251ee502de07a8f6c8133000404c80a3884a3eca04ccf971bba013c07a8fa8812f38ec71f84911ae501ae03b80010032148c82c806b007a3dca035c0010032148c82c80771ee6000400c852320b23a340c68315077e03642588779008e334a02cc2470ef100ee13b822f09d1006600c8f57003201ac01d820501120c0c06883251bc900ee02c80190076)) (q (ReplayFast.packedGroup 6 0x13c0d284690119016628987e4809311a408081a48077002c07a400d80323ae47738ed7007601240068c111c1e007c02f804b009e34840628ede801b0034608404980323b5c01d88110092383c00f805f0096013c69080591dbd017e0df8fed048a367a02cc1c504360f3421783470356055c1fa845506fa030c03d4049981a01dc604403b8402050408f4019807601640ae801880773b14015c1211dae005c15a8ee105863bac0158edf04023044006805f1d9e12d4777803b194e012420d801f1c1d017e15a8eeb1dc2102407d402b9dc2057c05a8ece802f048476b8ee11dce005c76f82011822367c12281291dde1494195805f1d9e0944775840d0a5e085c340867f052a404437d802a8253304477082b70a2219ec340863d2022208c2138e0f07620d2202fc38d04f20ae200bced71dc204842938d9f002e11d4170901102da3b3c093805f1dd630444d98e0e81ab36947788ca91c2a103406a405f8a4e017a093c55f082d04860ae80551dd9047e16b8ece823b37c403b8dce822f07140aa8190822b05543ed411383b208643f2825d1195043e18c825d0a61042e3008614820f122c1138212806b140c1d2803506820f742704103905e187c47e86590c7a151207ac40d04f503c63f2830b0e4103b6281849d059e036631d864106810356024831c81a3041427040cb93021c7c47e40c5879a0012061c3cd10f6028417d820c817f0ecc20c8340817b013c45440bb809e011c66240af809e02ba05cc45d0ab60fbc26f84cf088102de3128621053a0962059c2011845006e1b284eb003502c660b8d25050a32b2022c0450096011c6344045995a0114692405d825605ca007c05d001d02be0238cda80870f240e28042812f002420d400f8a2e003c693408f853a0cba046c6d320223fec47681068117002404740758a02116a035c4df0809018e1728220800b121c002405d809601aa02dc0551cbd00de01b800280b3057400140558032000a020c40d07c100ee290803a807f01741a2833b006a0c4c1dd403b89f60edc37181e1068201e42a7849f059217ca01ac4e906c200ea00dc04918d1003e0228cb0800f17cc2a3400380063a340018e7b0006001c007820102820102007c003001e006c1818127006a3a6200dc03f000e000c02a80590186301400d8e7080b305040148d0e80ab001c001800f0112022c29381fd020607440ee836f05ce3ab2021c0e300d900fe001800f1d5d001e0018007040200fc020c0291d05001e001800f05b2001c06880359d5e345c1c58c04800f000c00782d91d5e3a6468b8c051932007404680450c4e0f3c738400380063d1400180071aa9006e00e804b034d001e00380031bb9001e00380031f2e005c4e8819f1c81001e00d80070006003c01a8ddd00020914021805b0a3e0102021c3a11f6a128c7894035800e000c01a80430a1a01dc6e34043802e3e84293841d1edd010614c8114803701040078003000e016400d804300c60eb44bf85c5097e046405e80728037000c0078007008201647da801b00aa147c2e2845f00ea091c04b80af053a0c8c60c829b01f502be12383f7202a10346e340979e1e0f1c61e40759f463dc46218f151342007404b4055801e000c003804100b23ed402a8063848e016e089807708f501661d3805900020cdc80e835d06b60ce41ec81aa80b30e9c0008337203a114c2ae90ae80ab310c00e8fab18863c54006804b053a06fc47e4043823e3e8a020c00700063e8401a8fb1016a3dba01ac5270241001e0078003000e3ed428d8cd0800f001c0018fa0800f000c003801380ee3dba003c00f00060bac0038f1319a20724293801300020cd41c28ddd048a261c7d980570635001e1758fa88007000c69d80430096000c01a80550402010461280591e660d3c00e800d030e001c0e587751b7901661008c25003a00340c38f4d0096172415d81b71eaa0edc158834d00ea1982020c0030086010401a805500b20074006804b08363d4202cc0410006010c01a80550402012c611850f0a2a106a02ac0551ead00d60018f57001e000c021804100ee0164100815100b632ec61280a7003a00d202dc06300b500d60de87c70cf619f431e8fe7006a25b40fc817d130602fc119822b0ed5018e00e820102a2012c20d8cb9037a172202dc20102a22f2428a81e280b33cdc225805b06fe016461481510096172202cc0631ec5010e02180031a75010e02180031ead010e0018041008608040018c29001a02c41c58f5080873d5c0218055828201dc79b404380ee010c79b806300a9010e6148cbf011a3be2020c00f1eca000e00780590082000c021406b809e179a001c0031ab201ac0148047016631ca035c02908960a740ce806b01b2098c388839f015e02ce0a08d48815f0b1c02d8c6880d7359c0318d48808701040078d6880830164007806b00860a740258041001a007424785508083000c03580411891010e020804b0006313c00680431bd901ae02c800f0052012c03580af053a112c0598063016e147c1038f8b048e02e44228cc9036e00040e640b7833a120a059cf8d02820152057c19d01b2098c14e804b047a1c4435181bf091e315c1758c3480d7112c0258f8f00b63f7407a8dfc80c70d640a0813a80b301640b180291a5a3524243808b0796018c6b3405980d6016401480ae811f) (ReplayFast.packedGroup 6 0x35c2b885730fd208ec01280fd0a0e098c14b818104d207e404a86ad03460c5c3be40db801629cc4158463084e16a41a582630786119c3e880ff07120ef2066cfff201e03343f440d1849218943f9900f019b098c1f9882a818b0c042b181cf00860aac2f6841900e9027e2b183c504aa0a3a03ece4100fa383c01680538602014c4b882a30555014e100830100a6006c0c58001013e134c03587b506960dd4091813501b1027e00d8301031603d41a88353000201b40478123013e075c0ec80d8813f00040bb81af00d204dc101805c811f132c263834a803703d41a883530002415400d40538316238c0008205011e0aac0d0878503b2014a047c1d7052501f67078037005f383c03e81a900a9008e017818b011e008a03ece0f00aa395c0e3807d011f0004017852d0316062401a80bf0086039201ac0e3089603d40e3828d013e0ecc021806d011e180c01a409f81ea0a340e38001068213841ef81e909ea0f12047c043018200d413685aa8047008c04f878507660342042c1cf000501f60168e3b035238647118e4500be38f2016c02d1cad0146028805480e703340eb81fe805b044401e80010e7a00b408f813b0222383c70f806191c6033402cc1d702d100b6016811f02760444707807f191e014600083a706d20acc03983e70232235a016ce0f0222047c09d8e2b00a200041ea807f00fa073c02c8061070a00b426a8697020e18142d58263010a070c729808f1ca1021638a8e58805b0e8c179816b0059018603f8001010a0cf41a082b309ea114c26b848b0c0a0a1a02cc465039e00042af857700c2186412a817700b2082c29a8697083205ac01683b905e6046a03ec111023e04ec03f83d51c56011c0288001018a036c1c2813d0a8202dc03e810e81b7157c088811f027601fc7158051033a00041a082b309ae122c490858702ee06dc1b3818104c61c5472240c582220f54000814f070a0d0423082b280ff000424380f5018a001403f846d01b60f2c0fa808502aa13d4184813e829f04f40478e42827b394c684815917f5023e71f85dd03861874047413b80aa380208fc15d00aa383a088ce3500ee389c0148e3c81d70004155806102e6088c0bd40b580ee3e3204cc36504023042046cec506ca0804295804f071e0034046868118221e7c707408d90360adc475407d80fa026400e8bf680e301c40468ec480e3000428e9059016a01c47b140b59e920236114808c814700b4216834a811b028c7768071823e075405a8055011a18240e381110886003c0c580eb03d610e412d82cf060e01c411a813a81d700a40758559008a0102088c0550c12075414481c7011a02d408f8111005206d4020cf85186e374c7c880411c6d0446088811f00523dea051ced700aa13f4051410b8ac609b4085411f82a6008c02a84b51dbe047c09e838f1db504f60118055096a3b2208fc023018f01547304023818e071c7764011889e008c008409f825a027a063c0c709f60fec2128c5c818f13ec1fd82af084a047c07a8301069a0d4419381830312031c09d8785027a051e0458ce682530c1c17b81ec823f13ec051401180222f1a080c1cf00b9039e24d84a10b2d01ce1d7807307ea245a069d05501cd01be092806f117e034a05cc9eb037e09fa055c0ab0aae0434544401597be0cb467d400f8dfe2434224400786421c8c1a440039aaa001c6b280e50006040400a800f060e0172007c0071aca000c22581d501ca003c05c802f031215dc00a8105087207ac0d68d670af6160c1e2410592e61cfc1eb84d5073a1bfa072c00300f713f41bb82af00f602fc2968353060e25c403680d90092006e12781fb01c900560038d6503aa35a4639801b1aba00546ac401b800e35940ea800f003504060038d65040e359a05cc44b0006148405c811f0999023627e81db0a4204040d8400f811a000a003c0031aaa001c09e851f0172003c27e83fb054234ec0148d4d17ae3404692800918d100be27e817d0eee05fc0b9817502de00ba003c00f1aaa04f40018567089604140038d668243133c276854c823f047c43c84c309aa1bfa082c4fd03b6148425b40078006112c27e83fb000e09ac13681290556041407d845d05a213d42a6811f07ca21e41ca84c309aa0a1a003c00302fe062c29d818104220bf40bf87cb000e166c1748348800f14ec0c0821105fa1f2c27a836d0896000c27e81210b560d1c21887b510f2001a090c44b000613f41fd818106da084417e83c50b560b9c27a835f06c6047c26f8006801f003c6aa4049828e048a01ac003060206240c58377064e0a341a883e9020a13d4290837904220ecc23782a8801f000c09e8567006a34ec00181a9055e13f41fd800f1a0a04845ed400f801e000c6b48d2d0092356209ec51d000613f482c8d668277062c28e84fd055604140c94129800613f40be82f5042207940b941219ac231bc69b80091a51006e00d8d46823f0be41a3401b859a35345eb8d451a0211a400d84928013011c004801f016d043e04c8d028203062c409817081f713f40ba817703d20aaa07ac37700a9030e298810f04b6066430c40238046002c227405d8a0215dc152805c8173238c0ed84fd086e13bc0618239031605c412980b8818713f40ed8415088102d602a808d89fa0fea02cc50300b101ee2bb810509561f9412a82aa80bf))) (q (q (ReplayFast.packedGroup 6 0x1cfc1e180b1003a00840d1868d07c6189a00ac047004a01dc7c6804700aa004c02c800102ee05e4003814b11f20aac17e8209031607b406781b703f200941fd805d003a03d400d8141021a00e409185e90682100c0288035008200c400a83ff07fa017c14e85bf1ab6038403380270195014602a801300b2062c0008177019e05e4003814b055623e410481ed0036048c2f48341028200943c585bd002a3cb4020c04f0096356200ac001008e01540bb801300b205e4003814b0316033c0f6801b003a0aac17e88f9024617a41a0840307f603d4086834d028208240db81f9004a060c01883fd084e10a4070834b078600d40d186870d1a18f43238627002a024c04880dd01d2009c40c82bf189a31641c48391029900d60128f2c80631b847f381a31e59001e02a8059031600040bb80cf060e075c0f381e905a6001c009801b004a000402a83fb005a048c0478148800f0004023805502ee0b540f381d7002601640c58025000e0fec02e8077001e13943ef873f098201040da8045079a02ec77f4025806a009402380550062014201ac03500b60094000804700aa0fec03b801d00ca05dc0db8075030207e403d806100fe040461a8cc9013a3e1a03fc025008e01dc6a4407b83f2011c02a800107f601dc00e804b03461a343e98c3480eb000402a817700b6157c012801300b206241fd84af05aa01d417887df0b421bfa032c05b0abe00940238055002601640c4818b00020fec02e8077003a095425782ab078a0604235843d0b6a160c17e8d490dfe0fac0108a7d0096109c37380b70802178c7c74061810a03ea02dc025008e01dc7c58013089600040238025006a108400e805507f602ac02c818300ee103461a80f700c21424431405180ee3c1201ac11d004b015400083fb00f62fc4032804700aa00c4009807b00ce01640c5802500f2042c07a828d01c60d442b1808303120f1400083fb026a016c040801b00ba00d462d8c1d094e2f4c06686d10d16191402840358026000402a83fb006a315c03dc055002601640c580250062019401a8079021603d414680e306a2158c0418189078a007409a805b069a060c03d8df500c209340578f2880f7004c012806500aa00c403c801d00020fec07a828d01c60d442b1808300b2062c0c483c500fe007c085813500b602041a6801b030601ec6d9804f190e129c31386210d1a190c367805080b7016c02a407b803a018452e824c80f301e403d807f802603d41a6805500b2060c7e480611bd101ee00980f5069a015402c818300f63f7c0308dfc80f7011c02a801300ba03d41a680590306017c79580611b6501e60338001008e01541fd805d18be017c60e4067800201541fd8c4880cb004c02a80f900fd018602e8047003a002c07b832d088e0d5202dc059031604ac1da807880a3013c0098393038602b434c806500ce07e41e180a5024a060416080a10115004e0288fb5002600740008ed71f660154018842507f6016439e8f131f5231040c18f97003e013c6ee800b105e09343e9861f0cb20d34284870b0c7a0cf409783850919004e009804680a3011c03b8f6f1dae015402d8f131dae011c02a805d003a000402f8f9700a20fec668800918810176762806100ba0152030c04700ee018479b403581ea0d4418081890316009401a40619df23b14030800100aa3d141fd83010036062c04380951ea203e40a0807f00f603b40168123011e04a40a44095803a03d41a680550602060c0cb80b3055e02f412640879bd2015407c807f1b8901867628f45009e03d41a680550602060c00e8061049a3702030c00100aa0fec614405d80623d8a02dc0311f65011e0238ee080b3000421f40318002238c195805902e605dc31b805d060e095416281af036605e427a86150062131410f40479f42011c0a28f56808f01547ea806100b600041fd8301030603d41a6804680c3018402940838182098202dcfd500aa00041fd805b1be101ee180818901e207dc235402580aa1ac4035807b004a01fc2944073800207541e983c10a3e112c2a54047803a30946de8ef7008e0932035c301031601cc0294047809e011c7a681411975016e035805b060206240c5818301ea0d3400d852d003a021c0408563004a042c629801f01ee0cb431f8663012a098c04140958316007407980eb084e030409a8a590245021e00e806b00b60c040c180f5069a01fc629824d010e3c8a045c7d50245020e629801d010609247e9407d82ce05fc17f817c80d7057402a8ee08053000418c831103e618da00ece41003a38ac0148e3480bb238c0b4403788d20a74116402f81ea0d441a9802d00ba241c1e8811502b500b607a835100360c0407685390146048c3c2809b0551007672b801d1c1e38ac016802f1c9900b60168e48805f00bc01b807d1cb2017c70f401d9c56383c0168e491c82047c09d801d1c9900961808189031603d41a8801b0002031404f8081004a12bc2cf85ef0ba500962b1818104220bf42e985ad0bda030200ec3010312062c0c180f5069a0d4407183d50ac62fe4040801d018a341c0458c8f038201ac13680c109ed00761ea8bf900fa387c6bc800b005e393c0278adb15be0c040c4818b0036112c07a828d1caa0f14206824901a20074683804308fe04d409180cd0da21a2c06d86dd0dce195437b86a506aa) (ReplayFast.packedGroup 5 0x11c00e8c0713663652006c003001e3bac00080130752001c063800d1d7201741238013000600740008011049600545e38c1314421cf4046825e802b01741238003008e007400f89b3144231e2008c003008e007460789b31b390036001800d00b9003e0018e610006003c2af800100260ea40ca80e3000e017400e852d0212001400a8341002e01b41da80e703e202e40318011047e095c7f687310ab6037c3f6850b0f89005e001805d001a0af200ac0050026015c2af80e3000e000c20c81550106030416084bf099214a42db831f09ee104c2e9400580260004002846d079612b2007c003008e00f476f80070026000405f80430cca08a42af80e30a5a020c03680c10b6e0b0425f84f7078609bc17683070092036420384030ce23bba003c003002600040038eeb00120ea425e800f0352006476f8113002a005a00cc00f0012004c002846d0191005e0018eeb008e005c20680190d0a3b9a00cc003008e0354609401780060044023801d17ca36946ce833f18f10056001805d0492367a007c00300ba00ac7304007800e00260018eec800f002400780030352049c76f8eef008e11a4009852d000e000c00e8d9f1dce3044005801f090a12e46908117194d003e00184bd1dd9002600180090032398a004c00300ba0ad400b8e60800f116400940038026000c0038089002a050407c8025000201541fd805d003a31747968ce700123f82003c0070026015402c8015003a009407a834d0306003c1268dfa801f0154012800107f63172003c007002a003c027804d0041003e0038055002a004c02980251e3e012c6ad4007802a004c012800305520c1c000818105da0bdc00d812301b204cc02a812d0285000e023800f000e0154009805900060894012800107f6006c0358023041200bc01682ab028204c416880790152048a011c01300aa01ac0128f2d00260154001805900d6001c112801b031605e41b681ed024603b40a08041002603d41a6802500aa01640c1800107f600746fd824d18b90086009805500d600946974015808e003e01280b4800f004c000805507f6001c012800f09ca1cfc04d844509ba01640018225031601c400a806902420f0409140158026000402a83fb000e009400784e50e7e026c26e80590006089403e825500e60aac0918209026e0a840824007800e004c07a835100aa06a402c800107f60abc29c8022800f01540d4836d00aa004c00180590316039412d400380aa004c02c817903f2009400083fb02ee06dc003814b0556082400a84390006008407a834d18ba009402a80590306051a010c0250002011c02a801307f601dc007804509ca)) (q (ReplayFast.packedGroup 3 0x3dc12682650cb2198c14a818302e605d4037823f02460c7409c83f901dd00160078001002600241d4800d000e000c0a08487005200140614011800e000c75c400f8026002400083a9001a001c0018047003a08a4157803d00c63b7c0078c071d7e327400f8096801f000c023803d1dbe001c00682af00c6004c004822900020ea402e801d0132017c00f8da5195214cc41780f70756063c32c863d069a0d540198eeb014e02fc0218d20801b000c776800d0006003c775801300020ea40038047003a08a401f8edf0022396c5fe8e65003e00ec6c0401180060174023801d048e00440278555006e304a008c0070006) (ReplayFast.packedGroup 2 0x4700ee00040018ece8003004c296801d0006017400680470026001476f80110132007c02f804f00023694005800708be0992000c00300260024071800101a6367c003c0130012063c1a68047003a000c00680051dbe004404c801f009e0004005882f0206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30347 : (runProg 6 (evenMask 217) (s30347,get4 s30347 0) p30347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6279 := (m.poolC false [10, 54] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h57 h66 h67 h73 h77 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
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
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have good : Claims4 f s30347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4977,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1180,Z5942,Z1180,Z1180⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6796,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3250,(R (R Z7307 u19 19) u75 75),Z3250,Z3250⟩⟩,⟨⟨Z303,Z5061,Z303,Z303⟩,⟨(R u96 Z1440 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2349 48),(R Z6909 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3495,(R Z7524 u105 105),Z3495,Z3495⟩⟩,⟨⟨Z588,Z5410,Z588,Z588⟩,⟨(R u32 Z1629 32),Z6392,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2557 113),(R Z7058 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3763,(R Z7645 u105 105),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5706,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6594 u35 35) u59 59),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2984,(R (R Z7202 u19 19) u74 74),Z2984,Z2984⟩,⟨Z4896,(R (R (R Z7750 u55 55) u105 105) u119 119),Z4896,Z4896⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4997,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1221 32),Z6012,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z6830 u35 35) u89 89),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3321,(R (R Z7343 u75 75) u89 89),Z3321,Z3321⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5178,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1490 u13 13),(R Z6202 u74 74),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2388 112),(R Z6963 u19 19),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3559,(R (R (R Z7548 u55 55) u105 105) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R u77 (R u73 Z663 73) 77),Z5470,(R u77 (R u73 Z663 73) 77),(R u77 (R u73 Z663 73) 77)⟩,⟨(R u96 Z1656 96),(R Z6450 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2714 113),(R (R (R Z7103 u19 19) u55 55) u119 119),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3859,(R Z7668 u105 105),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5751,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1954,(R Z6642 u105 105),Z1954,Z1954⟩,⟨Z3035,(R (R Z7224 u19 19) u74 74),Z3035,Z3035⟩,⟨Z4915,(R (R (R (R Z7778 u35 35) u55 55) u105 105) u119 119),Z4915,Z4915⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5017,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1309,Z6056,Z1309,Z1309⟩,⟨(R u48 Z2249 48),(R (R (R Z6852 u35 35) u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,(R (R (R (R Z7366 u35 35) u55 55) u75 75) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z401,Z5256,Z401,Z401⟩,⟨(R u32 Z1534 32),(R Z6232 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R Z6989 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3619,(R (R (R Z7579 u19 19) u35 35) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R Z748 u13 13),Z5579,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6492,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2778,(R Z7127 u89 89),Z2778,Z2778⟩,⟨Z4733,(R (R (R Z7698 u35 35) u89 89) u105 105),Z4733,Z4733⟩⟩,⟨⟨Z1103,Z5810,Z1103,Z1103⟩,⟨Z1976,(R Z6714 u74 74),Z1976,Z1976⟩,⟨Z3109,(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),Z3109,Z3109⟩,⟨Z4935,(R Z7800 u105 105),Z4935,Z4935⟩⟩⟩,⟨⟨⟨Z267,Z5037,Z267,Z267⟩,⟨(R Z1359 u74 74),Z6098,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2300,(R Z6884 u74 74),Z2300,Z2300⟩,⟨Z3425,(R (R (R Z7497 u19 19) u55 55) u119 119),Z3425,Z3425⟩⟩,⟨⟨Z521,Z5342,Z521,Z521⟩,⟨(R u32 Z1577 32),(R Z6284 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2479 112),(R Z7021 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3701,(R (R (R (R Z7614 u19 19) u55 55) u105 105) u119 119),Z3701,Z3701⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5637,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1869 u116 116),Z6538,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2924 113),(R Z7157 u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4778,(R (R (R Z7727 u55 55) u89 89) u119 119),Z4778,Z4778⟩⟩,⟨⟨Z1131,Z5855,Z1131,Z1131⟩,⟨(R u48 Z2048 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3176,(R (R (R Z7263 u35 35) u59 59) u74 74),Z3176,Z3176⟩,⟨Z4951,(R (R (R Z7851 u55 55) u59 59) u119 119),Z4951,Z4951⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4983,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1191,Z5956,Z1191,Z1191⟩,⟨Z2144,(R Z6808 u19 19),Z2144,Z2144⟩,⟨Z3264,(R (R Z7320 u19 19) u75 75),Z3264,Z3264⟩⟩,⟨⟨Z314,Z5068,Z314,Z314⟩,⟨(R u96 Z1450 96),Z6168,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),(R Z6914 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3521,(R (R Z7532 u35 35) u105 105),Z3521,Z3521⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5414,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z6406 u19 19) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7067 u75 75),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,⟨Z3813,(R Z7650 u59 59),Z3813,Z3813⟩⟩,⟨⟨Z1016,Z5716,Z1016,Z1016⟩,⟨Z1927,(R Z6604 u105 105),Z1927,Z1927⟩,⟨Z2989,(R Z7207 u74 74),Z2989,Z2989⟩,⟨Z4901,Z7760,Z4901,Z4901⟩⟩⟩,⟨⟨⟨Z153,Z5001,Z153,Z153⟩,⟨(R u96 Z1236 96),Z6026,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2193,(R (R (R Z6835 u55 55) u89 89) u119 119),Z2193,Z2193⟩,⟨Z3326,(R (R Z7348 u75 75) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z356,Z5198,Z356,Z356⟩,⟨(R u77 Z1508 77),(R Z6216 u74 74),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2402 48),(R Z6970 u19 19),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3566,(R Z7559 u59 59),Z3566,Z3566⟩⟩,⟨⟨(R Z693 u13 13),Z5480,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1723,(R Z6458 u35 35),Z1723,Z1723⟩,⟨(R Z2731 u119 119),(R Z7111 u105 105),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3868,Z7679,Z3868,Z3868⟩⟩,⟨⟨Z1070,Z5760,Z1070,Z1070⟩,⟨Z1958,(R Z6650 u105 105),Z1958,Z1958⟩,⟨(R Z3049 u115 115),(R Z7228 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4923,(R (R (R Z7787 u35 35) u55 55) u119 119),Z4923,Z4923⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5021,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,Z6064,Z1317,Z1317⟩,⟨(R u48 Z2261 48),(R (R Z6859 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3385,(R (R (R Z7373 u55 55) u75 75) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z471,Z5283,Z471,Z471⟩,⟨(R u96 Z1548 96),(R Z6246 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3639,(R (R (R Z7586 u19 19) u59 59) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R Z775 u75 75),Z5584,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6502 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2782,(R (R Z7133 u55 55) u119 119),Z2782,Z2782⟩,⟨Z4739,(R (R (R Z7703 u35 35) u59 59) u89 89),Z4739,Z4739⟩⟩,⟨⟨Z1114,Z5814,Z1114,Z1114⟩,⟨Z2010,(R Z6720 u89 89),Z2010,Z2010⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7249 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4939,(R (R Z7812 u55 55) u119 119),Z4939,Z4939⟩⟩⟩,⟨⟨⟨Z287,Z5044,Z287,Z287⟩,⟨(R (R Z1385 u19 19) u59 59),Z6114,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2312,Z6891,Z2312,Z2312⟩,⟨Z3451,(R Z7503 u35 35),Z3451,Z3451⟩⟩,⟨⟨Z531,Z5368,Z531,Z531⟩,⟨(R u32 Z1581 32),(R Z6352 u19 19),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2483 112),(R Z7039 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3708,(R (R Z7625 u19 19) u59 59),Z3708,Z3708⟩⟩,⟨⟨Z922,Z5646,Z922,Z922⟩,⟨Z1880,Z6552,Z1880,Z1880⟩,⟨Z2958,(R (R Z7169 u55 55) u119 119),Z2958,Z2958⟩,⟨Z4805,(R Z7733 u35 35),Z4805,Z4805⟩⟩,⟨⟨Z1139,Z5861,Z1139,Z1139⟩,⟨(R u112 Z2064 112),(R Z6754 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3184,(R (R (R Z7268 u55 55) u74 74) u119 119),Z3184,Z3184⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4988,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u119 119),Z5974,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2156,(R (R (R Z6814 u19 19) u55 55) u119 119),Z2156,Z2156⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7329 u19 19) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z323,Z5096,Z323,Z323⟩,⟨(R u96 Z1457 96),(R (R Z6182 u19 19) u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),Z6949,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3528,(R (R Z7537 u35 35) u59 59),Z3528,Z3528⟩⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z5436,(R u77 (R u73 Z645 73) 77),(R u77 (R u73 Z645 73) 77)⟩,⟨(R u96 Z1648 96),(R (R Z6422 u19 19) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u52 (R u51 Z2638 51) 52),(R Z7086 u35 35),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,⟨Z3829,(R Z7655 u35 35),Z3829,Z3829⟩⟩,⟨⟨Z1023,Z5724,Z1023,Z1023⟩,⟨Z1932,Z6620,Z1932,Z1932⟩,⟨Z2994,(R Z7212 u74 74),Z2994,Z2994⟩,⟨Z4906,(R Z7766 u59 59),Z4906,Z4906⟩⟩⟩,⟨⟨⟨Z162,Z5009,Z162,Z162⟩,⟨(R u96 Z1244 96),(R Z6035 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2232,Z6840,Z2232,Z2232⟩,⟨Z3333,(R (R Z7353 u35 35) u75 75),Z3333,Z3333⟩⟩,⟨⟨Z365,Z5225,Z365,Z365⟩,⟨(R u32 Z1520 32),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),Z6974,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,(R (R Z7569 u19 19) u35 35),Z3591,Z3591⟩⟩,⟨⟨(R u77 Z705 77),Z5505,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6468 u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2750,(R Z7118 u89 89),Z2750,Z2750⟩,⟨Z3875,(R Z7689 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5785,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1966,(R (R Z6690 u55 55) u119 119),Z1966,Z1966⟩,⟨(R u52 Z3067 52),(R Z7233 u74 74),(R u52 Z3067 52),(R u52 Z3067 52)⟩,⟨Z4927,(R (R (R Z7791 u35 35) u55 55) u119 119),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z247,Z5028,Z247,Z247⟩,⟨Z1333,(R Z6074 u105 105),Z1333,Z1333⟩,⟨(R u112 Z2275 112),(R Z6864 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,(R Z7389 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R Z480 u9 9),Z5299,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1558 96),(R Z6256 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7005 u35 35) u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3666,(R (R Z7597 u19 19) u35 35),Z3666,Z3666⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5614,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,(R Z6514 u89 89),Z1845,Z1845⟩,⟨Z2786,(R (R Z7138 u35 35) u105 105),Z2786,Z2786⟩,⟨Z4746,(R (R (R Z7708 u55 55) u89 89) u119 119),Z4746,Z4746⟩⟩,⟨⟨Z1122,Z5840,Z1122,Z1122⟩,⟨Z2021,Z6726,Z2021,Z2021⟩,⟨Z3153,(R Z7254 u74 74),Z3153,Z3153⟩,⟨Z4943,(R Z7824 u105 105),Z4943,Z4943⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5048,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z6130,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u77 Z2330 77),Z6896,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3456,(R (R Z7508 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R Z536 u9 9),Z5372,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1601 96),Z6362,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2507 113),(R (R Z7044 u35 35) u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3733,(R Z7631 u19 19),Z3733,Z3733⟩⟩,⟨⟨(R Z931 u81 81),Z5676,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6568,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7177 u74 74) u75 75) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4831,(R Z7738 u35 35),Z4831,Z4831⟩⟩,⟨⟨Z1144,Z5866,Z1144,Z1144⟩,⟨(R u112 Z2071 112),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3193,(R (R (R (R Z7274 u55 55) u74 74) u105 105) u119 119),Z3193,Z3193⟩,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4993,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1209 32),Z5990,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2179,(R Z6820 u35 35),Z2179,Z2179⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7334 u35 35) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z336,Z5123,Z336,Z336⟩,⟨Z1479,(R (R Z6192 u74 74) u89 89),Z1479,Z1479⟩,⟨(R u112 Z2378 112),(R (R Z6955 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3540,(R (R Z7542 u55 55) u119 119),Z3540,Z3540⟩⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z5460,(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u96 Z1652 96),(R (R Z6442 u19 19) u59 59),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u52 Z2648 52),(R Z7093 u59 59),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3847,(R Z7659 u35 35),Z3847,Z3847⟩⟩,⟨⟨(R Z1040 u116 116),Z5747,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1944,Z6628,Z1944,Z1944⟩,⟨Z2998,(R (R Z7219 u19 19) u74 74),Z2998,Z2998⟩,⟨Z4910,(R Z7773 u35 35),Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z186,Z5013,Z186,Z186⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6048,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2241 u75 75) u105 105),Z6847,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3341,(R Z7361 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z380,Z5241,Z380,Z380⟩,⟨(R u32 Z1530 32),(R Z6224 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R Z6984 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3615,(R (R (R Z7574 u19 19) u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z724,Z5519,Z724,Z724⟩,⟨Z1752,(R (R Z6480 u55 55) u119 119),Z1752,Z1752⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7123 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3881,(R Z7694 u89 89),Z3881,Z3881⟩⟩,⟨⟨Z1096,Z5799,Z1096,Z1096⟩,⟨Z1970,Z6708,Z1970,Z1970⟩,⟨(R Z3103 u116 116),(R (R (R Z7239 u35 35) u74 74) u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩,⟨Z4931,(R Z7795 u35 35),Z4931,Z4931⟩⟩⟩,⟨⟨⟨Z256,Z5033,Z256,Z256⟩,⟨(R Z1355 u89 89),(R (R Z6088 u55 55) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6876 u59 59),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3417,Z3417⟩⟩,⟨⟨Z517,Z5307,Z517,Z517⟩,⟨Z1572,(R Z6276 u75 75),Z1572,Z1572⟩,⟨(R u112 Z2475 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3675,(R (R Z7602 u19 19) u35 35),Z3675,Z3675⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5625,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,(R Z6524 u89 89),Z1853,Z1853⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7148 u55 55) u119 119),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z4769,(R (R Z7715 u89 89) u105 105),Z4769,Z4769⟩⟩,⟨⟨Z1127,Z5848,Z1127,Z1127⟩,⟨(R Z2028 u119 119),(R Z6739 u35 35),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3157,(R (R (R Z7258 u35 35) u74 74) u105 105),Z3157,Z3157⟩,⟨Z4947,(R Z7831 u105 105),Z4947,Z4947⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5053,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),(R Z6142 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u77 Z2337 77),(R (R Z6904 u19 19) u74 74),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3488,(R (R Z7515 u89 89) u105 105),Z3488,Z3488⟩⟩,⟨⟨Z569,Z5380,Z569,Z569⟩,⟨(R u96 Z1605 96),(R Z6376 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2553 113),(R Z7050 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3759,(R (R (R Z7639 u55 55) u89 89) u119 119),Z3759,Z3759⟩⟩,⟨⟨Z967,Z5696,Z967,Z967⟩,⟨Z1911,(R Z6582 u35 35),Z1911,Z1911⟩,⟨Z2978,(R (R (R (R Z7184 u55 55) u74 74) u75 75) u119 119),Z2978,Z2978⟩,⟨Z4868,Z7743,Z4868,Z4868⟩⟩,⟨⟨Z1148,Z5871,Z1148,Z1148⟩,⟨Z2084,(R (R (R Z6775 u55 55) u75 75) u119 119),Z2084,Z2084⟩,⟨(R (R Z3233 u55 55) u59 59),(R (R (R Z7287 u55 55) u74 74) u119 119),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4978,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1185,(R Z5946 u59 59),Z1185,Z1185⟩,⟨Z2136,(R Z6797 u35 35),Z2136,Z2136⟩,⟨Z3256,(R Z7308 u75 75),Z3256,Z3256⟩⟩,⟨⟨Z308,Z5064,Z308,Z308⟩,⟨(R u96 Z1444 96),Z6158,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R (R Z6910 u74 74) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3496,(R (R Z7527 u55 55) u119 119),Z3496,Z3496⟩⟩,⟨⟨Z590,Z5411,Z590,Z590⟩,⟨(R u32 Z1633 32),(R Z6394 u59 59),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2558 113),(R (R Z7059 u35 35) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3764,Z7647,Z3764,Z3764⟩⟩,⟨⟨Z989,Z5712,Z989,Z989⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6596 u35 35) u59 59),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2985,(R (R Z7204 u74 74) u89 89),Z2985,Z2985⟩,⟨Z4897,(R Z7751 u105 105),Z4897,Z4897⟩⟩⟩,⟨⟨⟨Z141,Z4998,Z141,Z141⟩,⟨(R u96 Z1229 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6831 u89 89),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3322,(R (R (R Z7344 u35 35) u75 75) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5189,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u77 Z1500 77),(R Z6204 u74 74),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2389 112),(R (R Z6964 u19 19) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3560,(R Z7549 u105 105),Z3560,Z3560⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5473,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1657 96),(R Z6452 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2724 113),(R Z7107 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3860,(R (R (R Z7669 u55 55) u105 105) u119 119),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5757,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1955,(R Z6644 u105 105),Z1955,Z1955⟩,⟨Z3041,(R (R (R Z7225 u19 19) u59 59) u74 74),Z3041,Z3041⟩,⟨Z4916,(R (R Z7779 u35 35) u105 105),Z4916,Z4916⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5018,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1312,(R Z6058 u89 89),Z1312,Z1312⟩,⟨(R u48 Z2254 48),(R Z6853 u35 35),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R (R Z7367 u35 35) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z403,Z5262,Z403,Z403⟩,⟨(R u32 Z1535 32),(R (R Z6242 u19 19) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R Z6992 u35 35),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3632,(R (R Z7580 u19 19) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u77 Z764 77),Z5580,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1796,(R Z6494 u89 89),Z1796,Z1796⟩,⟨Z2779,(R Z7128 u35 35),Z2779,Z2779⟩,⟨Z4734,(R (R Z7700 u35 35) u89 89),Z4734,Z4734⟩⟩,⟨⟨Z1105,Z5811,Z1105,Z1105⟩,⟨Z1977,(R Z6715 u75 75),Z1977,Z1977⟩,⟨Z3115,(R (R Z7245 u74 74) u89 89),Z3115,Z3115⟩,⟨Z4936,(R Z7802 u105 105),Z4936,Z4936⟩⟩⟩,⟨⟨⟨Z268,Z5038,Z268,Z268⟩,⟨Z1360,Z6100,Z1360,Z1360⟩,⟨Z2306,Z6887,Z2306,Z2306⟩,⟨Z3427,(R (R Z7499 u19 19) u59 59),Z3427,Z3427⟩⟩,⟨⟨Z522,Z5353,Z522,Z522⟩,⟨(R u32 Z1578 32),(R (R Z6288 u59 59) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2480 112),(R (R Z7027 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3703,(R (R Z7615 u19 19) u105 105),Z3703,Z3703⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5638,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1870 u116 116),Z6540,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2930 113),(R (R Z7163 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4779,(R (R (R (R Z7728 u55 55) u59 59) u89 89) u119 119),Z4779,Z4779⟩⟩,⟨⟨Z1133,Z5857,Z1133,Z1133⟩,⟨(R u48 Z2050 48),(R Z6750 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3180,(R (R Z7264 u35 35) u74 74),Z3180,Z3180⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,Z5958,Z1195,Z1195⟩,⟨Z2145,(R Z6810 u19 19),Z2145,Z2145⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7325 u19 19) u75 75) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z316,Z5078,Z316,Z316⟩,⟨(R u96 Z1451 96),(R (R Z6172 u74 74) u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),(R (R Z6915 u59 59) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3522,(R Z7534 u35 35),Z3522,Z3522⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5415,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1645 96),(R (R Z6414 u19 19) u35 35),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u52 (R u51 Z2635 51) 52),Z7083,(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,⟨Z3816,Z7651,Z3816,Z3816⟩⟩,⟨⟨Z1017,Z5721,Z1017,Z1017⟩,⟨Z1929,(R (R Z6614 u55 55) u119 119),Z1929,Z1929⟩,⟨Z2991,(R (R Z7208 u74 74) u105 105),Z2991,Z2991⟩,⟨Z4903,(R (R Z7763 u55 55) u119 119),Z4903,Z4903⟩⟩⟩,⟨⟨⟨Z154,Z5002,Z154,Z154⟩,⟨(R u96 Z1238 96),Z6028,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2202,(R Z6836 u89 89),Z2202,Z2202⟩,⟨Z3327,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z357,Z5202,Z357,Z357⟩,⟨(R u77 Z1512 77),(R (R (R Z6217 u55 55) u74 74) u119 119),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2403 48),(R Z6971 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3572,(R (R Z7561 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R Z694 u13 13),Z5490,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6462,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2734,Z7113,Z2734,Z2734⟩,⟨Z3869,(R (R Z7682 u55 55) u119 119),Z3869,Z3869⟩⟩,⟨⟨Z1077,Z5781,Z1077,Z1077⟩,⟨Z1959,(R Z6652 u105 105),Z1959,Z1959⟩,⟨(R Z3050 u115 115),(R (R Z7229 u35 35) u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4924,(R Z7788 u35 35),Z4924,Z4924⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5022,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1327,(R Z6066 u35 35),Z1327,Z1327⟩,⟨(R u112 Z2269 112),Z6860,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3392,(R Z7374 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z472,Z5284,Z472,Z472⟩,⟨(R u96 Z1549 96),(R Z6248 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),(R Z7001 u35 35),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3641,(R (R Z7587 u19 19) u89 89),Z3641,Z3641⟩⟩,⟨⟨Z777,Z5592,Z777,Z777⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6504 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2783,Z7134,Z2783,Z2783⟩,⟨Z4740,(R (R Z7704 u35 35) u89 89),Z4740,Z4740⟩⟩,⟨⟨Z1116,Z5815,Z1116,Z1116⟩,⟨Z2014,Z6721,Z2014,Z2014⟩,⟨Z3140,(R (R Z7250 u74 74) u105 105),Z3140,Z3140⟩,⟨Z4940,(R (R (R Z7813 u55 55) u59 59) u119 119),Z4940,Z4940⟩⟩⟩,⟨⟨⟨Z288,Z5045,Z288,Z288⟩,⟨Z1395,(R Z6118 u19 19),Z1395,Z1395⟩,⟨(R Z2318 u13 13),(R Z6892 u35 35),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3452,Z7504,Z3452,Z3452⟩⟩,⟨⟨Z532,Z5369,Z532,Z532⟩,⟨(R u32 Z1582 32),Z6354,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),(R (R Z7040 u19 19) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3710,(R (R (R Z7627 u19 19) u55 55) u119 119),Z3710,Z3710⟩⟩,⟨⟨Z924,Z5649,Z924,Z924⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6554 u55 55) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2959,Z7171,Z2959,Z2959⟩,⟨Z4809,(R (R Z7734 u35 35) u105 105),Z4809,Z4809⟩⟩,⟨⟨Z1140,Z5863,Z1140,Z1140⟩,⟨(R u112 Z2065 112),(R (R Z6755 u35 35) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3189,(R Z7269 u74 74),Z3189,Z3189⟩,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4989,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u119 119),(R Z5978 u19 19),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2158,(R Z6817 u19 19),Z2158,Z2158⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7330 u19 19) u59 59) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z326,Z5106,Z326,Z326⟩,⟨(R u96 Z1458 96),(R Z6186 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),(R Z6950 u35 35),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3530,(R Z7538 u35 35),Z3530,Z3530⟩⟩,⟨⟨(R u77 Z647 77),Z5441,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1649 96),(R (R (R Z6434 u19 19) u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u52 Z2645 52),(R Z7088 u105 105),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3830,(R (R (R Z7656 u35 35) u55 55) u119 119),Z3830,Z3830⟩⟩,⟨⟨(R Z1037 u116 116),Z5743,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1934,(R Z6622 u59 59),Z1934,Z1934⟩,⟨Z2995,(R (R Z7213 u59 59) u74 74),Z2995,Z2995⟩,⟨Z4907,(R (R Z7769 u35 35) u105 105),Z4907,Z4907⟩⟩⟩,⟨⟨⟨Z163,Z5010,Z163,Z163⟩,⟨(R u96 Z1245 96),(R Z6036 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6843,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3335,(R Z7357 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z366,Z5229,Z366,Z366⟩,⟨(R u32 Z1521 32),(R Z6221 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),(R (R Z6978 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3595,(R Z7570 u19 19),Z3595,Z3595⟩⟩,⟨⟨(R u77 Z706 77),Z5506,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6474,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2754,(R (R Z7119 u35 35) u89 89),Z2754,Z2754⟩,⟨Z3878,(R (R Z7690 u89 89) u105 105),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5786,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1967,(R (R Z6692 u55 55) u119 119),Z1967,Z1967⟩,⟨(R Z3075 u59 59),(R (R (R Z7234 u55 55) u74 74) u119 119),(R Z3075 u59 59),(R Z3075 u59 59)⟩,⟨Z4928,(R (R (R (R Z7792 u35 35) u55 55) u59 59) u119 119),Z4928,Z4928⟩⟩⟩,⟨⟨⟨Z249,Z5029,Z249,Z249⟩,⟨Z1348,(R Z6076 u105 105),Z1348,Z1348⟩,⟨(R u112 Z2279 112),(R (R (R Z6865 u55 55) u105 105) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R Z7391 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R Z481 u9 9),Z5300,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1559 96),(R Z6262 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2472 112),(R (R Z7007 u35 35) u59 59),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3668,(R (R (R Z7598 u19 19) u35 35) u105 105),Z3668,Z3668⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5618,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1846,Z1846⟩,⟨(R u52 Z2852 52),(R Z7140 u35 35),(R u52 Z2852 52),(R u52 Z2852 52)⟩,⟨Z4751,(R Z7709 u89 89),Z4751,Z4751⟩⟩,⟨⟨Z1124,Z5843,Z1124,Z1124⟩,⟨(R Z2024 u119 119),(R (R Z6727 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3154,(R (R Z7255 u59 59) u74 74),Z3154,Z3154⟩,⟨Z4944,(R (R (R Z7827 u55 55) u105 105) u119 119),Z4944,Z4944⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5049,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),Z6132,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u77 Z2331 77),(R (R Z6897 u55 55) u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3460,(R Z7512 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z538 u9 9),Z5375,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1602 96),(R Z6366 u35 35),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2508 113),(R (R Z7046 u74 74) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3755,(R Z7633 u89 89),Z3755,Z3755⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5678,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6570 u35 35),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7179 u35 35) u74 74) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4843,(R (R Z7739 u35 35) u59 59),Z4843,Z4843⟩⟩,⟨⟨Z1145,Z5867,Z1145,Z1145⟩,⟨(R u112 Z2073 112),(R Z6761 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3207,(R (R Z7275 u74 74) u105 105),Z3207,Z3207⟩,Z4968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4994,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1210 32),(R Z5994 u35 35),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2183 u105 105),(R Z6822 u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3317,(R Z7335 u75 75),Z3317,Z3317⟩⟩,⟨⟨Z346,Z5125,Z346,Z346⟩,⟨Z1481,(R Z6194 u74 74),Z1481,Z1481⟩,⟨(R u112 Z2385 112),(R Z6957 u59 59),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3553,Z7543,Z3553,Z3553⟩⟩,⟨⟨(R u77 Z654 77),Z5463,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1653 96),(R (R Z6444 u19 19) u59 59),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u52 (R Z2654 u50 50) 52),Z7094,(R u52 (R Z2654 u50 50) 52),(R u52 (R Z2654 u50 50) 52)⟩,⟨Z3848,(R Z7660 u105 105),Z3848,Z3848⟩⟩,⟨⟨(R Z1041 u116 116),Z5748,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1948,(R Z6634 u105 105),Z1948,Z1948⟩,⟨Z3028,(R (R (R Z7220 u19 19) u74 74) u105 105),Z3028,Z3028⟩,⟨Z4911,(R (R Z7774 u35 35) u59 59),Z4911,Z4911⟩⟩⟩,⟨⟨⟨Z187,Z5014,Z187,Z187⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6050 u19 19),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2242,(R Z6848 u35 35),Z2242,Z2242⟩,⟨Z3351,(R (R Z7362 u35 35) u75 75),Z3351,Z3351⟩⟩,⟨⟨Z391,Z5247,Z391,Z391⟩,⟨(R u32 Z1531 32),(R (R Z6226 u59 59) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2427,(R (R Z6985 u89 89) u105 105),Z2427,Z2427⟩,⟨Z3616,(R Z7575 u19 19),Z3616,Z3616⟩⟩,⟨⟨Z741,Z5520,Z741,Z741⟩,⟨(R (R Z1760 u66 66) u97 97),Z6482,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7124 u55 55) u89 89) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3882,(R (R Z7695 u59 59) u89 89),Z3882,Z3882⟩⟩,⟨⟨Z1100,Z5801,Z1100,Z1100⟩,⟨Z1971,(R Z6710 u59 59),Z1971,Z1971⟩,⟨(R Z3104 u116 116),(R (R Z7240 u74 74) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩,⟨Z4932,(R (R Z7796 u35 35) u59 59),Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z261,Z5034,Z261,Z261⟩,⟨(R (R Z1356 u74 74) u89 89),Z6092,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6878 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3418,(R Z7489 u19 19),Z3418,Z3418⟩⟩,⟨⟨Z518,Z5309,Z518,Z518⟩,⟨(R u32 Z1573 32),(R (R (R Z6277 u55 55) u75 75) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2476 112),Z7013,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3677,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3677,Z3677⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5633,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1857,(R (R Z6528 u59 59) u89 89),Z1857,Z1857⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7150 u59 59),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z4772,(R (R Z7717 u89 89) u105 105),Z4772,Z4772⟩⟩,⟨⟨Z1128,Z5849,Z1128,Z1128⟩,⟨(R u48 Z2032 48),(R Z6741 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3158,(R (R Z7260 u35 35) u74 74),Z3158,Z3158⟩,⟨Z4948,(R (R Z7843 u55 55) u119 119),Z4948,Z4948⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5054,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z6150,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u77 Z2341 77),(R (R Z6906 u74 74) u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3489,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z574,Z5381,Z574,Z574⟩,⟨(R u96 Z1606 96),Z6384,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2554 113),(R (R Z7051 u59 59) u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3760,(R Z7640 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5697,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1918 u97 97),(R (R (R Z6586 u35 35) u55 55) u119 119),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2979,(R (R Z7185 u74 74) u75 75),Z2979,Z2979⟩,⟨Z4875,(R (R Z7744 u55 55) u119 119),Z4875,Z4875⟩⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z5872,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6778 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3234 u59 59),(R (R (R (R Z7288 u55 55) u59 59) u74 74) u119 119),(R Z3234 u59 59),(R Z3234 u59 59)⟩,Z4973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4979,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1186,Z5950,Z1186,Z1186⟩,⟨Z2138,(R (R Z6802 u55 55) u119 119),Z2138,Z2138⟩,⟨(R Z3261 u119 119),(R (R Z7313 u75 75) u105 105),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z309,Z5065,Z309,Z309⟩,⟨(R u96 Z1445 96),(R Z6162 u59 59),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z6912 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3517,Z7528,Z3517,Z3517⟩⟩,⟨⟨Z591,Z5412,Z591,Z591⟩,⟨(R u32 Z1642 32),Z6398,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2574 u116 116),(R (R Z7061 u75 75) u105 105),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3799,(R (R Z7648 u55 55) u119 119),Z3799,Z3799⟩⟩,⟨⟨Z1001,Z5713,Z1001,Z1001⟩,⟨Z1924,(R Z6598 u35 35),Z1924,Z1924⟩,⟨Z2987,(R Z7205 u74 74),Z2987,Z2987⟩,⟨Z4898,(R (R Z7752 u59 59) u105 105),Z4898,Z4898⟩⟩⟩,⟨⟨⟨Z146,Z4999,Z146,Z146⟩,⟨(R u96 Z1232 96),(R (R Z6016 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2188 u74 74),(R (R Z6832 u89 89) u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3323,(R (R Z7345 u75 75) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z353,Z5196,Z353,Z353⟩,⟨(R u77 Z1502 77),(R (R Z6206 u74 74) u105 105),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2399,(R Z6966 u19 19),Z2399,Z2399⟩,⟨Z3561,(R Z7551 u105 105),Z3561,Z3561⟩⟩,⟨⟨Z671,Z5478,Z671,Z671⟩,⟨(R u96 Z1658 96),Z6454,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2725 113),Z7108,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3861,(R Z7670 u105 105),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5758,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1956,(R (R Z6646 u59 59) u105 105),Z1956,Z1956⟩,⟨(R Z3046 u115 115),(R (R Z7226 u19 19) u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4921,(R (R (R Z7780 u35 35) u59 59) u105 105),Z4921,Z4921⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5019,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R Z6060 u89 89),Z1315,Z1315⟩,⟨(R u48 Z2255 48),(R (R Z6854 u35 35) u59 59),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3376,(R (R Z7369 u35 35) u75 75),Z3376,Z3376⟩⟩,⟨⟨Z404,Z5277,Z404,Z404⟩,⟨(R u96 Z1546 96),(R (R Z6243 u19 19) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),Z6993,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3635,(R (R (R (R Z7584 u19 19) u55 55) u89 89) u119 119),Z3635,Z3635⟩⟩,⟨⟨(R u77 Z765 77),Z5581,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6496 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2780,Z7129,Z2780,Z2780⟩,⟨Z4735,(R (R (R (R Z7701 u35 35) u55 55) u89 89) u119 119),Z4735,Z4735⟩⟩,⟨⟨Z1108,Z5812,Z1108,Z1108⟩,⟨Z2004,Z6717,Z2004,Z2004⟩,⟨Z3121,(R (R (R Z7246 u59 59) u74 74) u89 89),Z3121,Z3121⟩,⟨Z4937,(R (R Z7808 u55 55) u119 119),Z4937,Z4937⟩⟩⟩,⟨⟨⟨Z270,Z5042,Z270,Z270⟩,⟨Z1363,(R Z6102 u74 74),Z1363,Z1363⟩,⟨Z2307,Z6889,Z2307,Z2307⟩,⟨Z3433,(R Z7500 u19 19),Z3433,Z3433⟩⟩,⟨⟨Z529,Z5357,Z529,Z529⟩,⟨(R u32 Z1579 32),(R Z6292 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),(R (R Z7031 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3704,(R (R Z7617 u19 19) u105 105),Z3704,Z3704⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5644,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1871,(R Z6542 u105 105),Z1871,Z1871⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7167 u55 55) u119 119),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z4799,(R (R (R Z7729 u55 55) u89 89) u119 119),Z4799,Z4799⟩⟩,⟨⟨Z1134,Z5859,Z1134,Z1134⟩,⟨(R u112 Z2058 112),(R (R Z6751 u19 19) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3181,(R (R Z7265 u74 74) u105 105),Z3181,Z3181⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4986,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u119 119),(R Z5962 u74 74),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2146,(R (R Z6811 u19 19) u105 105),Z2146,Z2146⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7327 u19 19) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z320,Z5090,Z320,Z320⟩,⟨(R u96 Z1452 96),(R Z6178 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),(R (R Z6919 u19 19) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3524,(R (R (R Z7535 u35 35) u55 55) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R Z616 u75 75),Z5416,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1646 96),(R Z6418 u19 19),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u52 (R u51 Z2636 51) 52),(R Z7084 u89 89),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,⟨Z3823,(R Z7652 u35 35),Z3823,Z3823⟩⟩,⟨⟨Z1018,Z5722,Z1018,Z1018⟩,⟨Z1930,(R (R Z6616 u55 55) u119 119),Z1930,Z1930⟩,⟨Z2992,(R Z7210 u74 74),Z2992,Z2992⟩,⟨Z4904,(R (R (R Z7764 u55 55) u59 59) u119 119),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z158,Z5004,Z158,Z158⟩,⟨(R u96 Z1241 96),Z6030,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2214 u35 35) u59 59),(R (R Z6837 u59 59) u89 89),(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨Z3328,(R (R (R Z7351 u59 59) u75 75) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z359,Z5213,Z359,Z359⟩,⟨(R Z1514 u89 89),(R (R (R Z6218 u55 55) u74 74) u119 119),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2404 48),Z6972,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3574,(R (R (R Z7562 u55 55) u59 59) u119 119),Z3574,Z3574⟩⟩,⟨⟨(R Z695 u13 13),Z5503,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R Z1734 u33 33),Z6464,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2748,(R (R Z7114 u55 55) u119 119),Z2748,Z2748⟩,⟨Z3873,(R (R (R Z7683 u55 55) u59 59) u119 119),Z3873,Z3873⟩⟩,⟨⟨Z1083,Z5782,Z1083,Z1083⟩,⟨Z1960,(R (R Z6674 u55 55) u119 119),Z1960,Z1960⟩,⟨(R Z3051 u115 115),(R Z7230 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4925,(R (R Z7789 u35 35) u59 59),Z4925,Z4925⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5025,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1328,(R Z6067 u35 35),Z1328,Z1328⟩,⟨(R u112 Z2273 112),(R Z6861 u59 59),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3393,(R (R (R (R Z7379 u55 55) u75 75) u105 105) u119 119),Z3393,Z3393⟩⟩,⟨⟨Z475,Z5293,Z475,Z475⟩,⟨(R u96 Z1556 96),(R (R Z6252 u75 75) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),(R (R Z7002 u35 35) u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3661,(R Z7589 u19 19),Z3661,Z3661⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5601,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,(R (R Z6506 u89 89) u105 105),Z1818,Z1818⟩,⟨Z2784,Z7136,Z2784,Z2784⟩,⟨Z4742,(R (R Z7705 u89 89) u105 105),Z4742,Z4742⟩⟩,⟨⟨Z1119,Z5816,Z1119,Z1119⟩,⟨Z2016,(R Z6722 u35 35),Z2016,Z2016⟩,⟨Z3146,(R Z7252 u74 74),Z3146,Z3146⟩,⟨Z4941,(R (R Z7814 u55 55) u119 119),Z4941,Z4941⟩⟩⟩,⟨⟨⟨Z289,Z5046,Z289,Z289⟩,⟨Z1404,Z6122,Z1404,Z1404⟩,⟨(R Z2319 u13 13),Z6893,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3454,(R Z7505 u105 105),Z3454,Z3454⟩⟩,⟨⟨(R Z533 u9 9),Z5370,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1599 96),Z6356,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2485 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3716,(R (R (R (R Z7628 u19 19) u55 55) u59 59) u119 119),Z3716,Z3716⟩⟩,⟨⟨Z927,Z5658,Z927,Z927⟩,⟨(R Z1893 u33 33),(R (R Z6556 u55 55) u119 119),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2962,(R (R Z7174 u74 74) u75 75),Z2962,Z2962⟩,⟨Z4814,(R Z7736 u35 35),Z4814,Z4814⟩⟩,⟨⟨Z1142,Z5864,Z1142,Z1142⟩,⟨(R u112 Z2067 112),(R Z6756 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3190,(R Z7271 u74 74),Z3190,Z3190⟩,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4991,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1200 u119 119),Z5982,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2162,(R Z6818 u89 89),Z2162,Z2162⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7331 u19 19) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z334,Z5107,Z334,Z334⟩,⟨Z1466,(R Z6188 u74 74),Z1466,Z1466⟩,⟨(R u112 Z2376 112),Z6951,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3531,(R Z7539 u105 105),Z3531,Z3531⟩⟩,⟨⟨(R u77 Z648 77),Z5455,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1650 96),(R (R (R Z6436 u19 19) u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u52 Z2646 52),Z7090,(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3831,(R Z7657 u35 35),Z3831,Z3831⟩⟩,⟨⟨(R Z1038 u116 116),Z5744,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1936,(R Z6624 u59 59),Z1936,Z1936⟩,⟨Z2996,(R (R Z7215 u19 19) u74 74),Z2996,Z2996⟩,⟨Z4908,(R Z7771 u35 35),Z4908,Z4908⟩⟩⟩,⟨⟨⟨Z164,Z5011,Z164,Z164⟩,⟨(R u96 Z1247 96),(R Z6040 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z6844 u55 55) u119 119),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3337,(R (R (R Z7358 u55 55) u75 75) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z377,Z5235,Z377,Z377⟩,⟨(R u32 Z1522 32),(R Z6222 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),(R Z6982 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3613,(R (R Z7571 u19 19) u105 105),Z3613,Z3613⟩⟩,⟨⟨(R u77 Z707 77),Z5508,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1749,Z6476,Z1749,Z1749⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7120 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3879,(R Z7692 u89 89),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5787,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1968,(R (R (R Z6696 u55 55) u59 59) u119 119),Z1968,Z1968⟩,⟨Z3081,(R Z7235 u74 74),Z3081,Z3081⟩,⟨Z4929,(R (R (R Z7793 u35 35) u55 55) u119 119),Z4929,Z4929⟩⟩⟩,⟨⟨⟨Z250,Z5030,Z250,Z250⟩,⟨Z1351,Z6084,Z1351,Z1351⟩,⟨(R u112 Z2280 112),(R Z6868 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3412,Z3412⟩⟩,⟨⟨(R Z483 u9 9),Z5301,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z6267 u75 75) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2473 112),(R Z7008 u35 35),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3670,(R (R Z7600 u19 19) u35 35),Z3670,Z3670⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5621,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1848,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1848,Z1848⟩,⟨(R Z2864 u55 55),(R (R (R Z7141 u35 35) u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z4754,(R (R Z7713 u89 89) u105 105),Z4754,Z4754⟩⟩,⟨⟨Z1125,Z5844,Z1125,Z1125⟩,⟨Z2025,(R Z6737 u89 89),Z2025,Z2025⟩,⟨Z3155,(R Z7256 u74 74),Z3155,Z3155⟩,⟨Z4945,(R (R (R (R Z7828 u55 55) u59 59) u105 105) u119 119),Z4945,Z4945⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5050,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1413,(R Z6134 u35 35),Z1413,Z1413⟩,⟨Z2335,(R (R Z6901 u74 74) u75 75),Z2335,Z2335⟩,⟨Z3465,(R (R Z7513 u35 35) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z565,Z5376,Z565,Z565⟩,⟨(R u96 Z1603 96),Z6370,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2515 113),(R Z7048 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3756,(R Z7635 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5693,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1899,(R Z6571 u35 35),Z1899,Z1899⟩,⟨Z2975,(R (R Z7180 u74 74) u75 75),Z2975,Z2975⟩,⟨Z4857,(R Z7740 u35 35),Z4857,Z4857⟩⟩,⟨⟨Z1146,Z5869,Z1146,Z1146⟩,⟨(R u112 Z2074 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3208,(R (R (R Z7283 u55 55) u74 74) u119 119),Z3208,Z3208⟩,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4995,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1212 32),Z5998,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6825 u55 55) u119 119),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3318,(R Z7338 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5132,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1484,(R Z6196 u74 74),Z1484,Z1484⟩,⟨(R u112 Z2386 112),(R Z6959 u19 19),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3555,(R Z7544 u59 59),Z3555,Z3555⟩⟩,⟨⟨(R u77 (R u73 Z656 73) 77),Z5464,(R u77 (R u73 Z656 73) 77),(R u77 (R u73 Z656 73) 77)⟩,⟨(R u96 Z1654 96),(R Z6446 u19 19),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2712 113),(R Z7095 u19 19),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3849,(R (R Z7663 u55 55) u119 119),Z3849,Z3849⟩⟩,⟨⟨Z1042,Z5749,Z1042,Z1042⟩,⟨Z1950,(R (R (R Z6638 u55 55) u105 105) u119 119),Z1950,Z1950⟩,⟨Z3029,(R (R Z7222 u19 19) u74 74),Z3029,Z3029⟩,⟨Z4912,(R Z7775 u35 35),Z4912,Z4912⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5015,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6052 u19 19),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2243 48),(R (R Z6849 u35 35) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3352,(R (R (R Z7363 u35 35) u75 75) u105 105),Z3352,Z3352⟩⟩,⟨⟨Z392,Z5249,Z392,Z392⟩,⟨(R u32 Z1532 32),(R (R Z6228 u59 59) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2428 112),(R Z6987 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3617,(R (R Z7576 u19 19) u59 59),Z3617,Z3617⟩⟩,⟨⟨Z742,Z5524,Z742,Z742⟩,⟨(R (R Z1761 u66 66) u97 97),Z6484,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2772,(R Z7125 u89 89),Z2772,Z2772⟩,⟨Z3884,(R Z7696 u89 89),Z3884,Z3884⟩⟩,⟨⟨Z1101,Z5803,Z1101,Z1101⟩,⟨Z1972,(R Z6712 u59 59),Z1972,Z1972⟩,⟨Z3105,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3105,Z3105⟩,⟨Z4933,(R Z7798 u105 105),Z4933,Z4933⟩⟩⟩,⟨⟨⟨Z262,Z5035,Z262,Z262⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6094 u59 59),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2287 112),(R (R (R Z6879 u55 55) u59 59) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3420,(R (R Z7492 u19 19) u35 35),Z3420,Z3420⟩⟩,⟨⟨Z519,Z5310,Z519,Z519⟩,⟨(R u32 Z1575 32),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2477 112),(R (R (R Z7018 u55 55) u105 105) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3697,(R (R Z7605 u19 19) u105 105),Z3697,Z3697⟩⟩,⟨⟨Z883,Z5634,Z883,Z883⟩,⟨Z1859,(R Z6530 u89 89),Z1859,Z1859⟩,⟨(R Z2892 u116 116),(R (R (R Z7154 u55 55) u105 105) u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4775,(R (R (R Z7723 u55 55) u89 89) u119 119),Z4775,Z4775⟩⟩,⟨⟨Z1129,Z5850,Z1129,Z1129⟩,⟨(R u48 Z2041 48),(R (R Z6744 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3163,(R (R (R (R Z7261 u35 35) u55 55) u74 74) u119 119),Z3163,Z3163⟩,⟨Z4949,(R (R Z7845 u55 55) u119 119),Z4949,Z4949⟩⟩⟩,⟨⟨⟨Z300,Z5055,Z300,Z300⟩,⟨(R u32 Z1426 32),Z6152,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u105 105),(R Z6907 u74 74),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3491,(R Z7522 u35 35),Z3491,Z3491⟩⟩,⟨⟨Z579,Z5389,Z579,Z579⟩,⟨(R u96 Z1607 96),(R (R Z6386 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2555 113),(R Z7052 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3761,(R Z7643 u35 35),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5700,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z6588 u35 35) u55 55) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2982,(R (R (R Z7186 u59 59) u74 74) u75 75),Z2982,Z2982⟩,⟨Z4894,Z7747,Z4894,Z4894⟩⟩,⟨⟨Z1175,Z5883,Z1175,Z1175⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6793 u19 19),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3235 u55 55),(R (R (R Z7289 u55 55) u74 74) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4981,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1188,Z5954,Z1188,Z1188⟩,⟨Z2141,(R Z6806 u19 19),Z2141,Z2141⟩,⟨(R Z3262 u119 119),(R (R (R Z7316 u55 55) u75 75) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z310,Z5067,Z310,Z310⟩,⟨(R u96 Z1446 96),Z6166,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3519,(R Z7531 u35 35),Z3519,Z3519⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5413,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1643 96),Z6400,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u52 (R u51 Z2633 51) 52),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,⟨Z3810,Z7649,Z3810,Z3810⟩⟩,⟨⟨(R u52 Z1005 52),Z5715,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1925,(R Z6602 u105 105),Z1925,Z1925⟩,⟨Z2988,(R (R Z7206 u35 35) u74 74),Z2988,Z2988⟩,⟨Z4900,(R (R Z7759 u55 55) u119 119),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z152,Z5000,Z152,Z152⟩,⟨(R u96 Z1235 96),Z6020,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,(R Z6834 u89 89),Z2189,Z2189⟩,⟨Z3325,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3325,Z3325⟩⟩,⟨⟨Z354,Z5197,Z354,Z354⟩,⟨(R u77 Z1506 77),(R (R Z6208 u74 74) u105 105),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2401,(R (R (R Z6967 u19 19) u55 55) u119 119),Z2401,Z2401⟩,⟨Z3564,(R (R Z7557 u55 55) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R Z692 u13 13),Z5479,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1712,Z6456,Z1712,Z1712⟩,⟨(R u113 Z2726 113),Z7110,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3866,(R (R Z7678 u55 55) u119 119),Z3866,Z3866⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5759,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1957,(R (R Z6648 u59 59) u105 105),Z1957,Z1957⟩,⟨(R Z3047 u115 115),(R (R Z7227 u74 74) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4922,(R (R Z7781 u35 35) u105 105),Z4922,Z4922⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,Z6062,Z1316,Z1316⟩,⟨(R u48 Z2260 48),(R Z6855 u35 35),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3384,(R (R Z7370 u75 75) u105 105),Z3384,Z3384⟩⟩,⟨⟨Z405,Z5281,Z405,Z405⟩,⟨(R u96 Z1547 96),(R (R Z6244 u19 19) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),Z6996,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3637,(R (R Z7585 u19 19) u89 89),Z3637,Z3637⟩⟩,⟨⟨(R u77 Z766 77),Z5583,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6498 u35 35) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2781,(R Z7130 u105 105),Z2781,Z2781⟩,⟨Z4736,(R (R Z7702 u35 35) u89 89),Z4736,Z4736⟩⟩,⟨⟨Z1113,Z5813,Z1113,Z1113⟩,⟨Z2007,(R Z6718 u19 19),Z2007,Z2007⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7248 u35 35) u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4938,Z7809,Z4938,Z4938⟩⟩⟩,⟨⟨⟨Z272,Z5043,Z272,Z272⟩,⟨Z1372,(R Z6106 u75 75),Z1372,Z1372⟩,⟨Z2309,(R Z6890 u89 89),Z2309,Z2309⟩,⟨Z3437,(R Z7501 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z530,Z5363,Z530,Z530⟩,⟨(R u32 Z1580 32),(R Z6350 u19 19),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7032 u55 55) u59 59) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3706,(R (R (R Z7623 u19 19) u55 55) u119 119),Z3706,Z3706⟩⟩,⟨⟨Z920,Z5645,Z920,Z920⟩,⟨Z1873,(R Z6544 u105 105),Z1873,Z1873⟩,⟨Z2946,(R (R (R Z7168 u55 55) u59 59) u119 119),Z2946,Z2946⟩,⟨Z4804,(R (R Z7730 u59 59) u89 89),Z4804,Z4804⟩⟩,⟨⟨Z1138,Z5860,Z1138,Z1138⟩,⟨(R u112 Z2061 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3182,(R Z7267 u74 74),Z3182,Z3182⟩,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4987,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u119 119),(R Z5964 u74 74),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2154,(R Z6813 u19 19),Z2154,Z2154⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z7328 u19 19) u55 55) u75 75) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z321,Z5093,Z321,Z321⟩,⟨(R u96 Z1456 96),(R Z6180 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3525,(R Z7536 u35 35),Z3525,Z3525⟩⟩,⟨⟨(R Z617 u74 74),Z5422,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6420 u19 19),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u52 (R u51 Z2637 51) 52),Z7085,(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,⟨Z3826,(R (R Z7653 u35 35) u105 105),Z3826,Z3826⟩⟩,⟨⟨Z1021,Z5723,Z1021,Z1021⟩,⟨Z1931,Z6618,Z1931,Z1931⟩,⟨Z2993,(R (R (R Z7211 u55 55) u74 74) u119 119),Z2993,Z2993⟩,⟨Z4905,(R (R Z7765 u55 55) u119 119),Z4905,Z4905⟩⟩⟩,⟨⟨⟨Z159,Z5006,Z159,Z159⟩,⟨(R u96 Z1242 96),(R Z6034 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,(R Z6839 u35 35),Z2223,Z2223⟩,⟨Z3331,(R (R Z7352 u75 75) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z360,Z5223,Z360,Z360⟩,⟨Z1519,(R (R (R Z6219 u55 55) u74 74) u119 119),Z1519,Z1519⟩,⟨(R u48 Z2405 48),(R Z6973 u35 35),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3589,(R (R Z7563 u55 55) u119 119),Z3589,Z3589⟩⟩,⟨⟨Z697,Z5504,Z697,Z697⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6466 u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2749,(R Z7116 u59 59),Z2749,Z2749⟩,⟨Z3874,(R (R Z7688 u35 35) u89 89),Z3874,Z3874⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5784,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1963,(R (R Z6676 u55 55) u119 119),Z1963,Z1963⟩,⟨Z3052,(R (R Z7231 u74 74) u105 105),Z3052,Z3052⟩,⟨Z4926,(R Z7790 u35 35),Z4926,Z4926⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5026,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1329,Z6070,Z1329,Z1329⟩,⟨(R u112 Z2274 112),Z6862,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,(R (R (R Z7388 u55 55) u75 75) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z478,Z5298,Z478,Z478⟩,⟨(R u96 Z1557 96),(R Z6254 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2463 48),(R Z7004 u35 35),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3665,(R (R (R Z7593 u19 19) u55 55) u119 119),Z3665,Z3665⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5613,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u52 Z1834 52),(R (R Z6508 u89 89) u105 105),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2785,(R Z7137 u35 35),Z2785,Z2785⟩,⟨Z4745,(R Z7707 u89 89),Z4745,Z4745⟩⟩,⟨⟨Z1121,Z5834,Z1121,Z1121⟩,⟨Z2018,Z6723,Z2018,Z2018⟩,⟨Z3152,(R (R (R Z7253 u55 55) u74 74) u119 119),Z3152,Z3152⟩,⟨Z4942,(R (R (R Z7823 u55 55) u105 105) u119 119),Z4942,Z4942⟩⟩⟩,⟨⟨⟨Z293,Z5047,Z293,Z293⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6126 u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2329,(R Z6894 u105 105),Z2329,Z2329⟩,⟨Z3455,Z7507,Z3455,Z3455⟩⟩,⟨⟨(R Z534 u9 9),Z5371,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1600 96),(R Z6358 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2487 112),(R Z7043 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3722,(R (R (R Z7629 u19 19) u55 55) u119 119),Z3722,Z3722⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5661,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6560,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2965,(R (R (R Z7175 u19 19) u74 74) u75 75),Z2965,Z2965⟩,⟨Z4817,(R (R (R Z7737 u35 35) u55 55) u119 119),Z4817,Z4817⟩⟩,⟨⟨Z1143,Z5865,Z1143,Z1143⟩,⟨(R u112 Z2070 112),(R Z6759 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3191,(R (R Z7273 u74 74) u105 105),Z3191,Z3191⟩,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1203 32),(R Z5986 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2176,Z6819,Z2176,Z2176⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7332 u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z335,Z5120,Z335,Z335⟩,⟨Z1477,(R (R Z6190 u74 74) u89 89),Z1477,Z1477⟩,⟨(R u112 Z2377 112),(R Z6952 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3533,Z7541,Z3533,Z3533⟩⟩,⟨⟨(R u77 (R u73 Z650 73) 77),Z5459,(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨(R u96 Z1651 96),(R Z6440 u19 19),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u52 Z2647 52),(R (R Z7091 u55 55) u119 119),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3842,(R (R Z7658 u35 35) u59 59),Z3842,Z3842⟩⟩,⟨⟨(R Z1039 u116 116),Z5745,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1943,Z6626,Z1943,Z1943⟩,⟨Z2997,(R (R (R Z7218 u19 19) u35 35) u74 74),Z2997,Z2997⟩,⟨Z4909,(R (R (R Z7772 u35 35) u55 55) u119 119),Z4909,Z4909⟩⟩⟩,⟨⟨⟨Z165,Z5012,Z165,Z165⟩,⟨Z1255,Z6046,Z1255,Z1255⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6846 u59 59),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3339,(R (R Z7360 u59 59) u75 75),Z3339,Z3339⟩⟩,⟨⟨Z379,Z5240,Z379,Z379⟩,⟨(R u32 Z1523 32),(R Z6223 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),(R (R Z6983 u35 35) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3614,(R Z7573 u19 19),Z3614,Z3614⟩⟩,⟨⟨(R Z723 u74 74),Z5516,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1750,(R (R Z6478 u55 55) u119 119),Z1750,Z1750⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7121 u89 89) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3880,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3880,Z3880⟩⟩,⟨⟨Z1095,Z5798,Z1095,Z1095⟩,⟨Z1969,(R (R Z6700 u55 55) u119 119),Z1969,Z1969⟩,⟨Z3082,(R (R Z7238 u74 74) u89 89),Z3082,Z3082⟩,⟨Z4930,(R (R Z7794 u35 35) u59 59),Z4930,Z4930⟩⟩⟩,⟨⟨⟨Z255,Z5031,Z255,Z255⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6086 u55 55) u119 119),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z6874 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3413,(R (R (R (R Z7393 u55 55) u59 59) u75 75) u119 119),Z3413,Z3413⟩⟩,⟨⟨(R Z484 u9 9),Z5302,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2474 112),(R Z7009 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3672,(R (R (R (R Z7601 u19 19) u35 35) u55 55) u119 119),Z3672,Z3672⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5624,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,(R Z6522 u89 89),Z1851,Z1851⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7142 u35 35),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z4760,(R (R (R (R Z7714 u55 55) u89 89) u105 105) u119 119),Z4760,Z4760⟩⟩,⟨⟨Z1126,Z5847,Z1126,Z1126⟩,⟨(R Z2027 u119 119),Z6738,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3156,(R (R Z7257 u35 35) u74 74),Z3156,Z3156⟩,⟨Z4946,(R (R (R Z7829 u55 55) u105 105) u119 119),Z4946,Z4946⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5051,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1414 32),Z6138,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u77 Z2336 77),(R Z6903 u74 74),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3467,(R Z7514 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z567,Z5379,Z567,Z567⟩,⟨(R u96 Z1604 96),(R Z6374 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R Z7049 u55 55) u74 74) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3758,(R (R Z7636 u89 89) u105 105),Z3758,Z3758⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5694,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1905,(R (R Z6574 u35 35) u105 105),Z1905,Z1905⟩,⟨Z2976,(R (R Z7183 u74 74) u75 75),Z2976,Z2976⟩,⟨Z4858,(R Z7741 u105 105),Z4858,Z4858⟩⟩,⟨⟨Z1147,Z5870,Z1147,Z1147⟩,⟨(R u112 Z2076 112),(R (R Z6770 u35 35) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3232 u55 55) u59 59),(R Z7284 u74 74),(R (R Z3232 u55 55) u59 59),(R (R Z3232 u55 55) u59 59)⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4996,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1215 32),(R Z6002 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6829 u89 89),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3319,(R (R (R Z7339 u55 55) u75 75) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5164,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1489 u13 13),(R (R Z6198 u35 35) u74 74),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2387 112),(R (R Z6962 u19 19) u35 35),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3557,(R Z7547 u105 105),Z3557,Z3557⟩⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z5469,(R u77 (R u73 Z657 73) 77),(R u77 (R u73 Z657 73) 77)⟩,⟨(R u96 Z1655 96),(R Z6448 u19 19),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2713 113),(R (R Z7100 u19 19) u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3854,(R Z7665 u59 59),Z3854,Z3854⟩⟩,⟨⟨Z1050,Z5750,Z1050,Z1050⟩,⟨Z1951,(R (R (R Z6640 u55 55) u105 105) u119 119),Z1951,Z1951⟩,⟨Z3032,(R (R (R (R Z7223 u19 19) u55 55) u74 74) u119 119),Z3032,Z3032⟩,⟨Z4913,(R (R Z7777 u35 35) u105 105),Z4913,Z4913⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5016,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1307,Z6054,Z1307,Z1307⟩,⟨(R u48 Z2248 48),(R Z6851 u35 35),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3355,(R (R Z7365 u35 35) u75 75),Z3355,Z3355⟩⟩,⟨⟨Z400,Z5254,Z400,Z400⟩,⟨(R u32 Z1533 32),(R Z6230 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3618,(R Z7577 u19 19),Z3618,Z3618⟩⟩,⟨⟨(R Z747 u13 13),Z5578,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6486 u59 59),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2773,(R (R Z7126 u59 59) u89 89),Z2773,Z2773⟩,⟨Z3885,(R (R Z7697 u35 35) u89 89),Z3885,Z3885⟩⟩,⟨⟨Z1102,Z5805,Z1102,Z1102⟩,⟨Z1974,Z6713,Z1974,Z1974⟩,⟨Z3108,(R (R Z7243 u74 74) u89 89),Z3108,Z3108⟩,⟨Z4934,(R (R (R Z7799 u55 55) u105 105) u119 119),Z4934,Z4934⟩⟩⟩,⟨⟨⟨Z263,Z5036,Z263,Z263⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6096 u59 59),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2295,(R (R Z6880 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3424,(R (R Z7494 u19 19) u105 105),Z3424,Z3424⟩⟩,⟨⟨Z520,Z5325,Z520,Z520⟩,⟨(R u32 Z1576 32),(R (R (R Z6279 u55 55) u75 75) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2478 112),(R Z7019 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3699,(R (R (R Z7608 u19 19) u55 55) u119 119),Z3699,Z3699⟩⟩,⟨⟨(R Z904 u17 17),Z5636,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1865 u116 116),(R Z6532 u89 89),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2921 113),(R Z7155 u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4776,(R Z7724 u89 89),Z4776,Z4776⟩⟩,⟨⟨Z1130,Z5851,Z1130,Z1130⟩,⟨(R u48 Z2045 48),(R Z6746 u59 59),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3175,(R (R Z7262 u35 35) u74 74),Z3175,Z3175⟩,⟨Z4950,(R (R Z7850 u55 55) u119 119),Z4950,Z4950⟩⟩⟩,⟨⟨⟨Z302,Z5058,Z302,Z302⟩,⟨(R u32 Z1432 32),(R (R Z6154 u55 55) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2348,(R (R Z6908 u35 35) u74 74),Z2348,Z2348⟩,⟨Z3493,Z7523,Z3493,Z3493⟩⟩,⟨⟨Z580,Z5401,Z580,Z580⟩,⟨(R u96 Z1608 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2556 113),(R (R Z7057 u75 75) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3762,Z7644,Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5704,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6590 u35 35),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2983,(R (R Z7187 u74 74) u75 75),Z2983,Z2983⟩,⟨Z4895,(R Z7749 u105 105),Z4895,Z4895⟩⟩,⟨⟨Z1177,(R (R Z5938 u55 55) u119 119),Z1177,Z1177⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6795 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z7291 u74 74),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩,Z4976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30347 ok30347)
