import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s40022 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043492064049366286352) (lf 134156257230956) (lf 1138821)) (node (lf 24741897609229) (lf 8855337977568157040698) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839118409) (lf 1157562557281550418) (lf 5839118409) (lf 5839118409)) (node (lf 1827037) (lf 1062926485256241164) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 7822131141761518780444) (lf 1125984577426210842) (lf 7527046280383705464964)) (node (lf 8855234388183685070992) (lf 9372026969911710318676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8707854109071898132620) (lf 81372988227604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 1098971777097170986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957683957892) (lf 9372080982320913285148) (lf 909820591136653354) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 17248141416) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530389) (lf 945866981549686858) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067180253) (lf 693635713455046676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 8855355984270085161004) (lf 9224281871739832057924) (lf 122606218076303)) (node (lf 12685058205) (lf 141297579835418) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 9396207628) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424567) (lf 115459056353306) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454789) (lf 9298122862643030704144) (lf 9002749782979330211866) (lf 92918464454789)) (node (lf 130303739125901) (lf 9298239979323086733370) (lf 130303739125901) (lf 130303739125901)) (node (lf 118760746287240) (lf 137449758998638) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642281) (lf 81373390766100) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1225023082331373585) (lf 8043555121041219354652) (lf 882795694300626980) (lf 1225023082331373585)) (node (lf 29140480991253) (lf 88520619204628) (lf 29140480991253) (lf 29140480991253)) (node (lf 122059683872910) (lf 765696608175472666) (lf 122059683872910) (lf 122059683872910)) (node (lf 66528440148023) (lf 107761669881924) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 9371783745845017919518) (lf 9224434979833511772202) (lf 50029859676187)) (node (lf 34638576115755) (lf 141297177247764) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406036) (lf 129751499784300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140754603163838) (lf 7453250299084138692628) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 28590255439909) (lf 9297996778346138517550) (lf 1126007667170394180) (lf 28590255439909)) (node (lf 8523341855) (lf 1157532867782803498) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 738667311682322444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391829) (lf 11006820388) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10403045515) (lf 7822194189957278826520) (lf 801725403449671706) (lf 10403045515)) (node (lf 61027123585067) (lf 9371909869724328706120) (lf 61027123585067) (lf 61027123585067)) (node (lf 119860593516682) (lf 1062926487001071628) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104396091597) (lf 16375726196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013756563) (lf 8043618171436002656284) (lf 90167873175588) (lf 12013756563)) (node (lf 134702322573461) (lf 141303082975340) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 1062939681140604964) (lf 14027432081) (lf 14027432081)) (node (lf 140754200461528) (lf 129751902421096) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 120409073901723) (lf 9150404808059149271080) (lf 909824988243640370) (lf 120409073901723)) (node (lf 138001394393243) (lf 1319016) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 909805199450259468) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 9224173758960495902740) (lf 3547567) (lf 3547567))) (node (node (lf 1499305) (lf 9372062977818008420398) (lf 1062964968700084306) (lf 1499305)) (node (lf 1056817) (lf 97867340251186) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 7453286323483111211020) (lf 16980353243) (lf 16980353243)) (node (lf 3506545) (lf 129754318340146) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95117487743115) (lf 8855364980474223640600) (lf 9002956948562189631514) (lf 95117487743115)) (node (lf 3288703017) (lf 8855392031758801862734) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849541) (lf 9530572910) (lf 121509793849541) (lf 121509793849541)) (node (lf 69276682272814) (lf 801730903155294244) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 117108525670547) (lf 7896161312436369653788) (lf 9002812842170206535722) (lf 117108525670547)) (node (lf 65425170161715) (lf 141296640311308) (lf 65425170161715) (lf 65425170161715)) (node (lf 119860996235410) (lf 909824990391124018) (lf 119860996235410) (lf 119860996235410)) (node (lf 140204578660539) (lf 97866467393556) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736230924) (lf 6862972516317008347180) (lf 1062947375977168946) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 1157522971104264218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 8707529812508821061644) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 81371780153364) (lf 3440925) (lf 3440925))) (node (node (lf 1400875) (lf 8855274924974350483510) (lf 137447141720174) (lf 1400875)) (node (lf 2105505) (lf 1157554860163170378) (lf 2105505) (lf 2105505)) (node (lf 4649007398023202455582) (lf 909804097522712588) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 3441023) (lf 13556891722) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 9463472261) (lf 9371765723749927010320) (lf 966766) (lf 9463472261)) (node (lf 59926403964941) (lf 9298077849736501100602) (lf 59926403964941) (lf 59926403964941)) (node (lf 5772001352) (lf 17247944808) (lf 5772001352) (lf 5772001352)) (node (lf 1826977) (lf 1098955282677874700) (lf 1826977) (lf 1826977))) (node (node (lf 96216999387275) (lf 9297870667660967264284) (lf 765702103586127908) (lf 96216999387275)) (node (lf 3892740147) (lf 9298239994716249522262) (lf 3892740147) (lf 3892740147)) (node (lf 5436465227) (lf 11409621034) (lf 5436465227) (lf 5436465227)) (node (lf 68177573347380) (lf 909824990793777202) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 10330573028833030774804) (lf 8043555122140730982430) (lf 945849387618811946) (lf 10330573028833030774804)) (node (lf 12416622761) (lf 17248141430) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 1098989368880562250) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445872513900345131196) (lf 693635714394570772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581619609742) (lf 8855401020266358947884) (lf 945863681806843972) (lf 999903581619609742)) (node (lf 16980091037) (lf 84671053348890) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 6567734521552385032204) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506491) (lf 134150754304026) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187435657) (lf 9372080975723843518480) (lf 7231889373497756303386) (lf 110511187435657)) (node (lf 103915460010125) (lf 8855355999663247949896) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033081294923) (lf 1157562559563251828) (lf 50033081294923) (lf 50033081294923)) (node (lf 65978214719528) (lf 81373390880788) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 114908697059469) (lf 7895990175650529263644) (lf 909817291662245924) (lf 114908697059469)) (node (lf 64325524299813) (lf 141296640524300) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 84671522996250) (lf 5436448841) (lf 5436448841)) (node (lf 65978684325942) (lf 945866981952340042) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 49481915793435) (lf 9371864810638310735902) (lf 1098971775486558250) (lf 49481915793435)) (node (lf 32439015923739) (lf 11007172644) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761367) (lf 134149546344558) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 765693307895758868) (lf 1056895) (lf 1056895))) (node (node (lf 3490021413) (lf 8855337970971087274030) (lf 9002956974950468698186) (lf 3490021413)) (node (lf 17114325179) (lf 141298653528106) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 9224110704167666089996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3539291) (lf 111062083518506) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624369291) (lf 9150395792063801491480) (lf 7453367395972985421850) (lf 13624369291)) (node (lf 97318524510351) (lf 9372062992111659581512) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921869) (lf 1125976881784373260) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168844) (lf 765696608578125850) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1220629) (lf 9371783744745506291740) (lf 1062939679932645412) (lf 1220629)) (node (lf 103915996881045) (lf 10805673996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1125990075923906596) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 129751902437484) (lf 2056315) (lf 2056315))) (node (node (lf 8043492070650799079562) (lf 9371846801737359360040) (lf 909824989183164466) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 1319022) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 78074721714188) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 9224254823753788719124) (lf 3440913) (lf 3440913))) (node (node (lf 57727649128485) (lf 9371846808334429126708) (lf 1126015363751723090) (lf 57727649128485)) (node (lf 1564849) (lf 1157562555134066738) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 801717706868277260) (lf 14832803997) (lf 14832803997)) (node (lf 3473785) (lf 137450899849266) (lf 3473785) (lf 3473785)))) (node (node (node (lf 112711552835723) (lf 9298113859841822457880) (lf 84669778165786) (lf 112711552835723)) (node (lf 7583703081) (lf 9298140911126400680014) (lf 7583703081) (lf 7583703081)) (node (lf 121509793849485) (lf 9933226004) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722695729) (lf 90169483788324) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525703317) (lf 9298113862040845713436) (lf 7748515309948968140842) (lf 117108525703317)) (node (lf 12819292339) (lf 2105486) (lf 12819292339) (lf 12819292339)) (node (lf 48933972369429) (lf 97865662578738) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555311210682) (lf 9932963860) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 103914386137229) (lf 8855247897879028072492) (lf 1098976173398802482) (lf 103914386137229)) (node (lf 8389107771) (lf 1157532866709061658) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 9224038646573628030988) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440927) (lf 1062930883839623188) (lf 3440927) (lf 3440927))) (node (node (lf 3892690987) (lf 9371864823832450269238) (lf 3892690987) (lf 3892690987)) (node (lf 5100863557) (lf 111059332415562) (lf 5100863557) (lf 5100863557)) (node (lf 14967070879) (lf 909804098462236684) (lf 14967070879) (lf 14967070879)) (node (lf 7822104113566684741648) (lf 14093713490) (lf 7822104113566684741648) (lf 7822104113566684741648))))) (node (node (node (node (lf 10000375941) (lf 7822320286348798918672) (lf 16778215542) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 9150512904345811009594) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 1157559260491448428) (lf 57729796874309) (lf 57729796874309)) (node (lf 1810593) (lf 1125976880844816396) (lf 1810593) (lf 1810593))) (node (node (lf 113811198828687) (lf 7822176177757792567324) (lf 801730900605157412) (lf 113811198828687)) (node (lf 102816485367955) (lf 9372026973210245202010) (lf 102816485367955) (lf 102816485367955)) (node (lf 61029271330891) (lf 14093975634) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104664330421) (lf 97866065231922) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280490633) (lf 7379535385880762466334) (lf 1062942977796407338) (lf 119307280490633)) (node (lf 16711622825) (lf 725164212334313492) (lf 16711622825) (lf 16711622825)) (node (lf 119311307415701) (lf 1062964969908043858) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 7748371182666264117268) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 9372026947921477763116) (lf 1126007667170279492) (lf 270361)) (node (lf 4228341807) (lf 1157518573728776228) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 8707556834106585333772) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473729) (lf 97867541135396) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900803498022609028) (lf 7822122132363240767512) (lf 765696606430642202) (lf 900803498022609028)) (node (lf 6936768500368374268044) (lf 8855365006862502707272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416455883) (lf 693631317556019212) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 11409670186) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697043081) (lf 7822230220953321111580) (lf 945846088681275428) (lf 114908697043081)) (node (lf 93091568025198314593222676) (lf 81372988317716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 84671523110938) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393817) (lf 1098989369283215434) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 102814874558611) (lf 9298140884738121613342) (lf 7748515314347014651954) (lf 102814874558611)) (node (lf 94905178124558541550665770) (lf 11946696754) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986733143) (lf 137448081277046) (lf 7986733143) (lf 7986733143)) (node (lf 2105599) (lf 7231925398996240449556) (lf 2105599) (lf 2105599))) (node (node (lf 99517413499013) (lf 9298086850338686091310) (lf 1062960570653573194) (lf 99517413499013)) (node (lf 12819226783) (lf 141298653642794) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 7748398199865981878284) (lf 8389369947) (lf 8389369947)) (node (lf 3473761) (lf 11409408042) (lf 3473761) (lf 3473761)))) (node (node (node (lf 24740957921293) (lf 7600959361861928157208) (lf 882790196742488090) (lf 24740957921293)) (node (lf 105015105904783) (lf 9298086866831360507980) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551710733) (lf 90169484050468) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 945840593673273370) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 46732801187861) (lf 8855337961075482624028) (lf 1125990074984284196) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1157518572118163468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6040485971) (lf 945849389363642410) (lf 6040485971) (lf 6040485971)) (node (lf 69827243499579) (lf 9530425454) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8043618172539877081226) (lf 9150539916047970631720) (lf 945853785665323058) (lf 8043618172539877081226)) (node (lf 138001260109995) (lf 1319030) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564384981) (lf 81373255860236) (lf 14564384981) (lf 14564384981)) (node (lf 3375385) (lf 9224281845351552991252) (lf 3375385) (lf 3375385))) (node (node (lf 11879653541) (lf 7896161325630509187124) (lf 1126029657402867816) (lf 11879653541)) (node (lf 1548465) (lf 107759522054177) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 7453367388276404027404) (lf 6376087639) (lf 6376087639)) (node (lf 3391869) (lf 129755526299716) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293082253) (lf 9298239960631389061144) (lf 1062934181837635610) (lf 95118293082253)) (node (lf 11879702673) (lf 9372062995410194464846) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 801722106659618836) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753663525072) (lf 90169483903012) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 99516339626117) (lf 8855419025868775440412) (lf 9002893906963499352106) (lf 99516339626117)) (node (lf 3825655833) (lf 90169483231265) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 909834885995774020) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 9933078548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 7600896322462261133356) (lf 9224471013028577312818) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 945844442769276954) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 97865930522636) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457321) (lf 1098959680858652692) (lf 3457321) (lf 3457321))) (node (node (lf 102816082649227) (lf 9371909859828724056118) (lf 102816082649227) (lf 102816082649227)) (node (lf 112713432342661) (lf 115459526295634) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 945832894944395276) (lf 17114587343) (lf 17114587343)) (node (lf 6198808649475800924176) (lf 14093828178) (lf 6198808649475800924176) (lf 6198808649475800924176))))) (node (node (node (node (lf 13221666949) (lf 8043699229632225706000) (lf 7748371185964799000602) (lf 13221666949)) (node (lf 103915460059301) (lf 8855419042361449857082) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 134148204118049) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105553) (lf 765693310043242516) (lf 2105553) (lf 2105553))) (node (node (lf 927837191354318991) (lf 6641602571436743295004) (lf 9224173767756588924964) (lf 927837191354318991)) (node (lf 102266662445202) (lf 9372063014101892137072) (lf 102266662445202) (lf 102266662445202)) (node (lf 999913480378728590) (lf 16375677044) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554908508340) (lf 909834886398427204) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 972878685320454280) (lf 8043618172535514284062) (lf 1125993373519118378) (lf 972878685320454280)) (node (lf 33539064487979) (lf 141297177133076) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206549) (lf 1126015364691345490) (lf 134705007206549) (lf 134705007206549)) (node (lf 115457138711704186634616894) (lf 9002749779680795328532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319065) (lf 9150404811357684154414) (lf 1098986069003452484) (lf 1319065)) (node (lf 4228309023) (lf 141298250989604) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 9224065668171392303116) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424585) (lf 11006705700) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597722763) (lf 6862900447727854010392) (lf 7231925402294775332890) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 9298113886230101524552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860593524939) (lf 882782501905924108) (lf 119860593524939) (lf 119860593524939)) (node (lf 68177238007884) (lf 14094024786) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 7674638256168252833928) (lf 9371765730346996776988) (lf 9224317882944665042980) (lf 7674638256168252833928)) (node (lf 103915996995749) (lf 141300398620740) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948559) (lf 882795696045457444) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 1062964970310697042) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073885339) (lf 9372080983420424912926) (lf 9002893911361545863218) (lf 120409073885339)) (node (lf 103916399648923) (lf 17248632906) (lf 103916399648923) (lf 103916399648923)) (node (lf 14497276114) (lf 738668413609869324) (lf 14497276114) (lf 14497276114)) (node (lf 3416479) (lf 8707664924895688933396) (lf 3416479) (lf 3416479))) (node (node (lf 98967322140804) (lf 9150548926545760272430) (lf 1126010965705277514) (lf 98967322140804)) (node (lf 499761) (lf 909824989921361970) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 9002776796880513089548) (lf 8389369933) (lf 8389369933)) (node (lf 3408241) (lf 107764085456946) (lf 3408241) (lf 3408241)))) (node (node (node (lf 24191134990349) (lf 9298059816646293913624) (lf 7748542322750639390746) (lf 24191134990349)) (node (lf 3288719405) (lf 9371927886321861476428) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 111060204978250) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438094895) (lf 1098962981004148762) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86321931657363) (lf 9298077833243826683932) (lf 7453286339975785627690) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 1157536164304470028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410819158163) (lf 1098971776694517802) (lf 120410819158163) (lf 120410819158163)) (node (lf 69277487677498) (lf 137448483930230) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 51129237069837) (lf 9371909852132142661672) (lf 1062947375842918450) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 738678859909857306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 6567707499954620760076) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 945837293527777300) (lf 3490073) (lf 3490073))) (node (node (lf 12416524425) (lf 9371900851529957670964) (lf 129750291824748) (lf 12416524425)) (node (lf 1515681) (lf 1126007669787672644) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 9002893890470824935436) (lf 6376054863) (lf 6376054863)) (node (lf 3506557) (lf 137452107808836) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112711552835717) (lf 6346391615862070296604) (lf 84670315085850) (lf 112711552835717)) (node (lf 16174686381) (lf 9298122900026426048596) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 81372988112916) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 945849389766295594) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 9298239962830412316700) (lf 909820590197129258) (lf 6641530511650192507012)) (node (lf 8120639541) (lf 141299190710322) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 107761267228740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672121417788) (lf 6567734525950431543316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551960982613844549658) (lf 9371783753541599313964) (lf 8707773037675025088580) (lf 10551960982613844549658)) (node (lf 12685107373) (lf 1062938033081122842) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 9396092940) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457327) (lf 93468823470106) (lf 3457327) (lf 3457327))) (node (node (lf 102266125508746) (lf 9372062982216054931510) (lf 102266125508746) (lf 102266125508746)) (node (lf 954875284611965060) (lf 115457378861138) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778329) (lf 1062926485121990668) (lf 778329) (lf 778329)) (node (lf 8043483056850111528976) (lf 16375513192) (lf 8043483056850111528976) (lf 8043483056850111528976)))))) (node (node (node (node (node (lf 1204357) (lf 9371720687753653223440) (lf 15838658668) (lf 1204357)) (node (lf 59926403964965) (lf 9298059835337991585850) (lf 59926403964965) (lf 59926403964965)) (node (lf 647241) (lf 141303082745960) (lf 647241) (lf 647241)) (node (lf 1827033) (lf 9003074034455920082956) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582794) (lf 8043492070646436053020) (lf 6567806592340562624548) (lf 7527046286980976582794)) (node (lf 1466419) (lf 9372081013107238862932) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1125981279830884372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68177774944340) (lf 93468018786346) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 7822230220957885309060) (lf 8043537107742221467678) (lf 9224281857446180896810) (lf 7822230220957885309060)) (node (lf 12416639145) (lf 141303083024492) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 111059802062922) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067180221) (lf 8707556838504631844884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592731) (lf 9371864818334892130348) (lf 8707809066472044118084) (lf 122608365592731)) (node (lf 16980091061) (lf 1098966830100152346) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 137448349712396) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473719) (lf 10335617050) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110511187370117) (lf 9298239956233342550032) (lf 738675009203240986) (lf 110511187370117)) (node (lf 97318390243469) (lf 9372026955618059157562) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761216090248) (lf 137447611514990) (lf 118761216090248) (lf 118761216090248)) (node (lf 62129453998121) (lf 1062930885450235924) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090458612408332) (lf 8855211860285916020764) (lf 882795694837497892) (lf 10035389090458612408332)) (node (lf 64324987412517) (lf 1319041) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465225) (lf 801725405194502170) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 1098986070748332100) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738724379) (lf 7822320294045380313118) (lf 1098971775352291370) (lf 50031738724379)) (node (lf 67624193450035) (lf 1157562553120800788) (lf 67624193450035) (lf 67624193450035)) (node (lf 9002984002601856041108) (lf 1099008060578234476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153061709118423230) (lf 7748398204264028389396) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 28590255439909) (lf 9371783754641110941742) (lf 945866979402203210) (lf 28590255439909)) (node (lf 12819325111) (lf 909820591874850858) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 738667312084975628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424597) (lf 137449960325156) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11476787339) (lf 7895981166252251250712) (lf 9002812833374113513498) (lf 11476787339)) (node (lf 1360121175547961386) (lf 9150666034429723279432) (lf 1360121175547961386) (lf 1360121175547961386)) (node (lf 1679437) (lf 76974941650956) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 1163382) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 8855274910680699322396) (lf 1125990074984235044) (lf 14161240211)) (node (lf 101716973625493) (lf 141303619846260) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 90169081184292) (lf 16174948553) (lf 16174948553)) (node (lf 140754200461496) (lf 9530359912) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 120409073868947) (lf 9371765736944066543656) (lf 8707773027779420438578) (lf 120409073868947)) (node (lf 105015911276715) (lf 2105448) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401673) (lf 945833996469288972) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707))) (node (node (lf 1499311) (lf 9372080992216517935150) (lf 9224435001823744327762) (lf 1499311)) (node (lf 96718788214909369626001440) (lf 141299190399026) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 7748434228663000907788) (lf 14832853149) (lf 14832853149)) (node (lf 3408249) (lf 11946278962) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112709673787531) (lf 7896161310237346398232) (lf 945840592062660634) (lf 112709673787531)) (node (lf 3288702993) (lf 9150548944137946316878) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871749) (lf 134149949161588) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 882795696448110628) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 8043735265026314502172) (lf 801734200079564842) (lf 117110136283283)) (node (lf 1396149973103861810) (lf 1157559254048997388) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 119861130453138) (lf 945853787410153522) (lf 119861130453138) (lf 119861130453138)) (node (lf 139654890217690) (lf 107762072190996) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86322065875085) (lf 8855220876281263800364) (lf 9003074055346641010738) (lf 86322065875085)) (node (lf 4094124085) (lf 882790193923629082) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 666609718046916620) (lf 16711884953) (lf 16711884953)) (node (lf 3473693) (lf 1125981278891212820) (lf 3473693) (lf 3473693))) (node (node (lf 32438747504683) (lf 8855337975369133785142) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445588753034933305504) (lf 141300801060938) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 8707773006888699510796) (lf 14967070935) (lf 14967070935)) (node (lf 5756068777307456864272) (lf 134153975529546) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 10000343173) (lf 7527109330774125920272) (lf 16778215534) (lf 10000343173)) (node (lf 59926403915789) (lf 9371864826031473524794) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 137449758998632) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 76973733691404) (lf 1810649) (lf 1810649))) (node (node (lf 113811198713999) (lf 9371657643955939688476) (lf 765702104525652004) (lf 113811198713999)) (node (lf 3892756531) (lf 9372026971011221946454) (lf 3892756531) (lf 3892756531)) (node (lf 61028331806795) (lf 11946491954) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028053) (lf 945853787812806706) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261056277933719577) (lf 6862972508620426952734) (lf 9002956957358282653738) (lf 1261056277933719577)) (node (lf 12416622745) (lf 141304022548602) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 111059802177610) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 9224065672569438814228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 9298122878036193493036) (lf 9224317900536851087428) (lf 1318945)) (node (lf 9298010295745849426076) (lf 141297579900954) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139035) (lf 7231817308207136849932) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375425) (lf 10335731738) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261177481) (lf 5829873772398985314328) (lf 7748398207562563272730) (lf 110512261177481)) (node (lf 130304812884133) (lf 9298077857433082495048) (lf 130304812884133) (lf 130304812884133)) (node (lf 5235114059) (lf 78074721927180) (lf 5235114059) (lf 5235114059)) (node (lf 61579698176040) (lf 1125981280233537556) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 97316511015049) (lf 8855220867485170778140) (lf 8707773020082839044132) (lf 97316511015049)) (node (lf 64324987297813) (lf 10805690504) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 1062934183582466074) (lf 7583965261) (lf 7583965261)) (node (lf 69277219209270) (lf 111060204716106) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 49481915809819) (lf 8043735266125826129950) (lf 9224471008630530801706) (lf 49481915809819)) (node (lf 67623924949035) (lf 17248321572) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401683) (lf 9127772270) (lf 5973401683) (lf 5973401683)) (node (lf 1056893) (lf 9002776801278559600660) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 8043708253324154880046) (lf 945866980341727306) (lf 99517413531813)) (node (lf 12819292335) (lf 1157554858015686698) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 6567806579146423091212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375457) (lf 115460130095146) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624500363) (lf 9297969744653746339864) (lf 7748515301152875118618) (lf 13624500363)) (node (lf 11879702671) (lf 9372081006510169096264) (lf 11879702671) (lf 11879702671)) (node (lf 59928551710789) (lf 81373391028244) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554573168812) (lf 801725405597155354) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 29139004497941) (lf 7600959364060951412764) (lf 9224434976534976888868) (lf 29139004497941)) (node (lf 134702859460773) (lf 17248124940) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 801734201287524394) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 129751902503020) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539944263826) (lf 9371864816135868874792) (lf 9224281861844227407922) (lf 8043618172539944263826)) (node (lf 138001528610987) (lf 2105454) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 1098956383800164364) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 7748542319452104507412) (lf 3457297) (lf 3457297))) (node (node (lf 57728185999397) (lf 9371864822732938641460) (lf 1098993765719113810) (lf 57728185999397)) (node (lf 1564833) (lf 909834887673495620) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 9002812825677532119052) (lf 16980353229) (lf 16980353229)) (node (lf 3506553) (lf 111063828348996) (lf 3506553) (lf 3506553)))) (node (node (node (lf 86321394720901) (lf 8855401009271242670104) (lf 1098962979259219994) (lf 86321394720901)) (node (lf 7583703057) (lf 9371927887421373104206) (lf 7583703057) (lf 7583703057)) (node (lf 130305886871693) (lf 693635715602530324) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279995991730552880) (lf 1062939681543258148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516071190661) (lf 8855401011470265925660) (lf 882798992432857130) (lf 99516071190661)) (node (lf 104465954169010) (lf 88521021964314) (lf 104465954169010) (lf 104465954169010)) (node (lf 51132995625029) (lf 1098976174741028914) (lf 51132995625029) (lf 51132995625029)) (node (lf 139654822838458) (lf 129752305074196) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 6936696433977169445004) (lf 9371765739143089799212) (lf 97864454619186) (lf 6936696433977169445004)) (node (lf 4094074925) (lf 909815645750247450) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 84671790792716) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490079) (lf 1098959680724385812) (lf 3490079) (lf 3490079))) (node (node (lf 102816082665643) (lf 7896134305132256542774) (lf 102816082665643) (lf 102816082665643)) (node (lf 5637734469) (lf 141300801126474) (lf 5637734469) (lf 5637734469)) (node (lf 14967038159) (lf 9224281840953506480140) (lf 14967038159) (lf 14967038159)) (node (lf 7895891089861657165840) (lf 129756465823826) (lf 7895891089861657165840) (lf 7895891089861657165840))))) (node (node (node (node (lf 11074117765) (lf 7896107262643771342864) (lf 6272631660065350516762) (lf 11074117765)) (node (lf 97318390292645) (lf 9298086856935755857978) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745221) (lf 141303082827884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777873) (lf 9933275156) (lf 1777873) (lf 1777873))) (node (node (lf 783713206245908618) (lf 7895963154052764991516) (lf 8707664933691781955620) (lf 783713206245908618)) (node (lf 102816619585683) (lf 9372063002007264231514) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 1114216) (lf 114912858300559) (lf 114912858300559)) (node (lf 138555110105300) (lf 1098976175143682098) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 828750302635262088) (lf 7527109338470707314718) (lf 93465871188010) (lf 828750302635262088)) (node (lf 16711622809) (lf 1157532866306408468) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771093) (lf 115457848623186) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827243729007) (lf 738671709728833556) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270353) (lf 9372062976718496792620) (lf 1062957271581818948) (lf 270353)) (node (lf 4228341791) (lf 141298250874916) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 693631315811188748) (lf 138003676356811) (lf 138003676356811)) (node (lf 3506497) (lf 107763145932836) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294115631236) (lf 7895909108658213191704) (lf 9002776804577094483994) (lf 900812294115631236)) (node (lf 8707709976289488486564) (lf 9371873840927309676616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813212455051) (lf 738667313829806092) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 11946541106) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674566190327676371080) (lf 8043591149838238384156) (lf 8707809048879858073636) (lf 7674566190327676371080)) (node (lf 101716973740197) (lf 141297177395220) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965201) (lf 1125984578365767706) (lf 7583965201) (lf 7583965201)) (node (lf 66528440295513) (lf 111060204830794) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120407060603027) (lf 9371927861033094037534) (lf 882803390479368242) (lf 120407060603027)) (node (lf 94905178124558541550665754) (lf 17248436274) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060287959250) (lf 666610819571810316) (lf 122060287959250) (lf 122060287959250)) (node (lf 2105597) (lf 7453286327881157722132) (lf 2105597) (lf 2105597))) (node (node (lf 810742502202318980) (lf 9371873826633658515502) (lf 9224434997425697816650) (lf 810742502202318980)) (node (lf 17114325167) (lf 1157562554597195818) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 765688909446594572) (lf 6241869853) (lf 6241869853)) (node (lf 3490145) (lf 134151828045866) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42333143965709) (lf 7822320290746845429784) (lf 9002893898167406329882) (lf 42333143965709)) (node (lf 12819226767) (lf 9371900864724097204300) (lf 12819226767) (lf 12819226767)) (node (lf 59928820162573) (lf 93468018933802) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574799) (lf 84671925649434) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 28589181566997) (lf 9298059818845317169180) (lf 1098968476951674916) (lf 28589181566997)) (node (lf 9002857885867424759972) (lf 1157522970164740108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6040502355) (lf 93467616018474) (lf 6040502355) (lf 6040502355)) (node (lf 69277555056730) (lf 137448483930222) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1286173) (lf 8855401018067335692328) (lf 9002956961756329164850) (lf 1286173)) (node (lf 138001260109979) (lf 2105462) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384969) (lf 5682263784414951669772) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 945837292588253204) (lf 3408153) (lf 3408153))) (node (node (lf 12416524453) (lf 8855392017465150701620) (lf 7919747176) (lf 12416524453)) (node (lf 1548449) (lf 107762944950340) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 7748515293456293724172) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 13154238532) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552868493) (lf 9372026936926361485336) (lf 1062934182374506522) (lf 112711552868493)) (node (lf 16174686383) (lf 9372081009808703979598) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629957) (lf 882786899952435220) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753663525040) (lf 1125990076326559780) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 117108525670533) (lf 9150566931048665137180) (lf 882798993372381226) (lf 117108525670533)) (node (lf 8120639543) (lf 90169483993124) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 945863683014803524) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419804) (lf 137448886583316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615890572) (lf 7896044227642150830124) (lf 1125997771565744178) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 945840592800858138) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 107761535320076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 9224470996535902896148) (lf 3522857) (lf 3522857))) (node (node (lf 837765199746654346) (lf 9371927874227233570870) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 117111478853765) (lf 141301337882706) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 9002956940865608237068) (lf 14966972575) (lf 14966972575)) (node (lf 6862891436130552741904) (lf 137453047332946) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 13221798021) (lf 9298077826646756917264) (lf 738675008263716890) (lf 13221798021)) (node (lf 95119232770189) (lf 9150566947541339553850) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761216090308) (lf 141303619682414) (lf 118761216090308) (lf 118761216090308)) (node (lf 1712289) (lf 801722107062272020) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354310794) (lf 6862963500321660567580) (lf 7453367401470543560740) (lf 927837191354310794)) (node (lf 102266796662930) (lf 9372081028500401651824) (lf 102266796662930) (lf 102266796662930)) (node (lf 114363102478478) (lf 1114230) (lf 114363102478478) (lf 114363102478478)) (node (lf 1135043461982617780) (lf 945863683417456708) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7969822190145161560200) (lf 8855274911780210950174) (lf 1062942977930657834) (lf 7969822190145161560200)) (node (lf 33539064487963) (lf 81371242700820) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704470204565) (lf 129751499767912) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711704186097745982) (lf 738671710668357652) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319057) (lf 9371765740242601426990) (lf 107760059269188) (lf 1319057)) (node (lf 8523341879) (lf 1125990077601628196) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 6567779557548658819084) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457353) (lf 129753378816036) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10403029131) (lf 7895918115857467949080) (lf 7748434236359582302234) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 8855401035659521736776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981897982156300426) (lf 909804099670196236) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68177238007852) (lf 1163368) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 10403094675) (lf 7379535384781250838556) (lf 1062939679261524004) (lf 10403094675)) (node (lf 134702859460787) (lf 115457848393761) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448465) (lf 909817293809729572) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 115458251276370) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102815008776339) (lf 7895990182247599030312) (lf 882803391418892338) (lf 102815008776339)) (node (lf 138001394393267) (lf 14093533217) (lf 138001394393267) (lf 138001394393267)) (node (lf 14899937495) (lf 765690011374141452) (lf 14899937495) (lf 14899937495)) (node (lf 3449251) (lf 801722104914788372) (lf 3449251) (lf 3449251))) (node (node (lf 98967590576260) (lf 9371909855430677545006) (lf 115456103743570) (lf 98967590576260)) (node (lf 499745) (lf 945853783786012705) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 765688910386118668) (lf 8389369885) (lf 8389369885)) (node (lf 3441009) (lf 111062620389426) (lf 3441009) (lf 3441009)))) (node (node (node (lf 41784394776589) (lf 9371846792941266337816) (lf 945840591123136538) (lf 41784394776589)) (node (lf 3288719401) (lf 9372026965513663807564) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082885) (lf 115458251489362) (lf 114912724082885) (lf 114912724082885)) (node (lf 69276749652046) (lf 84671925764122) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 99516071190675) (lf 9371864809538799108124) (lf 7748434245155675324458) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 141296640262156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119861130461395) (lf 93467616133162) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204713140443) (lf 84672327663636) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85837127537679366701088780) (lf 9372026945722454507560) (lf 97863917699122) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 765700457674129434) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 7231790286609372577804) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 1062930883168501780) (lf 3522841) (lf 3522841))) (node (node (lf 97318121808009) (lf 9372026952319524274228) (lf 1099008059370274924) (lf 97318121808009)) (node (lf 2105529) (lf 1157562556342026308) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 882782500697964556) (lf 6376054815) (lf 6376054815)) (node (lf 3539325) (lf 115462277578826) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552966797) (lf 6862900449926877265948) (lf 1125984577426145306) (lf 112711552966797)) (node (lf 11879653521) (lf 9371909876321398472788) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898132676) (lf 1062930885047582740) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867093) (lf 93468018671658) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822122132367603810436) (lf 9372026939125384740892) (lf 8707773023381373927466) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 111060204470305) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 1098986070345678916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792886373586534460) (lf 7231817312605183361044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10551960982613844549658) (lf 7527172396562072010796) (lf 909834884250943556) (lf 10551960982613844549658)) (node (lf 12685107357) (lf 1157554856941944858) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 129751768203276) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391797) (lf 97866870046746) (lf 3391797) (lf 3391797))) (node (node (lf 102266259726474) (lf 9372080996614564446262) (lf 102266259726474) (lf 102266259726474)) (node (lf 112163609419908) (lf 141301337931858) (lf 112163609419908) (lf 112163609419908)) (node (lf 761937) (lf 76973196771340) (lf 761937) (lf 761937)) (node (lf 9371648630159615164432) (lf 966760) (lf 9371648630159615164432) (lf 9371648630159615164432)))))) (node (node (node (node (node (lf 1204363) (lf 7379481334988652527632) (lf 137454792163436) (lf 1204363)) (node (lf 33538124898317) (lf 9371846811632964010042) (lf 33538124898317) (lf 33538124898317)) (node (lf 712777) (lf 17247879272) (lf 712777) (lf 712777)) (node (lf 1827025) (lf 1062926485793112076) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980775231620) (lf 8855148809891132719132) (lf 7231889378995314442276) (lf 7527046286980775231620)) (node (lf 32439284441139) (lf 9371927891819419615318) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898083468) (lf 10335879194) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68177774944308) (lf 1125993374861443114) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 1253401) (lf 6862963501421172195358) (lf 945849387216158762) (lf 1253401)) (node (lf 12416639129) (lf 17248141422) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 1062960571861532746) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664527037) (lf 693635713857699860) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581619609754) (lf 8855364991469339918380) (lf 945863681269973060) (lf 999903581619609754)) (node (lf 12684992669) (lf 1157559254988521498) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 6051225687487578062860) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522871) (lf 129752707727386) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261111941) (lf 9372026932528314974224) (lf 9224110711864247484442) (lf 110512261111941)) (node (lf 130304007577765) (lf 9372062984415078187066) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 141304022384750) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500509225) (lf 81373390815252) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 79724190736521) (lf 9297933718055750565916) (lf 9224254832549881741348) (lf 79724190736521)) (node (lf 64324987412501) (lf 141303082745889) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965263) (lf 882790198487318554) (lf 7583965263) (lf 7583965263)) (node (lf 69277286588502) (lf 107761669947460) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 50031738740763) (lf 8855337962174994251806) (lf 93466408108074) (lf 50031738740763)) (node (lf 34638576050203) (lf 10805788698) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 129751499849836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754602934462) (lf 765693307493105684) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 2953117733) (lf 7600959373956556062766) (lf 8707809069770579001418) (lf 2953117733)) (node (lf 12819325103) (lf 1157536166317735978) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 9002749775282748817420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359067) (lf 97867943788586) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624270987) (lf 6862999526919656341528) (lf 801725403986542618) (lf 13624270987)) (node (lf 1360147564766560303) (lf 9298239987019668127816) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 44535388921925) (lf 1098955284020101132) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 16778379386) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161436819) (lf 9150422815860589019164) (lf 1062939679395774500) (lf 14161436819)) (node (lf 134702591025317) (lf 17248092278) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 1098968478159634468) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410180837560) (lf 9530425448) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120409073868939) (lf 9371783751342576058408) (lf 909824988646293554) (lf 120409073868939)) (node (lf 105015911276699) (lf 15839010924) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 78074721665036) (lf 8120901719) (lf 8120901719)) (node (lf 3375377) (lf 7748515297854340235284) (lf 3375377) (lf 3375377))) (node (node (lf 12215238824) (lf 9371765743541136310324) (lf 1098993765584846930) (lf 12215238824)) (node (lf 1564861) (lf 97863917256737) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 801717706465624076) (lf 14832804045) (lf 14832804045)) (node (lf 3424633) (lf 134152364916786) (lf 3424633) (lf 3424633)))) (node (node (node (lf 95118293049483) (lf 8855392002071987912728) (lf 9224317877447106904090) (lf 95118293049483)) (node (lf 7583703085) (lf 9371909873022863589454) (lf 7583703085) (lf 7583703085)) (node (lf 112713566560397) (lf 9530572918) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 909817294212382756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657349) (lf 8855392004271011168284) (lf 9224173771055123808298) (lf 86321931657349)) (node (lf 1396180759832100919) (lf 1157562552583929868) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1744981) (lf 97865662529586) (lf 1744981) (lf 1744981)) (node (lf 139654890217658) (lf 111060607123476) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 103914386186389) (lf 9297942734051098345516) (lf 1062947376514039858) (lf 103914386186389)) (node (lf 4094124077) (lf 882794047985975322) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 9002677717688710758412) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490077) (lf 1062930883302752276) (lf 3490077) (lf 3490077))) (node (node (lf 3087368235) (lf 9150485880549023481910) (lf 3087368235) (lf 3087368235)) (node (lf 1613893) (lf 1157559258209747018) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 909804097925365772) (lf 14967070927) (lf 14967070927)) (node (lf 7379382255796850196496) (lf 13556957258) (lf 7379382255796850196496) (lf 7379382255796850196496))))) (node (node (node (node (lf 11074084997) (lf 8043618164838932889616) (lf 16375529588) (lf 11074084997)) (node (lf 59927477723149) (lf 8043708259921224646714) (lf 59927477723149) (lf 59927477723149)) (node (lf 5973286981) (lf 141304022384744) (lf 5973286981) (lf 5973286981)) (node (lf 1810641) (lf 1125976880844750860) (lf 1810641) (lf 1810641))) (node (node (lf 96217938911371) (lf 7379454319987958022172) (lf 7453286336677250744356) (lf 96217938911371)) (node (lf 102816619602099) (lf 9372062999808240975958) (lf 102816619602099) (lf 102816619602099)) (node (lf 6375989323) (lf 13154451524) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028021) (lf 97866065182770) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028833030774804) (lf 7822230222052832739358) (lf 945849388155682858) (lf 10330573028833030774804)) (node (lf 16711622837) (lf 10805739540) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319253) (lf 1126010966644834378) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513899808129212) (lf 6567779561946705330196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270367) (lf 9371909854331165917228) (lf 1062957271447568452) (lf 270367)) (node (lf 1564735) (lf 1125988427864424474) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 7748326142271943819276) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408193) (lf 137449289236506) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261243017) (lf 6346382606463792283672) (lf 765696606027989018) (lf 110512261243017)) (node (lf 130303739076749) (lf 9371864833728054919240) (lf 130303739076749) (lf 130303739076749)) (node (lf 6040420427) (lf 666609719791747084) (lf 6040420427) (lf 6040420427)) (node (lf 65977744687144) (lf 10335928346) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 114908697059465) (lf 9371729701549977747484) (lf 909817292064899108) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 17248141448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 84671523045402) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 1062960572264185930) (lf 2039929) (lf 2039929))) (node (node (lf 87421711769747) (lf 8855419026968287068190) (lf 1125993373519233066) (lf 87421711769747)) (node (lf 67623924949019) (lf 11408850977) (lf 67623924949019) (lf 67623924949019)) (node (lf 7986683991) (lf 137448081277038) (lf 7986683991) (lf 7986683991)) (node (lf 1056889) (lf 765693308432629780) (lf 1056889) (lf 1056889))) (node (node (lf 95119098552453) (lf 8855364992568851546158) (lf 1062960569982451786) (lf 95119098552453)) (node (lf 12819292319) (lf 141298653577258) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 7231889365801174908940) (lf 6241869909) (lf 6241869909)) (node (lf 3408225) (lf 11409358890) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7453250302387237781643) (lf 9371765728147973521432) (lf 882790196339834906) (lf 7453250302387237781643)) (node (lf 12819226795) (lf 8043708269816829296716) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 1163400) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957301805228) (lf 882790198889971738) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 46731190542357) (lf 7822320292945868685340) (lf 1098968476817408036) (lf 46731190542357)) (node (lf 134702859460757) (lf 725164211797442572) (lf 134702859460757) (lf 134702859460757)) (node (lf 49483795300435) (lf 882798994580340778) (lf 49483795300435) (lf 49483795300435)) (node (lf 69827377979451) (lf 1126029658745159788) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618172539944263818) (lf 7896161319033439420456) (lf 945853785262669874) (lf 8043618172539944263818)) (node (lf 138001528610971) (lf 16375881844) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 78074721779724) (lf 8120901705) (lf 8120901705)) (node (lf 3490065) (lf 909808495569223700) (lf 3490065) (lf 3490065))) (node (node (lf 1333096279248805924) (lf 7896134304032744914996) (lf 1126015363751788626) (lf 1333096279248805924)) (node (lf 2105535) (lf 1157536168062566468) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 801717707405148172) (lf 14832738461) (lf 14832738461)) (node (lf 3539321) (lf 115461874925636) (lf 3539321) (lf 3539321)))) (node (node (node (lf 95117487743109) (lf 9298122867041077215256) (lf 84670315036698) (lf 95117487743109)) (node (lf 11879702701) (lf 9150666037728258162766) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 738671711876317204) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225898279994892218925104) (lf 90169483837476) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108257235077) (lf 9298122869240100470812) (lf 8707746001783609655338) (lf 117108257235077)) (node (lf 3825655861) (lf 84671925854234) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 97865662644274) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 9933013012) (lf 2072701) (lf 2072701))) (node (node (lf 8117288054694580748428) (lf 7379535393577343860780) (lf 1125997771565678642) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 1157536165243994138) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 90169349013516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408169) (lf 81371780202516) (lf 3408169) (lf 3408169))) (node (node (lf 96218878664843) (lf 9371900852629469298742) (lf 96218878664843) (lf 96218878664843)) (node (lf 5637767237) (lf 1157562556744679498) (lf 5637767237) (lf 5637767237)) (node (lf 17114587351) (lf 945832894541742092) (lf 17114587351) (lf 17114587351)) (node (lf 9297843639466133225488) (lf 14093762642) (lf 9297843639466133225488) (lf 9297843639466133225488))))) (node (node (node (node (lf 13221601413) (lf 8855337954478412857360) (lf 6567779565245240213530) (lf 13221601413)) (node (lf 97318390292621) (lf 9371873833230728282170) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098593321028) (lf 1126029660020228204) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105561) (lf 693635716005183508) (lf 2105561) (lf 2105561))) (node (node (lf 927828394321764490) (lf 8043537106642709839900) (lf 9002812838871671652388) (lf 927828394321764490)) (node (lf 102266796671155) (lf 9372081016405773746266) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439694991) (lf 15838806124) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555110105268) (lf 97866065297458) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 972865490711117960) (lf 7600896314765679738910) (lf 1098971775352242218) (lf 972865490711117960)) (node (lf 9150418326558640242840) (lf 945837291111456788) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134705007206597) (lf 1098993766927073362) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975227999) (lf 8707601874500905631764) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319071) (lf 9372080991117006307372) (lf 1062957272118689860) (lf 1319071)) (node (lf 8523341883) (lf 1157554857613033508) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 9002704739286475030540) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522881) (lf 111061680865316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652502148) (lf 8043483061248158040088) (lf 765696606967513114) (lf 900812294652502148)) (node (lf 8707655931444491223180) (lf 8855392028460266979400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410282221707) (lf 765688911594078220) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 13154500676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850316) (lf 9150395794262824747036) (lf 945846089083928612) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 1319048) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448525) (lf 765702105733611556) (lf 14027448525) (lf 14027448525)) (node (lf 66528440295481) (lf 1126010967047487562) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 102814874558603) (lf 9372026940224896368670) (lf 8707746006181656166450) (lf 102814874558603)) (node (lf 94905178124558541550600218) (lf 13154656324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122060287959250) (lf 9530605580) (lf 122060287959250) (lf 122060287959250)) (node (lf 2105593) (lf 7748434233061047418900) (lf 2105593) (lf 2105593))) (node (node (lf 98967590600869) (lf 7896161322331974303790) (lf 111058594152522) (lf 98967590600869)) (node (lf 17114325151) (lf 882803394304573490) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 8707628891700623392780) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 11409473578) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 7896107267041817853976) (lf 882790197279359002) (lf 42334217707533)) (node (lf 855780697969082510) (lf 8855419052257054507084) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 59928551661581) (lf 97866065444914) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 1062934183985119258) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46182978224149) (lf 9371846795140289593372) (lf 9224471005331995918372) (lf 46182978224149)) (node (lf 9002857885867424759956) (lf 882794047046451212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410953392339) (lf 1062942979675488298) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277555056698) (lf 134149949014132) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 15944730714125) (lf 9150548923247225389096) (lf 945853786202193970) (lf 15944730714125)) (node (lf 138001260044443) (lf 16778535034) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885015) (lf 6051198665889813790732) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 8707809040083765051412) (lf 3424537) (lf 3424537))) (node (node (lf 11342749833) (lf 9150539922645040398388) (lf 137447141654632) (lf 11342749833)) (node (lf 2105533) (lf 141300398407748) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 8707745985290935238668) (lf 8523604059) (lf 8523604059)) (node (lf 3441021) (lf 134153572876356) (lf 3441021) (lf 3441021)))) (node (node (node (lf 95118293049477) (lf 9372062965723380514840) (lf 9224434971037418749978) (lf 95118293049477)) (node (lf 11879686313) (lf 8855401042256591503444) (lf 11879686313) (lf 11879686313)) (node (lf 121509793800333) (lf 909808497716707348) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663295664) (lf 882798994982993962) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 117110136348821) (lf 9298140883638609985564) (lf 9224254835848416624682) (lf 117110136348821)) (node (lf 3825639465) (lf 141298251186212) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 107761267179588) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419772) (lf 6051225691885624573972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1288063580436160538) (lf 8043618180232095678508) (lf 7748542345840383574084) (lf 1288063580436160538)) (node (lf 8389107741) (lf 1157540563290570778) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 111060070252556) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391789) (lf 1125981278891327508) (lf 3391789) (lf 3391789))) (node (node (lf 102266259734699) (lf 9150666024534118629430) (lf 102266259734699) (lf 102266259734699)) (node (lf 117111747289221) (lf 1157554860700041298) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 945832895481266188) (lf 17114587295) (lf 17114587295)) (node (lf 7379400270195359711248) (lf 15838576744) (lf 7379400270195359711248) (lf 7379400270195359711248))))) (node (node (node (node (lf 7231862348606289805445) (lf 9371864802941729341456) (lf 8707601877799440515098) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 9298140900131284402234) (lf 130303739125925) (lf 130303739125925)) (node (lf 972891882211803272) (lf 17247944814) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9445732885817342951584) (lf 909808498119360532) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 7748515306650433257508) (lf 1187857)) (node (lf 1482805) (lf 9372081032898448162936) (lf 1482805) (lf 1482805)) (node (lf 999913480378728590) (lf 16778330234) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511255) (lf 107761669832772) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269787) (lf 9150422816960100646942) (lf 9003074050948594499626) (lf 1269787)) (node (lf 67624059232307) (lf 141297177182228) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002018649834406084) (lf 9127772264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204578693311) (lf 9224110708565712601108) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1351717) (lf 8043618181331607306286) (lf 1126007667170328644) (lf 1351717)) (node (lf 4228243487) (lf 1157562554194542628) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 7453223273088327909388) (lf 138003407855771) (lf 138003407855771)) (node (lf 3539273) (lf 11006754852) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11476770955) (lf 8043492068447412797464) (lf 801725403047018522) (lf 11476770955)) (node (lf 1433647) (lf 9150548940839411433544) (lf 1433647) (lf 1433647)) (node (lf 113263389532298) (lf 945832896689225740) (lf 113263389532298) (lf 113263389532298)) (node (lf 61579966644268) (lf 15838855276) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 12013707411) (lf 7527109337371195686940) (lf 90167336304676) (lf 12013707411)) (node (lf 99517816152213) (lf 115457848778834) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 945846090828759076) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955257345633878072) (lf 1098993767329726546) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407194820755) (lf 7379517376979811090472) (lf 9224254840246463135794) (lf 120407194820755)) (node (lf 103916399583387) (lf 14094180434) (lf 103916399583387) (lf 103916399583387)) (node (lf 14899929298) (lf 801718808393170956) (lf 14899929298) (lf 14899929298)) (node (lf 3482023) (lf 9002812830075578630164) (lf 3482023) (lf 3482023))) (node (node (lf 12282355881) (lf 9371927869829187059758) (lf 1126015363751673938) (lf 12282355881)) (node (lf 466993) (lf 945853786940391474) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 9224137725765430362124) (lf 14832853205) (lf 14832853205)) (node (lf 3457393) (lf 115460666966066) (lf 3457393) (lf 3457393)))) (node (node (node (lf 41784394874893) (lf 9371864807339775852568) (lf 8707809043382299934746) (lf 41784394874893)) (node (lf 3288719377) (lf 9372062994310682837068) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323595) (lf 9530572904) (lf 130306155323595) (lf 130306155323595)) (node (lf 69276749652014) (lf 1125984578768420890) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 117108257235091) (lf 8043708243428550230044) (lf 8707664936990316838954) (lf 117108257235091)) (node (lf 1499191) (lf 1157554856002420748) (lf 1499191) (lf 1499191)) (node (lf 981902380739747986) (lf 1125993374458789930) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204713140411) (lf 90169885884436) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736280084) (lf 9372062974519473537064) (lf 97864454570034) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 1157518573057687578) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 7453151215494289850380) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 81371243282452) (lf 3375389) (lf 3375389))) (node (node (lf 101716168319113) (lf 9372062981116543303732) (lf 1126029657402949740) (lf 101716168319113)) (node (lf 1450145) (lf 1157540566511796298) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 9224254819355742208012) (lf 6375989279) (lf 6375989279)) (node (lf 3359103) (lf 13556842570) (lf 3359103) (lf 3359103)))) (node (node (node (lf 6346382602072256233604) (lf 7379409283991684235292) (lf 1098962979393536026) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 9150666041026793046100) (lf 16174686377) (lf 16174686377)) (node (lf 8117504253868195217548) (lf 81372988162068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867061) (lf 1062942980078141482) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230220957885309074) (lf 9298275991627431346204) (lf 909820590599782442) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 141300801323082) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 107761267294276) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245805) (lf 7453178241490100633620) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1288081174635479071) (lf 7600977387255553949740) (lf 9002920942854914785348) (lf 1288081174635479071)) (node (lf 16980091067) (lf 84669777584154) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 9396142092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424565) (lf 107762474844186) (lf 3424565) (lf 3424565))) (node (node (lf 1417261) (lf 7527172404258653405242) (lf 1417261) (lf 1417261)) (node (lf 116561655931012) (lf 1157559258746617938) (lf 116561655931012) (lf 116561655931012)) (node (lf 729169) (lf 76973733642252) (lf 729169) (lf 729169)) (node (lf 6862900443329807499280) (lf 16778215528) (lf 6862900443329807499280) (lf 6862900443329807499280)))))) (node (node (node (node (node (lf 9799024772) (lf 7822230214356251344912) (lf 16375513198) (lf 9799024772)) (node (lf 59927477723179) (lf 8043699252721969889338) (lf 59927477723179) (lf 59927477723179)) (node (lf 712783) (lf 141303619682408) (lf 712783) (lf 712783)) (node (lf 2105567) (lf 9224434963340837355532) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980976582788) (lf 9150296715071022415900) (lf 7748398213060121411620) (lf 7527046286980976582788)) (node (lf 3624304691) (lf 9150666042126304673878) (lf 3624304691) (lf 3624304691)) (node (lf 1695823) (lf 11006967844) (lf 1695823) (lf 1695823)) (node (lf 65978550091828) (lf 882803393029505074) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1261056276323049492) (lf 7527046288075924013086) (lf 8707809052178392956970) (lf 1261056276323049492)) (node (lf 16711622839) (lf 141303619895412) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 111059802112074) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445872513900345131228) (lf 9002704743684521541652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843104910) (lf 7896161321232462676012) (lf 9002956971651933814852) (lf 8191210140627843104910)) (node (lf 16980091053) (lf 84670314455066) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 6272586616372495335436) (lf 138003542139083) (lf 138003542139083)) (node (lf 3359035) (lf 10335666202) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001391241) (lf 9372062961325334003728) (lf 6567806586843004485658) (lf 92919001391241)) (node (lf 130304007577741) (lf 9372080998813587701818) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 141303619698804) (lf 1663051) (lf 1663051)) (node (lf 65978214719560) (lf 1098959682469265428) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 97316511015053) (lf 9371720694350722990108) (lf 7748542328248197529636) (lf 97316511015053)) (node (lf 64325255864357) (lf 141303619682337) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465169) (lf 945840593270620186) (lf 5436465169) (lf 5436465169)) (node (lf 69277286588470) (lf 1126007668512604228) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 31887850700827) (lf 8043699237328807100446) (lf 1125993373519167530) (lf 31887850700827)) (node (lf 67624193450027) (lf 17248239642) (lf 67624193450027) (lf 67624193450027)) (node (lf 9003002018649834291348) (lf 1126029658342506604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105473) (lf 8707628896098669903892) (lf 2105473) (lf 2105473))) (node (node (lf 3489988645) (lf 7822320302841473335342) (lf 945866979804856394) (lf 3489988645)) (node (lf 12819325087) (lf 1157540564364312618) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 738667312621846540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391835) (lf 107763548586026) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476885643) (lf 7822230218754297856024) (lf 9224173762259030786074) (lf 11476885643)) (node (lf 11879702699) (lf 9372026963314640552008) (lf 11879702699) (lf 11879702699)) (node (lf 59928820162635) (lf 76974941716492) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127393965) (lf 738675010813853722) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 945853788618653843) (lf 9297996768450533867548) (lf 9003074047650059616292) (lf 945853788618653843)) (node (lf 134702591025301) (lf 141296774774796) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948497) (lf 90169081249828) (lf 16174948497) (lf 16174948497)) (node (lf 140754200232120) (lf 137448483930216) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 6862900449933387776138) (lf 7822320299542938452008) (lf 9002920932959310135346) (lf 6862900449933387776138)) (node (lf 138001528610995) (lf 17248911468) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401625) (lf 1062927586781134860) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 8707745989688981749780) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 7822257255745224917044) (lf 115456640663634) (lf 1384489)) (node (lf 1564857) (lf 141299190513714) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 8707664920497642422284) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 11946344498) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112710479093899) (lf 9150539907251877609496) (lf 1062934181703385114) (lf 112710479093899)) (node (lf 3288670225) (lf 8855419053356566134862) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629963) (lf 137448484044922) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722695761) (lf 945846091231412260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339658901) (lf 9150539909450900865052) (lf 7453367404769078444074) (lf 99516339658901)) (node (lf 12416639155) (lf 1319054) (lf 12416639155) (lf 12416639155)) (node (lf 48933972369477) (lf 1062947377721999410) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144052860663316666) (lf 115458653700116) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121506572230805) (lf 7822230229749414133804) (lf 9224434984231558283314) (lf 121506572230805)) (node (lf 4094124061) (lf 882790198017556506) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 666609718583787532) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 9003074038853966594068) (lf 3359007) (lf 3359007))) (node (node (lf 3892674603) (lf 9371846809433940754486) (lf 3892674603) (lf 3892674603)) (node (lf 46734412161093) (lf 111058593857569) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 9002920912068589207564) (lf 17114587355) (lf 17114587355)) (node (lf 7600743184681767469072) (lf 137452510462026) (lf 7600743184681767469072) (lf 7600743184681767469072))))) (node (node (node (node (lf 13221568645) (lf 7600959357463881646096) (lf 137455329034356) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 8855364999165921312826) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 141303082762348) (lf 7047028805) (lf 7047028805)) (node (lf 2105565) (lf 1098955282812141580) (lf 2105565) (lf 2105565))) (node (node (lf 113810124955787) (lf 7600815248872875294748) (lf 7748434241857140441124) (lf 113810124955787)) (node (lf 100617462112403) (lf 9372081014206750490710) (lf 100617462112403) (lf 100617462112403)) (node (lf 7449731147) (lf 13557104714) (lf 7449731147) (lf 7449731147)) (node (lf 136905641074869) (lf 1062947378124652594) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101715094446217) (lf 8043591150937750011934) (lf 9224317886243199926314) (lf 101715094446217)) (node (lf 12416524441) (lf 17248190484) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 115457848574034) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872510601273245884) (lf 7453223277486374420500) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270365) (lf 9298140892434703007788) (lf 107759522349124) (lf 270365)) (node (lf 4228341815) (lf 1157562553523453978) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 693631315408535564) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440961) (lf 93469494558756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 756688309946753156) (lf 6862891440528599253016) (lf 8707628899397204787226) (lf 756688309946753156)) (node (lf 130304812884109) (lf 7822347338732888768584) (lf 130304812884109) (lf 130304812884109)) (node (lf 6040436811) (lf 9396355084) (lf 6040436811) (lf 6040436811)) (node (lf 1941613) (lf 11007016996) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559503) (lf 6862999529118679597084) (lf 9224281854147646013476) (lf 114910844559503)) (node (lf 93091568025198314593337380) (lf 81372987531284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 1098962980601495578) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393833) (lf 111060204765258) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 102815008792731) (lf 9150566932148176764958) (lf 7453367409167124955186) (lf 102815008792731)) (node (lf 67623924883483) (lf 11409825834) (lf 67623924883483) (lf 67623924883483)) (node (lf 7986667603) (lf 134149546360948) (lf 7986667603) (lf 7986667603)) (node (lf 1056881) (lf 9224137730163476873236) (lf 1056881) (lf 1056881))) (node (node (lf 99517145063557) (lf 9150512897748741242926) (lf 111058594103370) (lf 99517145063557)) (node (lf 17114325175) (lf 1157559256062263338) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 7453250294686092181516) (lf 6241869901) (lf 6241869901)) (node (lf 3440993) (lf 129753781469226) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155085) (lf 8043618169236979400728) (lf 8707745992987516633114) (lf 1155085)) (node (lf 11745452175) (lf 8855365009061525962828) (lf 11745452175) (lf 11745452175)) (node (lf 59929625469003) (lf 84671925911578) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371571884) (lf 909811796654243866) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 46732801155093) (lf 7896107269240841109532) (lf 90167873224740) (lf 46732801155093)) (node (lf 134702322458773) (lf 1157509776025010188) (lf 134702322458773) (lf 134702322458773)) (node (lf 5772050515) (lf 909820592344612906) (lf 5772050515) (lf 5772050515)) (node (lf 68727731871803) (lf 134149948997742) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618171440365453450) (lf 8855392010868080934952) (lf 8707809056576439468082) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 17248977012) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 1125977981564436492) (lf 8120901657) (lf 8120901657)) (node (lf 3522833) (lf 9002920916466635718676) (lf 3522833) (lf 3522833))) (node (node (lf 10920940896786848227364) (lf 9371873829932193398836) (lf 129749754937448) (lf 10920940896786848227364)) (node (lf 1548473) (lf 141300398358596) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 9224173754562449391628) (lf 16980353181) (lf 16980353181)) (node (lf 3375485) (lf 13154189380) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112709673787525) (lf 9371909843336049639448) (lf 1125984577426096154) (lf 112709673787525)) (node (lf 11879702697) (lf 9298239990318203011150) (lf 11879702697) (lf 11879702697)) (node (lf 114912724033677) (lf 765693309640589332) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 1098968478562287652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136316053) (lf 9371909845535072895004) (lf 882798992835510314) (lf 117110136316053)) (node (lf 3825655849) (lf 141297580097562) (lf 3825655849) (lf 3825655849)) (node (lf 46734814781461) (lf 1125997772505301042) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732084845) (lf 134150351650836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615939732) (lf 7527109346167288709164) (lf 1098976173533069362) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 945840589646340122) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195859) (lf 93467883945996) (lf 67626341195859) (lf 67626341195859)) (node (lf 3424553) (lf 1125981278891261972) (lf 3424553) (lf 3424553))) (node (node (lf 102815948431499) (lf 8855401025763917086774) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747322053) (lf 115455700910113) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 8707809035685718540300) (lf 14967038111) (lf 14967038111)) (node (lf 5829873768000938803216) (lf 134154512400466) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 11074183301) (lf 9371846788543219826704) (lf 7231862351899992031258) (lf 11074183301)) (node (lf 130304007577771) (lf 9371909862027747311674) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 1157562559026380908) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 738671712278970388) (lf 1777825) (lf 1777825))) (node (node (lf 927837190414786698) (lf 9297915703657241051164) (lf 801730901544681508) (lf 927837190414786698)) (node (lf 100067639189650) (lf 9298276037806919712880) (lf 100067639189650) (lf 100067639189650)) (node (lf 122059751022794) (lf 1114222) (lf 122059751022794) (lf 122059751022794)) (node (lf 136355885252788) (lf 1125997772907954226) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 972878685320454292) (lf 7822257243650597011486) (lf 93466408058922) (lf 972878685320454292)) (node (lf 1531963) (lf 1157540562887917588) (lf 1531963) (lf 1531963)) (node (lf 121510330671253) (lf 115457848688722) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975227967) (lf 738671710131486740) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1319069) (lf 7896026214343152943150) (lf 9224434994127162933316) (lf 1319069)) (node (lf 4228309039) (lf 1157559255659610148) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356763) (lf 693631316348059660) (lf 138003676356763) (lf 138003676356763)) (node (lf 3547567) (lf 115459727441956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 6641539518842936737816) (lf 9224137733462011756570) (lf 900812294652559497)) (node (lf 8707709976289488486540) (lf 9150539933640156676168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416439435) (lf 801717708613107724) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 13557153866) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850312) (lf 9297969746852769595420) (lf 945846089620799524) (lf 7674638256168252850312)) (node (lf 134702591025331) (lf 107762945163332) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448521) (lf 801730902752641060) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950943288) (lf 115458251227218) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120407060603019) (lf 9372062969021915398174) (lf 882803390882021426) (lf 120407060603019)) (node (lf 103916399648939) (lf 13557309514) (lf 103916399648939) (lf 103916399648939)) (node (lf 122060287959250) (lf 693632417336082444) (lf 122060287959250) (lf 122060287959250)) (node (lf 2105585) (lf 801722104512135188) (lf 2105585) (lf 2105585))) (node (node (lf 94569275629700) (lf 8855401021365870575662) (lf 1126010965705211978) (lf 94569275629700)) (node (lf 516153) (lf 909824986230177825) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 765688909849247756) (lf 6241820701) (lf 6241820701)) (node (lf 3539297) (lf 137450362978346) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217805837) (lf 8855337958876459368472) (lf 9224254827052323602458) (lf 42334217805837)) (node (lf 1450033) (lf 9298140910026889052236) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 107761670094916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856700463) (lf 84671925698586) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46182978256917) (lf 8043699236229295472668) (lf 7231925411090868355114) (lf 46182978256917)) (node (lf 9002839869819446395028) (lf 1157532865769537548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211795902611) (lf 93467616067626) (lf 118211795902611) (lf 118211795902611)) (node (lf 68177976049722) (lf 1126034056791670900) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 51129237069845) (lf 9298122875837170237480) (lf 9224317890641246437426) (lf 51129237069845)) (node (lf 7010609527555859234970) (lf 17249026170) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564384921) (lf 6272559594774731063308) (lf 14564384921) (lf 14564384921)) (node (lf 3473689) (lf 9002956945263654748180) (lf 3473689) (lf 3473689))) (node (node (lf 11879653513) (lf 9298113875234985246772) (lf 134148338385000) (lf 11879653513)) (node (lf 1515697) (lf 141300398473284) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 882782500161093644) (lf 6376087583) (lf 6376087583)) (node (lf 3473789) (lf 13154304068) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112710479093893) (lf 9372080980121890029592) (lf 1098962979259269146) (lf 112710479093893)) (node (lf 11879686289) (lf 9150548947436481200212) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 945837294735736852) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011597390000) (lf 909820592747266090) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136283269) (lf 9371927859933582409756) (lf 7748542331546732412970) (lf 117110136283269)) (node (lf 3825639449) (lf 141298653839402) (lf 3825639449) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 1062957273326649412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658288700) (lf 6272586620770541846548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1288081172622204954) (lf 9297996777246626889772) (lf 909834883848290372) (lf 1288081172622204954)) (node (lf 12685107381) (lf 141297579786266) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 115458116829196) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359023) (lf 90170288537626) (lf 3359023) (lf 3359023))) (node (node (lf 95669055742090) (lf 9372026953419035902006) (lf 95669055742090) (lf 95669055742090)) (node (lf 116561924391109) (lf 115456103563297) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 9224317869750525509644) (lf 778333) (lf 778333)) (node (lf 7822122127965194256400) (lf 901224) (lf 7822122127965194256400) (lf 7822122127965194256400))))) (node (node (node (node (lf 84122371432581) (lf 8855391997673941401616) (lf 738675008666370074) (lf 84122371432581)) (node (lf 130304812884139) (lf 9371927876426256826426) (lf 130304812884139) (lf 130304812884139)) (node (lf 114362699776136) (lf 137447141654561) (lf 114362699776136) (lf 114362699776136)) (node (lf 66528037642313) (lf 945837295138390036) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389090458612408332) (lf 7895981168451274506268) (lf 882795693897973796) (lf 10035389090458612408332)) (node (lf 33538661834789) (lf 88520082333708) (lf 33538661834789) (lf 33538661834789)) (node (lf 122059751022734) (lf 738675010411200538) (lf 122059751022734) (lf 122059751022734)) (node (lf 69827109511223) (lf 1062957273729302596) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 9297996769550045495326) (lf 1062942978467528746) (lf 32437673631771)) (node (lf 33539064422427) (lf 1157559254585868308) (lf 33539064422427) (lf 33539064422427)) (node (lf 8117540287063797563540) (lf 137448081277032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140754603163870) (lf 7231889370199221420052) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 29140078370853) (lf 8855274920576303972398) (lf 1098986069137719364) (lf 29140078370853)) (node (lf 8523341871) (lf 1157522972178006058) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 7748371178268217606156) (lf 138003407790235) (lf 138003407790235)) (node (lf 3391821) (lf 134151425392676) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13624254603) (lf 6641602569237720039448) (lf 8707664928194223816730) (lf 13624254603)) (node (lf 61026184060971) (lf 9298122893429356281928) (lf 61026184060971) (lf 61026184060971)) (node (lf 119860459298954) (lf 76974941601804) (lf 119860459298954) (lf 119860459298954)) (node (lf 68177036410924) (lf 1163374) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 14161191059) (lf 7822257242551085383708) (lf 1098968476817358884) (lf 14161191059)) (node (lf 134702322573477) (lf 17248092264) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 90169081135140) (lf 16174948557) (lf 16174948557)) (node (lf 136905641107641) (lf 1126015365093998674) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120407194820747) (lf 8855256902879259574312) (lf 7748542335944778924082) (lf 120407194820747)) (node (lf 138001394393259) (lf 17248698450) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 882783601685987340) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 801722105451659284) (lf 3514795) (lf 3514795))) (node (node (lf 1433769) (lf 9298239972726016966702) (lf 1062964968163213394) (lf 1433769)) (node (lf 1056825) (lf 1157540564901183538) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 7231925394598193938444) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 11946229810) (lf 3482023) (lf 3482023)))) (node (node (node (lf 86321394720907) (lf 7822347312344609701912) (lf 945840591525789722) (lf 86321394720907)) (node (lf 7583703087) (lf 9372081008709192351820) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 129751902650476) (lf 114912724082829) (lf 114912724082829)) (node (lf 61580100878382) (lf 765702106136264740) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 99516339626131) (lf 8855364982673246896156) (lf 801734199542693930) (lf 99516339626131)) (node (lf 65424767508531) (lf 88520082178060) (lf 65424767508531) (lf 65424767508531)) (node (lf 117661972979858) (lf 882803392626851890) (lf 117661972979858) (lf 117661972979858)) (node (lf 139105067032763) (lf 93468420816916) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 9372080988917983051816) (lf 1125997771565629490) (lf 85837127663781805736280076)) (node (lf 9224218816401005428890) (lf 801729254693158938) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 7748299120674179547148) (lf 16711885001) (lf 16711885001)) (node (lf 3391773) (lf 1098959680724336660) (lf 3391773) (lf 3391773))) (node (node (lf 828759099802157192) (lf 9372080995515052818484) (lf 134148338385006) (lf 828759099802157192)) (node (lf 2105521) (lf 141300801011786) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 7748542315054057996300) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 129755928952906) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7526974222789667537028) (lf 7526983236581629083676) (lf 9224470999834437779482) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 9298239993616737894484) (lf 16174686353) (lf 16174686353)) (node (lf 8707800064226900869260) (lf 1098959682066612244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528305913909) (lf 93468018720810) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230218758660702340) (lf 9372062967922403770396) (lf 9002920928561263624234) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 141301338194002) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 1126007668109951044) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245757) (lf 7748326146669990330388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 105014032031887) (lf 8043699245025388494892) (lf 909834884787814468) (lf 105014032031887)) (node (lf 12685058221) (lf 84671053283354) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 134149814779916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359031) (lf 111061009776666) (lf 3359031) (lf 3359031))) (node (node (lf 59926672416811) (lf 8043681238323460374586) (lf 59926672416811) (lf 59926672416811)) (node (lf 116561924366468) (lf 141301337997394) (lf 116561924366468) (lf 116561924366468)) (node (lf 106390194915959185433296928) (lf 1125976880844701708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7379409277394614468624) (lf 15838593132) (lf 7379409277394614468624) (lf 7379409277394614468624)))))))
set_option maxRecDepth 524288 in
private def p40022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc17c884d01ce2712964c0230e6e1ccc324864b0e62183c1f083d525924b4445c807b02e54b46967862f0e621cd44fc873713ee1ccc4fd87270c2a0f841ed85bb06ea1bec4cd87d1077a0bf417f8739128621343dc811b0cda00b425789e6a5931cc439a89f90e6627ec30a860f0cf219ec29089ec93370dd42dd86bd0df61f0c2fec7d30fa1008e39b87330c92192c967862f0e621cd44fc89f713f61c9c30783e107aa266c4a182fd04d24b6c06492e100461af43e187c50e721cec3e887bb0cda17ec25986fb10120dd403992d0804717f40ce92db01921cdc39986490c961cc439a89f90c2a183c1f083db0a8a15242a6854f13e227b44f3884d09ae0fbc08d85270046001c8fe8069053607bc96445fda5c21cc439b89f71336250c134873513f20bf4967862f0e4e4b8c2fe86bca5c34b6c06487370e66192c0fe92cf0e621cd44fc89fb07b60f5433c867d138a0b5416d80c50536486c18b81e717514b7e30c83e107be4b8296dc7270e661cc44fd873513f24b3c264899b12860bf496f92da8bfb17f433687bb0e761dbc0e752e38e621cdc4fb82690e6a27e417e92cf0f921cf43b881cea5c301cc05c52df8cf615242da86bd09f249ec3e152db8e6e1ccc3248443259e1cc44f68b190a162f3e1f68bce93371cdc399864b03fa4b3c39a81c713361a5414e92d383564b7a4cdc7310e6a27e496989e70a9a1cdc4fb84af0e66192c96789fb07b60f5496d89c524ce06ac06282db05360324603867b13da03bc07a884d133622e296fc1a31725266e399873113f60dd42dd873513f20bfc0c887370c9606ac967862f13ee1c9c08687530eaa1ce439d875f0f760584336804f04be266c96452db8e621cd44fc8733259e27ec33e8c06a5a71cc439b87330c96192496d92cf0e6a27e44fd83db180e19f44e29267018a4b4c14d52db8e6a1ccc30c861525b54b7632492db8d264b661f7841aa5a71cdc39983df07b6192c32481ab03be009400381ef00d22e72967c7310e6e27dc39a89f90c3e279c39992cf0c924b4c1f792d4a5af1f1c3ea52d58e661cc44fd873513f227b433d8b4ea5a71cc439b89f70e6a27e430f91e313cd1d6e3a0875aa5a305cc45c52cf8e621cdc4fb873513f2187c4f386190c2a106c39b87330c921cc44fb873513f2187c4f383ef0d254b3609186cf171d4b2e0b780c1000d4b26399873707be0f54118864aa58f2eac56e820117294b1639b87330c954b0e30783e107aa05cc05d8170933707ac4cd52c1808e001a95fc0c3000d4af61a980c105354aee2478c24a57301040a852b781864ad60208006a5670aac0d452b18e6e1ccc32452af8e6217c430e52ad8b8604dc0b852ab872e0bb41e1528984ea4a22954d2a906d20d9445252a991360dcc46352a78e5a15142e885fea5034a040b04135879a181c0c34131826a04c400352a580760202951c381032e037c099816ea5431dec158529f84da08da94ec03b000d05362ac852082970534002814aa51b12dc2f29295251a18742188ad78ab20ffa33bc737098619da56acad515ae0f8a94dc6070c120f8a94cc3ef0b8a11f294bc7370ced4a562de85bf07fd4a4e05d80f8a5231e341e1528f8cca197a946c4b709314a2e2188480a4f349e41e152898356077a943c03b00f94a163a087b6a5071cec3e252818bfe1d7c3e987aca4ff1f4c3ba42ad871e0ab293ec1970b9a01ec0b8527b8fa61e823d9c73f0f6617fa93cc78b0fbe1f72939c4310b450ab61b182ed050a0f0c93982aca4ef1f4c3bd527585620f0c939c77b0fa61e32938c55f0d8d49be19690d6a4db0d1c935c2e9052949a61a382e905352e7613a837f035608c25cdcb9b173a0f8a3bec199023218541f1476182c20ac43b087c70ef9499e0d5837f05a549961bf827507c5044e0cc8112a4c70fbc21252618b961c3a92fc3a306ad4976161925b83a606e292cc55d0233066408c52578452088c1f147878fbe1e1a92ac35103f5494e3e9875e8f7b0f0c3de87bf0f214946395872f0c75493e28584e0a49b1f4c3dc524b8bfe1e943ef87aaa49300f410d807ca48f02f40035245859e06ea539c7370e661cc4539865514dd490e3078607018a03042d252418c32183c003800f0012121291fc6af170948f630a86070a1614ec26f52318e6e1cd4918523b801a06da91cc00f07f548de0078006a46b005c00352118816103c5eb8ac5001e48441fe52338e6e1cd4311862513e948c63118625150d48be15181a8a45b110c1f6522b8e6e1ccc90c5229802a11941ff522789da1342912c019000d486e39b87332435488e07b922181c6001a90fc1550251487600d83fea4370874325521988c6192290bc435000d48562478c1ca4270054003521189b2001a907c451085948360678b1ea417005c08052098c2a183c00b801b0a4d481e00d81b8a40b055406b52038a121a4a8ffc0bf23fd47f639a873307b60f5434a91fd05a148061518288a3ff00642858100a3fb1cd4399850d0d2547ee1528288a3f300e404b49c18d4627024b2c7350e660afc34a49638e6e1ccc4b28962a3ef00548f551f5814a108a8f9c44b085926fe01c80a5012d259639b87330c6a18dc4df496392ca18c44b151f188a247be0aa805ca3db00248f5c039000d47a6104845112fd479e247842ea3cb12bc13486230cd5478e30c86150835) (ReplayFast.packedGroup 6 0x19ec4e58a5305b6032407a80ef11b621740c785bb06ea05842a782ff12d704344a1c75f0fa61d4a45cc6c90e621ccc52f860f0c0e0f541e6835d0b4e213650586cf14b11f0e00982da8f770f7c1ea87bb0362002411d47bb8c320f841ef83d5000e1eec0d5803300c202d402182368f770f7c1ea823b007a08ca3cec15303fa18cc028808715b91e6e55c840f157d105635e84150f921efc3cd47998e6a1ccc34a47738012001a076c00d000d008e39b87350e661cc439386150c1e27ec4fb89f901da279c257854d0c3e27b496987c3109a064417f802312d60994319866d0f761cec3aa8799021a1e7420a40238e621cdc4fb873513f203b44f3861f00461ccc4fd87732591202601e80068f3b0f9406485268ee71cc439a89f90f86213417f819101da279c2a6873713ee1dcc039880904d615144f947738e621cd44fc873313f622e433e89c50f86213417f873713ee03b44f3861f0a9a12bc01186190c1e0f7c1ea848504760f940ce81ab082a250c3ce8269039e1d043b948b98e621cd44fc87c3109a0bfc969873713ee03b44f3861f0a9a12bc011873313f61c9c30c860f18221af431887c913d21cf43cd841517ba0f9424247c393da1cc439b89f70e6a27e407689e70c3e1534011873313f61c9c1ef83d525da4bac97080c901de03a44e288b906de0be435e899b0f8608ec39c819d25414bae4f687310e6a27e439989fb0cfa4bac4e252ed8e621cdc4fb873513f203b44f3861f00461ccc4fd896b0c66300a975c0ef25c12f7602787310e6e27dc39a89f901da279c30f854d095e1c9c17f86bd0f8a1cec4cd81910e9222e4038880904d6028a4cdc04f0e621cdc4fb873513f203b44f3861f0a9a1ccc4fd872713362f74318880900e627a2970c61507c20f6c08b52d38cf21cc439b89f70e6a27e407689e70c3e1534011873313f618643078c030c6618c44b589e925c21214027807310122f7417e82f912864b4c4e252e18e621cdc4fb873313f6008c39a89f901da279c30f8c030c6227a4319896b0cf227b42a6861507c20f6c28d92e1009e01cc4048bdd05fe4baa970c7310e6e27dc39a89f901da279c30f8b190e6627ec0118c030c6625ac30a860f07c20f7c1ed83d5047605cc45c92e125d7045c42652e1833a1cc439b89f70e6a27e407689e70c3e153439382ff01961af44e287c903561cf44a1877104d2073a4f6c7310e6a27e439989fb13da19ec96acb4f25a31cd43998692a59f00fc0034bdd8e621cdc4fb84b304d6064c39a89f90e4e1af43e2873b0e92027a22cc6190c2a108a076c0230e621cd44fc873713ee1ccc4fd86190c2a0f7c1ed80ed0c42250c22c8ac1084a077c319863112d627a40d583ef138a1a6c33e8ac288b31cc439b89f70e6a27e4076862112861ccc4fd92d1005a00ac012884d101206442598bdd13d216e431892cf009e028c3a387390f3e11641f291e2a59f1cc439b89f70e6627ec31880230c1e0f841ef83d515ba014c02a88b912d64b0c0b892c1046d2f76398873713ee1cd44fc80ed0c42250c0158809005a213401292e125a2008c30c860f07c20f545ee848509020fbc96792d512d6014445c92c325d305c4973c049000d4b56398873713ee1cd44fc86211286008c39983df07aa08ec96a81ab0d354b3e399873113f61cd44fc89ed0cf6008c39b89f707be0f5456e8ae30c661a6c4b581ab04752f76398873713ee12cc39a89f90a9e064402789f1814615163a4873b0eaa042a076c0230e621cd44fc873713ee1ccc4fd86190c2a183c97386330c6225ac4f492eb25d24b3c23d8485007e013c039807b101222e40c9826b0b760dd44f987470e721d7c0af816101922f7428f85450a9e27c442684d7248203b2975c7310e6a27e430a83db05fe4b8408c884ca5d31cc439a89f913da1ccc4fd867b25d21a4c56152e98e621cd44fc89ed0a921ccc4fd867b0e4e1af43e4873d0ee21f1439d87490e6e27dc973863113d218cc4b5802307be0f5496889f30476067460381cf0d3606ac4a149f3809e01cc404819313e54b9e0118c02a5c30bf417f8943005a2132968c26904d6250c015880881db008c398873713ee1ccc4fd86190c2a183c1f083db02362b0407680dd0c6618c4003896b13d201a424252cf80461cc439b89f70e6627ec1f792c993d218c46014bdd823a008c398873513f21cdc4fb873313f61c9c30c86150c1e0f841ea80c90a4e05bc33c88b90d7a266c0aa87c50c6618c439d896b13d21d242428073101209ac4f9c4b30145008e398873513f21cdc39986150c1e192401189f30a9215342a789ed13ce21341f7851d0a3e03bc34a49f380461cdc39986490c5e1cc439a89f913f61c9c30a860f0c0e4b2406492cf0cf219ec33e89ed138a147407780f508c6213445c81910b760dd496887390ebe1f440ae86f9023a168c4f985790af62f72968c7310e6a27e417f81910ea60422967d2c901924b3c31787310e6a27e439b89f70e6627ec393861907c20f7c96888b9031e16ec1ba899b0df60ef417e82ff0fa21f644a1884d0e721cfc3dc87650cda058425784b3009e279c404802d01714b4696480c9259e18bc398873513f21c9c96886bd0f861f2c39c873f0fa21d64970884d25cb064408652e384d612cc33652e18e661cc44fd872701d2039c4f689c50b6a4b6e1b786faa5a3)) (q (ReplayFast.packedGroup 6 0x118c30786070ade48f42d1456f876e185430384e10a6913de3ef8766876f185430380bf0a69023e39a873107761cdc54c92b108c600641f285b50e4e18643038a5b076e023c2ff84a5092e29c2047d2b107ca006423183bb14b613dc39a87310c32181c05d808f152604fc49b85dd14e24ad424c413f817604fc003408f8e6a1cc430c86070ba6175c53889370932023c00344f78b6a032439a87310e4e183c303856f1526168c2d384c90d9213dc37c8a5da5ae1e8a2b7c7350e62181c1f083cd0bae061449b43b78b6a032439a87310e4e183c30387ab0f5a1ebc3a187390e761d9c3af87a10fa21d5427d84f70df21a0426486c913ba168454986cf0af215d42b78a2502ba2db447f812f01ce24dc43a8179076e042252dc7350e620f541ba836906e623fc5128993026249f21ddc4e52562118c1f284430b6a032439a87330e4e19ec2a484fb0f421e8c39c873b0f5a1f5437d83bb0d261c9c5f2842b091212342ff4a5980320ffa529c10d1286058246dc8db25a128b60ea81b8941700ec09a48db8dea186430a841b00e21bd446d92b10f32002c16780ef01c600d40e3829d0f7620740d38b9493f710141f548db80e21cdc399879b0c92185430c841d11b62b024f6c6070c2a14cc39888db14822fd42978c1291b71cdc3998731149618c4523481d8e6e1ccc398881d11b62a6a4e5c7350e660b0434a49c58c4a256a4a4c6211291266e39a873301d2039c34d486f90ea1a8443749838e661cc439a8a9d0e6e2a6c30c8615084a252e525861f157d24a639a87330d2a03d434948db8c6a265240ec7370e62207245cc7350c2a186420e87310f36292242ec7370e6a1cc454c895b148e189455f481d8c6218dc4c840e18e6a1ccc07080df0d351bd628d92d08a8b1a845a942af8cfa4832108c7410e9d01c639a873114ba1cdc52d8071129618845a140718e6a1cc452e873714b6084403883df07b6077c1578a2d08b3187c5a142afa5620f541ef807104761cc4027873514ba1cdc52d802b005a207442e819304d612cc051854f05fe1512108c07125621cc439a8a5d0e66297c39b8a5b0c1e0f841ef83db07aa260c3198c030c3e1884516894b03be00ac012881d0f3a236c10892c725864b040b842118e6e1cc452d881d09664ac43998a5f130618cc552837304ca01c4393804f0102266c051803d007e00ec3a388b90e721f4437a407188b2004c03881b704220abc4b2845904360a7439a873114ba1cdc52d8071129618843998a5f07aa0f345e1869309ca24a437286e3138a0d5c2ce8bf292532f0c5d4873107aa0f3460683590656282a157c459043607f439a873114ba1cdc52d807112961884958873314be0abc5d48c030dde303439987310ef71b943bac31703cd0abe39a873114ba1cdc52d807112961884603421180e2116400981b880e31164027819d0e621cd452e873314be1cdc52d872700e228b4257861f0422260c0d589cb0cfa1e64603421184ca18cc1b982110cda49343ba407188b2013c0ce87310e66297c39b8a5b00e200ac40e819304d612cc05187470e721dd415789cb0356260c319837304210abe3988071005a2174015881d0e6a29743998a5f0cfa0aba038c45900261cc439a8a5d0e66297c30a860f07c20f6c1ea80710cf219f433d89cb14a606ac15880f502de148416a803b0ec3031400342b18c320f841ef8087010a00e405b407188b2004c027819d0e6a1cc452e873314be186430a83e107be0f6c158881d016e00e403888db010a16ec1ba81ab13960be43b080c9019627b23b0c18f0ec101c622c92b10e621ccc52f873714b601c44c1863315810ac622c801325621cc43998a5f0e6e296c30783e107aa027415881ab1306021c040863300763044167816e85631cdc3988a5b096609ac0c98459009e067439a8a5d0e66297c30a83e107b6272c1b782f9055e217408d80c905610abe39a873114ba0be43998a5f06de1164009819d0c1e0f841ed83d5079a27ec06480cb11b605bc01d89290e721dec15782830262282c14282eb004524a639a873114ba0be43998a5f06de1cdc52d826b03261c9c3c683c30262001c505812d072624a24fdc7350e62297417c873314be0dbc39b8a5b096609ac0c98459009e0674158c2b10ef627de39c89e78e8e027a22cc19d0e6a1cc452e873314be1cdc52d86190c2a183c1f083d513ce187c3108a2d129627cc40e89f7032627ec0d589cb06de11640b988db08460be4016885d0a9e032c08682b124ee1d4a22cc7350e62297417c873314be0dbc39b8a5b0c42252c30f8a2d01920ac43bd87390ea61164016885d0a9e04324fdc9f70e621cd452e873714b6279c30f8a2d0c42252c4f9881d25621ccc52f860f07c20f544c1863315ba304402888db02e627e61678017037527de398873514ba1cdc52d89e70c3e28b4310894b13e62074958873314be183c1f083d50cfa19ec4e58a53035606bc4c1879d11b603d40b949f38c320f841ef802b017127b608d885c93d31cec3a480a093cf0f5495883df0e621cdc52d873314be300c3198983046e1cd452e89e7180e19f43778c0d0e661cc4372831706a20a245e149e78e621ccc52f873512ca2f0c34a8693053a13944e28bf30a122f3a4e2c7330e620a2426883170d9e1b94606499b8e6a1cc452e873314be0f6c1ea86790cfa) (q (ReplayFast.packedGroup 6 0x17e398873707aa017c30783e10f9a058439d8771000e00ec0b788fb007e00f433c82af126a013c0748023051a2c9c08f8a228ee303141478a9300451cee5a7816100be1f343988737055e24d43998a9b0e6a2a6430a860f07c20f5433d8a810a420314003803b02de23ec158811f0242288c548828d09aa2a2c01142b196ee1abc5c5405f82c21f3439887350e6e2a64013887305fe153c0c8804f0e662a6c06480bd0562001c08687530eaa1ce439d875f0e920edc47d806500be019c4c8882500e2098c25680a28e831efc3b8416182c22a9443a416182c2478c3a049e78322294a43ac7310e6e1cd45608a988e831f34013803510b90ac639987310e6e2a6c2dd85b511f603d454041618e621cdc1ed8abf24ce0f5416981d515721ccc54d89e702c22a042da874082c31ccc3988737153626441b980c90f9a009c4398191009e038c07a800711f60ac403185bb02c20fbc412875f148e098c3e9887495832d3c5a186af16a52afe55c81c7053a0b3c0d38b2a95730f6c1ea82d105aa07544f38aa594b62a92549c7310e6a1cdc54c86150c0e2a4a553c7350e66480a552c7310e6e008c39a8a990e66185430386930a122a4e2998a8b8a8a2a2a52dc3db079a0baa4f3c7310e6e186430a84250f36291a3c7c3c302161e3c4a4c7c70ea91f3600987cc855f256c4a48a0b000e00444ad87310e6e25245058007002a004c01388730e662a6c39a8a990c2a183c1ed83d513ce0aba505c60707c20f34060818493cf25244b287cd87be0f6c00481df002a002430c86150f9925261ed83cd05d625224eec011132702ec00349498046256c39887350e6e2a644c9800712921a844cd8a8a92d723ec2dd80cb12d60eda4e2c78f0785266e30a86070a75264e39887350e6e2a6430a860707c20f345a986a1151614dc061818492b70f8401c8a0a825b183c1f083d5025a05ba4a4cbc70e6e1cc41ed83d5002600441688b9916420a844ed4937865a288a47fc3db07aa0b4c05e82da855f149c16d8a81055e276a45cc6cf15211f3620e885c8f0b031416a477f87de149a3b6c191021a028c3aec7550f8e1d223a3ca8101ea276a3a0c0c90e621cd439b8a99004e21cc17f854f0322013c3998a9b169e042433d867d0ea62a044ed873901ea1d7c1db88fa8e7f1ccc398873715361cd454c867b0cfa2a0407789da87331f3417287410f0903a639987310e6e2a6c1ba85bb031e1c9c3078607073203a40af875d0eca1d0c39f87670fb205e437b85d70d92169c54840e987321cc439a873715320bcc3998a9b06ea16ec393860f0c0e0f541e68121023e2a4451185a706ae1b2414186f705c61f3c06cc7df0efd009e1ef83db07aa0f343be8009009e009c00383e107b6185408b80c90e661cc439b8a9b0e6a2a64393860f0c0e0f3405d80bf01ba036c06c81851502276c34d88fb126a16d433d836f154e0edc5c2876502421cfc54887d90b4a1b2437b402787c20f6c30a811701921ccc398873715361cd454c8607079a00e40c48935004e23ec074899b00ce019454080710ca2264433d81cd8c6e3042013c18d007600f402787330e621cdc54d873515321c9c1ea85bb06ea0edc3af87390eda1e343a38991004e256c17e826107860e641c980231446497c14681cd033e276a013c7310e6e00b40138a47104a098c43a47478e661cc439b8a9b0b76063402783b70ebe1ce43a3803d07be0f540308069104a01c425680a304ce256c0ea92b1046521d6258818f13cd209e39b87310c32183c1f083d508fa10d40228049152205c409a88fb126a0484577473d8f6a1d622b7c045000d12665ef848f1809100639a8731149229c42008a8c877702ec95a43b786ea0582132c0bf09bd041e33e92da811f023c33d84e525a9039639b873101ca187c4e240e58e6e1cc44a48a46811f023c0728106827f13dc3d54107827e1cc439a873715324ac42da86190c0e22e4005810708d6099425284b314e2209c0528498820f1cc439a88750a961cdc54c84e50c32183c23e83bb017e0edc0838a8d094a29c459f843109962a4a1ddc60f07c20f5497480fa820f032439a87310e4e181c1f083cd01760edc0c28a8d126e176c08385ff0eaa1f1c3d742658e6a1cc4958804f08d600441328067000e037c07089dd0d022d3a132c7310e6a21d42a5813f0b6a139406487270c1e181c47f80fb06ea02ec05f83b72502168c54685d11525039609f87350e62023c95885b50192039447f837507761a044ee80db01d6001c30c860f04ca11f4024856f008a2bba132c7310e6a1cdc54c804f00d2018c0b08993104e1d8c13284b3014617e639e874a87771cd439892b1011e039447f8375027e16d427280c90e4e186430786fb0fb21cfc3b2816102ba013c23e83bb01b603ac003856f823a1cd439883e1086a01145498135024224da1ddc7350e661a6c5a740e58c32183c1f083d501b20394003806708fa01240b8413f8e6a1cc40c7819111fe21d44cd80e7154e1a044ee408fa562139439a87310c320f841ef801908ee0ff41dd808f0322064c43a8827005202e2047c7350e620eec00c84e5256211dc2da80c90c2a181c1f083d5011e17e42a08a8d076e15bc08e853509c2001c09f92ad028a24dc47f8a2507260dd40ae875d0e861d9c0bd456f8e620eec39a808f0a822a341db84e52562) (ReplayFast.packedGroup 6 0x5e63998731138626f496689a282c3048c5c740dd8e620f7c1ea8add046e023e04787fb00ae200a047c05300aa229a02fc0270e621c9c40b88d510b628144e4819304d6032c156402787aa009c30783e10e621cdc02f88fb02e621d446d80dd001605c496187331536186400381cd0092209c240851b011e2a0206ec16102f2009c398873700be23ec96183d50c1e0f840b987330e6a109439c80dd0d351ce6398873700be23ec1ea80270c1e0f840b980f525a1109639a873301e203cc34d416182c22b0a157c17100824b0c00341798e621cdc1f0802702c2183c1ea805f11f605cc46d8ac282c30f54013860f07c21cc439b805f11f605cc3998a9b0e6a2a6433d867d0e8d0426328881d15b9041e5b68451159d03de2a4818f05fe0334086894302b9038e005800681c30f541ef82310e6e1ccc0388651103a4b1a02fc7330e621cdc54d83750b76063c013873515321c9c1ef83db07aa017c39c875f0fa2038c070862f020e1bec37c89db0cf219ec47f82db1502032407b815d023a04244c88231000e1b2439987310e6e2a6c3078607009607bc0bc41098e661cc439b8a9b0b76063c02f87390ebe0f6c07187270e6a2a643e880e10c5e041c4ed83d506ea1bec33c82db01920edc33d8a8101ee23fc08480270c320f841ef81fd00a2209405a8161000d038607082af0e621cdc01383d507be038c11d89910c1e1864084848107c20144104820b104a2e4405a804b049e07da157c7310e6e009c1ea83df01c608ec4c8860f0c320424240805f0e721f443998a9b06ea16ec39a8a990e4e0f840838add0df64b1c4ed80510cf2012c47f8825248202e2084c0e3004e1cdc39883df07aa01c4958823b1322207402b8adc81c71ccc39b80e3021219220bcca230b4e22e2084c7370e621ccc54d873515320dd402f87390fa216ec39380e30c5e1bec33d8a810cf2041c4ed81790212003401386150c1e0fbc41392210a4d038e0bc805f0e721e8439987310e6e2a6c2dd80270e6a2a6430c860f01c612141f283ef150219ec2a482af09f50be6025800681c7017c39c810905f201c400680270e6e1cc43998a9b0e6a2a6430a860f07be0f6c1ea84250cf219f44ed80e30192148416a80c50e7e2b74377881d000e2b9411b81ef0dc91cfe01387370e6218641f083df07aa014c02b873e81c71cc439b873315361cd454c84250cfa276c084805f0e720be4038800d0ebe16ec0c780270c320f841ef83d5076e2c3c029805701c61cfe4128991016a08dc39dc043000d109602f873905f201c43e8875f0e661cc439b8a9b06ea16ec013872707be0f5437b86fb103a08dc21286c90e661cc439b8a9b06ea16ec0c7802707aa0f340af8ae3023a25941ad893715a5109639987310e6e2a6c038837500be1ce43e885bb0e4e1bec2728109001a009c30c83e107be014c2288825016a010c0038b39087a10fc243856709b2196c2688bfa85f301c43e887330e621cdc54d83750b761cd454c8727150219ec2a486fb05f21e843af85bb031e0edc22a84fa85f31cdc39882af819a0aba0e6c62f0c32183c1ef83d5008e012411b8481103a01c20bcc17903990abe43983e107b6032430a8116839b1cdc3988735153203945a1417983aa04220b0c7330e6e009c30c860f008a192c240410980be1ce43af87330e621cdc54d85bb031e009c39a8a990c320f841ef80b9104a05e433c867d13b605841db8051132206ac42e80270e621cdc30c83df07c202e44128733153616ec0c7805f0e721d7c0bc867902c20edc029807102122a0430a926282c31cdc3988109150218641ef83e1004e02e441286150c1e03240b081cd0a4d05e639b873100be1ce40848a810c320f7c1f08027017220943e8875f0e662a6c1ba85bb0e4e185437b86fb0c5e05e40b08425039b0fbc038805315510586398873707c20f6c30a80c9023621cc06589db0c320f7c01380b9104a21740b081ab00a226420bcc6c90e621cdc30c83df07c2009c05c88250e662a6c1ba85bb031e183c30383b702ba014c08e8071090a2acc28d850b0b4a2ff42bc8a9082131cc439b861907be0f8401380b9104a1f443d0875f0e662a6c1ba85bb031e1cd454c87270c1e19ec2a486fb0c5e04241db84fb00a60f94242807082131cdc398861507c20f6c06480cd021105860138aa88213046c439405f8e621cdc0c7873515321d4c02f88730a9e0bfc085405f8e621cdc02f89db0e6a1ccc30a83e107b6045c39f80ef0d262d3a06ec51b0211017e39887370e6a2a643a9805f10e618541f083db01ba032408b40dd8e621cd439b8a990e662a6c33e875300be21cc14e80dd0f322c7a06ec7330e621cdc54d8735153219f414e802707be0f6c1ea83cd0efa2d3c005869b11b6146c06e8109904e001a070c0271595017e17c818f0a9e032c08440278e661cc439b8a9b0e6a2a64027802710e606442a782ff00be276c4b587cd0e621cdc1578935004e21cc0c8860f07c20f54070816f023a00ec0988161000e288c3e7813307261d0c548876701d3175c0bc40e18e661cc439b8a9b0e6a2a6402f89db0cfa1f34074800701c22d3a0b0c7330e621cdc54d87351532017c4ed867d06de1f34393803b0262001c5118133152216c436786f681d31ccc398873715361cd454c805f13b619f403280671322194403888db0399)))) (q (q (ReplayFast.packedGroup 6 0x5cc3e840f7804a260a070c0e101d203dc3a680390e661cc41ea83cd13ba0abc00340e981ee1d3401c87330e62009c1f0860f07aa0db405280071052042c0c9826b09660284480874502de04c409681330fbe04745138939152a1d9c1c980e886db1ccc39880f70e9a00e41b689010216001a1b6c02907b60f5439887330c2a0094307852715061cd454e836d0cfe277c16a83e101ee1d3401c92ca86db00a456140f7804a002400980110ea9038601280290e661cc41ef83d507e60384006800b046215144ca8b9715c608045d740e18c1e186401280e108fa1d3402287330e620f541e680072586240407b810b055f02f41ab8a270dca1cfa085c02500521ccc39886150c1e149c5418109019a042a084c7330e6200a430a80250c1e149c5418735153a0f6c1ea8b1f162619fc27689df0f0a2c5a07bc02500521ccc3988735153a0f8430a860f07b60f5408e80c10176045c29382d510ee2a0c4ef85b706da03da070c74d07e61ccc39883e10c1e0f7c1ea8a5f256208dc4ca810901c2015c00682af12010fce39987310e6e0f8430c83df07aa02e441483f3083a192411b441d8e621ccc52f899500aa04221f9c619004a183c242862f004e1cc4399861907be0f8405c8829096609ac0c980250e6a2a743938615083a292c30f92e30d6e1f02051c6190c1e0f7c1ea823709020372012c0290e661cc439a8a9d004e0f8430c86150c1e0f6c1ea80a307e62a0c2a48b430c3e1884525895f084600ac012802d0a9a001c4148877032612cc05082ff0e961efc3ab810d0192033c06689df12020b54060816e87e72d0c05180290e661cc439a8a9d004e186430a860f0c3e1884525895f08460fbc1f9802b0a9a00b452f8007105221dc255819305fe153c050874f0e961e5c3df87b70eae0434064852109ae13645478a950b5e4a9a051c74d0e661cc439a8a9d004e0f8430c86150c1e0f5401c8041008605c4480818f0146187c3108a4b12be108c015854d005a20a443b84b305fe153c050874b0f7e1d5c08680cd01961bd454189df07de06ac06e40a38e661cc4307874d00720f541f0804102e22404021800500020f7c3e68adb17521d1c051850b02020af45c982310f89028e3a6804517be01045bb87330e62183c3038bf30b46028a3fdc24f03f51f4654180cd12011f365e1874d0e661cc41ea83cd0082010c1ab8b7717520ca451347c5840226523d0c01110111d56014875485fb2c1c58086af1611073e17e81ce8eb3119401f807e8e9b1d3455647558a8a2b0a3a6c7330e621cd454e80271602187c3108a4b12be1534016802b10ee20a40c882ff0a9e12cc4f887310e66009c39a8a9d160218844af81d5009e009c39887330e6a2a74580861f149618844af802b105212cc01688770a9e0bfc0c8854d0dea04344f487548deb00a4399873107c2183c1ed83d5019205cc16d89010196277a35bc7b50e9a02822a6c0270e661cc4134826b12be00ac414454580521ccc3988735153a185430783db07aa0b6c29389df0cfe2a0a29bc7c1082b1ed43a6410ba5c221da031c191021500a639987310e6a2a740138029129618540148619084500a61ea80630c1e0f84014817302de00ec00480070186030429b402980521cc43998735153a009c30c8615082a187c20d8a4a882b1ccc3988735153a10542a782ff0a8a240220ac3e107b6018c30a87310e661052014c7310e66018c33c8735153a009c39383e10c2a0f6c1f280291496061c17f8415822e21da051c577152900a639887331202186430a84230e661cc439a8a9d00520bf417f895f005a21da014caa700c619e439987310e6a2a740138727005221dc2a7854d0c42257c015882904d612cc05186b90d6e297c1f78a83019a105458b46b7831e014c4f840a3804e12cc13587330e621cd454e854f031e1f143e587c70f6a1d243ac80a3021a014c0668a5f07de2a0a2a6c7330e621cd454e802910ee153c2a2c18f0cf21c9c35e87cb0f6a1d640854029954e063c33c87330e621cd454e80270e4e00a4016882912be09ac259862117e6105435b87c50d261f1c1f7874914be014c05144158e661cc430a86070a5e14cc5474187895e187c2a6841482b700ec95f4063830e272c3e6800b248a47f43998731030e236c37a87a10f7a013c06487350c1e181c2a28929007e256c03189010b4624e4414815b15291f3639987310c3218542118a4b0f361d0e28d801907f9061e3e689cb11b61ccc39a86190c1e4b4428d847d0a8a1ccc39883e10c1e181c1ea83cd0096011421a804906ae061c0b88a270dce1d0c48040eb81b603ac00347cd91b60044034875f800e02f405f85368a8b1a54911869282b7009c259826b032616cc090815b13ee1d7a29bc7330e621cd454e86150c0e0f6c1e6853705d62a3c2a280228ecb093c04d43b78b760edc3b286fa8f7b00ec4ee41098e6e1ccc08480708f43186430792c509091e6605d92348ecb1f643da87648f1b1cd4398886e8efb17f43c642ad855a23dc464812511150ab615689210242287a3b8cb810cca2dda3a3cadb16ee055458c473f8e7e1d1c196832f173d1d1e5d9832917911d0e39882ad0e7f2d745c7832b16c1037639b873300e2194440e80dc8e731ef43364425804e1cd43988a250c422512156c123023e24ca0bcc73102f222b20e6c32f03cd) (q (ReplayFast.packedGroup 6 0x2dec5c286ef05621dc454b4161847a0f541e6835d00ae1cdc5858c25182e03740038c0d2576026c3328a0b0e7e283a051c60f0c0e169c39986190c2a058420d817903e210cc0518bdf17c22f34207896d0c6e280a051c0a303cd10ce399807114121b2c50340a38e6e1cd4051857b1432286c4ff86350c3e300a051c0a316f507c630a861908362fb46068c1717b6112c20789fc82f3183c30385a703c605e41978b6d16f62da4225887300e105e630a861908362fb46068c1717b6112c207897a82c3015c30c8615002a0fec8fa80808147112c5b440258e6200944de86cf1345015e02b80a3008a037630c8607092d028e02b80a303e21d5439b87330e620f8430c860f07be0f541e68afd007e01242198437016a2b1c0b88aef0c921b8c11b8b0316160d7406e8209065e20743658976814718643038427092d023e221842a811b1864303849c80af07c43aa87370e661cc402b808f0072011456c80a30c962f84104808c814707c43aa87330e6207f4046c77b008a2f8c0208b6d0c1e0f541f0803902e207c43aa87310c0e0f341ae85a717da028c046880281472db45f6832f0c1e181c2d387d1014504d64ce86cb1341028e398802702f2195c50a408f80ae07c43aa87370e661cc41f086190c1e0f7c1ea83cd04aa2c1457e803f009202d456381710146192c5818209011e04d4371843501ba1e144c0413595de1cc41ea83cd16160d74197896112f219644b8408f8e6e1cc404789630cb219544c240a380922bbc1f081350c1e0f5401f817103e21cdc399873107be0f3411b8649086a1b8c585835d055a1c4c5844069881e0fa202bc7330e6201a43e2803900ae1b8c2b3842d0e6e1ccc32591e70145041e0ea81b681472b842288c0e80af183c1ea83e1007201040b887370e66192c30c8427090207c43aa80010c0e0f341ae85a700ae01c408388270f3a058432c8089011a028a3cec7370e66192c30c84270c1e120403887cd0ecd041e038873714aa281c52686531049015e213860f0c0e169c1ea83e102e21cdc39887cf020e0cbc2bd8a0d1432230450f89750ca6015c57040a3884e183c1ea83e102e2028c30c84810e66181c1e6835d0b4e217443788730f3a1b2c3688a088f3b1cdc3998a5511ae295c3ce881890e725bc368897e90df109c30786070b4e18642408ae5171e305c8f4820912de0494483485d884e183c30385a707aa0f840b8861909021cdc39987cf03ca041c197857b1432230450e879d1019041e0838b7a903b25d4366898e8f9f2b942288c168f8b1cdc39980690c9607c43aa87350e620f541e68b0516061f1401d87cf0dca0d5c5808665091e29b44c282fd0406259457a47cf83e21d540348427079a1f1401d8aef0c1e181c1ea87ce8f8b109c3e2406983e21cdc39a87330e620f7c1ea83cd103a00e401d8069160a19241198b0310ba1b941ab896516020bf4332848f14d9217640e803900762bbc21381f10eaa183c30383d5079a1f3e1ae85a716161f3c197857b141920760fe81f10eaa1cdc399873107be0f5411b8649088620743bd81f103fa1d5440b860f00820f540f883cd06ba0f840b887370e660f7c11b86490886216e213860f0c0e169c216842b104e05860b088298cb2195c01341618e6e05e4329899f11561b440b04827970215ec612482597020cbc612481d8efa2c1240bc23d03c907c6021804b007a07c439887330dca07bc3e2c6190c1e1cdc399864b0902181c5638afd1606114424e8b05091e1f120f8c04b008607c457e4803855a1f463898bea83e3010c0f887cf891e2c120f8c04b0c0e010c30c849d160a012c30780470c0e169c02181f116151d9e57287370e661864307864b0902305c22887c483e300f40258047000a1cd439883db07aa1d9c2bd857516ea1f3c270850b154e2e140f8802514e21bbc33e8b7b139e486c16d41f18e661b443658a73142607c44d847cf8af62b3c39986190c1e11f45b4844d00e21f363658a508ecf1cdc399873114ce29a453586550d9a26ac0f88a0c8eab1cdc3998755175619243b38463174a2eb4221877d891e10aa3afc57b08591d563be8755175a0f7c1ea862f046e2b4430c860f0c0e2e9424084510ebe125c3e2c0710e6e1ccc52787858ca625f43198a508ecf1d9c3bec03915ed1d9e5d087370e66186430783df07aa2b443aa8ba508fa11343248bab046e2ea45d087370e66186430a841b081e28ac4bd863314511d7e2478bac8eab011457b474f8d5e2eba086c18f019a0bec086474d81e60e14255466d8e5e09a4311866c82e7185c305838102e51d2e00783fc8e8f09dc05a47278bce1c9237ac999138226e2210c10f01fd107e20f861308411ade1c4870c8cd712f42df861c8a9b1cbc3354545898a02d226bc6910b8e1c2a255c19702e510760f5929e87e709dc11b436d87c60acc11842af818a138a09fc3750df1040e27b87ce81fb040c00180fc825b180430284808217154c2f584b70c3904262ff813f02f903a61b7872b04b218dc955877d01d103de3238a5881d31cac2da86810df5038605f850d09c100a62ab8116804b1cc4399802510ee4b843a680f701c2010c01440258e9a03dc070804301d20094014c00b0ebd00963a680f701c2010c012802902122c7c003800d0a8903a601280290e661cc41f086150c1e0f54064852701d2) (ReplayFast.packedGroup 6 0xd4c02f87c50a66023400180bd05260a4450586950a422d4c0b08b430c2a181c299860f0b461cdc39986190f321a84218864907fe106c3bd87670cca2d1a3bdc7350e62009c546861f14811a8602b8735013606fc35087670ca627ac34f8a628ecf1cdc39a8a870d3e27ba0b0c6150c1e148439a8c0517f62c7460d879909e21abc53b408d8c2a181c3e285330e6a10cc5a58b53168619640e181bf011a0584351877a8cb306bc0e08799011a196432a87668f3314bc59f47678e6e1e620d7c057000e1cd439986150c1e0f7c1ed83d5052e07140d787668f8b1cc439986e506a61b8c18b86190c0e166424b87850f3b08f40f4478580ae0f8430383cd0ee3061404d405f8e621ccc371856716122c143b88afd0b32017a3b8c7310e661d3e371873f8ace479a22cc7310e66009437185670dca015c39b87350c32185430383d5079a0d5c2cf81410286167424b853308b210cc04d8a5b037e1e145a98b4302c20234351869f150e194c53144599612017e2008afe804b009402f8bad17661cdc39a87330e62186430a83df07aa2ec43898027175219945d586490c96118c2358ba1083608c4207808d0356292434a874e80bf009430a860708b2017c0608771038214ec09a843316ae1cfc30386150a76301460e8bfb011a14bc212479992a648c451d477188b2017c060802508661dc40df899b026a2d5c3c2873f9686039639f808d8e6a1cc401380e5011a188c52447858e6a301460e8bfb02c214bc350877b8d3e25549188a3c8ee3030402b8007052e1cd439986150c1e181c1ef83db07aa071429d81af026a1d9e0ef800b001e147c34982da8cb31cdc39a879c884b1dec36584d2826b166c271405f879a0f6c175802508b20f541e6835916ae18543038b4b00be19642998b430ece06fc5a98713084a1a8419581348ecf185430385330dea2d4a02fc02508b20f541e6835916ae2d2c11e81c51686017c39fc71316a5017e02b87370e660f8430c86150c1e0f7c1ed83d5004e008c3328b470c92192c231846b083608c45ce819d0f32075408b84ab01721e6c02f46a18e6a1cc40138a8d0c42256232cc59b0ecd116601283d5079a0d745a18b570cb22d2c350832f16a61c4c21281c108b11a8639b87350e661cc430c861507be0f545c58713004e19945bd86490c96118c235841b16d208c42078965247e292232cc73f03d22d5c39f8b4307aa0f341ae8025169619643c281c1084a1c4c1458bc68cb31dc441480570e6e1ccc30c86150c1e181c35087130caa28843658a190b4a484421884c91402192420d8c1307ca1bbc32c46a18e6a1cc430c8615004e2894332861f140a106c9158c130d4210223cec9b9127618844db47858e6e008c32a89e08ee320a439b8731141e195450a44598e621cd451286150c0e008c350853b142d100629784d282c31cdc39a81612466278c31089e483e32e640068ac482c31cdc39a893f1282187c49e40258e6e1cd439987310c3218540128bb3174a2eb406e8ba91762123c389802714e2199430f86af175628cc96e8bae804b009459c408d8e6a1cc4072895c804b009404680dd02c207c420081c3037e1164060849d05351266389866088b30f541e6835916ae2d0c5a58713084a0cac599440181ba1cc430a860707b60f3429d86f505d60704060843308b22d2c38989b30802126222ccc0d2576116237ac7350e621bd20f8c1611812485460e81f1251e304a22cc7370e6a26bc4d6861f1349058639a87310c2a181c29d8b5702c21dc40608433169620a43898a71004e1164519477b8e66255c9188a3e8803039420047718e6a1cc452d8b4b10521c4c0118a710d4229920b0c057047a2d5c30386150a76026c39b8c09242a30740b080c108661dc40a081f109c6304c5ff86650aea299a3b8ca730e6e0a6c0e087710caa1b3450747718e6a1cc40728a7082c30f541e68359178e0cac0f8816118251bd637a87710d3e1a744cb47718e621cd437a80230d4226ea046c7370e6a1ccc39886190c2a0f7c1e68b0b011a2c1458482550e26009c3b8882914e22c0417e86650c3e1a4c5818a3325b219223b8c731091e26ca3b3c6150c0e030c3aac53b09c519666138bff154e2f5a24ec31703d110de35186d88867015c30c8615083648dc21141f18e6e1ccc047864882c31cdc399842b03ce18dc31a8a20826b14bc5df40a3802606da012c60f0c0e0f541e6835d0b4e028c0128bb3174a2d742bd8bad174a1ccc39886190c0e125c24781f114d61b3453440258c1e181c2d383d5079a0d74399816117da2db41978bdf086604d4012443397c606fc3e8842482c31cdc399843302c207a4412832f16f6123c3b8865e82c31cdc3998161182e10ce325817983fa07920b0cc252576197c3328c0c8147028c5d98ba516ba15ec5d68829085d028e11e83d5079a0d7439b873302c2028c324864b088649f442d41618c1e181c2d38bed16da2f8c197882901ba07c2051c60f0c0e169c1ea83cd06ba18640bc80a302c210cc414849703e110ce39b8733181e209c4ba8a190c662872158c01507f507c63998731141a28543658a1282c31cdc41281e3065e2dec06e8771091e2612051c179047a0f541e6835d00ae2c2c612816101ba4aec3b3809700de028a0bcc3d507be07f411b8233002605840f387370e6a1ccc39f832f12ca))) (q (ReplayFast.packedGroup 6 0x10ca3ccc39705da0d8c199878707c207240d247978aee10ba3cac29d03511e4e14e82988f2315dc269436d86fe0db20b0c04902c10ede0c783b6830f1cb40c340578092015a086c54b021910860058420827f1cac09f478d8612499235ec72d0d791aee39686ba82bf063c0af415d831e057238cc7290e311c6e394871a8d731cb435c409f8326027a37bc72b0ded1bee39586fa8de71cac37946f98e561be23b5c7b50ed51e2e3e387a28f031f1c3c047858fa61e9a3c1c7d30f3d1dee3ef87a48bff1edc2ff47798f6217fa3a6c7af0bfd1cce3d685fe8e631eac2ff43c38f260f0a336c791078505de0c6817682f706340bd4175831a05d2050c193014105f60c6817c895f12bc336407580ea1d32393c7310e4d135e39984d68e6b1cd493846b78e661ada3a3c19b0e8d15160cd85448eb300543ac4029833200a23bbc01b07f910761bc841c8ee31cbc971476f801a28b23b3c4bd25311d9600992488eab1ccc93047378612499a392c01724b902e60cd80b88167066c05940b7833602da0b7c19702dd02d60cd80b482db065c0b6416b832e05aa0b8c19702e106260ca8188830b06540c246758e6e19d2339c7370ce519c639b86708e471cbc8f2411b8332046a08ac1990229045e0cc81168e1f1ccc38747218e621c92363c7350d8d1b1639a86c48d871cd436146c18e6a1b0238fc7310e451c3639887208e171cc438f47098e661c32383c7330e151bd639987088cb31ccc38340e5807a039230cc5c3254518561c2927c8c1f012c22046078f8e1dba299c6ed0dd112861e185ff250a1e5224dc51b14b111663ef8777048910de29784338d56134c38885670dd5109638885670ada1bac38d83170fba079c3ef820707c31e2c1e143df87861e5c3ca43db8072029404043d5814a02521e6c28b086e134a17ec575085d0b8e2508605093507c63ef877683d7159c21741af80861d920d0c0430ff5058622c8440826b003c21140e5844207e206ec1df0042024a038c4650879015e2cd8440804f0d3c14d40258406079a011cae90e621ccc01186e3004a015c1f0861907be093c0fb8071000e009c2cc80dd0fa2025c006821b0171009e01280230e621ccc372835114b6181c01280230e621ccc37283550c1e1b8c2d1805700e2001c12781f707c20f7c1ed83cd038a06b40134071804a093c01187310e661b941aa86e300ae0f8430383cd00e2166406e877080e30094398873300461b941a883db079a0bac01287310e66008c37283550dc6093c303860f0b46071403880e503aa2b12072c02500461cc439986e506aa0f8430380e480e3009412781c50e621ccc01186e506aa1b8c02b81f71696181c30785a30c2a14cc00187370e6a0f8430c83df0dea04d490d81d50436108c05c809708620fec3cd807113da19543b3869d148501c639b80710caa28a209ac0250e621ccc01186e506aa1b8c303860f0b460f84072c3df07b60f34013c1df030a015c012824f03ee1cc439980230dc61b941ef83d5012607ac052823a8047009402b83db07aa0f340118027049e06840fb81fb06b603941758057000e185430381c5035a14ec09a87d081cb008c1e683db05d6008c0138025049e015c0fb81a1000e10cc1ea81610c2a181c29981fd0e6e1cd439983df07b607140d681df0016002400782d104761a543248443035e03945e38b2103e2097e15081a8835f30045918c2917b613c41f641618c2a181c2998c25183a30145fd852f0ef605840e0842482c3307430a86070a661cd439983df07b60f540e281ad03be002c168869502c1009e01180250e6e1cd43998b0b15f22c145808b090e26009c3328b030c96486c0fe8af503520a741518695160d0686011802500ae1cd439986190c2a181c1ef83db07aa0f3412781f703f607f41ad81430176030c09d853314b6026c04981c5092e071c21f807325be27cc0ea82d10d2a2d4c0b080e516462e6c5e482a1034103965a187130f321dea011c0250e6e1cd43998023018a03945858b0516022c2438980270cca2c0c325921b03fa2bd40d4829d0d2a0a5c17e82dd0d4d039601180c5004a015c39a873307c2186430a860707be0f541e6824f086607dc0fd8007069e1e1424b80e508624ac40d7828d0a76061434a84df01264824121c06d047506be1ed8297038a1eec94440e58c0e008c06286150ea9008e01280570c1e181c01192430b4a0d3c0fd805f83860a6a011c6150c0e14cc398861900462c2c582849f16122bfc02f87130a5e2a12011c607004a015c39a873307c218641e6824f03ee07ec1a78785092e10fc01181af0866001c0e0828d030a2d5c34a809325be002c1218c0901ca3072121c6150c0e14cc0b086591685008e02b802503f6185430385330506078439a873305260a4405e869525c22d4c37a8161004619543cc87668047009c011878d04be0e5c17882430ef21efc3c182e29007159c26941eb80ae1cdc39986490c9610c40f5809a8fa3015c39b873307c21864307860707be0f5424b809700da02e411d800f08fa19223e7c7130db11f362bd842e8f8b15e426946a182aa016222cc1410135017e02b85670aea110457e40258e661cc401286e30ace017c5d8845908022e9a22cc7310e662eb437185670b32479c5d2408d8402079a02fc7310e66009437186e50e6a1854307860708b2) (q (ReplayFast.packedGroup 6 0x61c7fb84cd085610b424385670ada15a41c680010026005c4e48097013a016c4e5cdd710ea358a4e4cea110ea38924e1c62f0849270600d89bd88860ffc4d9c4e50f551c6e93c871a935706ec14c81fd0ee9267615f82968cef006c33b827d04f206da4cbc2c503711f8626087468f4b004c8f5405b8412016a0f8c44307fd068e3568692830f07c43be81a3030e112c7c94447891e10ac31a865e834707c43be81f10346061c22184470186031405f848f085e26ac2b385318a12260a223c45103e2061c223848f034607c4217856709c21424281862f0cca196c38889b30a611a0e062829a888f39a48fb8da08347061c0d18f96830f07c410181e51076112c0f384470d06061c06180c51efa0ca47dc418783e2111c10181e51076112c0f383170c5e123c217856709c2138c37586e90a521c442f687210b8e257c32d86a50d560f14179870f0cf2061a341c44703e2080c0f2883b08a2110c11e81e7062e18bc341800500060ffc281850909b21ba437586ed0e1e18ec1e283870712199439080850be217d404d8d448d07080c0f383170c5e1cfc298c4e109c61ba437585030a121c3c2f68996888f07c410181e51076112c0d18fcd0d06000c0f8820303ca20ec223844f047e09040f3831724a2068c247842f0ace1e94374852d0a621bb40d281a90c760bd41b1866517de1282341c1f10406079441d844b03463f340f8820303ca20ec22881e7062e068c247842f0ace1ba4376863b0cca37b48fb8eb683e307c47ce436f8b8e1c3a122c4e509c1021e0438001010507c610182450d920dbc0f381e524a20e44341918f17a207c2341c20303ce0c5c3f087b7088626741ff83fb0a12102c34192b303520a7415089ad22d11a0e284850b0d063daa4ddc5ed0e4126e637486e5075e1c9a4dbc6eb13671b8c1be870e93630e0c38749af860e1b124d6c0c5053109160d1824521691e7e207879e848b46ec5fb8bf90406079c0f2839103e306a40d282f506c607241f081f1048926ae76e8f9f1eee3e444d2c32923f5268e216856709c2268627283ec8a0f02fc28384e08e4714241ff436f889610b431f863d07d20fb40d481a50b5a0dbc3408722933f14a4271499d802a003c6214983930613824cdc5830b1e1872122c1a504b609124ccc6e90e1e265e1e287209323171c374468389ca142c341498f8a12261626f898380060ffa341c6831eb9259624787b8834725943be81a292cb2594225888b1f25260625f929692ff12e494b496583461df40d1852f12c925ee1e483d705d525de376863a92eb19943154971a0a613c477d496f89e2133a4b6c2a1051125ae00780328fbb199432e842d03d218e43888567062e1f7238bc2410e2e19724b2c443099e13941fb89638816257a4b0c40b0811257e2478408907710ac32b863c8fc3080c41d4789a5061f823b5c76b0f111ee6225842a8e471c8c37b85fd0f712576151828692b7102c27283fc92b31c44372494385ba0a7418b8294907714cc354c567085919a610181a8871b0e3433386af0d4a1c4437185330dda07f4342829d0375199e0349198871b19a446d80230a6607f4104820713f206ec0db82cb03a2133c354883b07c623541c686eb0dd21c4437686a50c721cb435986b50cce128241dc19703364a1c56f46a9963613bc5e844cd88a2112c6eb801309a610a4204840b19f23a840ea8489814a00ca212c1a31fee1b2400d895509122df45bf852f0f4a395c266842d0cd2159c41d90770d5e1aa43528533073610940fe82ef12b206ea41dc01b099214cc0fe820913f206ec6c982bf018e47da266c01b088610a41ff84e5099912260d18ff7003614bc4a1842d085619a42b3856d0ad220ec29981fd040e06ec0db829d038e070495e89590e5a1abc35986b5183245a424484a106420a224acc6a50c5a1c4420586e307f60e0c3aa483b8cd2006c46d80230a6607f410381bb036e0b2c0e381d103aa133c27283ff0eee12f420584230c5618b430b853f0aa6158439786670d6a0f8c46a838d0dd612841da818d032220ea299c1e70c7e0c5c29949558036254e2bb894b885a13444a2c44309ca0ffa4a1c01b1283110c49fc90107fd24ee00d81fd127624f60e381b69277110c31a83fb081618aa49bc01b08860ffc1fd84e508161a0a49ac1d5036524a63578686920f0afc46d926d24ae06ea480c4e5099d23fe19d829891f7112c47bc577085923561a088d491b70b1492d48d5869a0f8a464c567029522e62b180fe915b0b240dd48ab8b9e0e24255447588ea0ffa0d1c8ab03463e723ccc29d0511068e364820324a2079c0f28317047a14bc3c8843305ba07140e381a3053a0a143cc8295178922ae85e888b8406079c0f28317047a14bc0d281c710ef1e6c0e24875889613bc1f64873838e06923c9c1e703520c5c3c9486f870e1c3a42ec2a1050d216e27784ce905300ec909482786521f4a412c6af0d5120761bc82368ff713b426746698cd207fc31e47df857e1ec23eec6ed0dcd1f4e14481e7053a1f460fe81ba8f6f082422887b703ce10b43e3c6ed062e159c37447bf8d5e13c434347bb88960fb23dbc20908a218fa341c6af0d0618c431347b58a5e1e423d8c3530f5f030414c47ad89e21eae29784ce8f4f006c0dd47a5881210ac205844307f51e8e228842a8f3f112c1f4479b85ba) (ReplayFast.packedGroup 6 0x8c46a466b804619aa085c02302150db6011836c8f1b008c946461d80461e321f1c0230c390d8601183e286bf0cac1978ef885b30d7c1e2836085af0b641e782d6951714bc2044a878cea19c41398a85842e07da083c013020e075403980329507159c24384409503110c52bc4870879275e2b3860e916f295c498484b93ae212c06688b6918f04844634a73865607a2538c32b051129b60fe81f694d713c42684a69854a0a1a484c8d7124e047c5034905818616740a4487990f22424091890494cf02940184a6586aa07e2318c6311145298e00d81b694bf079c31b86d694b7080c0d24a57943a047c47a4a55817e493a529c03d01010f6e00483da94a3010c0fb4a4f8aee1342526c4ed07d5292e01d81630109292631181a4948f00449234a438022058c05d81009483011404d4a3d8092166c21f49218d962482519c04b03f128b602581fa80e300fc038469d8d3a1022051c21b014528ae00c83fa945300340ea8034944f0034083415b8012056a512c7130d49288e15581a6944308049594a1f8c4228d250bc2dd053a0a5a50ac1fd0351284e35786a4941f088401e81f6941b11342154a0b800606c414c4a098bfa1cca502c44309ca4872501c32b051528062ba84d293ff1abc38986a693fb011c1aa81fa93ef0d3c0fd4145828a001a4f9c03f08d610f24f8c201034926f618386c68e9b064c3bc874d0bf2252405083bd25c9267e0b68171070203fa49dc37b02e124de2de85a6920f02f415e82988fbb006c1fd4717870a08da36dc6650c791ad62ce80c309c118a635786288ad3026c04a849184e202e2245c28f0365049e1b78965024e3f34093848b06de1df4225848f085e15dc7be448b86de049c0c384910ad2122c1b781870efa123c31a844b03fa10bc32d85670e22008c0dd81b70dd60c240e88353176a2352248c36f024e061c24885698efa00340098451089630e2248c36f024e061c4f9848b86de07940f3883b062e112c247842f0ace1bac388865b0cca3f3a227c30105d5081e0db81fd03cd07fe0bf82530135049e1b78187003626f42b4844f03fa07fc10381b7038e1b6c4838fe90cca24ec31487dd0e2e18e4215842d0e5a1ad435981e30b62124424584a1031a063c0938b6e920f267c3be46db81823efc49d877c889f15a400289bd06de061c00d86c924a2079c0f28317048208fc41d844308a2113c1ff83fb09ca102c36d899f120e19944ba89370c4e18ec0e386b506d21bdc0dc87db053a488c1ef818f01ae2c52483c01b229a37b45f88bf3017a241c0a692951321241e00d8906933f006c22183fb08160ffc2728955099e134421489c11f051b6e00d844307f6102c1ff84e5089e494406086db229a2eec33289370c4e18ec35a836913e11b6e26784d1085227047df4569937a0dbc0c3801b000e15a40fe8209037606dc0e386db13ee00e44cf89551bda370c3328629057e1abc6f9499f9b12267c15f86650c521abc6ca49f793ee255475b8e8b0cca18a415f86af1d7927de7258e53057e199431486af1cb11b6e08e803b0082267c69e86650c521f7c3578d4a8ad3061c00d8007137a0dbc0f2883b08a21b6c4fb803913fa25546f68dc3126e15a415f8df293fb36244cf8569126e0afc6ca49f783ca20ec0c389f71d6e3a2c49b8569057e3af24fbc01b08860fec20583ff09ca255426784d11ca610a44e046db80761b6a4dec36f030e006c4de89f383fa06ec14e828903c6111a4f8c6f713bf17f494849bd830e006c1b781e51076110c1fd840b089e08fc0f383210632494436489bd13be3fa24dec18700360dbc0f289bd1075277e33289370c4e18ec35a86f70fb62cec1ef49c18cca189c34e865a933f35140208d8e8db70dbc0f2883b030e114402089c11a8515b622589a28a6713942b384e0871b08240f3436f830e1edc1b78013001a310a1b7c187071a27c4317853303ce07f40dd81b7053a277c4cf842d0ace27bc06289ab0ada1b6c271836f068e26ea4f7c1d519d1267e225899f127618dc2b689cf2331277e0c387d30a67061c1c6862f062e14cc36d8fc2933f112c4ef46db818a15b44d6829b0cce0b744dc87110db6267c35549df888644dc49b83ff0a1245a2299c317030e0e344f887b70c5e0a0c19489ef085a159c374853303fa06ec0db830913be276c27080c31f0d27be22589ef1bae056c82849f193e2004c3db8dfa93e31edc6fd815b20d2209c8ad80c5000e00e476149ef8886114449b83ff0a1238240ad907693db07f40dd829d088618dc4f5c3ff09ca1a224f4c52909ca136a4f2c59d0186138a1b7c6e306de13824f1c7d103cd27861ab86ea8adb03142b649df870626c428382d49393061404d44cd86fe09b41f1438d830e0e3426689c903c9272e37689ce939308246f8801303fa06dc0ea8d128ccf1bac37285c1136110965ba8b7107c50e3626681870c5e10940f281fd04120e34009801713950e363178ff7084a061c0db81bb038e07541c6866719f10e360c3862f1fee109416782cb13921e7c0c381d103a618bc212852f0f222f4c5ea905107c6094c1c646678896103c33389dd8d5e18b24edc6910dd1273e35786848cef006c33b827d13020fea4e1c451089636fa4d5c2b911fd15b615f89aa8ad3006c4d544cd9fda270c266852f0f2241a43cf9050899b270c11e852f071b))))) (q (q (q (ReplayFast.packedGroup 6 0x24aa319c18b05ee047c1c98367138a252441e80cb25c9152e06692e486630bdc1b3811f143a06540cb83d307ba4794498813f0dee19f43198679121e21e439b81ab050608cc0f0833087874b940aa809e8727065439791f512590bde41e819b032a062c0cb83d30c22066444187f90726480c47a870f07861a3434588b301fa238c1b182f7019e152c55091f511e209ac5ee92e4878718441e98197240623d43878679032a220c1c9819b0ff220f430d83dd11e60bfc2a7929711e209ac25983c306ca0d8c18d88a11166484444a86210d7a2f043e482bf0bf208ec027809ea4230f4c1ee81ab046608ec01e81bf03f50f0e0cb819b0ff212cc13582ff0e5a062c1e18415032e066c05087f8a41b1bac38452038dda28743748b54943b18241e586c90e3e2872463c19b032a1ff4135891a918b06540cb891d0242231241cc195032e231a417c195032e06644178121107147f6479811f125d479608f85bb126120f60ca8197033220f408f8834943b18441e986c90e12066c0ca81970c360f7415691e523c6203450e826b241128760cb88c10c220f4c3648709143a16ec1ba81951232177c1d087290c360f7490191fd24134a5c50c51fd83160664427819b101a185c1ec84b30942153c8fe52038332213c30b83d905fe47f63638a1aa3eb186c1ee9296a3d3186c304824f093d47960ca81970da21b3445b51e3832a065c36588c7918e247a8ddc19b032e0f4c1ee8233047600f400a807ea3332dac566845116f1258e4b183fca31f09b411d4ff78b8605ba621c5c3157d30a606083390531309e0c7819300b130962e18170983b17bc0c2468f861a1a3c3624c1b84ee02e260cc50f0a2a0f8a60bc463087d304e21f84b50881304622e8a3c981f1bf43744c0d8e0e0df415c89ac87f3003c1fc4c098b7e1202603c4b90ce930161168bd108ee300e3268ae90c9d30062858a5897ff035c091828897fb0afc34c425184a209241b04475802a11d25fdc693061a1a625fcc0c117ef0a64180829a8877119421d4bf585422fce0d4828903fa0c5c0fc4b15874606ec58a81b8959f12d454684e3159e13825f8c4fd07f92fbe27784d097db2a942f2843e8ed71bf437486e507661c9a0bdc393066a1dac0bd4beb841606925f2c2bf03712f8e0cd819501292f8630b819b0c3606640178037001e106a57fc0c115fd2f7e377863e97bb25244e24bdb86ea1bda5ebcac917ab002455a4bd3851a0b425e8c013045a06ea5e7c24f04a60d5a5e6c5c3095508e60178035098a1d1a11ac23507a208e25e4c30103712f1e01a802f0aa613141f1454d84d612cc2a6475d85fe153c031853d8eba028229cc53d0c0614e25e2c60308351ae617f86b8978715e426842b188ca0ac25dfc22b044a0d82111c22304520d824ddc3af1375135e1c184d681ef03dc34d4bb58aaa1b025d9c5e5093d2ec625c8670975f00345d5830b03712eb601e821b03f12eae017854514512ea637a870f0c02170439086ea974f17043844ba583ee00040db4ba18e121a625cfc1f903f60864109824d06c12e6e748848f1d112a4610d8a9096a708743264a9183ee07e45488b529733180424246e18bce1b8438f4b9787660ea45164b958abe156c3bb4b9387560e8c5164b2787662c9a5b8c01b00962d5c0dd81b703f20ddc5b84b9186fa07e25c7c04b09062e2e00d83ff087e1f742ac85e50b7a12dc1f1466b8bc619aa5c2c4c101712e0622683e896d308743274b538026086c0518b5316d206ea5bdca090ded2dde2ba84d096db07e40fb81b703762d5c1bb8b6c96d30ddc5b44b7586aa1ba25b8ca3303ee2db61d28b6984de0d825b0c5cd09552d762e484aa96af06ec18481b683bb00340ee81b896a7086c00980a3061206ea5a7c4e11697154429d4b478dde1b525a1c4c30ce92cfe00681d5167706dc1bf81b8967308641e881f900022cce0dd838315b9120e025843c88ff120c306847e965708643b28013070206ea49ac00d12691e063c089c4964f17c43904b2383b20712590c40f07d52c7e1c38360963b16642714b1b83f60de40fb4aa98dc22aa2335c5530cd52c6623e864c962f087c19f81f894a716fc23e4083844203940418a5306f604e4008816e962b0c0c5874b1383f62c3c0fb4189875a17bc0c44b0f84ea0de41b04b0b8af61b62584c4f507d52c1e0e283a303f52c1610981f696072ca4580cab515fb066c0cc800d15f92bfe0ca8197069e051a57ec1d5005d2be60cd819515ef093c0494af586b2051a577c01901f52ba600d83830c82135c1ff4ae58c9619341c18ae38b961c1a570cadf097219d424b82e304fe17cc0494adf897209cc33a4add8c9e2b6e3258ad9897e19d2569c0bf0016142c52c83fd09be138420c85e30cd52b462618670959f1544565c5eb07c52b1e2cc843e958b0e9c2f481410309090e13b824295870afc14a4ac18072029400483db00fe2afe1c2816e816702e4059827114a12ae6022843e956715543634aad86221b120afc5bb0bfa494c93f86f902be0cbc1074aa98bda0ebc38f4aa783f607dc1bc827704752a96231843c953b0e1c32387088237158c189811a95370aec14a4a99801600242554a958b3210fc00284e0952711dc1584a91807a2a3e0fb83a503f12a362df85c509c11336042807f04ee02da011c0230999266e011899a91ab) (q (ReplayFast.packedGroup 6 0xf7c3ed86f882bf186c1ee85f702b206540cb887b0b66066c3fe83670c0e20bc17f872d02f618bc0c58393055a1a340af84ad0966129c489891b122a19143208adf10f220e448583710df20e7c4ef415f8c0e05640ca8197055a1a342ea887b0b660d9c417854f0e5a05ec317818b07a618443d987d9027e057c41c468d87a61844364870723c50f0e25883c28cdb12cc1e1c3c30bfd17de33a88c686cf0564303836702420654091868d12390d9e0ac86070d1a0d9a1dec7c1082a02821b3c195032e2314092888682b3185c1ec81590d8e1d5a0acc1590bee065c1de8199106a153c03181590bee206c405819703361fe413188a102f6181c460826b1032191446b85b9077218bc3a985fd06ce1be2319c54f05fe1e3a2fbc8b7032e066c0ac87f90bee06643ae883486cf1b2430483cb032a065c303880b02b20d9c46045f7832e0564460819b0ff2181c1ee84b3094e206460388dc86cf1b3438f82ac85ef252403141598c0e0bdc1b385f702b206540cb86328bef066c0ca860705ee047c400817b032e1cbc3958819126219043218927010e014c54f43678336065430382f7023e200413586211031056630382f7107a236430382f7107a238c0ac415f8dd61c1a0acc18b05ee0d9c948815f07be1f6c33685f903360654303811f100205ec3178609032e0f2c0ac809f0bee014402988791212191c40586f90d921af20afc19b032a181c17b811f10020d9c0bd862f032e12b4259890910321904322880b10f201440af41598cda12842fc8159013d0bde0cc884f0d1a1d5c0cd880d0c42286413582f691e316ec37d48e385fe22da46cc54f116f1a343ab484d8df612b4504473984d612cc39c481b832e066c3fc88c10c0e05ec131826b1142190c40c47838c82478a22bc4ad00a61ccc3c18456903306540cb88f1023e24b23abc6070eae286a405c607032a065c45b47c9843a07d23abc195032e47f23a0c03f087d1cde10081a88d97106c01846218c360f7433a4607832a065c0a58b24884b1c4c355420d8656079a0e7c03f08d610fa0bdc1cf032a065c0a5817b041a2dac198804515d50cc6221843e841b110c5bc819b032e109c225919916ca0054106807e82f706540cb814b039e2de40bd8b5b03360cc40fe820304122d645668013041a01f2198c1cf032a065c0a5861b0c220cc42128b6b09021cdc5754425832a065c0a581cf02f62d6c57581e5008a066c0ca86068663073c0ca8197029605ec5ad833116d62ae4575433188560cc40f2420d80722baa0bdc6cb084a06540cb814b039e1d5c3a0819b07a618440fe8087159a1f2402888d7117a05ec36486cf0e1223620bdc621084a06540cb814b039e1d5c3a0819b03fa021c56687c900a2235c2eb88bd16f208340f0817a8f9306540cb814b039e2de4212819b03fa021c566820d0eae1d040f08621101620642eb817b03360f4c30886c90d9e1c2440d46cb832a065c0a581cf16f21d5c3a087c9032a065c0a581cf0eae1d045bc863f0d9210940ca81970296073c3ab87410c120f2c38f884d0d961b3450348b38c120f2c38f489589ca220e14e8698884b06540cb814b039e2de43ab87410336186c308848108f600f400a807d03fa10943e4cb8d0dd21bb431f44258c221d5c30d847b0f92065c2408015033600f403e81fd032a052c0e7876516b20f4c3648709084a2d7c0d4829d05421a6428d8b10884b18441e986c90e121d5c30d847b0f92065c2408015033600f403e81fd032a052c0e7876516b22dac3ca83d907a60f741e58699135a13945bb84248f93065c30d86110eae120423d8015033600f403e81fd032a052c0e78b790e820f4c3878b830dd22f7c5c6476d8aea10b23abc60f23d228b2310c3930c411d065b58b790336065c22191990896021c3b291bb16c91cde01c8be3090e10aa310c6eb039e06540cb814b0c120f2c5c686210d7b1c7c35e86cf0d9a24ca35ec921123118860ca81970296073c5c6861107a61c2430483cb1262247c368871f12710cc611e819b032a121c1984607847a024a198c09915d5073e30483cb0e42065c0e78607024a065409191f5110a287437583308c0f066c0ca861b07ba181c3fe86bd0c360f7494b81cf105e1a34462854f031606540cb860710f616cc3108393055a17542ff82ff03361ff446383c38eb608441e14621832a181c30d83dd0e5e188235ec4b30c434a5c48d460787a618441c9920d032e073c09091f511860e4c50e86e706633054610866518150bde259875c839f073c30d83dd2412073c3468a1b0336203413584b30332213c0cd875d1019073e0ca883d05ee047c0e7854f0e6d073e0ca82f7023e066c400883d07b20f4c198890304ce0bec8fa892d09661a3449786210e821db404f80c901961d2448792830c0e1af40e78679033a0b6a3a0c2fb04ce06540cb83d307ba013c028815510f24b9411d8757033a1d040e74331832a0bdc08f883d06620bfc39bc92f0d1b185c1ec86c6866306540cb83310c670e542a5c2ad072718241e5872086630bdc08f819b032a200430d83dd066209ac94b892c86630bdc08f8393032a0d9c50e861703160f7c3ed8633121e0cc44978aad0cf21a348f286f712610cc617b811f032a18cc487883d03160e4c1b389c5129247d449683e10f0e0f7c3ed83d30c220cc438786910a96) (ReplayFast.packedGroup 6 0x2bde2f9818495d708248f74ad58b9a05b2567c2ab22c52b36100845512112b2e099816c957f082c9594aad88aa0fb2553c38503f12a862bc8a9f865a22ca50dc4ef14352a7627784ed1ebd1d6e3ad87da94cf0a846b24a65881e2452525c45500d1292615182a11e5528762768b20943713b47954a198ab215743224903920600ba503c4f518ed18de27a82ab0c6d27de2cf844093db0a840d3462d8d5a18b2234c003000a11a43a085c30109275e09180d6938b080c0e649af840624824a4d0f520ae0ca489e493981823df2499c203256524c61508668925f164c24f492d9dba02f47c8492b814a00ba493c8d9087d248619481e6923f3e1405d8eea923b103c65f491b865a47ea484c90907d1246615087d8922f0a9406a491589de0faa08ac5570229244605280031221244e1a881f892231914214c4290065243e300860d092d235e46b802e92171d5437448f3800a23ca484ca490c791b86001800505561b82481c2e711ad23d631e865703c923ce05289bf012a0ec61d8818491c7159c53548dd975226e231ac40f034a01a431a862a91b3110c03448d78226045c2b08032918f01f404085cd02dd23161b0929b0c2e14d2461c5e5126d020e235808313e523062ab8118917f065c0cd807c917b103c62e48bb8aa2149a041c5e5010622de306849e91671bbc36b48a185ae0b6c1a883010d05226e1d580228c331864042447188e202c404048898e4e1b92443c6130a75220609c88808ea30e8c1b0445f88be1d42442cabf010122061bd816e90ff1b7c1be870690fb0ca4900487b86520a2243cc44118262b2a427c6010c06149a426c60d0c26149a41ece4f091e395a417c4df105e138a41cc48f0f9920d60cc819701f120364068e2705423a4a417c5bd0a4d20ae21884da9037170432c422f845e089c1b040838bca020c25d849e903307f418b8a32901b0a8c1558e1a9017069c1f586250d0d200606282968ffb0c5c4d647f98b7a171421f47f38ab61b023f7c5670e811f6605f8e128f97004407f47b389c2178c29d47af86a226b23c7c599158e1e0e56784408a4b0d3c3d745238a4a182c291477186aa1baa319c1fd0c6518de1f686890c6e06a23aec57523e51d5e19580248ea7121c4eb475188d20f8a3a4c2a30e730cb4144472d81f24964080471f89a20fb437dc56706611b8606b92b302a607f404246d183aa2eaa35ec01b13d91ae60ea8bae810700f404146b780962a9a34ecb8b08790ede1ba83b6872712d41c9469186062f22347c46317d91a361268b068167306c059466d848e2c12322c00914cd19062dd8bda8c670044525443b807e10ea310c04315f1181e10481e48bff010c57b45fb808e27da09fc5bb027d17de1d68c1c8baf156c34745b3808e2bfa2d8c55f155916ae2aa89ae8b53011c532454b818a137a27dc3a90dc112b62e58a9c80eb172403a44578b9e1ada214c30f022d0f0e025843e87730e1c1cac5c70e110e4e25b83fa86d7142426f836780060ff2156c5ab0c0216a2131c37907920d0c11842118b821c1a0c5c30b01de0b520bdc27d180d057e009822d036d05661eb83d117a5036603182e501b21d42092c45b07f612dc21e41218c0e065c0ca854b06ce181c0ac8121024606540cc8197024a20ac17f854f03361fbc396817b0c5e062c36885d5072a057c44485b106d21be43ec87db0f660f7c25684b304c621fc442864510f1057e090839502b20d9c3038123032a06640cb812510560bfc0cd87ef0e5a05ec31786170316186c0af85af0b5a21fc44086410c8e221443c83650e72187c96c887c82bf05ec30381590242048c092815f0baa0d9c0ca8199032e20ac17f854f0e5a062c2ff875b032a06640cb80631055057e0cb819b032a1fbc25684b310fe1904442412186ce1cb40ac860702f618bc0cd81950316065c417854f05fe057c33c8c0f042204842d987fd11660ab42ea836b09620f0c1c987b30772098c3ec86fb10f2190c41c436b82b206540cb860702f6057c6078211024222cc15685d503361ff42d9867906ce20bc2a7872d0c5e062c1b584ad08ae1ecc21487cb0d3a1ae21b5c1590c0e084409081951222185c30d891306d60f9420d4393832a066c3fe818b1236231c336436b832a065c303817b02be303c0ac8211024222cc156819b0ffa16cc33c8367105e0bfc2a783d907a60f741e5836b122e0fbc5ec857b23c62f2c32381cf10f2014456a436b819a4b9427d927b0ea508460ca81970c0e05ec0af8c0f11660ab40ac887b0bae066c3f9867906ce20bc17f854f0e5a18bc0c5836b082a230c10883b904c6226c3228643117a213441c4211832e062c0cd87f3032a21ec2eb841511860e8410884ad07261e0c45e441584d612cc108436b832a065c43d860702f6057c60788b3055a0e840ac819b0fe620bc1b3872d031616c42d785ad0bee20e445e88bf1186191c348826b113622bc1b5863282bf05ec30381590bf6057c09081970b5e22f42d688bf0c42230c1b3882f0c5e066c0cb87f3096609ac17f854f0c2e18440508749082a25243e092e50ee2032430f852707de22ea2fdc19b032e0564303815f02421fcc31088c3096609ac2eb8367105e153c396818b042117de0cb85b10b5e20e432088bc842317fc10880a08727066c0cb87f30c5e062c2fd84ad117a191432092a91072))) (q (ReplayFast.packedGroup 6 0x139434c8693061a0b4436386172559043e3d58bfa81cb2fec2978b55099e0f3407284e5000a2c5c141811d0992031c5a68c991c82093c0d081f70696085c1b08b23021e0c0407e8c250c2a10fa5fdc3cd000a2c5c5aa900d0dfa1dac1a58e431ff61884124840f042e0d841f584e517f54c7e145931d85ba0712940c4e525014c6e0fe8adc8e3f13b438f531988864a6c490531783fa193a963c19f0c752bf659f8afd03aa289c10992c6a62b08742d441a38cca068c31353138d324c3614e8286a55b00143b58b170dfa0d2c34c82c706c24a8e1238a84a53707f4315c6fd0c9d0f3631583cd253613bc5908ffc8ebb1e1c19a43cd8c561d741e684ef25462ddc926475da5461d7419583cd00064ab4144829d0542278c7ca52ad89de2dda3aed2a3079a13bc956930d079a13bc00293130eba3e5459b8a91155a35d2989cb771f2a3f7c59b8b6ca55b4a8c1e684ef255a4c365bb8fa8a55b4ab41e652a3a5760f3234dc1b90376074c11143cd8d3618ac77e832b000a4a141e685670aea2e2c21f844300d22ea234dc62b00060014986869b179648fc951927b15fa075459f866d11b64b1e3468360a54718ac92092a3258d4c363158efc8d3718ac5e5930d24f24ac414e92850a5e10943898a25099e0a1436a86ad09ca1a6a986d24116ab0a8c958462ba62618ac982927c8c5718ac5aa93130006209c7d1462b96aa0ca4989892103d20a240cf900b1ffa40442078a8b0cae18aa97fc567039d2d569898fb72626047497f80051c8a093c0d0930d16360d6c1d38b550d1a06bc049804f097602cc0ea8fa2a61b00149864b55800a3e8c5aa8a911b054c4e989857917de1f142979296a6274c4c2bc92270af20cb41e6900ca6270cb42bc84d126231394441c88305114c3e0e381c49107220c36b530d8342093c58d81f726170d6c0fe887390e61a32041c083039d2d465a8900316da3e82984d001260f2d345b68f9ea60b13bc4fdc9fb099d4bfe97f930505063f94943930320114c1697f828325764a5a946d267251a4c0e2478796a603123c17e52ff85064bf477e92fd0a5e0a0c3e2927ca5fb14bc42d47718ee227f297dc6fd0c911b4e38986d2843f087c19e81f8a5f318345604619839e11ac116861917a14bde13d80b6a5eb17b438552f38dfa4bc660786e515ba4bbe1e48726a5db0afc5e8424983ee092456e52eb853a4b0637e92c0a5d3159c90f52e388d6193a072c22101ca073c23586df0c9d4b861da8720a5bf1bf493285f10dc51dae002876b03f54b0634c86950ff24b0244ad1f5112a4ac2932c6fd24ca303a96ec6fd0d314b6e941872506c12c660028b6d1632186c54352d980064b5e5c592d5904e3ea258cc3e5000600145b6821d0c22186c45f8b18a5a70a8c40c52d1865a4482966c589087d4b2e14e862d8c5a1a5a964c32b12d92db60018005043a2db2963cb8b248215d491352c5889a35ea961cae503754b062ad851e8347068c31c52bf8dda1a4a95dc4ef23e948ce27784d124660fb2958c00517e520660d48819051124ae001892aa55b00145fa52ab9f7e02f477452a9865e1f3a953cfa5017a3b7a951c4ed23e93d667ac80bf01863c227acd06301763d62915d22b1fd94a867f880bf1de14a6e7c680bb1de525de14e89770d314a667da8b511522360294bcfc7017a3bc2946ceed017a3f0a943cf8b01823f1a927d24f1f854a167c580bb1de148ce2b39232a507086445652818f321a6293ecfc9017a3bca93dcc690176321293cceed01763e1a93bcf8d01823f22938cf7901823e92933cfbb017a3b921dcc69707721a52932c6e324c70ea43905261982610fc374925f8b9612120d1c6ed0345497634c869324b70c34559525983fa289a441c6ed11053bf677e80bd01823b6a92bc2ab1251494e7c280c11f81493e0608f86a49b3dfc0608fbaa4933ddc0608f90a48f3efc0628fe8a48b3f0c0628feca4873eec0628fdaa4833e2405d8eeea47f3b7405d8f76a47b3de40618faaa467110c1e152319f0e030c7f6490988aa082c484522b817e3bb2911c37705a948861bd816aa43708246d3521589ea3c8a909ca1507b548462cf81cea41b167c21f4771964e167c3b8520984121b6a901c4c9024d25663768958a3fb110c401843ea3eb001438f51e988861b6a34dc6ed0d35479622a86daa3c711548ddc20b0db546667dc80c51f9941667dc80bd1dc53d7e305861308f62b027a5cf5f018a02f47a54f5fa27e02fc7994e279f2e03147c84b5996b203147134efd9dfa3b82568c67315a23c0e13f827d00653bf605d8f7a9c9f0e9c0c2493992723ee2583cb07018603147bd4e2796b202fc7704c21818602fc77c4c1d9f2e030c7bb4c15869607ea605c0c31f992fb67d580bf1dbd2f767e680bf1dc52f6e7f480bf1dd12f66247928e97a71bb43444bcb9dbe02ec7bc4b5f9fd2030c7c140d3831e06440694b0596be02fc5824bc188060fa25d7cee5017e3f6a5d5cbab017e02ec82c4bab9e96030c77e4ba99dd202ec7c14b8d8aee10bc203c4070f212e2e77280bb1efd2e0e76e80bf1f2d2de677580bf1fd52dae5b580c3017e3c0a5b5cf55017641725b2cfeb01863e125afcedb023a030c5824b5b89da293a5accfbd017a3b9a588c4f510152c1e7c080c11f792c1677380bb1f012bfe6bb80c51ae12be66bb80bf1aa1) (q (ReplayFast.packedGroup 6 0xfea9cfc3f509c14e7611d81f6914b06540cb88b1121a047c1444849916a033442446318c62229255bcb01156d2bd63048195032e18449cb8af50b4203049cdc04102914e660e09206a72f18241e9861107964e5a57ac60907a618441e583590b420482482c195032e0f4c1e580c3120a2bd29cbc35d0b4e048255bc3d307ba08c411986cb0336065c00a807f155700e457346cb84660f741e982310c2e066c0cb861b03322adc03f80390d962aaa55bc3dd07a62f54118423396820f741e98233046211dc03c86170336186c0cc86cb156d2d0622183e9081e2d025f0c1bf17c11446288851707c50e661cc86baa72b1c4c32d4029861e00a29c9c5c50a414de60e982b326f206e29c8c1d30566481a58fc01b240e06ec0e88b1ea71f2e54363538d83820a5a9c5c51b0d2d4e2615f8696a69703141d3934aa70f4dec08b53858036481c58781baa707179c1575381855e4d4c2a885eb0a751bd637a870f0b06171c9a9482f8a7620ba9bfc0c515671b1c559855b09bd4df639087270bda0aba9bdc5570aba137a9afc55d26bd4de60018296a6ef106c211800f07fd4dd62a9841aa6e709ec05c537183561a6280ac32f065640529b7c5510b8e0f8a3c2c3830e0d113e146844e88ff12d423e847f0b96192a2bfc7330f0a15fa9b6c6fd0d294dae260847c826f09dc1184133826e04cc00353698bd206129b3c29905d5264e0058992a6cb06841a782eaa6c700f410d81f2a67b0afc99e471784ea1c5a9b0c277036d062614680c5055e4d4c07a814b029e01040c444ab870212aa489c38116b9141628284e091830c14460475186021d4244dc3011226226c92a45c98dfa303c37285e70b7a168a07cc0f901fe17240b8535f81de045a82bce511d5215ec75f5049a092415c2bb85792301415e8c5857b22e9412682b904b0aea41229aec2e903094d6e1738b22a6b3012c1a1824d03f54d5e0258b9ea6ab0ba40e25353818a1382997c7f9265d4d462df84310b4d4d3e02581f6a69b0afc0da42ada69a0ab2553c047154e051a9a6c5a50b7e120a9a5c3ad05354d26305853aa68f08640fc4ba583a22e929a2c09315ee025a17ac36305e94d0e2638674a683173c0b8533f8b9205ba17ac2f507c12e96109824717494cf658a8298a677157c36053398d321a4c2af9337861a1b1a99ac64d0c924cce1c385c70e0d4cc628484de8f071e0c21f532f8aa221e2996c1c9034d4cae2de85510bc60f8a991d32307f922e645c8696a6531134216532798264abc220532586020c1c34a466b8cd611840858440a6470ffc33584e0a64311941fd521589da485298cc20b03514c5e1018db6a62717cc24f47718ee227da984c2cf03714c1e60985cd090903c603b80f116c11a6e009869aa5b3302c7be4471801211c235cc3d70d710ede39583b6a507005c941520d809248324fbc04913ed087e023821e89130024244441583261052963c275070e08da95dc37906ad4ab637e86e2a557385c0068c4aa53308744fc528d8886121c21c4a91807a2a42940c1190c1605c28fec00b0e7547d602181f881cb039427787ab01ca1cd65328ffa81cb039439a8b8b250a14bc5aa9278979314bc5aac48f099e257c1f3842a96a31eac9434b199f7e03047c14a81847a071239ad2bb0e6928ee6a880bb1ad51cd607292850e6a2ea2480c7ab1fc9039648080e513f613bc9464901a576240230cc003000a1862480c0e52556039439a929691f72e347d4476b87ba19b637e8adc81cb039414184c9023a032406344e78dfa192a1e6c2c503b90396072866d14762e3433684e70a5e03941e68fa91f2a26bc7ef8fdd0ff601a498c8fe28cdb139c0728a810cda23ec981876a8cdb14bc001800509920f943368fdd0f5613b47f188db15fa2c64339841f12023f7a540c4e70a5e03943c88f950a5e1fec2678fe309ca4ac414e86971fba3f84356840f0d4a189c3298a8a94772e3496c476b96323ffa273c0e5021f2e347f240e589ce000c08780e5104e3eb439ac40f000a2a02273c4e701cb043c0728fa11f6a09260018826821f000c00284c907ca043c29782490c5e1cd43b5866d11b619cc57e841f192624062078c970cca14e451d476b821e139e29780e5000a139c7cc4735821e14bc07287350ff6000c0028e411932093c0ea8afd1792071239ac7fb1f3d092612480e51f36000c002873511b62bf464a4735821e039429787fb261109261e6810f01ca00145a886fd0ed60d2c124821d0cda2b72124c3cd0dfa14bc0028e2f0c42093c12489010e692d46087852f01ca1fec983410f81ca043c8018fa116a211540348ffa96a307840029298821f18bc5a840e5800a043c5aa80e5135e4a047d640e581ca2d5400292811fe92d5608780e51f6a26bc801410f800a043c51f92811c7528fe0028895849e06840fb831703fa18d239ac6992626187498e463585160b74275d30f0349139e8fe8068821f03940879009200622547fd863525621bb433292c6821f2d5480640e5879a1b2431780e5021e14bc8fa86790dfa133c27284eb09ce1a649898693053a0b7c186887b1f5a1b1c5598735081e158c51f88550de61d6c97251f5821e00148fa84ed1ff24a062078a8180d22a045454bfb8dda4c5a087c0e5079a3ed41949201201a1bf494089fa81cb067414183cd000a2c5c07286fd021e) (ReplayFast.packedGroup 6 0xf8a48ec91d19712ade196832919b92ad6194832b21012aae04783fa955314441fe4aa788ee0ffa551c567029d2a4678a82091aa9293e194832b2049286e1558d5893b3161c21f49d5a42a43a42788f1e93a7286c87849d19e0e0a8482149c79e9e0a848a3499b93360a84567499b9e720a8c7b3497d9e820a8c7b9490d86f20d5c1e48230920b23f46e783291b3123f6197832b1b1123a6474820b040240ba474cd910406361a46ac26b014123161e883d705a9044e1858112918702fc45fc0190a162112458c59d257a06243d848af82920dec1ac48a58bd217bc157489d867a2a9a32ec6650cb907660eb81d906c1173e2e7838902dd226e44c8cb7198a0a946364899913233ac1558c7091330a8c1508c7e90f3137c46184e290cf1424422484b802e1882424d065065640ea422c84509bd211e002809680a7014c99e484580a64c8a288c0530a2120de0298b1e906b014c9b7480780a64cba3f4c053264d1f0e02988788f07014c3c1478f80a64d5a3c6c05311351dae029932a8ea3014c3a8476980a64e12335c0530cd51a6e029869a8ecb014c96d475980a62db2365c05315211b16029878e88bf014c22f422f80a608ba354c0531831088e02982228d3b014c5cf467f80a62efa336c053178d094602982508c43014c58a461d80a62b4a30dc0531625185e0298b0e8c23014c5b8460980a62e3a2efc0530d39008e02980228bb7014c4cd45b380a62352085c05302150db6029836c8b57014c3c6454f80a64aba28ec0530c390f8e02983e286c3014c1b04415800210f21eec6490c9e0f6613c8b4287a701cc60d43cb808a1a3a17fc041030215a217bc00925390b4e007873a8467118c552800107f5066e007856e83332c742cc80050881065e59386e2832b000c9cf4177800613641ff41218a1a0b0434c405584022482029c05500a62b9a08fcae90f4d01560908b37023e110c0cd8197166a11342258ac9168a021c116805480a704843108053169a2cdc08f84430336065c55b8087159211445a2862b15ea14241ff83f7001e2262090cae7008a066c0ca809317c22ad208fcae702422b2408f8b370336065402285ff165e024c11e8b0302af08040f24121823e2cdc0cd8197009e1d6401f8b3517ae066c0cb8156823f047c9d88ab717aa2aac45f411f80a62d3408f842727622adc30d861107ba0484336848082432d24090842727622adc304861b092e123c4be41219592047c9d88b2f156e014c5a682090ed62d1208fd3b1084e4e5c35483d3079604841ac80c127362b9a029c3d90336065c1e9867900a605dc5648233033200f43b2807f05a60b6c2218b410b662cd4592811f0eb22cf447b8b36833305dc564867900a608cc555819884670f641e980110f85066655b88be82ef2b9c029829d16022ca40cd81950e6e0bfa08fc0bf2745014e0298ae680ab08843654053823e2cd417b83ed0cf2047c59a82f70466066458686170c22149c0bb819707a60f2c221844d08aa014c02a8b37168a22c444e8045054a0aac21f8b311652159c10e8a6b167a19fc54a835d1359066630b81970c22066407e851d017e20d40058ab485ef047c59a81970332139427a80fd161908ce08f8b350336065c564803917ae055e5a0807e823f066c0cb8ae7023e2b2400a803905ee01fc45f86210465047e573811f02ae2cf49498b0d082a04844d6856709b2153c59285df243d153e0ca81970a9d10569498b0d009e176c2d584148bb7176c9498b0d023e13949028b248cff030c2cd939a8bb72b9c0ab8b3d25262c3415282ab16622ca4062801b03761cec55b45ab95924a4c58685b3165e2884594801b156e06ea17bc015032e066c0dd8765156d047e0ab8b3d25262c3417b85ab023e2b9a2d5c679032e26b4400854b26a616ac2ed86c50cfe034434088fc8d8b065c0cc884b0cf621222edc3d30c221b7c383411f85ee055c59e9293161a06540cb819916620a9420a86c5019a20dc422811f0bb62c9402180c3028d1b160cb88af0bbf18842edcb31165e24141948b24882b2cc4152831705110bfe2ff8b2e85ef055c59e8ae7082a0bdc2ed82ff001e2ad22edc195121a065c45889c7023e2c94061854f8082051a17fc3d307964adc310835685ef10540cc8847032a24340ab8b3d0cf226b4400854b26a62aa42d589d913aa177c1d082ff0a9e0bdc0be441582ae2cf49498b0d0cf2065c3088199054a0aac5988b29135a20042a593530b5610542ed80cb10ce19f443445db91ce19f447444158dbe30320bbc19b032e066440387f701961fa20abcab502ee2cc45738611252619e430b84c90a422c3427883d907a60f741e5800f118a1b145928157008a293c59b41579546066c0ca8be301262b7c0ab82ab1605055e0cd8195032e0664458890d100e211c4e889d302ae176c2a384148d8b030495a41778c224a4c33c86170992148458684f107b206540cc82a5121a211c45281770d8a27520bbc4f10a9e0bfc26784d10ba205dc17bc2f70ed14a4e0cb83d30796066400c80fd106a4a4c272850b017a2cf4268856702420d5c9d8c62115cd4ebe10e81b6a75b0d4414d53ab86a21a0a9d4c4430fb94e6e0ca81972735226630b861b084520b6101863e819f226441680cf11394e9e10081cca74b080412f4905808224129d1c1970332142c57753a188c6)))) (q (q (ReplayFast.packedGroup 6 0x4da404c8e3884af18ac96e86fd0d26192c9ea8377061a0b449e58b9504ad0dc62ec84a30e562102166c0c7242d095e2df84bf0cea09f40db815f0002027e23e859f27a1014637e869325ba0c3436392dd0dfa1a4c16693d50dfa1a4c2aa855f0ac614fc31585bf0c9612fc31786790d9213ec37288810cea095c13e827304fe1fdc9e9809f131621b44ab882111da0bec0288371019a279a04fc72b0de61f543eb87db0f1617e427c809f1066227c44988a903220dcc17d83df073e23ba04fc0cd10aa210c3f580510962027a3fbca790fee29ec4c3894d136a218c470872b06e60bec1cf89df027d4f5618693cd8d8e180c9325337a66e1a4a166d3cd25ba0b04166862b0dfa192c25f869324ca16fc1f185630abe15543a1826509f61b949e785a3086a4f429e9c5b70b6a23b29e8c67507922a1c1ab53cf8b7e050c09c859f01f6004423e44fb89f64bca9e6c62b0dfa192c25f86930fe7180c3f953cb8dfa1a4c99b92dc94bb16d452e48bf817a22fa9e4c5e30a76182c2d353c7a7561e343d74789808e0d3c2fd878903f14c9e00592b696530adc15d836093b7167435a87b106a6276a49dc2c105322ca428680e101fa1f2c99385c312754f162cc8438a78734e41048e6a95af118c56b93a0a783118c552868f0a2135561418a67054a0a8c6aa52e588a21b6a31cc6650c712fee9728bfb2565144652c8a2b096e14429afc30b26bd186601f80130c32001a9dfc34b06c14ef62268bc108554eee167920aa77300e40529344a76f103c4ba537387a64dcc9dac4c507f54ece008801305a10f6637e83fb0c560f6432453a988164ea21d8c0950762025a9d8c0050002219a59ec047167a001a9d1d39b1dde3f542778feea7374e6c77384f51f994e7e7cf8f91054a3b729cdc4f109da3b8a3fbc193031e1fda3f9c6c707ae19d2394c2a105563f1238dc7290e351a2e34587f28627158c18986c6a72f06dc0da801711894e46151868493ab33e463e84f51a51274e4ea89d322154e2679a8f3d09da3cc27abcf111eae0a8c79a4a679b4a299c6e553859b5e378c1018d9c81e31b7c5d340cf870203c2065c0cb019d14d630286130a694cee08583faa643116c1f14bf1881e2c22360d33b17e21b027b9c071264248a425b8f728baf156c2eb89bd052d4de600085e50bd2026a9b7c7050d254d5e2c68806a67b1424270532f87960114354849315494cae4ce89bd27114c9e26a813901f94c8e02286c4a613140c1f152e589e20aac3444b5b817a006415e8b5a988701fc621808082b305643a84bff85422ffa067c6970236033a96dd37d0dc52fe635a80c317f24832962c4930879065628483f7032a0ff2957c03f08ca10fa952c03f15bd4a4e2e283e2a5170b0414b51eb89da1eaa5ecc2bd16252d6e3108296965702fc6484b158bc6169a41ecb2b118d1b76043864f254a173a245c4c10c9910760e88360837b0bac1e282d480bf017c18b83b3047a1c448e2841d09f606fc0e181b5036e1c34593937d269a4af458a80010dba0d44139824b0882192c0de848b1caa394c72b883d251d122e24581e91ced122e2458ebb16b63b3a245c48f0cc106f65318ea11d3e3a645ec8e9c80bf0ecc8e2841d037a0ae41b0826f0916017a74dce9f1d4a3a649018e9a94173fc47ed81271fd5122e00181b6837b0a5414c81bd091510761d991c504da0d8433f8223083a008c5058295037a2cea8e2c2e726f1122e001848a86f70dec09c934096670d8433f8b3294bb1bdc52e84f88ea30ddc3a850658bca12d41f1461b84de0f5c1e4861a9ee71aa41f78593087d3c1e12581c49b331154104863e98370d4460cc29917260a6a5fcc59b08ca116c23080490a1613f41f18be117c717cc02b4be182a205241bd8b6097af01242cd878282631a6400c80bd053204041be813126812f560e789f30bca11ac00a93a107260ffc2ac929507c52e4e1808a2d14662e4c0114bc7851a26e25dfc01726112e7e0238b8f843a4ebc0fc81f703762d5c1378b1496eb12f42114b718e4a4a0c5804b6d81262b4c04d4b4d881e32a25a4c04b0d892d1601a802f098a106a5a0c44b25892cf602386b50b3a16a41aa8075029d2cde8e282a321692cd628686b4933f267c07d45578aae03ea598c59909c12ca628684de900f0abc403935295cf11445ef478981820a645fc80228a4b011c95e878d0a491c661da8b288d77154c573439b8baa0e6c34f87190f121aea597c3470dd60ebc14d4a09a53e09b41e2825492cf09c405a48fd86b60b641d281f691ab361c47e8d988e9b140c4c1413587fe04d41fb454d8aa60f8a29bc37d06c10f062a6853711a9014e029899c877f1d341df83c10a7b14f497248f186f20d841a5823691d31434132437586ea23c2420c18f0b76282409f483f84fa2d0a2eec00307f5034600891ea8197032c41f80cd12cd032e06880cb1081129e4748d852026082480e425d84ba02820c6c18d094e177408441198626158c08c4b298bea06120a2c14302890f4e26083d291ab12cc46a4b2589ca102c3a54b1f896a4a2a2d8c6990b612c561bb83a506c12c4e9c681b8961f0a2426886810dad2c365528c170b564e82581c59f16e92c065d2836106921e3a57ac61104322e949ac939106c12ba636781e695cf12dc2114adf88ca177a569c4bb26e52b3e2af8ac9896e) (q (ReplayFast.packedGroup 6 0xe1c323918e9097010404d430386060c24400484388321d2a410c07109262082420c6990c9e1394916480f8792203a2d1c5a3052d1a9e35786a6907f1c0c325483388a22baa418c8ff052e0b9c1b04823982610fc23383e29043001491482b100e2207e3fc8559102b12541f144d9a452119426c83c290270cbc45948118e6e37ba407c27b2689201640291570af644fa402c5770af2452a3ffc6af14491fde1e482ea8feb3e240618fee8fcf1f9c65247f3935e45e23f8ca2122711fb610492e48fd709341b047e78b5233fa3f2c005014a4ee43f1c3a701251f0607f80fd017618523c5c0e516c91dfe30781af158a06823b5c3d7079e08ec47e81f88ecb16041f1475d89ca01444e9475b8d2a1a642ad89bc875b0eb40c2473d8b7e04b42d34733920a23546d5832d1b79172600b80bd17b11086163842085e3172402840d985e20362394c513117109a633c82688da300fc7b9441d860610720dec30103790bfe30282fe8bfb003436845f598061e9a2f3c5590efd17660618bd68263146c09845bba38a4dfa260c0170981168e1849288896302fc49d425d89620972013c0c1004d155e2df8b1e8a7f0b3c425444f8746113a29ec4b726e914d6160938a89f70cdc9a340f186fa03c227cc5c110fd131e2fa92e089832e943b244af952611dc116815f107e1932252c4c500564bda251c5350ed5122e2aa83e288f70a8473644358b7e179421885a101864d42037c4c1090211ec03783fc831b063465f43bfa78608041018d46877b08041058e7c876b0f440b7439f881e0f021cec5510aad0dc622a805a85f722ac32742cd898e122a139c553098a0f8a134d38909e213d4898426784fe4d0a0ccc7291dc1064e6aa8a671436366a0c8ca910402080c6b0418d9a36080c669413f8eba0f8209cc5db09c5027e7648d4908aa3a82031c3b3074a1b92028c05100c64b7437e8693061a027a086c5ed24c5042695685ed24c903ee37485e70dc9033625a90650a9e4ab2011c3a50045018e37e864925ba01441bf8693061a18bc33c86c90d8e0c4c92d93390c26180c29f813904e606641b880fb08d627dc30a818d00c6033401b839f0e420f245cb8231059e3214617815518d1033628e8b971739018e30a8109032606440318267027e04342ec84a309f20334411410d91be043453740cd8322176427c88f90b6e03341df413f91d62a24086c10d0eb604fa133c81f11ca29fc53a8a6109621cac133406385f612bc3e0873d00c5064e16684b1032620c4432886910c6217c39782678bb221020c9c4b10326099c438886b086a2182133c4b104ce0ef425741098c2a0424166885310b2215442b8851032613ea0c6c277016a0d8402283b5013503ee96e86fd0d260c34028837f06e6184c30580fb08fa0ea41174109832218542d18719021228d44088a2f1472269c491872f0b760632084c5b7019a042440a8a45146226a4492872b031b0e740c641098e5e09a4402880f0ffe12941ce881303221764084426984d20bec259853c8b471fd446888cb119e234c27d88cc86e34b7437e8693061a04e4363860324c60dc227dc4b3086b176439943718dfa192402892dd17fa1a4c92d830d027209cc36386030c160dfc374837108d628b49778230873f223c44687f11122224c44b85d90946064c27c43718a96168c5e392bc859b1fac3f187e70fca0dc43f641998dfa4ce496e869324b60c4c18686c70c920664374843101f6152c2fe89b9257903ee96e805106fe1bf4349830d06e61bcc11693b300f60b4413280fb017617f20ccc1390dfa1a4c96e830d0d8e180c93141398dfa1a4c96e830d0d8e180c309860b2672496c32480510dca4ab43c584fb027210c41cf836b08f904e696e86fd0d260c34028864924b61b1c30586030dca4ab499c878b09f60c4c0cc83c9044a085c13a8277257600dc2a582c10522168c90c84350271066696e86fd0d260c34028864924b61b1c30586030dca4ab499c878b09f60dfc1b0834b068e08c41b982cf03621bcc0cc82cc8fab370c0aa8f348f174ab437e86e525ba01441bf8693061a167c1a985b306e6089c37944fb88d613ec13285a28e67150427cc72b0b6a13e2379c60b0c2611f22fec6e90dca179c2d1860b0d8d158e13c867489f70dfc116822f068e0b4227cc7330bfa1bca139c3b30045027e13c86750c261b1a028d2dd0dfa1a4c18686c70c5609cc95692dd0dfa1b941bb864b097e0144002829102864f42028c6fd0d26157c2b186030c5609cc95685bf0dca0144264864b25ba027c1608bfd06a60d1c2d18b2908d6118c21a827d04fe00dc09cc01d000d027e37e86930abe18ac13992ad25ba1b941bb8051061a04e400093b3013e0dce3a1877705a1027e31585bf0dfa192c25f809e8273180c2df83770992192c25f830d02720b440db827d0b66485c2d141398ac6180c2df81390b4611ac4cf42738dfa1a4c27d862b0dfa192c25f87f324c904e62cb813907c6158c07d4257a5de19d2028c6fd25e21bf4349831300a21bf4325862b097e095c1e4867484af4b7416083770dfa1a4c325862b061a0d8413993cd097e16fc12b814302722bbc9e7425786ae4f445078001000a267a028d2dd06ee1bf4349864b00a214a4315830d27aa095c2a58353068e0d84139827f073e14a41b9439f8b7e179493943738a96) (ReplayFast.packedGroup 6 0x211427293b327b647b46a992571b294f6e70a92571cb11ca64618caf196231ac61882ab002a1ca2835d035205240cc4618ef7055624a4272906b10894f669ec907920a223bc97853d9818a123c21792690ace4df499e92ad25de4152835c00f1941419e062904d205a230c780906720d628846c7920fa3ee394a833c0c511de1d8499e9067002a159c9078d8ea7ab03147bf93d527af103c4d18b2109ca137c294895f1b254f56062871b93461c6a9e9c00f0ec14f468f68d8ca79f110c3915395891e4e52122c2451251274615189d0a79b159c52a53cb89ca258a9a8c48f0856396c228893126a2365a9e2d0430f5a3be29e1cf8b1f0a061c7bc5071a0f20dbc83853b9a056418c093905c8997123c5aa89fb099610ba2eac2f1062e17529dac1fd102d1dce01e8772a767365c8f68e5a8a0f160c283529b92623c2a6c9cd93253632b23fec20103ce1ff40d453a98dea1ebc5e393aaa7271e349d6536988ee29621fcc44309ca0fe294dd1ed1cad1c6e6548e5323da363a2eac05109ca0fb4221929b03cd0da6151852f0d5e20949c892010f560b7c170836909ca284c99684d312c6175438d4729a6d224a229acf010f5a41aa210c76d128a2dda07fc0190a3603fc29a82c1017a1ca421086c6a7170f240ef537f8a1629549e4854aa6eb031458a536989ca211258ac50926624cf42e58b14a6a34a148fb4ae984062ba431f534d8a5e28029a5cf7b050e4d1e1508b04a68732cc99d8caca6831134034533b891e126297bc56725ed268e22689a2a643112c98447fd853a1ff298bc039148d1e361a8878d05314c261f6842d09ca159c9a952f78a520aba978d071030e40c2977d04f030e40a2970c4e500a103de16789f90a3603da96ed1c50cfe4d32138d26904e14b2e20783eb09ca4b2c0d352d185320a5c3ad83170dda1b52962cb2905311f064d98050805b0b3c4fc8743005a1f024f5cbdf0dde110c4f54b5b96b6241a3e0c01b0a361f0490e40ff817a006429a82c10a36046407f5295802e0af4310402383aa289c01181c48ec34ec43b05293909e24da310c8010c4226b2944c2bf133a1d6c174841d06fa0a62939c52f1049485e80f848f1516408a282c5830a09161e00785930b0e25341fc8367242d253620c894ca4df47dc43281d9001e001c1b081c50616022292fd0170e6e362c8f68ca4885310fc609925e806310a4018455d8aba156401847e9890a120428484fd0fd226da0b8c4b52525019e2e6806702e1122e2f1848a8a9b178c2a6447b88f63892931c48f1419496e6208cf7089a3412457c8af02a1488e1bb83588be317c438548f3840608046e3435f865e23cc1af49118aea15ec81d48f38556410a415c4771581191620c88148053030c05f891109121914305860300521574560882b11e54196832916725a240ba8b3c32b065241d2832d0dd22ce0cbc81f4f7381ca323260cc6db275225d240dc6591036140c9a94c0385120e3c06c4bfd8ac6193a1c4c38926812f6628792289743005462144c3807e310a1cac37d072908ce25c84c30465263e284898f02160fda5cfd219182e2e7c32647c3807e140c5d0850b0f8629849da8c428f8713f428187c3055d2e862cd82af267610ea2a7c4b70a9d20562498814973f0e1c1084b9d812617cc24b4b97980e08cc3394b1f8ab2154c2a54aef854a29c23a6c5810e992b2624185ab07852a46281876507c610fc491800509c52a268a586ef228529fe1e88adc94f7006c5cf4a798bb6136a186ca390d8e0f3c1868ba094731a5c51c869294eb003c95b4a6fa6960612533c0c51831298627e8764948b3ae43328eb694730e0c3844a35918a28c61bf8236945f142426d4a1b8f4e2d5c91149e7897a106a4e5c551261127264da8def040242ca4dac20911aa367a40ec275103926a600a92ce934f004c9674999a6b20d822e5d25d0b961704298498b878e095223ac50308e9261e374810d821a1b8a4abc9b7021a26624a6c41707c525264928503278a2b241fd43738a120dcc34b493b846a463c0fd4195a76214c433581948da300543684491876202e424883c913912496230932085f744f4389913680eb01d417d49238bc617ac21c4913808a4b1220ac3f707fe12dc20a48f988da105c91c48ef8a120142476c4730a06160c4c148eb89ca003c42248e1865e2382472c0490b121102470c5790db1237e14d8377052d235610582031b61234e10489208ecb16343b2446788ce11741f148d19292233e467832f065640e2467d26f2051233622a83e89197082410090c6877b0efc69d83bd1cbd1f2e0e881d306c11486022846315ae305c1ff9295265e1482098c1310a3614d405e82c123da04643e548b985820a62454cdb91b4a080c701489787fa4e4c1fd489386120c3c07e4891818a4c8a447c36104a2010c446c0ab268922062728b2090ff091c19b836090e31c4c32e486d9ae62d046ba486b896a11f22a2c04b100d09c659488308113000401a802f011209c42a246f5818a1bd41c188fe82630b0409840cf800600041a987b1241a167c067814e90d314bc3e2486583ae3c1a0c4d35301861a0c4d6814f0312244a431c04901861b12430c0490b3e054242fc4ed13f50e66179839890b30024967485782da170c282485584164c5a429c29d13962f1a29bc3a50a6d1f8603987e090a3))) (q (ReplayFast.packedGroup 6 0x2e1e71d8e43104a3902387c6e50b821c3a5bfd1cf030e474a5bec2c125161bf43ad4b738cce0a625b7c4ef09da3d3a5b3c6050ac52d8e2cc800500062b1c22087a908c2136c08583fc965f17ac24f48518b3e48344fb885106aa27f42d4809100f6052a2d5c3e907da102c2728564856300542d582b087f300541fc4b2581ca3e4a581c01901764b9a576cfb10db63eb2542c593088126de2768c44819f012406080ce85a70b4c4db485190a24832067c0cf000d21464fe85a910a22c0a4e8cb1706c20944542490b88c62a9460b86df180e192222fc44323dd0ed601f83b5087a11042c9845e876b00fc24a881508be276205bc4cd076a02da475c0bd01c5223e2cc8a548f53116c2e284630b32223c00287e883c7166406281e3267a1ea2447c599267a2c744e5881f8bda26da3d4c6f5165e4b6a3c0c19b129a1772290c045278214823a5d32f00a11c560078b0c8cc31bf416d43f987f2116229ac01507f11166158801508ca01c42d5874087f300fc158922900e2049440f43699abe27c47914365911e094460a4319a3da02f456042e58dfa18ac113c649044e301a0cac195145d0b4e39083c50752242a0b8c1710a7629e20f1c599055e4d4c2a888070002118c491894883931ab427292be827f3dfc394813f039241a40f1901f208203948288003000a1b245be90790f560da493c84e520ee2fd402892f083c7034c82f81c9827e000c00287290d92034c7bf836503c6039416981c91efa0b848228bf52509072607280030e963df4170903517124a145c389ed054207240e5828705120e3c17283190f010b4e394813f06ca001481e82d307f1078e247905b16de2dcc81d9063160a0a844f6828725620a240d4932d03960e3c815831903c60f7c215842f0cc21ea42d787150af910ce18b843286cb3dfc09f800301a64064072901720460b8629793cb0f550b4e5fa8ba8842f146c028413f81a604fc834901f042e40c482f90790a5e32b472b80430e76038c0078f0510b6414210bcb7f1b2627c41008c2702ae07240f381a90722116417a413f8e521b240698f7f042e14d41b2848f05a623ac265813f05c2396c6278a8b164a1eaa170c04317ea4894170413f83c23294726804301c604fa475cca713a2412c007873b1ca10b4e81d8ca3208a2f2472582d320710d9610b8f7f0e52034c3a5848f11d6132c1b29055206a32c472d842b26a2003c8fb844320e6365c1ec8737054641f21b2c4cb091e2a2c3d5840b09ca0d943be844307ee483c81448eb9efe085c24780d30e521d2c815842f0ace4ee4475824520c22a06151873693a3123c50682448e9740ec247842b208a0d942218a8b17924f142058a2b207114d67bf80d320b6123c836852f0f562d54272904d1516102c3a58ca887f3034c82d906d0a5e3dfc24787ab16aa10ac1b284e5209a110c52c8534842f3dfc80d8217202e034c80c90231efe123c90b840b0f5610ac1fc8c9e91d70bc437e92ad07524aec53f83568e533dfc1418729249e0a0c247877d08862c1c0728939250e17743c6c40b15151ca639493ad0f1a010c71647299eee12648188d930e3708043c944999f163dfc0698f811792123c297877d1516110c20584cf09ca0fdc7be43659792123c3be852f1516110c20584cf09ca0fdc02892ee86bf034c7c04335802a11dc1ec4245994e4f4472840d39f163dfc0698f77066a1324122934b1ef60b749188b051f1a123c4f6849906a3071c54042459efe034c7c18f77066a0d947be88c3162a09143948351038e1c6c007884509ca4f6c39d906b040227440f3835f03511c6e6518c6b195e4d0c1f0ca69047a4c721b2c4c927ae3dec5828f8d05420a2498d832b1ef10cd60628f7f01a63e0c7bb833527ae415446193751e1241f465887291442396c007873b20690cd60628f831efe4f5c19a8f7c86a3230c1a88729001e27c4422906b09ca1cec9ed435198d6288c657433581a64dd47bb8f8311860314642800f108a139439493db0e761ff4835424591863c2c83f82ab196623ac4944217993e01a46a98e4681a73dfc38d8d851f06497c10b84c91ef6034c8288cad001e395c918873a81a7132498d81e10d92091409f82e10542034c4f681a9265a0a1c14481cb062e0e3c1b2833503421e1c57683e085c331ac007873b1c2904fe5b38b6320aa3bec15089ed03524cb4143828903960b8409f4245891e230c82a87a11b161e8c21790670ace0a8c122413f86ca04fa10bd3ab0f5e0c049e38001018a0d444dc838324d2070c1b081f5042e4ea43b08f7ca4bf132492f93d726374d1c958525f89922c1c9eb50679186413c8298d958a1a01426c2c4c91b0a405c7238c1d0086001c0078c9e9b0b132480f8e470efa327c60e8d53a3da11346c2471b9efe3ddc6a9871b1b2a419c2648f7b25b2497c9e18f891f16257416e82a3190a273c5828e2d10ca1bb498d92b2a4bf23bc9e150679ef2419c7be925f13a3230c394820113a206a292fc509267a21142b3800f085e123c656520f9c9a414c151925ea0cf40e483388c320861ca45108ef8a0cf40e42848845001e328a6cac4c9209a40b481e88c31e020a8439b8d8f16be483a38dc71b09924f5c207879f16423e142728b0500a22c247c4471b89922d7c38d4d539eee3dfc9ea906727b203148358f7d0ffa1ca64618729001e) (q (ReplayFast.packedGroup 6 0x216442983bf0ee9114e73888691c8d07264ff8fa10392114c29c8f99127e24bc713493f800600142908b0c925f3e3c7ce8003000a049433883f90a5e08d47cd866513121b461048d6c88a7368c4ff84530ad615c43688e17033631b2368c52f08c61b440cd8ab90ace29ac3a58cc48da3118c628800f127d15c609a80451ce515ae86484e9a46e32f2229cda313fe114c85890c321123c4c80d90bb0a5e25bc85f86d104e2368411a83d102aa08240b58539113d114e6d189ff125e32d42298cc3033639b2229c4531982066c73544538a5e4f9426987ab0ace4abc269856708a6066c55c8c6d1866110c575445389a615ac2b886651c2e2bcc57883bf1a7225bc27486db03ce18ec229831f16f5367e739819b199124be85a90b9216619946cf8535807e119400a853500e210fc1c9892e9b3f40647889087046a367c0f08155216e19cc32188a3070205aa85bd0191e22367c0aa83d102d6228c338845b1226399a0e4cfa11b4627fc86090130392389c7c790b70e2623847bb50138d92118c09a800107fe1394864901321a62f0c80f50d3808a1c4c4708e46a02721a480950c9808a399a860d0b1217a422480d908b8e2623820e4ccb52116072485bc869203d0726845852f0e26238477a896f1c8e40840cd91f70391422e85990191cce07348fb89b4a04729ac36d856708862ae47384f1ba04642dc8458f1b0af20cbc26884e5243e48a46d34da3809203045a3d237190d07266618cbd1866330429786650412133c51281c90c7527fe45f87c30bb227fc0f18fa293ff2d1c9f0898f1f3227fc663498f88c64ec43a6898e93ff1b246d182dd198627fc6624da3818a4fa25a3c6c9168e431485d90c90e26368c9e98cc09b47031486386a705ba4fa25a3c6c927ce08d438580c5196a0cbc5a390bd1b423c4c860871302aa0824453922112f12d1e19780c521a607341048da3168e1f3c2b3933c968f368c6d28713168d434e06290cf0cca434c9e98cc6a1a7434c738863b23ee486a65ace5f033632d29f4d20b0d054f9e06293e59c8e066c64f53e389fa04e29f0c463001e23e454883fe826b118c60b868f0b4a182c30687f902694f7e025880f04662a1a4c7c98f1549098e022934f145a1adc13193448f8711943e1922888cf011440a846708794f762728a948dcf22ac26386e6a49730d463787bd194147f61518cfaa31f02ec912518d840607848fb8eb8a0fb0cf40f943b78dae0edc09445d38dda36622d6c2cf2319104e228876c882311341f6842d085616b42e98b810afa1044209924a913b0d544fe85a9180e463c44e86ff20f93c3e0d581f488f313bc5e140df9e1e47f4732407d800a0034052822d17a20f6c03e84790702037c0b751dfa44e477a9edcbd10376087402653d9990e4f646444337a38a0ba419b53d9985e327450b8c96a61335e44128d7e942f109450b8736907b1134984421b801a010c10d80a510794f5e37782a5139d4f5605f922492b3199432e89590c754f4619583291f194f2e4f2859d0d6a22ec3808986a78f02fc91a53c58e262c2a0edc1db24754f0e95b8f86a77329cc7d181571b054ed602a8e10a767478c6dd53ada28637048a091e321194ea63268649045608429cec9e50b3a04229c4c4d70c912c765b18b1ca707299c9c485448e174bd49c1870aa727166c0248806a7130c5c9bac5670f9d4d465018eb4a5270a8439c4c6398ca318c4948c5ca4170a5c46f82db078e0d72409c57b1025464615792930a954636905871783721c5c0dd509fa31a427c8c8875721d54cb658d939ca1a7434c37790c8a5170b9c174864306c241ae1c18bc6973f057c5e882b90f950cde5d2836105720cdc4d649bb8b3a27941a992bd13761baa4efc2a312511be637c932d13bd2e5e15084f512512df60098052929313f44a4407581e601d2548c4fd152125f6141897c964b0f948354ac9817a2df24e4cac907f51f0e00a87c283c307844e449b583c226d2588c4632669172e28485ca901f118c5cf439b85562c42137c26f101d0bce179839a93a3010c4e8481b964a30723d4c4650f511bd637a881a882b116c20a487f849a21fa418cb43172d1e2e3c58fd08c8749a4418411f8c86047a016c02d177d3086231864e8e9b11843a645e7818a308226ac5c50bcd128e26a84a29597170c56548b9817a4a2a3c4c0bd1171032e06480ca87570c5c9004027804e1e241d585faa55315ec954497d854225f2866c0512199214e14c885305354d2e00583baa68f19944515343817e038a97cd1f71859279e4f392f908352cf60618b3ca637029446b83c7079e4d149da88c6a5e336d48f68cd4a5df36b48f68ccca5b72c7c2114b9d87262e7295fc003129530562728c14a57737848f68d02a4bf4b848a35217808248da907cdbf23da337a8bec4e509e201448be4f239e4631ba8e9c0e319c1473e8f68de89713102c5c4507d898e1b92835d38904d213bc8a94bcd828e2f3495c50678082165c0c08148a07b171428f502b8082038a791d1ed1aad35966b2887d1ab13c2e8fb8dae921b0bc448684e69b2714bc7eb4d8599ee480c67e4d53a25e47dc6e0457f991247b46b7454380864e4a254c3ed07d6133c26885d10b5e150c254857e982b33540288cd88ecf014437e87670c91301e37e835513fa03ec37287210dfa018a5c4c4e506cd) (ReplayFast.packedGroup 6 0x24bc1cc804b246e32f46648cc712d315e419687ce925f0e6437d8499008e48dc07f45358a6a399237dc39905f2003c64343998c8a1bec497839909923e3c71384c9183a25a47ca8c871c5e3e640348921088611340fe83db1ad925a60028ac711b23e621ccc3991f251bee3228399125e3e747c98f8f1f46206c37d896190723e5237dc0c3018a40540028fa11f3201a437d87ce925f0e64497864492af427485290a32116405a497cf93124703947cb47a9a73a4f2a322cf9d1f1e0e6432287a91246398c734892d881e234c8f349238f520e6464391ed1f26123c5068d6c9177113403490c2911f138c2708109130e171c45d47a99f2a38bc3228045111e2f5c6439357008a23ac9918fa3055e159c3d48f771dba24760aa832f02510abe9a98b4b055d223e322891d1f22321c8f6804501c64c8c447491d8bb21912486c4e109c603cc28084a291a714cc1f5488f911e0cac3c185670db21c4c7d0488fa04a36a478e83290fdf4ba43c146458c8a3e723bad0c509ca13b486646459f2e19141cc8f930eea2f247d047759f261dd47ca47a99f2a21646b647759c5e011407193051db91b464fb80910d0d1aee59482968d0f0124906859f17c1191666186450d0e132c65e4687873232e2322c3991976314465e8cb9008a19142978cc68c8b32fc48e80690886144652b840887df00049bc8a6f01350e661cc8f9c81030e6485a8081215a0fbc288901f0aee003c4a54511a42e39b21f7ccc307330e642478c8707de1444007842b23ce110c2b382af07f615c629489608a2314447c844a3894614ec2f781488a6b4c0473945119f1e0fbc04083990a22034c64384c90a6a2e0c04789a51f3d023e007848f011e1c8a29ad23727623e7c4d2861d1db914461f78c8714ea38ba1f7c3ef1f2d05de007817700a10fbe1cc8c87001e0b847d0439981023e520bbc3d9121a0fbc7818ad881ff32f46649301197502067ce80ff0102118c1cc8535182e15c4563851102ee48da2b8c93f0ad748dc65b4535808a39821ccc081073214d42acc463158e2a5454880010c0a252229ad3e10a6a14464c78463154a305c4078177046629841fb86bb09bd0e66040893f196a020449f8463073248342b58bd5127e15642888c328ab3118c007819b0eea0ffa288c5110a6b01146284511a782305c2b38c6d193e0ca490f43998732020449f80ff0ad6144449f800f03364b9c7378e470ae20ca42bc8b0e8a233324195851100321484628451191360a221ccc08108c60e6497d862b0466158a1ccc081127e15ac0408463093624fc1cc800f246e4b9c2b890d31e350e660408cc9198e0cac8098049125e1f3a040c0811f350cc6022881508810c8628785150d522054542408186423e3c040833107322f6491484e50a2a144423287ef09a11446733881500e10e66288853507321564104838d12420c5c7cc80450cca1b6c31d84430dda48344ec80fb0f02327a2acc0451b4e14bc3d584d309ca30cc2b3800f0c8914d64b4811d0a6914467d1832b071a35b2198d3b10a1248a44968509245227fc1988da911a64092198c5090656220c2b3819486433e6c2ac8f8f01020c84198868708ca1442343c331073201148c78f770da2248229ad019136a24821ccce69077a1b6c4908443241a391a198c399007e3e7c198803f1ce60cac4598e670af2463c723439995e60e640228331a31e3e8c19583311166406c2bc90b0873339cc19583bd03cd0c862ac8f8f0102223c29a89230f520c84194896907323c4c0c889571de90e661528a6912de13c43d6852b0d0e0e6490d902292d340644da90b112af47a49064923a17e369410486db1242110c9069020911f03fc16b85591f1e020444780151f3e3e8c19591fb1c2e3c442b78aa1247d223e11a8af312461ea40078ad10656430c78e8da90cca0a9410489688ab33e3c0408559003202fc2b780bf111e39cc19581e713520ef22accf8f010215648638f15054a2694144901d06562fe48654923998a1ea41958cc88f5347ec0c881e68ab33e3c04087a9007e119456385591cde39cc19591fb1c2d156600a84650ade05dc2ee8475245210ec2ac88148f533e3c04087a91e263c640c8866512422bac77a8bf91e391ea63d48b6301862bcc52791fa8f532c0c58e859916621ea4281892312ad2c0e57991fb06560ca48128049246e3322579cda521aa2bc6104820c8c8b0ffc1fe844108c21912496cb630d89020607f892d0101144603887410b261442496c01901923984496856e810303fc04048e38a5e1092040cf0d2106424c04088e308ca0054914872309ca423c3d5909691c7420c84990911b360824471909915e2423c84b87ab0db613942218e61196e161c55c48e3a106366c1048e61196e07340229249246d020684890950102366c1048e61196e011491b8e2712de14bc8114081807e11940409099158e1d04471908e81030054232803f2122199457581fd010239842b783db01521774211855924512bc65b193231cc12bae377863a8663011419588b30dde159c198863894d7012460b880f0b1208cc418856307a21c1c61049ff8186166c99e492f8ace305a229d23718a10726905829a81ff0a0c4ff81c9017a00642b78e69160603fc05e80190ade399c229846314b21dd627287ab1ce1114e73384531cbe39c46cf8c511cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aae16e82eb15560c1c51c4b47808a11042b38a6e965301145948495102a24949664b29808a0bfc492843c961f4534898914f1607292c6e14a4f8802293c7eb4af785423baa579c52f14492b4e8a6806922612aae143828b12fa0cac5244a9587d61eac2078d1c950b01a454e83ec8bd3183448780b9012d05ce0228441087a16fc2d285e902e527fe0348ded13fe4412537cc9b191632746448a6186561f3a52bcb61115617341c283d115ba1212527c4d109de3bc24bdc09315a602e44bd81c493ff181c7f549cd97c210fa4dac359179925865a68a8b194d15a678080691df505ce0228605092a15a20a3c1732446051a497d33f26a5198618481df0a3a0b6c13e84e687074af41a987b105ce26e41c186609247030497348bb8086093c0fb81a106962cf456383d3268922d6991882116c521462218ab88fdf118c1ec478189e2245a350c00f10cd150e02386fa8a4b119403883c3072616242ca8781093d0d3e37686d281ff17942d0408f808e093c0d083f902c2124c05985ff158a305c42840579f3a00ae06f8021018a0e64292802b084e037c7d18057010720e406940578732009c010402b8056399406f8021073215145338567062e39cc3e78e708057037c01080c5073203fc7ca40219f3a037c1cc802b0042015c59e80831f32103c6438e2f0342093c5c087e51ad9020e4968f9880af008401580df00ae3e647ca840f000a2b1c22183e880af008406f839916923e52010c0df0042030c02b8427093220e47d140579c5e037c010802b0732093c02b8a0f0a6a3e5202bc0c30992093c00283e5034207dc58d881b03fa0d6c1d385ff013a2e0c3508d6c8043015c010802b07320d3c2478a0d1a71015e02b80211cc1015e010808f00ae0e640418e6480af023c0108e731cca037c1cc804b18a2001c0718057009634e49558e47065a1fba10fc5670f05015e025821f00ae166c51e8c1116c205245f1849e811f00841cc808f069f1dcc628408f805600847358d3908aa0d3a010c02b073200840478543049e283c6cd93412121150e4b29092811f0e642a18021084e010c01580df049e06845078b1b062e22d441c80d30692023c1cc8043000e093c01583e5003a076498f48b5917636a22a1c39901be008424784270056321c8f685430f9a034c428c24f008620249964543a1961e7c86140218732010c010808f81c6321a010c08f0732010c01583e501be093c39d81a1141e2c6c00e8f950e76010c3c185d9158a0d6c2ff80210d19023e01580df073214d48558cbb215247b45258d9c80573e4c015839901be150c7178043167a136406984c9168e02fc6438fa11706093c0d08f9916361f940b583651ada023c5918301060e05547cf939f0d5e22d22a1c39901be3e5426ccb4909b22d8a20ac98f082900ae2a1802b1f25114e2c884968057123c21380df073200ac22980d30f9a39ca229c0c3008e114a015c39910a2010c247824f03422c6c1ad83c707921a341d381df0bfe003c0158aaa90a3037c53a8c86901306841a48043049e07dc1eb827526ca07123bac04b2449150e2a187751f291a3e4c7868e8eeb0e6406f8f93131e4f7a2a1c5431c5d17ee00a8808882b14240ca85fb0e9a0d9c20a858d07c6157c51c46fb8186166c02b8c13093e17ac27144358006142439181950e9a0d9c20a84350b1a253424845fb8a124cf4998874d0b1a14ec2b5c5551471150e1cc80df0a6a426c857854312c2034a2a1c0df14ea32ea29ac0430342093c9a78b1b0bb20d6c1e383c90d1a0e9c0ef823b04c702942ff40df81be433c2a180df216a14d48568263217a1eac3cf87748a87037c85a8535215a4d34868453581be433c06f8263216a0e64072804b0f56330c27780e31e2d037e131892301bd14962a18e2e89d315e43e740ff80964d642b7824f0efe4d3c2fd8b1b268a124c13b806d01724d6c1b040df81be399c06f8263073203fc1318e65179239c21a7c0691cd10b8e1e1860f18262e6424f40ff8096314498280e31c2d037e7cb82e301be0e6412789fd09d1037e1718263073203fc98284cb01bd0b8e7d0839904c61dfc7cc8487081e2a2a131c2631f390b5e001895284c70b5c1718f931c4e4924527834f127e38bc1cc882104c50d3e847834f211a123c3cb9248869f24fc7308821108e0e62171cf9305ae0e64171834f211e150c733434f85c60e641a78c1b0a4a13a65278498869f0b5c7308399008615aa171c2e31cce0e6402184e885c71bec29a839884c70684127834f04c50b5e7c9892f10a23e5c1cc89b513fe3e542478a4f07320a0c91f84991f4203241aa8c070a5e14e49cf82d7139a068417149ff949e12647cd8f9513fa123c11e928f1f3126d64ff89b5183927fe0018fa308423e52428c9ff125d1ade410861b90a20014127934f0d6e2c6c04980970476125430d83ad038927fe717839913b324fc4108847800a093c0d086b70126211c09d83a715ed26a602392368d1f2a94347880f0466127a45bc5e5116e1692497cf93073224bc4d484e90086399a4d4c9a913b212644ff804309324c0c7324a4fa6063e524ffd237260632ea4ecc04706aa48dc0d08c509353012c91b8cbd198e14bc628824f269e32fc0fe88030096305c1e191e9198124be7c98399125e26a429a89b5a17220e4853453581fe003c39d85349353) (q (ReplayFast.packedGroup 6 0x34342bc832f0f9e341a4bcc797091e33a24b0c4991959249e7d48fb726023ec22afcfcd1fd24e8c5904149803e05242af8fdb008248dc7f68fcd091e2834472d1ed1aed23867f98fbd25923b9a2afc14919210bf67a292c92261052600f804105fa48dc2af81490e69157e7728fe525fa3f2a0a4d30102910bf64708c9d0abe0bf2470c01f191d21268dc918125fa3d42401cdeb1bd210946f24735a016132c7ec45cd814a002446b4569814a0024017411b823644ba2afc48f192d046e8a492fd1e65032e83a929b208d007e00f80570196046c82f910923920734689820110b237c208dc0cb00ae007c08d9063221a47340e68d17040221646fa411b8196046c7d54173a3c604d66d891ed19a1046e08d80cb00ae007c09a80451fe605cc8f681cf13e6159c24387cf065e258482541738e2605cc19781cd0f9e08042b38ded124e374a0b9d05b1dfe3634825839b04021cdc83081e7053a4b444244135826a05cc8f68ca7039a0bee1018d1082e707840e6905b1b1a41748f1904a826b462c8de91c323c637dc8f68d188237032c02b801f008a066c09a8cd123ee235468c81cd194d032e02b801f0196046c2e682fa8237046c0658057003e05cc17dc55f05f615a48f68cfd190213bc54a45698ad227ec2778d67274e3dd22b4cddb274e468217dd06d20aa299478441738a5e007c0b982fb10d21cd217dc52f1dee216c81441738a5e05cc40181ce82e7007c02b804502e614bc3d584d30ace10fc22182fb0ad221a47a080551ad10bee27788d112da0bea08dc0cb00ae007c08d85cd20f244948f089c523b117362e687ab09de467443490508b9b3dbc4348f048abf3cb488b8a6521e5046e08d91ed01960d6223cccf71a36299463d411b8196015c00f811b08f21ab41bb9117276643ca23cc6ad0b9a11e410181cd0abd17368368d9723c641522afd081276a45ca08dc0cb00ae007c022811b02e7173402b411b8a5e1eac26984e50ace304c21f842908861214305811b13a64cdc34c411b8a5e134c08d820315d206a436d915f05423d8a08dc5ab20ca0232065c01f008a04d40cd91f700ae007c0658d2119ae32b469688550399032e0cd8c9b003e47dc0cd80cb00ae14bc0b984871516102c3d584d309ca0fdc22188e111ca310450b8d26819708d402b804502e61254249855f0d5a032c81a90e31e5a4a4c89640cb840606a414e88990d521a5c34c811b0dda173c31d80cb0cca3d822afc0570a5e157c2698567087e110c47088e584062ba436d8d1e91c332844348cdc91ab463446a91068f2745b48b58869208111e6796912d08f243ca17dd039227a0bec47046ada0e6381488f93a723b9157e29785ab0abe40bc86e8969224116ae6c88dc712d2381a2afc05704020b6411a906512e64bd44bc87131a4d05862b3843e803f007c02b81610abe16ac7f68fcd1fd23eac7f98ff116421c4c9d18c9125a2216414e87371aed16ae0b0855f0292007c2b7805702c2157c2d588590d591cd6797885b21e91ab62e68fd70e6a3bc22e6c52f0b9a216c6a88ef3142e3b7a2e6cd731fb2285c7d345ab803a073c2b38c6909a213bc2cacd9309a5157e02291f7242e118c5358b291556102c6488aa5090e2a2c64d416182c2157c7f68057192221647f58fcd1aee478c7f4455f82c2052402b8161003e0d6442c85950abe3f5c8018ffb121236022cacee91aa23bac8f18ee28abf1eac2778fd11f4e0dde101879286b331a464d87ab09de32320b0d2171922485c64b921723ee015c00f816106b214bc9ec43599de2400c7da89332019058690b91f71652182c2878a390d5a32745798c9a829340242e68fd2828f0644793820b1aad02462978c9a803f024400f81470292159c5278fec829301140e781610881051e02291f7242e118c5528a6b16524cbc555855f028d024602b814923da02420a4c01f00ae16ac1ac859502920ddc2e6c7ab09de3bb22d5c01f00ae47dc90b8ce91ffe21540d482a118f916568b08dc9226e24248ad4377a33a43bc3ab919286b3454488491bf0eae47220a4d12523b21d5c8f04091991232546458077926231a200fc01f23ee47b403b8567149e324203bd1ed008a15bc220843f00ee053c0a4817f01220d641e883cf05d60da60ef81c4832704dc11881d7006d051e34b936f05a20f1c1808309168e26d200fc1470336064c00f81610ace293c7de8fab1fe229847f94161892601144e6843f02fe295c0a7835906fa0de453f401f8326051c0158595008a10f4221819b0a720ddc569801f02c2071c0e2823d1aee055c7d5416193da0da200fc045087a110c0cd856f05ba070c14381610136025c14e82a102fe007c9b38f45060e16aa1bbc4410ace293a0c9c14703362394249802b008a064c242843f0ace293c7f58b0f11aa06a41508ee6832701142c487f9139a10fc214817f012217340a7835906ee1a641e782eb038a071c0d3819317d6266a472c045088210f45378567088602b404b823d0056293c7f58ad313fe235436d909e8b2b011447284410b2a119a537c8e5090a10f20a3c56f008a0074594860b0c0629bc2318aa514d64cbc1fb8acf0d2e4dbc16883c706020c240a38b4781220712555c50f07ed29be2b7801d1652182c0158045168e29bc2b38c2f139a10fc645817f01220fd455581c5038e27c45f589ed1e4d) (ReplayFast.packedGroup 6 0x148411a814901ba037c23f832b05b214e41998973040638042d58e04866714bc6c0414981ba037c00f80e5029223440468ddc8293037416c80df003e000c29082350006052482388f322e6373c297927d1336133a0a4c5391b06080480893d10a5e25ca06ec01f01be039400280dd01e605247d38539000614847da8d6f1f621c4c11a852f131a082c7d74149803e037406f80e5029235cc072847f1f710bd61508ee28293007c00280f301ba037c0018521046a052419982f51b9a1d5c70242f58a7214bc38982f4866737243ab8e0085eb263412dc2031af505260a4811d250e1d5c8014149840214e4297898d0e263f0c3ab8ffe81e717c40ff870c81bb3edc00f80df01ca3f6405d811d000614846c18201200a296c61381a903ce0794928836304b60e4417a8787066624c4779401f81e6007c2d180dc803f03cc0a4840713fe037c00f80d111273fcc7d593a71bbe20e46f84849a2a220e489f44078292007c2b7800b192105260a480f3080e007c06f88cb12ae168c43488af01a221220a4c0f301ba052406f840701e6007c465895710d2224c88084cb2249224e068886911262e3402a8de892af3dfc24c934d20f1232e0a4840701e6168446584cb1fcd232e5c691b6880f03cc00f856f0022002c20385a301be232c4ab8ca10e3630c2465c56f00163272203c56f003e002c00880f3149e037c20388cb12af255c4348cda92af0cbc434808d188d232e6508ca3186211fe195808c880f33746598cef18922adc0464149829203cc00f840701be232c23f492790d23f92465c8cb1296168c49393171091249e49390e692974604981919c9197168c8fb84bb109221a4457d1012602449225dcfe70aee1ed44e6447f89323e1a203c1490b4603cc00f856f008a291c00c800b19fe101c6528ccd0af20cbc0468dd70f9e376a203c01f0ade006423f9084829303cc06e801f01e6015c25d80d1029222bc4e9840721be4c0486c4407880e232a493d30121dd232e87e8969220122be42485e891270cbc2bc8893274e4c046e44893a2921f3c8a24849971a0cbc0468d748bd33dfc24c90510aea00644a54149803e0524021922501c633fa0a4c01f01e612ec2f48149206d17a600f80f300ae12ec06885a10bd220268a5930322d917a62d08329011a38349818dea8b43126483d44bb8ade00640058c8c88ff03cc00f856f0032255c85042759f9604be9808fd281e7037c00f80f30082038c3de802719121c6c61740fd8082038c64e40f384ea010400f80e30f7a463c12780f301be068440481f71636054418b8349025e07f41b080fd09ca06940e381c505ba0a2c0b3913084eb03cc00f804101c6338c07980df003e010407187bd193a3eac195808d1aed03ce00f804101c603ca0b3cb2119c9059689e9301225d03ce6458041003e038c00f80f30e76004412780410342202458d834906c2054409780fd09ca059207ec893038a113c18280fc82cb1eac64d4151849e06bc2ff84bb12f503ce020801f01c603ca07fc90f01fd03ce0798849003e01043de81650b42243c0ff8151121e17a404b83d704f60bac0e241658bca0bfa079c01f0082038c00f87bd003e037c42480f302a308f49dc892681e703cc16e81c5038e249c4f88c2e81e701048c7800702a205fc0c0895d05160a1c18b829d029e059c0b280f3115e0f5c17581c5038e09f413a827b034a025c24b847f0c2619344938c2f061a232a457c36106d21a5c64c436986220c1c0e24151808222bc0a883c707920e8c12983689093007c020918f01c601e421f8443191a01a46494091a3ae467c7079129159a476a03cc5670122134a00fc01f00f2168e021824f004e06840fb8b1b06864d1413b836105ce2c8c2d181c480f3007c03c80dd8e76010c12780dd0341023e4da8f7e80f301e4773801f01be01e4021824f03ee07f412f8fbc80f32124776801f01be212403c8a5700863f842ba8bf5080245aa03cc73b0086093c516808f00f22c6c4048349003a0d8459182dd10ba3f0a424c01f10923bcc530857503420c5c3e78ef094c3007c4248ef31dca1cec021824f145a023c03c8b1b10120c5c1a4801d06c22c8c16e828b11c63cfa52bd00b1093007c424802b149e12645c68a4f0932295c2bc804303422fd418b87cf2291295e0218bf52295293e021824f0ade28b406ecb1b06b60f1c1e4868d074e0372424ca4f109215d400f802b0086068418b8bf50f9e3f1a527c01f1092293c0158043049e068458d880906920d8452b8b2305ba238c7f24a5797ea3382527c02b003e010c127856f145a023c03c8b1b10120d2400e836116460b745fa88e3246644ea424c02b003e010c5fa8fc880f3093c9a78a2d00da01e42ff81410785023e0cd808e880f101c3e64149971a440a00fc149003e21244ff8a4f21ee443c41c9108949f007c0a4884913fe037c7ed8a4f1fe647b452b92a9274e37d252bd3a71be1293e68c8d172552344a4ffc49920bd21260a4801f1092274c4ff87b5224a4c0489649ffa20221a488149d3893240c24b0d35d0131212600f814901be258442489b50f6a274c98093a723da382a4e9c577139b479c8f049b5893241e49a6907a90933dfc42491b9274e473a424c8691ea221248fb800f1bd61eac100899b89ca07c48f74961933625843da8d31260234aa4cdcf7f1a16))) (q (ReplayFast.packedGroup 6 0x14bc36d84d30886159c55c41438ade050c0058cf70293080c01281a9062e0a1421b8cfc82873b8c09dc2a1126206a41008dd4810b3cc43f88dbe8103335403c8455186901e60348cd280b301642b78019008a48dc04091f7003e01e409d874b010904ee66588f3034a079c0f28ced025f071c18b823d0a5e21da03cc56f003247dc0229237025e01e460b412f825e3354194802b8f3a00aa097c9af19b626bc29784d30ace30d46378ab90416117a042cceb18e213c415587ad240a373202cc56f0032011491b808123ee01646518085182e159c047c4011961021625381a9054231aa02cc56f0032011491b808123ee007c2cf86870da2131c37583171916167c60b802b8c6a25b40a3401f80b2023c00f812f0056093c00281a1010a07da097c059003e04bc09d915710922c1a09dc08f01be28fc00f412f811e016406f824f003e0014516934f163607f4097811d028504be583824f269e07f451683170c69023e02c8fab00b2007c04780c10292007c02c80df025e0a0c9228283160e0cbc4e28ff11fd6089c3e7408f80b2037c00f808f02ca27fc7f98fdb10723fb2047c01f00b2037c0ef8ff3011e03247de832b25423fb4389813b0db2159c0e7808d15f1023e00f805901be077c7f9808f207645441979155004a1f3c8a782278ace02340e78afe811f016404781df1fe6016406f8227003e016406f832b051629cc16e823d038a0bf439c9293038e3d5c9658bda844f0cac4b68efe83bf016406f801f02cb02ec470402b805642d2097c0591fe5023e02c8fab00b204bc00f808f018205264ff8ff30506491492192a91fe104be04780591f56007c02c80030a42037c7f9812f138a3faa097c01f00b203047c0408f80b2007c047812f13fe037c0a4884922ad052606388931f563fcc7f683291072480401291a5235211dc24d412f811e016400f80030a42037c09790db2076455c4e2914e825f3fcc0978fea82773e044d78fea811f01647de801f00b2023c7f98fab065602ec4b68ee6825f1d5c7d5408f803e047402c8c1c80e700ac8504059803e039402c807304ea3f62039c01f00b201cc060808f025e15e495f8926825f007c02c80731fce030416b85a080e7016400f80e5029205940a4805900e6007c072812f0276007a039c14900e6016400f80e51296039485280050b4202ec5fa8f488293016400f814903be201440492bf10d245220efc149003e077c2bc92bf0292077c02c8fe112d23f920efc0590976052606f807300b2007c0a481df24ee007a0a4c149042a00142d080bb17ea3bca0a4c00517ea2e2a039c05900e6015c00f80e51f4e007c0a480e5044e05960b29136844f03945c6918122f625a48bf4149803e039449c801f01ca04ec39a832b029225b4771413b81ca3f2a039c13b00e6016400f8fa9042b000c210413b80e6016409d87c50a5e043a09dc07300b2037c00f813b03bf4934980924e8293039405d85e88277016400f813b019202ec24c92788277016400f832b000604ec0a4896d16ee00942728aa7123d052614482a1011a28ea09dc32b12da3b92039cfb700b2037c00f84bb1f92168405d80730b4202ec77982a11262401464e8477242501ce6c193a51de5016600f807301be01641278a2d269e021614981fd09d5016600f807301be01641b18149018202f414180e500060014042813b039e11ac62180a5191904ee072813b1f4d052606080e5029241446eb93a721dd052614180e5010a15e4045832f0f9e3f5a09dc0e5065e03760128fd0810b039449c4059803e000c290805900e62084042409d8af20cbc3e780252005021606f80851f6203047c389c51ffd021614180df010a49c44348fb4810b03040428579065e1f3c01286ac810b03041418d6b250e1cdc046852f1286109202cc01f00e6016406f922908ca000c29080c105063edc93e90051266403c64e85150631016600f80030a4201cc05e80df05063edc802820324ee360c93e89f102aa32740f281c700b208f40e2809d120501ce00f80df010a03740a480e500e644ec434893880e701cc423824f269e07f451680051636039409d814390e60d6a09dc0052546093c9a78a2d062e2c6c09d8143069205441e183612402191c59193251fa901ce127800516364d3c516821500e60d6c1e3868d074e098c0ef4073849e4d3c516813b028617fc03983c28293021406e8363003d03764ec801e810b007c0428149011703947d3408581ba037c00f80e50722052404288d1011640e489b85790f9e44ea045c0e50116073c4f9846b092a169423485c1044d022e012904f232625a48ca408581ca047449c832b000600143ab8407039e27cc2358133010a01fc0fe808b0c69101e08e878a8723007c0a4836381ca3f620a4c01f1042037600f80e501ba05247db836321de435c814896921e50d8e00f80df02923edc06e80030a420d8c86e90271b56082c2bc84d113364a9a1b1c1491f6e03741b18d871b6e25a46dd436381be007c0a48fb70006148406e8363206221a4892436386c640bc4b4911e86c7082c0d482a1179625a47da414981ba037c00f80e502920d8c1c89039274e36fa1c8c0e5119e02346c58ddb12d2375a1b1c14901ba037c00f80030a420d8c4798793072240fc83284e922c90e4652d81c7039a0794822823d263a238a1b1c01f0006) (q (ReplayFast.packedGroup 6 0x4be01580df0236016400f90d906c6451c097912f09da2c848a0412fa3ee37048a4820113e20794097808c86c7007c02884e50f56452208dc02b003e016408d836302c50e468f390de86c700ac00f805902360d8c86f90dd091e1e8c6d591ed19950d8e08d8319064a45841b7916a864b0c9489a8bc922c90c9690181cb92ca44ea08dd08d21b245148a182030236451c8a086650c76072c42f8d5283971cdc340867d099e1014313411ba11a43648a191450d9219e408d813f04062ee45db8025064a0c7c0f2823f2282199436d863b0b721bdc3ed83df03964edc4f88d528237010418c91d302350c6690b8c8a8103014427286fd09a20fb42b3844324ca18ac5b3864880570164040802b003e058e5c6813e80570104040802b003e058c17e831909ca1d7402880e306c50c663d590f31642445a17ed2171911058e02080810056037c00f816306320e4407191ed05fa159c0428317011a3554144439182c60d8e1b1885f19190d8e67d84cb1a510c6602091f7242e463c0ef8201185a31143d68c4685fb10048f391df2335058e00f805109ca09e426784d10ace499460786010c06419c18b851f02c6023419942798dfa014402091f7000e0fd403a862b25f6419c13c823124ca0f141a0888885f72c84646408180b202047d442f5880248043e39390850b14bc3d587fb25c243fa0b3d217199d020602c802b01be007c040813f02ce0a1419491ed011a098c2ea8dd0850b0ca49008d090baa33c20b3c01f027e0ca48fb816702ee098e900808d1bcd059e194808d1875020601580df00b2007c364811d0082059c04080e304c613940288b6f22fa3d0a040c11d0d92098c272805119e213b40408b6f0f7a379a131c7ab17ce2fa4254917e82cf01048fb9217231e059c02881df040237a46ae87ad1bcd059e27289008277446c8f9842d21de11448fb8db6805700ac02c801f027623ec09f413b805601640b38fa923da485c09d911b1b6e43bc3d18403170104ee247813a82cf00ac644413b9f5e1e8c6b7402b80b2037c00f802b027e26bc5c68091924208049c291ed1a0900ae02c80df005647b490b801f02ce04ec04891d91c0a498c8ca4091a42e02442b391e723e6466a09dd217003e049c09d8b7f1c024d048c9413ba42e2f2409d902b1e8d059e90b8167236a46c48d78de922fe080c8f241678a5e10042b380911bc61cdc0468285086502460208025062e038c042402b80b2007c01591f7191e02446958d2512ca3232048c12719ee132c690402b81be059c64d801f024e00ac68d8c41268233da015c01f0082463c0488567010a0c5c015416780b2323a048c127085e123c69040858082053c37392b880b3007c02c80df010a436c0b3914d0ade098c8988b2101220b960058ce284c715bc3a59153039f00648fb8f351442370a0b3d14f229a338c0cd91ed160644c2042c56f00b2037c00f808502ce073c068800b0526334468a82a304c50a4e02885130a32119c13ac5930661098e0d482011879073e0428fab003e073c42c921113e611ac17281df03fa089e971864d0b9e099c04341df913206a20e7c01f008a05ce0b982011ba6357c6f6840f07d62c2427280511be505ce0d2825f02e506963ca92c082e7357c7ab873682cf01642b780df010a011400c91f7246e334400f874b01be050e63b8c3d14423452047cc210ac64862042c56f011e002c06880851a2233cc6898c3d23c6343a047c085011e4424874910702e64412047c07723da023c06a8f551abe2b347a940d5854224c4408408fa30624c47a2407785f601da042c56f008a00648fb923700f3235403bc25f18ed016600f805901be01dc2b78079010a023c005816709ca13b40288cea811f0244590808e812313940288b24810b011486b8cdf241e47b4005873725d6021203cc56f00f202440058c8a8123024442c816709de31c2048c08f164213bc6ac8a4b1e71023e9828f3680f315bc89b90d7226644d41018a5b0cca06a40e3863b19be483c14e86ed23da002c3038085047a1d6c0e2407781be01642b7801f011e01dc048801100f10246317809101aa002c66d852f0f561fec60a40d58eba1eac2678f2d0a560a8442e8c0301a9024603c800b03be02044db8a948103080404681a910be0c5c14284371a5d01e60228149150a110c55c8567244e2fbc269852f1ee101de2b780810022216403b8091088601e2048cab90ace2fbc637407780ee11e2040c56f003e02440a1800b0101050e0a18db314ca355a0a1d3051e4e3ca48f18f24812315bc0a1800b034a02440e78dfd143a383a048c201012202320d2c1a5188e073e29784d3192e310461f85670406214436d41a5840202340d489fb062e0a1414e84e5086e1a642e98d2482870694100808d028602460d4885f062e0a1421b8090834b069470289311acd06963d584ef1aa1050e100808d035227ec9828317050a0a7427284370d32174c7b4408f81be016400f8143034a013c42c9211039e27cc235856705ca4bbc0478329240233ea0d2c01f02863e9c2b781a50016077c61c820123fa06a20efc05109ca144c28c84d10ace0cc20d2c045029206941008ddb1ab61eb46ec41a585ea06a20a4c05109ca1fe428f84d10c06159c93241438ade050c027801110b211e40a492ee8287050c6d690ed21de43cc875820b02cb) (ReplayFast.packedGroup 6 0xddc09a8143027d04d695e835305ba1aac3888b7282630354297837720021fec64a819b1fa101de015805700ee035400f827106ee14bc1eb8131026a1ec40d24135853a0b040d381a908f2071c10085cd1af504c68fb8131026a069639481438f223f7a09ac7b106a6485c14e8085035234142b3820123ce380206ac3772005033610186da80ef007c0158271008a033c125926900ae4d140558377192900ae09a8fbd026a00ac06f8fab00ee0d8c06a8ff1160a0a8414382dd0fea2d7c64892b3139e21940fe86ed15b901de03b801f019a0474194814302c60a2415085d517b9058e10b80c6828726bc8d291bf091e10ac2218d11124207f41ed81e0819b007c4ff814300a213940668c0b16422d7a066c0510006001419a83d90a1e145423683e3019a05240c08341012a04dc13384e68287073c0a18bab030e2daa03bc07706c6058a0b9d2011fdd058e001801f01aa14840b191cb1eb2418c51092111be9058e06a8005160a03240b9921120c2416c5cb904a81ab050c5824077803e000c00280d500ee0ca44d7896d16f1035629082930dfa06940b981fd25c501de0b181c7160a032406a8077076a24ac2b08488839f3d6449891c082c7050c52d8b6a828724c45b241358056007c09a80df0286073c0b18278839f43740e78279a1b22e3493842418302125a0e7c0e521ae000c4108dab21c6082c3d592a7133649c20abc6650c75050e09a80df005603940a18fb9003e058c0ab816305ae452493387ab09e2497a0b1c0e5127e44ec3d584e520b201443d69138828704d406f802b01ca007c0a18163226e0c948974163805604d406f8143003e058c0e79009260645220e7c0030f5613941b383ff05ae102c221914522862a2c10188f482c73eec9299203250d050e072801f028644d4445913a8287007c41082350006058c94b87ab09ca050c64541639042058c08e88f300060014064816d201245946e6893302aa45bc8ae81250cca0c8433888a315aa0ffa0b6c11d0006001429787ab09ca0d9c1ff81e709a619ac230812302da227a0b1c003249e494c77e8b5109ca13c41b383ff1f8a102c22181a3163104d609a802b02c603940e78fa6847f0b5c7d441cf80063ea40b2cfb105c23ed20b1c02b026a01e603c808a82870ffc2c3884308c20cc203cc0051f6a1eac5c48078826b04d401580df0286059400f816301ca04fc7eb80bb02ef14bc26784e500a24e8a0b2c01f02ae058e1948b8d24023f943e08fe282af058c0ab81652012401c3d6927882cb000c170877d250a40342218a2112de13c4370833282af01440ab84e5066a1eac6c041639fca2e2c3d587ad09ca01447f1414980a21bf407d86a8828704d401580df01ca007c0a18149171a1fca0a4c13f0f1602ec4988ee2828704d401580df02862e344d78fde8287000c0a1893120063f7c1708ffe8287000c5c5928505c249e209ac02b003e037c09a801f127e050c0728149065248047ea414981ca3f5c7ea87ad05ea1abc5d44143927e00141498148826b04d40728fd101ca080c4d789311fae49e40b28ba8826b208409a814302c60ca4490808d240222a20b1d003123e1eb49d28e028287080c4d78931245e490209ac003000a0494190836726721bb400183ff0886102c002882d200601e6200805995062a2a015c02b01be016403c813521b644fc8a881432262498c6e191ed19c5050e89f9151091e45545de8bbb003e47dc6e1820102ae454c0e78a2123ce10ac39b80071e6a16bc221844905520a9c0208a2b03ca04fc2058241047e15cc4af852d094104d601580590286442487b816321d2498c09a41638056050c886805921ee4424247801f00f2037c364816322160a8c8f3842b088606a40fe864f0c9a1bb4331895d2722273c32d86b105e5058e8fb801f04f205dc6684143805601e406f8059003e058c0a1831908660f7c6bb8403080e0f9c8f68d1287cf047436491e70efa16bc22283e712be15042e8857d0ef647b455d8abd0e6110ce10081a905462cdc93191868633050c01580df00f2007c02884e502ae0c642018407964247b46874403a3da33ca18ccdd3164237b20abc6fd011a27c40ab8317038e08f44dc81c48287016401580df00f2007c18c814307bf04fc1b1c87d1fdd050e8fb8041242e463c0a14319a3ee007c13c813f02ee0ca40468c3c82c7007c0b19175063246a415187371bbe47b4680431980a2139459091a282c747dc6ef8163150246a20b1d1f71bbe080400f827902c501e601580df00b20f7c18c807906c6442488390f721d2442c3dd9263242a03446d8436386c646948d48203245d0f7e8a8913f229e123c3d18dc323ee44c4225806922990c6601580df00b201e418c910721ee43a43cf910486330c641b1c01f06c647048e3896523110d8e09391bf2306498c6f791ed1a210c6633c801f0d92469c8d591a522ea080c49881a9053e468c332840f164218ec31386b314b901e68fb80792212441c87b812f1b6101e68fb88d5003e01e40b1c921027d04be24787a280f347dc90b8041231e01e208dd12f229247ac8a3402b805604bc08d805902c60d8c18c916b226e47ac8b4431989963ee20b1c059005604bc00f831902c50d8e1b183de87eb4c0c89b43df803e014427283df0f562c848ae43df8f5644ea1b1c01f23ee09e40bb8979027d)))) (q (q (ReplayFast.packedGroup 6 0x334671802b026a037a066c7e5019a08ea02cc02b01aa037c00f824f008649540fb81fd03420d2c4fe8b1b0e76033c50789d100b20da4087811b22aa45348a986af05ca04c6898903b02d62c9429187d511cd046e0d0831702e5043e91b922503bd035600f802b049e010c92a81a106960c5c4fe810f13a20da408d813101ca035489d90a32402467c0f080c681ab04c408d802b049e043c02192a3003e06844fe890b01a904de127801f008649544fe81628263046c015810f003e093c021925500b207dc0fe81a1062e015c7e3920104be34bc0718f7080b301640b6411b8056093c00f810f008649544fe811b01ca04c409f8159032e04da0b6c24f03420d2c4e8836903c205b20acc01f0056093c4fe810f023604c40219255032e031c06480031f860b84933413181ca093c00f804324aa24fc7dc8057049e010c00f81a1062e49544fe80c7052648040ac411b8a5e00ac087824f003e010c92a8131039e065c0f88fc300b2046c5aa817680b3093c02181a106962c6c37e805883e3007c015810f0a5e04c40e7824f008649540cb873b03420d2c4e88369141e00740f0811b02ee2d546744197849e015c0d0804303ee07f418b819683c30b1c9b641cf849e010c92a805703ee07f491b922502da077a0cbc24f0c6905b612781a1069627441b4804316361bf499286950cc20712098c02b049e007c02192550e7614bc08792a30342242c098816d02ee216c8f58f3d001633aa0bbc24f03420d2c4e883690086495489991390d5e337c071852304d214e453b416d803e00ac087813100860684127805703ee07f418b920104be05b40718eee82db007c01581311931056602181a12546242c7ea413180860684951890b049e1cec507834b16360a4c37e80590039043e01580cf021e007c12789fd0262035609f80e501a904d602188948263007c07286b71fad043e067802b01ca007c127804324aa07dc0fe81a106960c5c4fe8b1b00ae043c09f813103b2071416e8135051604de1fa912e826b14bc00181350516254c8a2914312821b6a09ac52f09a615dc7ee4131849e010c92a8043112a25e4670410f80ae007c0d0824f008649544fe861b0d6e1f940728043112a337a067c01f005601e6127804303ee06841a589fd16361cec03bc243268901660ec80e3038a05643ad402b805601647d5402b80b2037c03b802b00f2033c08780c1017a0a0c6488003000a2d647f782ab14461cdc0e3931b15fd043e060801f05e2014437e833b05221a54189855b0d8e0f5c1888add046224ac64840cf819e01e402c8c911f9a3f6c7f48069089a2392067d1f700b2037c015871b1aed01e602c802b003e01dc06f8079019e0a0c05e8b59248e3fc4648810f2746495c7f7410f817a000c022805125821fe428f855d05220aec50c813725e5033e00f802b00ee04c402c80df00f2157c38d80d11aed01e600f8045127e1d2c23193c1182e244c04787030dbe0a6c14c82e705b501de02c8fab005601e402c8ff1019e01dc00f40cf818202f400f8283019e000c7f592471922466420788cd07d22bfc22180a509862ae2067c003000a208409281e1046a033c410867116b22c1c7f59245248e2bfc0aa9346819f0e249108acb0dd10336125888c80f3016403c80cd1fd23fac7ed879f1f9903368fb8feb1fb63fb40978d7680f301642b78079019a3244005855e819b00ac02c8045003e033c138824b04de09e464840798336324203bcfeb030e3f6a02cc059005601dc060801f00f204fc072823f1f4d016603b802b00b2007c07280bd019a043c0bb8fd6821f030409f810f018204fc14187ab09ca0b5c028926709e23f8a066c0e5127e3f5c49f817680b301dc072802b0182015c00f8059019a04fc06acfd70006254c7f240cd81ca000c0028283252e40247fd90031fae24cc1018125201a1b6c19081f080b30394060801f0a5e016409f84cf09ca03343c88fca819b000c1ff82d708863f847ee80cd1fbd016629780bd0006001400f828301aa133c9d1852f099e13941fe84d30816016206ac52f01ca03542678fd31fa23f3c27282030cca25dc0d440d5800600144108125046a0c841ff83fd08864ce4376882d24a635ec100816c80ef01dc7da8077003e00ac06a8131026a04c40cb81cf13a509e693481c5268a02ac94541cf8a5e49a43c890f921fe0a14412885321ce0b74667833b24de0a5a0cbc3832056322209ac52f0ade011426984cf0ace3ecc6448c1700164e6a06ac0771f6a007c015807701aa04d20a1cf0b21cd04d6297813513a61e447d44135a57a0d4c3cd40d5805601dc02b801f1f6a14bc02280cf24d20354138864325160a7446f81a7038e07142698567157211043aa819681ab092c9a280ab191101de0158057003e01dc06a81350286043c09f4143826a0e0c3de902b0e36311a09ac71b0a5e04c409a813f0f223f8c6ba87fb23ee3f2a09ac52f02624af41c182dd0f7a4c22098d26904e2014437e8ac907a2175c34a8bc710ca198478340d5803e03540a1871b026a40347fd8131143a364a0d2ce0910b234a20a1c52f026b011438d8131026a25bc0a18859148e31a20a1cd73143a35e209acd7f10b23262098c04523ee4f042318d7f17f6354206ac045019e09c437e82930e964b045e3826f1e0d01de0158057003e01dc09880d50a5e) (q (ReplayFast.packedGroup 6 0x3dfa065c02900b2024400f80cb21fe440c88090fd21ce43e459084e509c2137c2b3834f24b9032e01480590042032c8f680d11a1a0cac4b68c74819700a402c80211fce11fc6ba4091805201640108091054604c415180cb22061ce40b38f7e81970a8c8fb8737054637ac39c8f7f242e30ea048c01f005201647f1933d0a124cc435085e30a76154c2aa86970d260a74382837306020c240e2824f199e29c464e4059803e011401080590b3222d49918ac70882110c96f809109923ee4034924681231664220809105464804143831705ba1bac0d38b27261d024656384431ff201a47ea40598042011400f80590186046c00f813f00b30084022801f00b2176404881430f063f242b380cb0dda3dec7d281cd03fa08049718dc9120a1f3a0a1d0e322e641141978ced10b202346e64091803e016404880210bb201143c18567028640441518739206a2ad4900414382860a8c39c8f871ef24f443e741439f6e4f4490040918042011400f80910186050c08dc11b1f4a3f2426480c31ef60cbc0e6808d03fa322c57f846b07b5050e00f8091027f030c010804501e6046e1278a2d269e2c6c98540f3818602fc0798fb5156a0a241508ef081e703cc061810e81e7030c05f84c901e60cac0468289054248ac57c92ff0f9d03ce9e880dd85120a8477940918042007c02c85d901220374821917121c20cbc675808d10b2372a06ec5d9008a1e0c2b385810b1a119c27f84df24ba1bb47e380cb9f4a3f2436986d7065e4102048c0590042024400f405980b2007a048c5d90122032c8948ab51a5e21640468e0e8197176402287830ace16042c6846709fe137c92e86ed1f6a2ad436b9010812317640488045019644ac819929301b9032e02287830ace403c195808d0f9e0692048c5d9008a1e0c2b385810b1a119c30984ff09be497424586ed0d2e0a7414493d11f6e1b4c7d840598bb2293a014c01f099200a402c80910042490c00f80c301a60014065824f075607ea065d20106523ea2048c01f012200a402c802101964514079811b21b103ce8a1801f04064acc79980d111864eb489740cb9fbe0a8c098866901963c84068813e81972afc31b8142812300a402c801f0122030c06984c9004203cc8a18f4b01960aac09840f385461ce47f34091805201640108091229645248a28a890e261b5418b81a1005201640108091229245148a5871315121b5418b86d30ace450c86c8203065e4acc7bf8f33008203cc0a780d108ae08d44ca4091854604c404891b321f60cac90041318086093c53681a881230a8c7d489310eae1cdc7a880d11bd5016633c801f008a024400f853502b201640108fc101973e9405f82032566179c0e68f4080b3030c010816b018602fc15180cb02622afc02c415982b23f0400f81590a6a3e9400f8159004214d42b78203256605b40b98171208905ce1018045039a3d040718cee82e3411c8208ef90dde1c4c00c80d10daa23446cc8d8882db176400f4159803e14d401081590bb205ae832920082b30a8c0d482030416176402c813101a2361c3a48dbc82633cbc39c8ef680b347ec31b873307f22342014c0291fc6007c0228059012316645638441182612540b8860b05a5016600f8091018602fc01085351f8a400406580591e55024600f93230a6a0084048917122c6438410181cd0bb2410a048c04501224474691885901c6380c9d28f668123007c991804500b202444d780dd9e56038c66c4091803e02442ec903281234c8c3ab85d920fd0166150893105121764895832d206500a600f84c900b200a40489243003e016401480c301a63f7c01089af026a3ea2048c0570122016401480dd225e33848a291ed2759037600f93b1246e3382048c0590052037409a809121f6333c8f68daf149643e2048c01f0262034c4d78090826304c435a40dd803e037408dcb3d049e010c0d081f716361cec1a5807681bb007c08d90e721f603748fb82a1027f4c646d7411b803e05648bc811b135e2cd409f4159803e4ec428492370d6a034c4d78d04823745e44988f428053007c2cc8863116a4c8c0228ac701c21104609849502e2182c27f848509b6261c29e85550dfe00a434b88bb05a20f1c39089e081bb439c4618f2080b3007c010805901ba056426492430186001444a811a82b3033c098c4e507d6103c8d68aad2575033e27084df019e170492e40dd803e14d42ec80dd02363dec7d28fc9039a080c7e0411b817e032c087c4c91f6e3de49498bec8197032c195875701bf2bdc14440cb819626bc80240dd808a1e0c2c080cf09ca13fc40a922d0879033e06784de80b3008400f805901aa45e48bd9181225e45fc8bb871310e2199411e865b090e1d5c8738043034207dc58d81af012e0e9c12192b706b5035628480d509be136c4c280c30b7e169c301830c81ab14242e580cf8ad60c3202cc01f0a6a01647d385d911a2037202cc5d9008a14241fc874d147210d418686bf156500ae05388c6803f007c015824f0086068458d89fd24aa0d2c06a80df00b2033c50789d106d2043c09b811b22aa45348a986af026203245ac413783420d2c4e8824f0dfa05b49928b22821f00ac12780cf00b2035406f801f008649540fb81fd03420c5c09b863522a606a41558b58819f016401580d5003e093c021925503ee06841a589fd1636) (ReplayFast.packedGroup 6 0x23bc0ef4079804a01e40354077849e010c0fd834b03ee2c6c00f873b167a01dc02180e3246e47b412781fb06962cf444793450b061b7c133936b0c9101b602c806b80d63e94014801f00da47b403580250c8a0354350809522d637348b791e71442159c52a8f3e812b1a840078187012a23e442284fd0bb604e429d85ed0dd60c5c0468d70812b23cc8b091632566479c9e68f3880db01ac665802900d600940368095030e072c8b54095803e01b40358029004a02140688ce7111e024639f8ce8810b33a461b926319bd01b600f806b0052009465b91f700da061c8b5812f1b9901b60368c371186226439b406d91de339a035c0250052007c03591ed00da021421380d30c8a3ec443e89af065202341448e091c020a846ca8d62810b109c00f806d01a647b4322848f23ce10ac2b3844309c614a44af840b010a48e42bf92631f4d02168f3856709c614a44af840b091e10ac221887d135e0ca40469239010a04246bf40859bf224b46ea406da3da279435a859d00824adc99380850aa214ec25183410c022a62035cc970052109c00f802500d6034c322848f085e10ac2b3844309c21394036809101a2033c04a8cd3125a333204ac87d0652079c1008c448123191444780cb19aa334c3cf8ccc80db159c52a853111360a24194812301ae31ba035c01f13ca1ad495b8551008214ec25185ef0bd6025403582fe804b00a4213801f01fa02440128029008601b48f6923701a901b6081801f01220094014842700da0374069406d803e1cec021824f034207dc08d85ff00da054208dc18102822d3c2714103804a3f22048c029084e007c04880fd8186034c0128fc910723f0a048c0570052109c012801f0122034c07e91ed0206439441c90de8207109c069810322da4e9c6e44103884e034c41c8fc881fb33bc06ec83919d102460128029003e024453a91ed01ab3ee47df93411ae102466458025804a016609a8020804b00a4213801f004a030c06980591f6e01d641c8fb080b300940108029084e007c06180d3017e132419480dd10724a4c9154025804a18bc0148021084e007c03a805901a60244893857b0f9a1ce419681290db21b5c095848d05460dd41d0810302f9024621380d310723eda02cc01f00b2024488980d521de4d046db91ed19ad035690b8cd681232cb424782fd01aa013c0688091054225b44f681a9050e0c7419181c705de098410782dd24fe0714948823d0e5e197a06acfad1f4e4d046b7405999ba29d48f6805880eb009431780290042109c00f807501a60b64194887d12420a2c14481e9011a07f416e82a1047a071406a857b076d035607e848f23ce1df42b3844309c2193c326868b0cc6099c0bd865b23f2284434f8e1080eb008400f8075065611fc4b680d523da034463440d59aa24c9c6174075823a00a406a801f099201d48ea919d183e308c20880fd9a5a47b470640758052007c01291e70efa159c22184e109c601d48f68c9c80eb154495b804100ea128a06ac0210052109c00f91f701aa034c58a83290512023415088c31ac90356020921727aa0354195847f12da4be206ad2171939033e39f80e081233c7c9318f22804b035400f8029084e008401280d3019e034407e88c30122016207ec0d1084e2c5407080590ace20e409d40cf8052007c213802101aa009406980cf14921ce409881a8819f109c0698b15019e03f441c911a81ab007c0148427004200940698329135e02340658fff01a220e470340cb935e0ca414489210542046c0c8409190720242012c025008204740148021003e035406480d127aa038c02c80cb0122335424787a32495035601480250042035452481a9034e071c0988137223e446c88e8f2707c24cea09bca490352082c09b813f23da06343cf92ee827f082c0a38db91b664f5c6dd4137a3ee485c61a4131a242082c6de91ed19b90356012801f00520354067911b21da498c97840cf81fa033c27287bb21d643bc879866527290356014842701aa007a07ec427224244643cf80d521e900960208021004a034407180fd0eae11fc62040cb8a1a033a012c021004a032c195875708fe25b46b0811ba3da31ea065c97d0352080c1008e0723da349a012c029003e0084065832b004a25b423f8f5b1eca358449691ed23ee33da065c01f0052008421380cf01aa1394065919716424742065c9310ada3d22048d1231b6e446c42a8ae680b3449c6de926321e900a601480591f7600a402c80910042032c127804303f604dc18b92011fc5032e010801f0052024402c80cb0186034c7d48329017e48040f3828903fa0a74150811b138d032e00f802900b2024401080cb0262034a065c01f0052032c04841318d9218bc098910117462cb487c813f21fe0a8c4ae89df2402273c1c782df0b6a0c6c37c413f91de014444090e682630ca44909201051207f414e82a10236098c0688f4e8237365447786fd10823d0a065c9e50d6a167402092b7273a261c2a887010946243429391f7115502460148059003e132404892430052016400f80910186034c0028021112a13247d4832905120a845d74091805201647dd8021026a024400f802900b2008406582a30236440c87387391efe43e41cd8f21264e333a08dc2a3003e046c8f68a711a19046e15181a9040237846f58dd107361ce46ae8c3b264e))) (q (ReplayFast.packedGroup 6 0x23671c80e510b2038c09a808d0263392469b847f1cb902360a08329011a04c46a741419d0a25a474141359cfe3b4c23f8d4881c7039402580e2819b04ac62680cd026e04d40a08ea91cf221f475e85d502cd05065c68e7710be26bc75885d51d5904d609a8ebb1d5205040a881679d76259475c41419d7a498c15181671a8504d609a814100a213945908eab09963b0a0a0c0e5171a3aac75689090ee6350209acb8d1d563ac427682a3101503360958c4d019a04d40a08e511cf20ca49008ebd02a301444408eb68283039442c80810282054402ace5300aa35120a8ca1d1cb201546a541419d0247ac74141359c72012c0958c4d01ca038e03680e31c2503360958c4d026a033475c816d1ca10336626812b026a03740728859013f0ef404f8ec11ca626bc73d409f80d2027c06689211cfa242469d413580961b2409a8ebb1d724b4c75b8a45081e2c849db8bf30c4e0a7c150819f0a92297431d413580960394036885901c634cc7128e2323c63882095ce3501bb037471941058a06166458e881f1291037662680dd020a030c0ad812b026a23e4350800f1c820a8c4ae81a9034e0b740fe81c70c3a21140e284e512ce1a2401986ed09aa193a09ac0c30d420ef4084c1a905463902082c109084e313406e800f01a6041409a88ef0e46110c3af8e44826b04d4720887d1c6104d60078e4105460a1c95882dd108a069c0d484e5038e07f434481c50dda091c56e4105801e041439184430efa38fa082c105118620341438289034e06a416e8329038e071473f8e7d047a111a082c00f1c820a8c900895d034e06a418b82dd038e07f446192b1038a07e42fd88450112139408289171c46082c6994109989a0374007810911f204d471b4109989a037400781090a12230c1fe8419082e05040b587650329050628483fd08161c8c22181411d5e3ab40d18eaa8213313406e810902a2230c0b5cead1cee24c470e415187f2230c1de880d0351042600781511d5e3ab47558eb102120a8c6a08167a5621dca0a8c2f9027e203495841358ab2263c9d08ad708c6023c9bb85c70e0e2c441e8883081bb38e462680dd001e03f607e848f1c7d03f6215844307f6102c5458e4281bb037462680fd1c6d042610581a90db60a8c15084431d62126c70e40fd801e01240a8918f01fa149408440fd82a201248c780fd021338f471889311c2503f60a880491392110c0b38e3e81bb313406e81091c6d037662681351ca23aa46a18eb7001e3aec0b58eb901fa39e443e847f1d7a037475f416b841605ac0b6c9af1cf105ae8f489c8826b38dc626813501fa05ac69b8e4908fe1cdc72e82a301ba39620b5c135189a003c23183ff09ca03f40b5849b1c6221f43d58ed482d7003c23183ff09ca03f40a9816b05422f0c715416b8e72353c39b8e84826b313409a83bd1c5a05ac4908e7c82d726bc7184135801e012c4e4844302d638f471d8e3f237604d20b5ce3f001e012c4e4844302cf2fd471d8e23237634ca0acc221150e19320a9c8f9001e4e8456b8463011e03749bb8701029905460248b0c828f167c96f89f68287498c6a5414189b2105209fc0bf0ee902de05b8885099904ee22193dc8273203440c41378932395a09ad22500e234d2098cd4312d23532095c0c3135104a625286dc81af0a8406b896d02a60c5c55184d08237119451e410980e22162081c04b14662b741be88fc81fb012c38a40df8092264a06ec8f90dfa023a06ac463241903367298d3723c63952065c59f241a0124983814e815b0a943df40959d1603947434071800a01c423282b1087d01e6433801527624cf4998850911de497437f86df127607e203ac05109ca4812036c04b17e901ae04481c480b3159c1c840298402096a012c0751f51008600f806b00da01640148021018602fc00284270992491c7dc8069089a110c57f8ac1014a180448783b08043009403c801f00d601b402c8021018602fc00284c911da23bc4158095049e07dc0fe8199035102565ac8fa51f8a288457f407980b200940358095003e030c0028078812b009403680291f823e940c38fc680db00a4012806b003e008402c806d084e030c0698003000a0254065824f03f62c5c1a58365268a076459180ad060a2d143018e4f092e06ba065c0bf0992032c7d8922b065225b2065c48f0856110c0658fa71dbe498c15092131add032e43e832912420a240fe82a10c563bba04ac029004a01ac00f802100b201b421380c301a6001403c80bf010a3e9c7d789651f61021619489af01bd01b600f80c3017e001403688ef010a093c0fd8b17062e0d94591920105ba21747774085884e030c06980851f6221f48034085817e123c8f3842b0ace110c4c184e517fe3b7c43e8eee80db007c061800500da01e612781fb163607dc1a580cc80db109c06180d300da3ec44d78ffe80db02fc264848f23ce1df42b38443130648e4272840b17fe257c77592a113823ba202ccc8b00b201b203bc00307fe177427e84c5084501b600f802500d6008401484270186034c03b806d191221f464c8c9300a2139417d4077803e01b447784270186034c64c887d191101b664d8c95030e3222035c06b00da00a4213802500ee093c00f8079012a283c042409599ce15b466f407980d600840148427004a01dc021824f03ee07f400f88c300f2) (q (ReplayFast.packedGroup 6 0x3aaa0a8d0e7091e43ba0a1c223036d050633f81b6827703947d541398e1e1baa09bc0411efd04d652a858f0a0e142c00c894d07f903d63018274810f03d425280868263300400c81bb0c2a47fa095c04527a9043e2328c00820701545a183d10e0d03f614e873881ef146c4fc8743177e126c16780f7095a16c2079c1bb240e1c5c40e814e81d310b45028b7681c707347bf40df81be1f7452c85171299037e00c846108b6253455440dd837206dc14e81fd13d5035e109834906c1034e0228320819f00049ed40cd8036286a04fc5fd004d01c64108070811b01040ff40838d72009a010c021004d007e00f802680f317143f4406d88e6145c52c403b8a02267a013c05700da00ec04680270ffa020c69a4027807601b403c808d2726031404f80271cfe39dc4968e7a813f009c73a408d80da0234066809f007601b4062871b1a6a2164626409f807601b4046809f019b034c71f8e371072391204fce311c7e390c9c18e44811b01b403c803b011a38d471b80c51c7e24b471d408d807601b403c80c50b322cc49c0843909ca48b471a408382b6313203cc079007601b40468082813b0f5c1b6408d818a1c6c4148d3481070234041807900da034c7218e3f1c6e4aa4722408d80f2020c01d806d018a390c71f8e37091e061c71e88ef1186390470982ab085e159c046408380f200ec03681e30f86176404e83bf0ffa34dc0e68d4e80f3027c71b8e31007601b401380791c8a020c71f409f80da00ec3e185d91c621514533813f1a6a38b42b38317243e384a03cc8c3018a1ebc03c93ab20d6228204ec1e3010902563028484811f0e9443f835c810b263c347846300020ffc99a823315210206302853a80db38e4040806d010a132c7684085979238fa040ce371c7201b4721852f09a6159c71d840f00d24a34545406d9c6a38e46268081012a01b404780851db23b449808eb2810b0254036808f001e00ec2978085018220a404e87ab140213944b18ed2813b39dc7578eb5142e3502047ce4311f200ec2978085257a0d4c16e8149170d0216071813680db0254007803b15a201b40428137018220a4047406d8076038c09b80c10f6220a403640958076003c4918095013a118c1ff84e50f563b645e18e5a813b00ec00789231c5a38c471f809d1c89025604a815308c6296427287ab1c85025622c800f15a2023e11a83bd0a7238f471f8e431c761994297898881033134007808101fa38da042cb8d1d6621a475a4081989a003c025871508b227242218e3f1c7a38ec8dd8d3480db0a741de81a880ab4864119808e8077015c7198c4d01ba00ec040805500da021404f80c302b6025409a892d1d6a050c73b409f826e027c0668e3110fa0ca40f4892105160a2411e81fd05ba0a840e281d715ba1bb4067857b0dad033e76b8ed3019e38aa066ceaf15f63ad473b8eb31d564d441958a730e7224843898b2100d203a436a409f81be04da042cea71d4a39d4042815b01ad021674c813725523a82036c0cd00ab04ac040803b189a01b404285d901e621640988135013e248402a8329040213946a78d4d26ea138204fce851d0639ec1968b210a661f3a042c081025601b401d80dd189a176404f8859017e043c0428e2c80db04ac040803b189a012c9a1854300da4a8c08181fd03520a8423d8e151c5638a419687cf0fb2087a036c06d0a86012c3b987830ed616045598139147213945908ec1155a2c846a240d788fe34fa040ce33189a037401d808101ae1ad4272886302b62c8404a40d79d4a2cf473a88631d321ad427281871d3e4e7474e89df1d45020606e8e35010204dc06b8e31065221f449082891c7639040cf92ca81bf04ec06f89af1c7904ee73b89af1d59037e73d879f1cf9035e04080cd989a037401d8e3500da1dcc04a8e37134624b46a440959d863aac9318d44811b138c270898709ca2f4a040cc4d01ba00ec71a8599011a02540668005158e1104609844301010336598885909ca01565908054812b39ec207806902760faa046c5990786110c307804b1826020659789a109b501b648c92b080773134095808d00763a2c0368e971d2202049808e888103037c066406d81ba00ec04a8e8b011a04ac6268e9100da132c744406d93ee48342cf84b52626050201dc08d02563134040806d01ae3aec75f8ea9091e28346a1803b1cf20cac215896d03ce110c3198e1e80773aec2478a0d1a8600ec75b80690f3e110c75c8159044211c206bc0d702d64c140b387bd026a132c75a814388fe350206bc04717ea264c7158e1d26023892036c04901be01b475f8e1f12da2fd41958e7880db037c072885900da035c7158e1908fe34ca06bc0e5009213bc06b406d81be01b471080df00da01a422183c31c5204262b38400810338e40958c4d011a05440848143010205ac07282f7077a079471f8e37168220ec71e416b9cfe132c73b41679c3a132c712414381ca0bdc42f8ecf02863ac2084c12b01ca3134046810905ee2272084c5a903fa04220a8c04913ee48342cf8c13093e17cc0a080e51c71050606f804910b22f82046c12b01ba31340468e4b1d16050474b88691d2905067258e8b012a0504748885f1d26216469e8e8d0102478c74741419d122e6c3cb40cd9c364bf474a408d82563134066808d026e038c75d8ea920ae479a071cb8d1c6d) (ReplayFast.packedGroup 6 0x4fe05f8017020e008c14c8e971d8e0be4753813f104e3a1217cc1071496353c42c8c668533005c01182991d1a0bde37786650c7218ec0fe86bd1d0e24f49db4299802e0cb439c88b3053a159c3e881b38dde07345ef863b088619941e18e7a82af047401181071d123ad4757832d053239048fd86ef004e387400b8739053a0bdc0d981fd02ae3aaa14cc023028702c40134023804e0be400d86210572471401182e90f96050c08d82988047009c17c801b0c421a0c8e280230533009c17c801b0c42031442284e5053a0a6463142f99c6a38ec14c8e4117e2009c2e48e128533009c0628299066e267214cc10704b703140138129133a0afc2dd82e905321a5434b835d0e0a0e52058c0b11899083e62e8c5718be1e7c62c40b1841e000c46d8005020e04cc51381d511ae07f408b80b10fc2057c391825b0609083e1078e95020e061c7438e971d1a103c1f584e509c2137c2b3925d069e3a42107c107030e083c72d8e5d1c9a394c20783eb09ca138426f856724ba0d3c72b420f830e041c1078ea71d8e319c0068827000e3a14769804b125a3ad2107c187065a083c3cc876e841f315c62e88bd11a60be2094c99d057e30a4174820f25124b72043c12917a2057c5498477045a021c9b4411ba38a07543b78a27057a045a079c59b0092030c0c388c3182e046c07942ff862e26b4341829d05ba273c36686a685f3103c98883ea820f009c17c8599020a31340ea8a270ede0bfc01f8741182611040838bc5093d0bfe0be80830472045c9af80bf16610be617f8c4d03aa0034513876f05f2020c11c811726be4f1c35a804c85f30bfc7188c4d144e07f43b7800d03aa057c18288c31c7638f471f8e4305f21b6c9e78e40860b38ec71e8e371c6a38fc22586da85ff07b462642fd94c603340df81f485f70ecc1d2813885f30a7433c892909ca0794422823d018a06f40e242f7804e075462c42a7974a07bc17b4141a38a0a9c0a0422b837206ec11587ca85ef2e943e48b390fd50bd61278a5085e72e9426081ef049a1f220a4c3d908da0522177c30b061e06e2172c48504b50b7e00d82f885b32e9402584fb238a2662082c105116a009a082c17d254a0412169c6cb05090b460ea8afd001a06e40418301049e0712163cba5043a4d3c51982b30a6e074c0da82c502e10ace10e8adb16d10ac623184fd07ed0aae5d281ef0f1d087e5d2861100f223c43c740798096006c0038af500f21c943b880c680f31b2c03c41ef867e4efa0f6c21f007a020c00681d5275e2e945138b3f03da07bc1b081c5075e04e4154cbbf022d087e57e86cb0105064e0c9884d09c1064e27084e3109e20d20bdc7e111ad017e0ea800d238a2f9402f800524d226ac10f81b9051a008a02fc1d5001a2f940038b3f03720a3c14881c500be04e201bc01f018a009c02288070b021634233937b163e2164218819304ce05ec01b41938c9219341c38192822f235c11c81170e8d0a9e0e8867f0f961c0c56e42a38f9619fc456429fa38a19fc51342978ea2008a149d3e309bd0a1600f8021004e03142d142798082025a13ac76f192109be00d88db0cfe298c3d382cb0f9509a643789b10f4d03a62ba80e884c70ee43d342619252256c4ee425f8b32138c59885510a76180440f425b887e2ecc21e425184164b920f5c19d004105a624781eb2679048620087ab0ace139430782f9090e1e341b3407989b201e2008c011148604040b4835c81c322e407084b111d2002c46040e18f120b0405e81210a1a03841bd8100848f011423385811045046628682c1096223ac08c869684874ab41d48c0e847f3ce46ac8f3723ca3cea0b5ce8d1d221b6c74740a59ffa0cac7d6407d814a00e45ce89be8063004c95b80a500fa3d7c4f38030821b08640b5407980962b1c2cc8c1308521ba403c810d09b508ee02583550b3e4982096c3fd07fe04b425e8c0909024d2426d407787a601da094c01302be08b423b8129152508ce0618f7e80fb01f48f6422386561f4a0a8d0e902a2439a110c1dd039619fc19d82b90e060e2a0a8d02902a21e5a0a1c0130285087e46e829a8427004c94e420f857e0a644ce875b072a1c24305932a822f184c08b41ff8726125a0f8c46300aa0ffc99985f4829b0fec0a683fe83c705fc04941dd856607720f0c7a7103a481a0efcb5d16c20ffa0edc00d2569075e15c8c28839f15ec48e41cb86c219fc0ed41a79fee24ba0d2c19f279246420cfd353109e0aba015c0390026088c0158360824b32543778c9c81a7003402281250bbe034c23080f5033d068e2778aac833f0ffc1fe8419124904ee09d8fa683330fcc46b41979a8a4adc6c7410596c6219c082414f91de065a082c55916c6041459840f38e9a006c024859b01e628d425580cd029d065e28488670e460ff45b1812d097a30242409349145d065637584c70295064630185530b4e28ba0c6c6fd00a205dc31592fb03621a542ad851f0c1a158a0c3c01b10cd05f600080030d8905de379903c82e7103c669416792fe2604241403b822202fc305803a82b306dc59d83f3005d04ce099850d13f22efc07088e902b24dc41c285e3184a170c5d386190b4d04ce00b80e10266056207cc16701f105c6572816d8cea2b64306878516d105ae128804301af07ec06b81f682cf4a043964159817e14349dd4153a576))))) (q (q (q (ReplayFast.packedGroup 6 0x7b4115829d118a2ccc1e781d306022d5c0ef81fd02d20c5c0a2809f038a08f414481e524e1051638086470299027e04f83dd0fb9027e0f6801b095e044c137822b118a2ccc1e781df061611b40a286e30e42180c8338897013e108a0a2c01b04de07b4089822b118a2ccc5ab84af079e077c0a28169825a065432388888227030408992691376007c00d81408227044c4588353120e007a0a7c64f0c9612fc52941138226053c00f411382d2053c3ef8523018226ac3d892bd06020d4c934928b13721b0c0e5867f0f9614e438088ab0226107c0ca85650b2e0f8c0e1866f059a0a020b4c15f018226ac95e92690839053e1a980c113b616740c986e8825b05341ff85bd1321042e1e283cf05721da2048c01b256e01fc2478015099210ac8f384430ace0ffc1fd84e50816102429484e31f662fb414c8f7880ff322c7e1801b002a1dbc4618b3f05aa0bbc5148419082e176c205829d1f7e3f1c00a8fc5125227a417b40599186006c08392b700b201fc03b81a11f62209c838407780364adc00a8317019a0de45e78091000a0a2c14482dd053a07143b787cb00ee1f8a048c0cd003647dc39d8a3503c101fe00d8107256e230c00a91e70efa159c22183ff09fa140c13486e9019a0de4085405980fe01643658fa480b301fc00d8107256e230c2138015025a13f42818269012207f402c83790216410479d916123e23722085c01b23ce1df42b384430dc60fec1d484c70a9e06bc1ab40598dd2068402c4091819a289c8fa8c3721ba04bc86f407f8036230c213801500fe04b42818269012207f406687a716ae1ba437282d5078a1c9a048c1e503ce08f418b86e91372159c0e291e713dd01fe00d8107256e230c213801508ea00e4134809103fa08a40f281e702de08f418b807f01f61b9424b8719013502460668a2701221ba200ac10b02d20054364850902f6006c3bb8553029d042e0858509243a00820b4c0150d9210540b4817b821600820b4d33101860dac00a86c90a12261451785bf03220fc40a7410b8a12152c06285cb002a1b2408582bb24ba1c244c793d3191e05a464b410b8a12152c34b88010aaa26f200ac01502161a8464e410b802a142400180c506ce1c8c0858021029f12f446d8423144e12b49c78692821714241b380c300de0054305819080df005420a402b804e289c0ea88db02f5005600a81070a12003c1fe8417083229e49d8853b04ca17bc2f583d4802b041c45a806f002a1c8c221850907fa102c08586cb11861ad425e802b0846154c26d85672762094c301849701360eb40e281c711de053c13982a912ea3f841b78fb0855310b47ee427391de32520a7c14f04e625d421691b084e710b48d7414f885a46d2015c01507fa108c99c8b950dfe1a5c162802a821701bc00a8761004101be28486b52762053c001933d09be14142c7806f021609cc1d8406f829e000c9d888b50a120fdc28288ef00de4cf42ab86b50b1e0ec2132c6a1001e14245b188ef02590436086861080ff11bc03f84c50fb9098e2258bc10f710606061859103024ae2042c0850207263c231874d008a244c1e5880f07c6040c158418b8316173211cc0170b5907c60f88951129e187c4a341f183e229f43118a3683e3189450f418b86160c242b44183820e3b320a5c083004e07543b78a27141228c43fb81c4822347149c782630d2a49b441b40eba38a0ba49b0836081cf009c626800d03aa2f947208e391c8647ac2978e35240e0afc15e8e4112de384a06dc1c1052902d61748ac2810f267494482e925b901b6626806d1c82009c00681d5144e265c0af82a880db009c33c806d0046313400681d50ede289c59f815f0472020c0c582d501b6099408887b280db01d40368027062619e400d81f118b2316c2108c6680db009c1898087003619e40ea876f144e2cfc47c823901064ebc11280b5052e19fc03a896b063a07c416a818b00da03ac073921d129a013422181830296159c2168e368627009c189800d03aa1dbc0af93af053a01d418e83191d4e39d45388e86863b009c18dc00d02350c6642f8e388627315c62d8311917a2932187c21d25850c160c1814a85f3074c3e5867f107d0a8e7148ec517e23a920f6c0170e4a19fc15181b6836722f462b407580ea38e40f681b3081e3b120d9c1b307d507b63d581b389ca13b40d940759c72390c297802700ea3a743e08e41104a315c16e81d5144e07b40e281fd102e39d203ace3f004e006c04382f91c8209bc0a486fd07b2236c10b87ef04860d34221938f0ace1a54216829d1a82387403a8f7e85f3009c29789b3003648743bb846308160bdc4b18eaa85ef1abc2048a130ca6189a0d9c0511c8103b60768026830f316401180b10186061c2b68c5682af313c09fc11d0046041c09f8157004e02c4720814303663b4c247896523ce10ac75385670886487452a84e51c560a6615289d723f506ce09f81570046047401380b11c82050c2bd8a9e8287008c0838e9710723a4209fc11d004604fc0a18e40827f009c0838023027e0a640d98e971c5647ec4d283171d0a1e3c5d6808318cd06ce01182f7065a22cc2b381b303fa289c62642f79c363a345f882f700363a1a06ec01b01b90a6601181071d22389448d8ed2827f041c09f8ed300463a4405f811d1d861ce414e81311d42292c6a4885918c1) (q (ReplayFast.packedGroup 6 0x66207acaf11939037e00f800301162cfc59d81c71832324a06dc61104322c02069c01f1f6e3eb47da8871084a08f416e81c503aa3222038c05f0056022c0518fc91f863f047e3871300be3ef400f8fbf0cca196c243805f1f7e21c411e886911c63dec6458e3305ba2cfc591808d031900ae04580a300be041400f80710056322a038c08b0146041400f802b01b6325464b808b000a177c2218071020a03f46bb92091fd100ae038821f000a177c230805f0ede289c0a5802b146a03d406f402b800a177c001802d01a600aa07ec08b000a177c22180710006209c07e8ffb17521eac2788e3b1ff2034c64940fd8db607f41048a27185d036e04580710146041400f821f000a177c2218faf15da07f45138c88818b2c148fd87f4814724fc08280a28183017c01040bd833a007a051c003000a24fc0818b0c8117028c7eb808b01464b64264801f0006017c7dc8f7d017605347ea88db017a3f640028c8d0ede2bf414e8a711f4d02f6051808b25b2132400f8fcf1efa00d49068fd108863f4c64692590db5028e045800501ca028c06080c31f1a02f456340c181ca2c14064805f018e3fcc90680bd888601a45af40a3811603945838b0500060014051881b16be01a4207844307d613d43fa88db017a0304538828902760c5c34e40c1853a09d205ec0030fea236c2728b07000a030c05a8161110502d618b832b0f1e3de2051c0e5160a2c1c1508a71035207f44b68317146648f2047c76f03aa062a045c05f000a008404780e50146022c7de92471f4a322c0348a27088607f456381cd1f91022e04780a30006017c01080b519263eb40ea808a816b023c051805f0042000c0028069104e110c09d8c89158e1dbc07e8fb68147017c01080050eb21b2c1688c2f192a292c649408f8006017c01080051f7232340ea88271f4e028c168408b8652081a031c1d50145017e02f80c5000a007c5d291c509f60d841a182e9049a1a3414a81ab03e5017e062801f00c61dbc02f80c11909018e031805f018a007c0a380bd01820a7415f8edb1f061efc7c4406380be0a0c943405f818a007c001814900be3fec03181bb037207f40e3808b0456400c60c9008811702d4031c0c5003e000c02f8283252e05240a38005053a0afc80684f112a63f949028adf1b01017e062801f238a017c031828f05720632031c063047a022c062801f000605e40dd406380be0524062801f000603040028063051e1dbc0dd81b90d364dcc9a280e680c7031400f91c5031a0ae4085829480bf017c03180c5003e0ba404780db26aa075414a829d0322326206dc0c5003e017c03180db05d20f240a391c502924e3c0458283047a19cc0f4832f201e4014805927d1ffa25bc33286af0cba1a8c4fa40db8792017c0318149018a007c00180b501b64d540d58add023e4b0a06dc0c504a6039a05ad26b011f022c062801f00060c5c14889e280c70524062801f238a0304001800502de0afc5f28111078a02d43b781bb25da023c1d393730126039a02fc149018a007c0bd805f016a05ba02fc0c5003e05240a38063200e4c0c7f1893f00be3262031c149018a007c8e280bd0006036c14e828f057206340c881b7038a0bec0a2806283230524062801f0006071c0ea82611925063600187cb06c206dc13681c481b705240bd80c5003e000c06d81b882f7031400f91c505220d1c3b44149818a007c0a38149057e1dbc7b94149818a051c07280bd02f5022e0a4808b028d05260628149031a24fc7d4418d818a007c0a380bd02223b7c7da87ad1f65044615f811082930b5c0a3c149028d05be062801f00062f940e882bf0376471434d822b06c2185c963875b153505260a480c5003e1dbc51381d503fa0a3c40b81c4829303146484147818a3eaa09ec21d05ea01b204ac04b012904763a88b92812b0b8c45b8483055a16fc04a4113802e209a06ac21d061e2d4c325800117222b8a066c4d704224d4a01ac0750226035406180bb00424c540668147006a04f408e4035831a000c0728d7719221dbc51381d5167e06f40fe82d5038a0bbc11e803503ca102c5c090f6828f035405d816e81ab044c0a4886313ee48340a3845d003e03540c880170e4a15bc2d9931310c106460a4816f828e218c906844300ea05bc0c6cfcd02f74e8c3d58fd682df4e8c1f6414980ea044c01080cd02de4e740a4811c82df044c010816f03b601b20b7c12d02ee05ba096c1130042035409689e482ef324442f8c9882df01d4646412d8a72167409686b50e4a07b428085b30a761c7437540d5844a07449cb40cd82261ef4116801302be2f440668b5703a2035416a83c515b20be206ac15f03a208b406a416985ba0a1a0a6c7ad1dc5052602886fd027a1c9416785130d8e1a5209ec11300421bf4028939d044a08b403a8177031a4bec46d867f0b66090c372858b04ae184c28f412d80ea1ea208ec0510c5627e40bb40d595b2139a066c1130f7a0084315801317a2193c5ab870305a901d6089802100ea27942ce88c3002a29ec00d8113256e12bc4c3870311560654066834d044a08ac1b087cb04aa0c040e2409f8082094c0f140758036027c95a8074813f044c00d809f069a05241e483c7078a12bc06a80bb05aa077c096876f037206542368b85037e165c09e8497013201d204fc4af14f6006c089811d04de) (ReplayFast.packedGroup 6 0x1fd42728069019200c4037879f089a1e2c3ac806d00a2017c3b7808f053a35bc5388d8280bf03040018031193a088c6444005818200c401580051fba098c7fa87591f5a0ca403e4005818200ac001800500be2e3c0318071191d018e002806305a101c63cf8c9480bf00c400180c1104e103c072802b1f522fb45c080c91c6235bc0478c888063017c0378fb901ca491402f806f1f720394010802b1f7638cc7de80bf091e10ac645844d006235c2037c02b00be01d403884c9002a01dc0378fbb1f4a2c1c7e280211026034c7e4406f800a01c49ea80c3002a01d4037802b011a3ea47d98edf1ef203048fd832d012203147db408d80be0084015807101860054264806f00be09247bf87f5160a47ec02c93d080fb000c10381d5192501de03884c900ea01bc02f80031f822d947d78827004101c603a806f005601dc0388a0b1f5501c603e807500de00ac00180711f523f9400f8fdd104e3dfc5c580ad01763f8c46d8e37013e323a038c06f000601c4801801f12aa3e1448f80bb0f5a400446d807500de38f404f8c9480e301d4001816500ee049c00f80710192390c7fd90090fda36040478c9a80fb01dc03a806f0056017c7dd8fc11f4a3ef49018fc680ef00ac02f800300ee01d4001807d1f563fcc111801e80fb01d40158003003e01f47d482231fcd01f6037801f000601d40468215202225547c680bb1de602b480788db00fa391404fc08f01e902367f480e91ff901f60018421193901de7dd8fbd08423f2203ac0750056017c00280770992031c03e801f0e4a2bf4647407d800a01dc264801f00be01d4063872515fa032416b927a80ef01d402f800503d6015c03b80c70e4a2bf4595407780be07ac02b807500de00ac002801527aa01dc7dd8fdf1dca3dfc7f18fdd1fc20a948fd8739062e0bf47f381fb03fa08f44ac407780de00149ea805f03d6015c03a807d1ef63e147c38e2d00ee093c09793631ad501f6037800527aa017c0f5805700ea023441c807d012304fc0c1407d800a4f5403e824f000a4f5402f8c8b00ee07ea046c0051c7e325c03ec21b05a101d606180750176001400f8c911c72023c16840758056001403e807500ae1b2c1688c8e80fb01bc03e8215200a27f41278e3c80fb01f40018e3f049e27f4210900a80fb023403e89fd049e38ea03ec00300fa1084722407d849e00ac0018421025e360c03e8c9c811b123c0158003251e108411e812f13fa360c64e807d1c89022e10c907c80eb017c0f5406f80be0084037802b00be000c0028b8f00ea022c7dd8fc31f923e9498092a9160d022e046808b00d9023606d8003000a2e3c11580b5053a030c39c80030145022e06d8003000a2e3c02f83c5078e022c00a80c327aa0b540dd876f03fa02441068f78811701d40018005171e01bc257802b011a03248c7808a811b0f241e383c500be000c06381df013e02341c981ff01fe02e418282970edd036e03a8003000a2e3c03784af00563f9c8058fb7091e32740ea8b3f040e0c5c9e880bb01863bcc0ef8ff30f5a403c036842f04de05fc464407580de40440158fe501b600140018b8f00ea03a41118faa81b7017c7e340b5805602d47d88fa926023eaa05ac003044501d60018005171e017c00a80c327aa01d2051c2231ef1024602f8c8b0492322203ac0b51f8d01be001800500ea01bc05193d5012203045c780d3016b3ed48068f8b134a3bc2048c0750056017c0488f7f004200ac02f8fbb000600145c792d481230304051806f00ea000c0028b8f000a4f5400180b501a602447c38f891f06123c152842b128a24a2048c0d300be000c4138091020d034e02f807e818b017c048c0911f6102d602f80031dc23b7c4138eda814701d402f8003000a031c0648021171e01c4045c08b0056000c96b92668117000c0458f8705c23e02045c05f00060b5c7de88271f5501c60158ff1250a25547f2406f80ea017c00a81628057022c051802b00e2132403780d300be000c01080b51f8a401c807900d0fea3fe4389832d104e199436c865b0ea63eca05ac02b00e2132402f80b51f86402c915891b246102d6038802b011601bc051805f0042000c36084c901a61d3432c80b51f923f1c7df80dd0dde1abc3328677152d02d6038802b0116028c02f8021000a4f5406180b520223ff47798f8d134a1abc1528fb70d0a1b2c1688124816b01c4015808b00de028c02f8021099200149ea80d30186037437781d301b602d406240db865a47ec36a87131de1034e02f90051f822d945bc891b200101c6015808b0146000c038801f01a6400c7ff90051fd60fe44b48f85123e02ec3d690011c7a236c08680f51929034e00f807100be00ac045800507f2034c06380c901b6037c7f98b051aee0cb41c68fab05a22caa06fc08b0006037c8088f8d104e04847db40df8116037c7c58aa1201a00b464d40df8116000c4b481211ef22bc46b540dba0123fb4805886924f1034e045802b07f2007c00180710176034c6be90091fda402c77687ad200e236c06d8af11f61034e04583f9003e000c05180d307ae0f3c0e98b57037207f411b811d0c120714221824f0db638ea069c0bb011600ac1fc801f0146036c06980df185e03d659f80fc81a7034c7da852f1f55037e027808b003e036c05d80710056028c10480df01ea03f60018a2703aa))) (q (ReplayFast.packedGroup 6 0x24849e18e3e8187325c02c80a3091e313406e8a0d185d029601d8c8880b3030c02c8c8d01860164051800d0446209c7ec8f7d02fe041a02cc0a300b2029400d80ce814b006c00a803b03aa1dbc103829d02020cac05284e5201e24a48084059802a028c141803b118601640ea876f167e06f416a88c5038a0f1c092825480b3028c00d80150506209c02c812d1909033e1118c9c8187028c01d8fa7007600547d9801b19123eb43b7829d02023ed4059c4e51251028e1418020812f4f249c04095914a0612045c0231d0d00f6174808a807700ec01e8c4c809302fc9e480b8807b0124061403b8092001c01e80c300760a140ea80472475012606a804900022c6a024c095009200041428ba5151e0d8204ac04900020a145d280a280930a140068049049e3132024c095050a034c0d8804900be0004067800d03a607140fd8307264a0ee40788b3d016a14ec2fb85eb035e3132024c285003600041e38095001a004c01d804901aa313409e80b30bfe025c1209344827b1814309818281ab033c142801b001a0124127820e81a70a14067800d0036012417a820e819f02540008285003600ec5d2821d056607dc0fc853703a606d416284f902ce033a04ac285027a0252067c285043a2e940b84095812a0a14006801b002601246788c3919e633e467b8cf508a24b9420988f703fa1f9a04ac095050a003400d80130092033c61d8d0503463402067c0cf187a4d0468740cf89de21d492d83ec812b0a14006801b007631cc01d8049050a004c0068c75277a30b2023c083022d010e14380d480770a143928285018e011c0698095050a00ec00b82bd01862e9416482c306c20124126829d050a010c0d581c505ba0a1c7444043849a01240fa8317034100ee1428017007600f4003403b850a010c02384c10e4a093401d4043850a1c940218095850a005c941876f01f1010e02180c70509010e04a8285174a0b0c1648361049a0af41678049008e010c067814301aa0a74142828705ba0a240e283171e1d03565cd842f122203520a1c24d050a2e940f7866703ea0ebc0d581c481ab20148234095850a172414280170186031c067804701aa050c3b7809482870a140638017018613041268047053a06ac0e282dd050e050c72540d5850a005c06180c7019e011c5138094819f011c1428017174a012410e9299019e03545ab82a702d903561428017043a4a6406a8b5705e506861448e888337006c02940798036001a024c0790091000e00182128333000c11c40ed800603b2094c0030251021e0018086832b000c5be4193800607220c8c003052500460018010831b000c4d1418b8006097a07cc00301f1060e001882e82ff000c0ed41538006054a065c003019505ee001871a82f3000c962416f80061aea0b3c003111d0596001892c82c7000c90b416180060dda0abc0032515053600192ee81a3000c0684149800648da0a3c0030afd051600182448277000c1384125800649ba090c00311bd047e0018856823b000c321411180060e72086c0032645042e00188788213000c58941038006066a029c00300a50406001884481ff000c9c340fd80061e0a07bc00326f503d6001938c81cf000c39640e5800623fa06fc00325cd037600187a481b7000c2b740d7800647b2069c0030f4103260018a8c818f000c91a40c5800626aa061c0030e7503060019268817f000c26f40bb8006137205cc00309c102d600184e2815b000c080408b80060a6a02fc00309fe1a5c2aa84de80971c4c36a4049850a04f4142804b05a60b4402f80490bb2022a024c049012b055c62f405f850a012c16982d11a1e0a145d2816700960b4c16882d9012a017c5b88c5b00060a140e9873b05ea093c0d08369038a006c0d889fd062e0ee416e841f0a460a2c0f88b2522610256142804b05a60b4462d808b80060a1402582d1174a02d203cc0030992007c5d2804b05a601e416380ad0116017c04a873b05ea028e0d682190d1a0d82045c0ad0992007c03c82c701160b4c16c81d30146093c0d081c5062e0b741458fb8815b000c26482df003d01e6264801f0556012c16982d101162e943b8813d015a01e405140ad878e012c12780ac8147012c17181091d49022e00180a30992007c5b882d307ca022c16380b900960b8c2c482e50c26147c076830d24661c7c63f40b98006132400f80a300be074c16c804b05ea093c0d081c5027a269c91a81fd062e0b741459233047d028e00184c9003e2e9402582d305a2028c05ac73b05ea093c0d6868d015b1dfc9a284930171028e264801f00960b4c1688c4c8013002400192ce813f000c4d3408b806a08ea01dc08b01ad002e005803a812300d4178408b808e022a047c21701ed023600a86f480fb008c073407780062fda03ac0030f1222e429f801f01c203440134071820e3a6a024c0490df501be00191f6800f000c003406380064ad202fcb01067a1e3a018ccd9002a3332015c3d7079e08dc5ab400584de159c1214003800601bc01880c1000a00ac41380631f4d00ae03780c1000a00c40018f7d00561d6401a8fa71fb20cac10381d5191900ae002806f00624b64060800300563f2c7e8806300be3e9a031c06f000a03040318c8c80bf088c7ec92031fad001602f800501ca00ac1198fda80bf00140728b0501822d7c20783eb09ea) (q (ReplayFast.packedGroup 6 0x2160058084819b008c0554073804a02dc0558045100e030c07b8b1f05623234514817b00e502de05580cd081e01a422180b707d61394011854b008a14a428840b7816e033409d818d02ca35f209dc0b71aea02dc05580cd081e0f94012800b07d613942a5852902f6015c94a816713aa342c68687ff1a1102de05583e501e602dc01380d701a2325c0cf856723ce323a078c0ab23ce20e40118567185e35ac9a5819e819b0094055800b019a03ec07880f31bfe37f46c7813b065e009c6fd80450f9e159c40340f381f6186409e40f1819a013c07d8025015605ec02b80f300d903360558025019a340c0a9804f02f6059c85440cd81e203346bc816d804e035c64940cd8156002c09d8b9f045a2f441e283c9019a2b7209dc167187d03c641e80aa814b035c0b380ab001600ec40081210d062194118813b06ba0e9456e84d7009200dc520402580763eb405280ab0046035c012803b01e203ec0798045006e236421e40f181e2009401d81651f6103c601d8fa8804b009401d8fa6816700ec875871321e21a9c35782dd144a2004294829d0166152a012c00b007600540128399180a059c0788cd882cf02ac14f831b03aa094c9aa40f18156009401d8399003604042728621053a03c2012c0ab00460674005803b010a009453a8c88804b274c0128fb6802302ac005803b0f120b0445c850d074600420a7c46b044d04f601380d100de02ac005803b027a064c0cf82e705d2160411792e30156002c3c284f9135902a619c813b0152092c069812d85ce05ba054c0390126026c05484532701029e055803d007226b403b818102f208bc053824b23f2125c570812c8287009c055800b007620040908683056e034c1ae938b0389050605589ad001600ec40082e906ba0de494a80870f4e04f6055800b0349032600580ab019a2b74572864f07ae19bc064847d11860b6a094c0ab021e009c020803d06c2034c09489ad0276212c049938104ee164416684968277229456282ae825302ac087802702520104005828d031206042c2813b04f209dc13f864d15ca00549b5413b8156002c5708497017e12d49c4854a825b02ac00580bf096a152c26b86508253010434188651e0e09ec5b68279158a4e02087c0ab021e00f61a2803c821f002c055812903ae4a548e2867f0f9606d453180cd029e067a07dd393015503ce0558045100e030c30985810b1a036c0058087001a3034248843117fa4ea2071c1d5001a081a055c059015502de06e806c815702ac01080b70016322c0ea8a27001a057c0fe81e700da036c0bf8905031a038c8a540ab81563ee205bc03b1f4902ae079800b0042301406a406b80c601b2005c06b0042030405b80ab07ae0474005801500d6030405b80ab06020a7403b831706060f5c01d8027038a01bc092823d04622b7427c80b909ca07a40788c9881eb1e740e240f199a624a466d40cf8002026a05bc33b0e0603ec39086e48157002c00a88c300d60304082803500760b6c1b089ad100202dc2fb80270386015c03780cf0bd6026413b827f015619342218c9901e230bc5108c8881e331f43be8c74819f02fc4e582af092e0fbc08040bf8c0a221a05bc00b002a02d40c884f908da19bc324406b8016006c077805900fd00fe02c8ce0801700d405b800b0b9200fc04380f4807f002c01a80b7018a17240d380c10441002e05b803501e200340ea876f02be01ac0058b4526be00fa035c0b701e2033c0ea815f0ede2cfc006816705aa01ac2c1858f061619b405f40f181fa03c402c8ce119d2059467240fd821a041a079c059191503c605b80f3010e03c2079c0f300b2337c05b80f3006a172407ac0c1173e067c077813d0b32163c000849709223132079c0b7001a03bc078c0591f7103be0608140819f07540af80ce816f00840608027016e0f4407980f101ea070428e81d90cc209f414e82c10d06193432580d1088613e49a984e501de0fb407e40f3821a099c13b80a70c9a03249b540f1806a00840608027016e092c04a81c507ae0f440869345000200e4078803301324e0448785e5092e12e443585670c264bec0c180f9053a30bc07980fd80760e6439b8ccc81e74ca464740f1963e106c30284b712c103be61c8069187d02de01080c1027604740ab829d02421a0c1b082b500ae059c27c8a1515b900fe05c80bf0b1e14ea015c02b0ede289c0a58a3107920bac4324013807e004c01d80f308ca043c3a687dd016e131425b8ba10875035600d8015118601ac080408183aa004c003876f144e0184019802f05de03fc07b80ef1186106c04080be81a7092c1298360819f00ec0ea800d144e0f345df811701fe235c0868a2902b2099c3b3406b83aa001c3b781bd26be01aa061c58d048d028e00680da80b3028c02c8c8f01463134051803b191204340518c9d019e030c02280a3192629c4034829d01fa110c02f8581102a10f2067c2830042036c00d80a31919030e0518c9901460a0c01080db021a029400b8c9d15de31a2051c0a30506008401d80591f52003406d8e308147028c02c8283007638dc03680090295028e14180a3001a0082051c0d700b2036c95b8d751efe0ca443d829d03ce00ec0fe8201126a0e6202cc03b01460164061800d144e07f406781651f5a248471d92b71f05033e05180c3144e07f4006803b1f62) (ReplayFast.packedGroup 6 0xe6007803b002206740668039004e0084005804b223636dc55f8cd700923ca453a813526fd012e0ce8021001602340668027009603049be805b0e9e224401d8daf199e2afc09a8f2080b7002c01d8fae8097002c01d804b223e448435782ff144a4bdc3e7404b80761994024804b1b7a36bc9ca8dba80971994128820b15d6440a024c03b020601149ea8c35157e31ba01cc19d004e008401b800b0076448c88e90f1019a36e412890ff020600c201bc19d001600ec00a803721da43bc8798f1f199a053406b8251041608d4873810d0bb21c2c87a9029023e1c4c0aa88a6806f038401c8118802300ec00790eb2226004401b805700de00ec00a9115001644446d9812f157e43e40958f24806f002c01d9111003601bc06d8db3025e43e2008c03b1cf5003e02c800f002205b40078011006e03747464037806e003e008800f187e01246e2803b1b6600840068827032d0096377832b0095004602d80250022003c01d802100ba01a469d8c350896003406d8dae80bb016c0128011001e008402e879f00e6008420780fd07d601a427280b90ace166c48281e714be07f45138c4880e7350461d800d00c6017e4138f7e80bb008461b8dc91a7a003406d89651b81016e01280498022003c02480231afa016c0228007185e003402e405b80160f946ba886d0ef9012601d81471a750096007803b00920094004814718a50096008802500b6065402ec16100ad016e024809f00410126012801100920654990802701ae323a024c0250022008406e80b102b6061a012c011004a012406e8e40809300ec02b8021004e035c0b08cd8804b004401280570042009c06880d7007618dc0b08c6e804b004406e809f000604fc72b89651efd00460078011004a002c01180dd1af500de06e8022804b0044007800b004a37e406e8ec0804b0044007800b007600946da80dd1cf900960078011001600946e380dd1d1d0096008800f0016009406e8e0102ca378c06d800d188100960058ec9020e3b2c6a38ecd013e000c19587131d5a2c2c72a4011801e004401b8009004900de0058d7a804b002c64a40118016003c01380111bf2035c68d401187ca002c034886d01ae3252007c011001e00940058f84804b004400593bd0bb23f7a00ec00b22c90046008820908aa00740078aad07d218fc27984f50de2016c02e815d0ec617e401240118022159c01b8455085900de0088455001e01a401b401180924d4c008401d803a01262728aac803b11541f4801d081e003c05c8567265200de01d90f90b3640b200ec45504120174556800f1b32115400e83e90c821f5c2fc8371004b0974303401d8412115402d863d071a1b34367832708aa0fa420684b304d61cac2db818f0c0e02841cf87450bf2195c27b877902ea10142f0400f806e11541f6801d004a00dc024800f0992115410481e70c7e0fa418f840d23de2972024c45504122ab4034863f07d219ec02d86070c7a10141e086550d4900de01b8049107a017a01bc00f001600dc802800b021a05f40c58053004d00de07e803680bf002c7ef404980b2002c7e04025801e0094808403780b2003c7e4402580b2007400590031f8e008c0868fe50ffa20cc7d085c91de10076007800b00760074890845500d2446200ec107021a00ec005801d277a43ea00ec107021a00ec22a826300d243e2008c03b00b23e92007c03b00b2003c7d2805900160cbc1c68fc0801f002c01d800f1f5e292c7d6400f865e002c0bd81e700ae07f41048a271929002e055800f010e015c01287fd001e02ac0438073003a00dc264835f010a0094005805f00920044624405f80e6007401b8011187501269548d80806f003c055803d006e0f5c0964037803a01cc00780ab02520aec0644011801e004400e80ab001600ec12d8015013a029407f809700920ba40e181c109fe02540678b44803b01cc0558011001e021c005803b04b6005407d80db008a201c04e801d018600dc02f83ef0576034a042c00f0156021c0398057004a1ff46be407380e602ac007800b0076004412d80d7010e03ec04e814f02860ba411740738156003c043800b0076096c06b8039000e0094039809702860ba404a80cf047a092c24e817880e702ac007800b0076096c053803d0151004600780ab00220382007c0bf010a059c01d8399001e01cc05b800b01ee37446ee80f11bad03de01287fd0155025e055800b012e042a05fc0b7001e323204ec3c7079e0d7403b400f9186021403980250016003c272809d021e05040b3829d193202fc64089291e9a3c047b192a91eb902fe005802500e6021400784e5013a043c0b38141053a326405f8fe5202236040e78f8a817f24a46bc8ffd1f06073c7ee409d8156230c0428073004a002c01d84c90732027417380bf135a0c5c064835f03ce08046ba8d7d1b064f146c040c9815630a409440bf815601cc04288c3013a0b9c007800b09ae0b6c1e8837f15b90276055800b007620040908683032604a41a2809d0191003e05588c3010a01cc012800b007604042a593530036003c5da80bf022a159c9e485850a9a0e641fb844301ee04a41eb830305ce0c5411880c881ef14a40908c2905ba0a7439b842d10050216055808501e701bc01140cd80de009a042c0b70156008c06b8c8c80e701cc04280b701e635ca039c0730199)))) (q (q (ReplayFast.packedGroup 6 0x16c020800100ae412c033913100b2209a033c0410002015c825805901de46248c592a92309016e013805900ae016c7be88270081016e02c805700b61c940f683c500ba007415e806597a203e202dc05b00ae0164029805d87ea40e202dc05700b62e34829405b80ae016c5e8829d171a25c4826892920a9016e02b8b8d207200e41ac4059801a015c02c8b8d194901660008cf280af01ac0068c8c80ab044c020404b80820cac5388a0314e6079c1768259072e081493a404180760164013805700aa012c0208cd307d624542728c6f177e0b3c0e3862c80b301540b9804080af0154025804100ae05cc526405799b20156000801f03aa012c020885f1f662efc9828ede8097000466880011cf2000401f9087001a010406d80d721ee4ef46d8404981a60712020c001008233440248001008243a40378e7880930004020803f210e43a400d8037000200fc020908721d2436c3b7829d167e075414382dd1cf207141298124808301246668001009200fc842800d000e39d406d804102a1012671880270036036c7d4804912aa009a024c0270036018c7bc404582d2071201fc001017900f600080910dfa015201cc00d006f009408d403591ae00a60308a268047000400f8029004600d401b80251f7500de6858ce1006e006c0cd8d090f56042427882bd18e900de6708cf123d64bf4684807518e900d60148037193600a42978791005200ec01b934d006900de0128fc7001a018c01287b51ef500d60008c85193a00d464a8127191100a601180290063000464840298002035c0129155227e370c00f81d5001a45448a68063091e40ec3e69157141a44c4903829d0052110c228921d229e13941ec892922a500a6000913f0efa4542012c001003e003401240278002007a012c1dd03aa007459f88d701a603ac0e2400b8002002c00f402380460004022801f01b6005c03c80dd001a00946718c77187a33cc2078bf11a2a021c4668d10804b000400f800d002e0d62011c00101b6008c00d801e8047000400f8017001a31e468e8d0f25fa33d2010c00102ed0076000801f057a1dba00cc0350195005601d851b011e0662009c71701cd004603280e6801f2d6c00f400b808a01e2000c001020e000401380310022003c0058013118604cc0458e411d3e3a9c0128ea4802700040138011001e002c01d8013002a096c04580b11d3e3a9c57880031a7d004e00080270062004400780190026123c8f3877d0ace110c05a85710fb90066005808b1c820a8c74f80251d4d004e0008019004600040138081002600fa00cc0010046000401380d50022390462a8c6715de312a000c011001600f4000801d0042015c0248103007200f4000801d00421324024816302060d7c03780150032002c02b808d0062004401481e71072479c3be80372009012601e8001003a008400580570022058464a403982c23f7a00cc0190776036c9bf402180de006c01c80db00c604040108605126e0aba010c01b0202140c00592db09021f7200ec001007a01bc0058021003601e406d806301aa007460081310a160b2439e80670eee02ec0888b74803b00f403780210002006c06d8063006200440248021007a1e9c14e8a63038e0054000801b00c6004400e882714e241fc840826120dd0076010803d0f4e0a7453181c700de035400a80010016006c06d8063006200440258c370412456400e826122c5012e005803b0095012600a800b007607f451a9207038e0124025c1e720ca241460c812f2281012600581e706520cac8b38c1920dd000601e800100b20122000c03d020a26ec0258011018222fc02d809500ba00040ab824b0126026c05793810b1e125a02ec011007a012c45f805b038200f445f8011018226ec025800b00b6040417384fd012a01bc01d823526fa02345e380e5023a034c37185db015e02645d8828080b70054341880102420c5c16d830301e9012e060800b011a471400d80c50c420d843e58bc71e0d012603f8020807b00c4008800f001600f401080dd0092016489a91331b7e44f4104810d225e270c36d4049807a0084008800f007601240068063119e038a024c03d001e016466f403d801e00f4008800f00ae002c0b08fd0807b03746468039a38a002c01d800d03aa1dbc0ac82bd01fd00de0058317135a01dc16d83d107020dfc33981230c6100c6018803700360054005803900922d6c3108101053a0ae4272805b240a012c4dd803d0f96298c0fe9007201627ac7ff405b9eba3dac4948f6c809741a483c892920ed012601c8031006e004402c8e910016458400d806301b641048a2883311863cea01cc031007235f403780591d2100e6018803700361884080829d09ca00e46fd806f1d8500e600a80f31c1624a4704403780620054008800b00ae008406687fd1c12380410192b31186358a018c00f1fa50046005803b007200dc1cc801b00224494741911f01ba036c6dd812f2201004601d800b1f5e00ec0088037073200e40078fb10036005401d86650062189c02486af091e43fc06d8e408063199401d840b0fba110c36d81fd14c6289c0e38629006101264e08408807300ec01b8399001e39d401d90ef007603746d6800b21da04bc87380db001a333201bc0110076003c005819d004e008401b803921da43bc87980b321ea0534448825121cd) (q (ReplayFast.packedGroup 5 0x104013801f0036002403182dd065200046578ca7196249cc65440278002007c16e930d0edd00360068008803308dc98687a68013000401d8019003a007c3b78301053a2cfc00482dd089e0bac1d78029005a009c036814a804f000400f84af0f7a027c09c8043004d00a6000801f144e075400d8017022d0076000801f003a009200cc07d0031009e0009147228244fc93991488033002462a40178002007c00d814903aa00d2008c04118c2317c62e8c2b0fda3162004c2dd261a00049cc801e800f009c00c8011000e00240d9800107d6316c2778c4a8023009c00c8007006200640138009000e03740088679002e103c1f5891509ca008c5588c2d155e012c5258c8300a231ea00bc02909de31e2008c011002e2a74014c7ab1a39005e2078915149a31fa008c0011a1e103c1f58a071a2900361418022800f00ec00380d7001a002401280110055001e0048017000e020c010c025167e0b543b7400780120034003802903aa003401782ef11ad005e006800703aa002446d8a27002e018446b40178076289c0fe81d5001a06e414e82cb00a60044004929f07e6071401982dd0816000414383eb047e13bc5874011801a0754004815f144e011c0008041144e08943b7800d01b6018c011801111b60a5c04893d101c5004600681d502be00dc3b78b3f000e0b540de82ef01122c8a004c00903da00440ea876f053a01b412980450045004600b80110027018c626401180121c940f683c500220b3c0104011802e0192004c5c9002600245df81d50022031a004c04f0026005c02c80db0012015a02cc85f1fc63fe43cf90008027013c00b801300b2217c6bf93bd1fc5016606d803900af0c4472040138076005c5df82cf11b607540094011802e27e416788db0021013e027803b002e015c015803080af000406b8c90809f00c40008041002e00e402787bd028a209c74540398076052a00cc02700ae00e42e4806700b6006402c87bd00b90166020913500b236fc3b687b72279019e646803b0002016c14180170032109c01585950f7a019c82440398072016e0008fcc8073364c01380570072006402d80671b0a0102033c03b00820064213800d00560374038405b9fb2009c02b8a01003101664e1913480733234012d1c5001a075401c8025006a03b200cc0190506008c03e401980b23f2c04f80410032016c1958067187201041c68cf680cf038c02040198082006400680db144e037c0fe89211c99006661c804119ee08241c68921062e0064652405b9d4e028c67f405980463a1a02bc041004e015c646800d000e289c0fe8059124201b406d813680b3008c0364057804e) (ReplayFast.packedGroup 4 0x400f801b0006236c037800d002e3132006c0010006007c00d849b0a3627e4167801500f602b2001c001003e002400687250006007400d806300160044007800119c633845c68ca280070004008801f001a003c010809f00063a2c74489551c950086000806d0022007c006800f0012008420587dd0886010469e8e8f041205aa010c0411a7a3a347488e8f12ea0d4430340118082000400f800d00360154008806f095e027c0018f7f0446395472e81271cb50046000800d003e015400787250012006c01080111cae007465640218002003400f8055001e006c0088021001638b2010c03b0002003400f80790e4a00240268f7f0efa123c22187dd081600746538a8b19610076000801f03aa2cfc02440118776037c03680390021003e000800e801b000400f800d050600940118c4c801b0004004801f001a007459f876f00420f1c092401d8002007c00d800d00c6002c00e8ce119c62554651401d800201044138caf194e31ac53487ad0f0225bc3e9838f0a8e0362006c001001a390462d8c4b0f5a319200cc00118b631644aa8c4e801b000401d8009003e1dbc00e8021164623144c5400980760004006801f0036002406e802700c61a4416e82eb078a0f241d18023005200f400c402980824f4414540278012008c16e828b0002))) (q (ReplayFast.packedGroup 2 0xec00681fd003e006c00188db0012003c0088c5d00da31845048c5f261e3062008c0410002007c00d8063004600444908ca6802300040208023003e006c031800b00be00160208001003e006c031800301d225546598cad1962049c2478cab000a10ba007c0010076007c0ea8b3f003a0714036929e801b) (q (ReplayFast.packedGroup 1 0xc513800500163132002c001003e000c513801b0026000400f8003144e323c0048001003e000c513800519210026000801f0006289c00c40038002) (ReplayFast.packedGroup 0 0xfc0038001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40022 : (runProg 6 (evenMask 217) (s40022,get4 s40022 0) p40022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u83 Z2605 83) 113) 115)
  have u119 := (R u115 (R u113 (R u83 Z2614 83) 113) 115)
  have u123 := (R u115 (R u113 (R u83 Z2616 83) 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s40022 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4779,(R (R Z7389 u11 11) u75 75),(R u65 Z20 65)⟩,⟨Z1101,Z5713,Z1101,Z1101⟩,⟨(R u35 Z1770 35),Z6652,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2472 112),(R Z7027 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z296,Z5066,(R Z7488 u123 123),Z296⟩,⟨Z1250,Z5849,Z1250,Z1250⟩,⟨Z1974,(R (R Z6762 u4 4) u123 123),Z1974,Z1974⟩,⟨Z2965,(R Z7115 u7 7),Z2965,Z2965⟩⟩,⟨⟨Z510,Z5192,(R Z7665 u123 123),Z510⟩,⟨(R u96 Z1440 96),(R (R Z6148 u7 7) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2166,(R Z6856 u4 4),Z2166,Z2166⟩,⟨Z3192,(R Z7196 u116 116),Z3192,Z3192⟩⟩,⟨⟨Z765,Z5477,Z7747,Z765⟩,⟨(R u96 Z1557 96),(R Z6336 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R (R (R Z6930 u11 11) u75 75) u123 123),Z2326,Z2326⟩,⟨Z3575,(R (R Z7300 u11 11) u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z179,Z4892,Z7408,Z179⟩,⟨Z1131,Z5748,Z1131,Z1131⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6698 u119 119),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2646,(R (R Z7047 u7 7) u116 116),Z2646,Z2646⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z5097,(R Z7527 u119 119),(R (R Z378 u4 4) u7 7)⟩,⟨Z1315,Z5887,Z1315,Z1315⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6781 u4 4),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z3009,(R (R Z7133 u7 7) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z622,Z5267,Z7681,Z622⟩,⟨Z1477,(R Z6228 u123 123),Z1477,Z1477⟩,⟨Z2185,(R (R Z6874 u4 4) u119 119),Z2185,Z2185⟩,⟨(R (R Z3259 u119 119) u123 123),Z7230,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5540,(R Z7768 u123 123),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u32 Z1582 32),Z6456,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,(R Z6953 u116 116),Z2342,Z2342⟩,⟨Z3708,(R (R (R Z7318 u11 11) u75 75) u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4959,(R Z7440 u119 119),(R u65 Z231 65)⟩,⟨Z1163,Z5778,Z1163,Z1163⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6726 u4 4),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2774,(R (R (R Z7065 u7 7) u11 11) u75 75),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z449 65),Z5143,(R (R Z7555 u116 116) u123 123),(R u65 Z449 65)⟩,⟨Z1343,(R Z6012 u4 4),Z1343,Z1343⟩,⟨(R u112 Z2071 112),(R Z6801 u4 4),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3099 u116 116) u123 123),(R (R Z7158 u7 7) u116 116),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z660,Z5360,(R Z7706 u116 116),Z660⟩,⟨Z1502,(R (R (R Z6270 u11 11) u75 75) u116 116),Z1502,Z1502⟩,⟨(R u48 Z2243 48),(R Z6893 u7 7),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,Z7247,Z3339,Z3339⟩⟩,⟨⟨(R u115 (R u83 Z971 83) 115),Z5585,(R Z7825 u123 123),(R u115 (R u83 Z971 83) 115)⟩,⟨(R u32 Z1640 32),(R Z6510 u116 116),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),Z6984,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3831,(R (R Z7348 u11 11) u75 75),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z276,Z5032,Z7471,Z276⟩,⟨(R u32 Z1212 32),Z5819,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1955,(R (R (R Z6744 u4 4) u7 7) u119 119),Z1955,Z1955⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7084 u7 7),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z492,Z5172,Z7640,Z492⟩,⟨Z1373,(R Z6088 u119 119),Z1373,Z1373⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6831 u4 4),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3147,(R (R Z7177 u11 11) u75 75),Z3147,Z3147⟩⟩,⟨⟨Z697,Z5420,(R Z7723 u119 119),Z697⟩,⟨Z1518,Z6308,Z1518,Z1518⟩,⟨(R u112 Z2286 112),Z6912,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3454,(R (R Z7281 u116 116) u123 123),Z3454,Z3454⟩⟩,⟨⟨Z1042,Z5659,(R (R Z7851 u119 119) u123 123),Z1042⟩,⟨(R u96 Z1657 96),Z6612,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2427 u175 175),(R Z7010 u116 116),(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3883,(R (R (R Z7373 u11 11) u75 75) u119 119),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4848,(R (R (R (R Z7393 u11 11) u75 75) u119 119) u123 123),(R u65 Z62 65)⟩,⟨Z1105,Z5723,Z1105,Z1105⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R Z6668 u116 116) u123 123),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2476 112),(R Z7031 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z329,Z5071,(R Z7506 u116 116),Z329⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5858,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1978 35),(R (R (R Z6767 u4 4) u11 11) u75 75),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7120 u7 7),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z588 u11 11),Z5217,(R Z7669 u119 119),(R Z588 u11 11)⟩,⟨(R u96 Z1450 96),(R (R Z6164 u7 7) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,(R Z6860 u4 4),Z2170,Z2170⟩,⟨Z3206,(R Z7200 u123 123),Z3206,Z3206⟩⟩,⟨⟨(R Z775 u75 75),Z5495,(R Z7752 u123 123),(R Z775 u75 75)⟩,⟨(R u96 Z1561 96),(R Z6343 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6935,Z2330,Z2330⟩,⟨Z3595,(R (R Z7304 u11 11) u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z185,Z4903,Z7424,Z185⟩,⟨Z1138,Z5757,Z1138,Z1138⟩,⟨Z1873,Z6708,Z1873,Z1873⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7051 u7 7) u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z383,Z5109,(R Z7540 u116 116),Z383⟩,⟨Z1325,(R Z5956 u4 4),Z1325,Z1325⟩,⟨(R u48 Z2041 48),(R (R Z6787 u4 4) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7145 u7 7),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5284,(R Z7685 u123 123),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1483,(R (R Z6238 u11 11) u75 75),Z1483,Z1483⟩,⟨Z2189,(R (R Z6878 u4 4) u119 119),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7234 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5547,Z7800,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1602 96),(R Z6472 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,Z6958,Z2346,Z2346⟩,⟨Z3741,(R (R Z7335 u11 11) u75 75),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4988,Z7445,(R u65 Z238 65)⟩,⟨Z1177,Z5787,Z1177,Z1177⟩,⟨Z1928,(R Z6730 u4 4),Z1928,Z1928⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7070 u7 7),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z459,Z5147,(R Z7559 u123 123),Z459⟩,⟨Z1350,(R (R Z6038 u11 11) u75 75),Z1350,Z1350⟩,⟨Z2083,(R Z6805 u4 4),Z2083,Z2083⟩,⟨Z3105,(R (R Z7163 u7 7) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z666,Z5381,(R Z7710 u123 123),Z666⟩,⟨Z1506,(R (R (R Z6278 u11 11) u75 75) u119 119),Z1506,Z1506⟩,⟨(R u48 Z2254 48),(R (R Z6897 u7 7) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3394,Z7256,Z3394,Z3394⟩⟩,⟨⟨Z1002,Z5616,(R Z7829 u119 119),Z1002⟩,⟨(R u96 Z1645 96),Z6532,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R Z6988 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3862,(R (R Z7352 u11 11) u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z283,Z5040,(R (R Z7475 u116 116) u119 119),Z283⟩,⟨(R u32 Z1219 32),Z5830,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1959,(R (R (R Z6748 u4 4) u11 11) u75 75),Z1959,Z1959⟩,⟨Z2853,(R (R Z7089 u7 7) u116 116),Z2853,Z2853⟩⟩,⟨⟨Z498,Z5176,Z7645,Z498⟩,⟨(R u83 Z1397 83),(R (R (R Z6108 u7 7) u11 11) u75 75),(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2140,(R (R Z6835 u4 4) u119 119),Z2140,Z2140⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7182 u11 11) u75 75) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z714,Z5439,(R Z7727 u119 119),Z714⟩,⟨(R u32 Z1523 32),Z6312,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z6916,Z2300,Z2300⟩,⟨Z3463,(R Z7285 u123 123),Z3463,Z3463⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5679,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6623 u123 123),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),(R Z7014 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4744,(R (R (R Z7377 u11 11) u75 75) u116 116),Z4744,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4861,(R (R (R Z7397 u11 11) u75 75) u123 123),(R u65 Z66 65)⟩,⟨Z1121,Z5729,Z1121,Z1121⟩,⟨Z1830,Z6680,Z1830,Z1830⟩,⟨(R u112 Z2480 112),(R Z7036 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z346,Z5081,(R Z7516 u116 116),Z346⟩,⟨Z1286,Z5865,Z1286,Z1286⟩,⟨Z1991,(R (R (R Z6772 u4 4) u11 11) u75 75),Z1991,Z1991⟩,⟨Z2991,(R (R Z7124 u7 7) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z606,Z5258,(R Z7673 u116 116),Z606⟩,⟨(R u96 Z1457 96),Z6174,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2177,(R Z6864 u4 4),Z2177,Z2177⟩,⟨Z3211,Z7208,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5505,(R Z7758 u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),Z6356,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,Z6941,Z2334,Z2334⟩,⟨Z3617,(R (R Z7309 u11 11) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4914,(R Z7430 u119 119),(R Z189 u67 67)⟩,⟨Z1142,Z5764,Z1142,Z1142⟩,⟨Z1899,(R Z6716 u4 4),Z1899,Z1899⟩,⟨Z2748,(R (R (R Z7056 u7 7) u11 11) u75 75),Z2748,Z2748⟩⟩,⟨⟨Z392,Z5120,(R Z7546 u116 116),Z392⟩,⟨Z1333,(R Z5963 u4 4),Z1333,Z1333⟩,⟨(R u48 Z2048 48),(R (R Z6791 u4 4) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3055,(R Z7149 u7 7),Z3055,Z3055⟩⟩,⟨⟨Z650,Z5305,Z7690,Z650⟩,⟨Z1488,(R (R Z6250 u11 11) u75 75),Z1488,Z1488⟩,⟨(R u35 Z2206 35),(R (R Z6883 u4 4) u123 123),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7238,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z926,Z5564,(R Z7810 u123 123),Z926⟩,⟨(R u96 Z1606 96),(R Z6488 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6975,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3761,(R (R (R Z7339 u11 11) u75 75) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z261,Z5013,(R Z7449 u119 119),Z261⟩,⟨Z1188,Z5794,Z1188,Z1188⟩,⟨Z1934,(R (R Z6734 u4 4) u7 7),Z1934,Z1934⟩,⟨(R Z2786 u114 114),(R Z7075 u7 7),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z478,Z5153,(R Z7563 u119 119),Z478⟩,⟨Z1354,Z6056,Z1354,Z1354⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6822 u4 4),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3121,(R (R (R Z7168 u7 7) u119 119) u123 123),Z3121,Z3121⟩⟩,⟨⟨Z670,Z5400,(R Z7714 u119 119),Z670⟩,⟨Z1510,(R (R (R Z6286 u11 11) u75 75) u123 123),Z1510,Z1510⟩,⟨(R u112 Z2269 112),(R (R Z6901 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3432,Z7271,Z3432,Z3432⟩⟩,⟨⟨(R u83 Z1016 83),Z5632,(R Z7836 u116 116),(R u83 Z1016 83)⟩,⟨(R u96 Z1649 96),(R Z6553 u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6993,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3874,(R (R Z7357 u11 11) u75 75),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z287,Z5052,(R Z7479 u119 119),Z287⟩,⟨(R u96 Z1235 96),Z5836,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1966,(R Z6753 u4 4),Z1966,Z1966⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7093 u7 7) u123 123),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z502,Z5183,Z7649,Z502⟩,⟨(R u32 Z1419 32),(R Z6113 u7 7),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,(R Z6840 u4 4),Z2146,Z2146⟩,⟨Z3176,(R (R (R Z7186 u11 11) u75 75) u123 123),Z3176,Z3176⟩⟩,⟨⟨Z721,Z5456,Z7731,Z721⟩,⟨(R u32 Z1533 32),Z6322,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,(R (R Z6921 u11 11) u75 75),Z2308,Z2308⟩,⟨Z3512,(R Z7290 u123 123),Z3512,Z3512⟩⟩,⟨⟨Z1082,Z5697,Z1082,Z1082⟩,⟨Z1751,(R Z6630 u116 116),Z1751,Z1751⟩,⟨(R u112 Z2435 112),(R Z7018 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4752,(R (R (R Z7381 u11 11) u75 75) u123 123),Z4752,Z4752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4871,Z7404,(R u65 Z70 65)⟩,⟨Z1126,Z5743,Z1126,Z1126⟩,⟨Z1859,(R Z6689 u119 119),Z1859,Z1859⟩,⟨(R u112 Z2484 112),(R Z7041 u7 7),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z351 u67 67),Z5089,Z7521,(R Z351 u67 67)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5870,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R Z2025 u99 99),(R (R (R Z6776 u4 4) u11 11) u75 75),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7129 u7 7),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z5263,(R Z7677 u116 116),(R Z616 u75 75)⟩,⟨Z1471,(R Z6212 u116 116),Z1471,Z1471⟩,⟨Z2181,(R Z6868 u4 4),Z2181,Z2181⟩,⟨Z3234,Z7212,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5529,(R Z7763 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1578 32),(R Z6396 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z6945,Z2338,Z2338⟩,⟨Z3654,(R (R (R Z7314 u11 11) u75 75) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4926,Z7434,(R u65 Z221 65)⟩,⟨Z1146,Z5772,Z1146,Z1146⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6721 u4 4),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z7061 u7 7) u11 11) u75 75),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z405,Z5137,Z7551,Z405⟩,⟨Z1338,(R Z5992 u4 4),Z1338,Z1338⟩,⟨(R u112 Z2064 112),(R Z6796 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R Z7153 u7 7),Z3075,Z3075⟩⟩,⟨⟨Z654,Z5312,Z7694,Z654⟩,⟨Z1498,(R (R Z6264 u11 11) u75 75),Z1498,Z1498⟩,⟨(R (R (R Z2239 u75 75) u99 99) u123 123),(R Z6887 u7 7),(R (R (R Z2239 u75 75) u99 99) u123 123),(R (R (R Z2239 u75 75) u99 99) u123 123)⟩,⟨Z3331,Z7243,Z3331,Z3331⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5574,(R Z7817 u123 123),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z6503,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z6979,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3827,(R (R Z7343 u11 11) u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5019,Z7461,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1203 32),Z5810,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1950,(R (R Z6740 u4 4) u7 7),Z1950,Z1950⟩,⟨Z2807,(R Z7079 u7 7),Z2807,Z2807⟩⟩,⟨⟨Z486,Z5163,Z7635,Z486⟩,⟨Z1358,Z6072,Z1358,Z1358⟩,⟨Z2116,(R Z6826 u4 4),Z2116,Z2116⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7172 u7 7) u123 123),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z680,Z5407,(R Z7718 u116 116),Z680⟩,⟨Z1514,Z6294,Z1514,Z1514⟩,⟨(R u112 Z2279 112),Z6906,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3437,(R Z7276 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R u83 Z1023 83),Z5637,(R (R Z7844 u119 119) u123 123),(R u83 Z1023 83)⟩,⟨(R u96 Z1653 96),Z6566,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6998,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3878,(R (R Z7361 u11 11) u75 75),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z292,Z5058,(R (R Z7484 u119 119) u123 123),Z292⟩,⟨(R u96 Z1242 96),Z5841,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1970,(R (R Z6758 u4 4) u116 116),Z1970,Z1970⟩,⟨Z2946,(R Z7111 u7 7),Z2946,Z2946⟩⟩,⟨⟨Z506,Z5188,(R Z7661 u116 116),Z506⟩,⟨(R u32 Z1426 32),(R Z6128 u7 7),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,(R (R Z6844 u4 4) u119 119),Z2159,Z2159⟩,⟨Z3182,Z7191,Z3182,Z3182⟩⟩,⟨⟨(R Z747 u11 11),Z5463,Z7743,(R Z747 u11 11)⟩,⟨(R u96 Z1547 96),Z6330,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,(R (R (R Z6926 u11 11) u75 75) u116 116),Z2314,Z2314⟩,⟨Z3540,(R (R Z7295 u11 11) u75 75),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5706,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1760 u97 97),(R Z6639 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2457 48),(R Z7022 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4763,(R (R (R Z7385 u11 11) u75 75) u116 116),Z4763,Z4763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4812,(R (R (R Z7390 u11 11) u75 75) u123 123),(R u65 Z21 65)⟩,⟨Z1102,Z5715,Z1102,Z1102⟩,⟨(R u35 (R u3 Z1772 3) 35),(R Z6656 u116 116),(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u112 Z2473 112),Z7028,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z297,Z5068,Z7501,Z297⟩,⟨Z1254,Z5852,Z1254,Z1254⟩,⟨Z1975,(R Z6763 u4 4),Z1975,Z1975⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7116 u7 7) u123 123),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z511,Z5203,Z7666,Z511⟩,⟨(R u96 Z1444 96),(R Z6152 u7 7),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,(R (R Z6857 u4 4) u116 116),Z2167,Z2167⟩,⟨Z3193,Z7197,Z3193,Z3193⟩⟩,⟨⟨Z766,Z5480,Z7749,Z766⟩,⟨(R u96 Z1558 96),Z6338,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,(R (R Z6931 u11 11) u75 75),Z2327,Z2327⟩,⟨Z3577,(R (R (R Z7301 u11 11) u75 75) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z182,Z4899,(R Z7409 u123 123),Z182⟩,⟨Z1133,Z5749,Z1133,Z1133⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6699 u119 119),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2647,(R Z7048 u7 7),Z2647,Z2647⟩⟩,⟨⟨(R Z379 u4 4),Z5098,(R Z7529 u123 123),(R Z379 u4 4)⟩,⟨Z1316,(R (R Z5891 u11 11) u75 75),Z1316,Z1316⟩,⟨(R u48 Z2035 48),(R Z6782 u4 4),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,(R Z7134 u7 7),Z3018,Z3018⟩⟩,⟨⟨Z628,Z5270,(R Z7682 u119 119),Z628⟩,⟨Z1479,Z6232,Z1479,Z1479⟩,⟨Z2186,(R Z6875 u4 4),Z2186,Z2186⟩,⟨(R Z3260 u123 123),Z7231,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5541,(R Z7797 u116 116),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1599 96),Z6463,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,(R Z6955 u119 119),Z2343,Z2343⟩,⟨Z3710,(R (R Z7319 u11 11) u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4960,Z7441,(R u65 Z232 65)⟩,⟨(R (R Z1169 u7 7) u19 19),Z5783,(R (R Z1169 u7 7) u19 19),(R (R Z1169 u7 7) u19 19)⟩,⟨Z1924,(R (R Z6727 u4 4) u119 119),Z1924,Z1924⟩,⟨Z2775,(R (R (R (R Z7066 u7 7) u11 11) u75 75) u123 123),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z450 65),Z5144,(R Z7556 u116 116),(R u65 Z450 65)⟩,⟨Z1347,(R Z6020 u4 4),Z1347,Z1347⟩,⟨(R u112 Z2073 112),(R (R Z6802 u4 4) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R (R Z7159 u7 7) u116 116) u119 119),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z663,Z5362,Z7707,Z663⟩,⟨Z1503,(R (R (R Z6272 u11 11) u75 75) u116 116),Z1503,Z1503⟩,⟨(R u48 Z2247 48),(R Z6894 u7 7),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3341,Z7249,Z3341,Z3341⟩⟩,⟨⟨(R u115 (R u83 Z980 83) 115),Z5586,Z7826,(R u115 (R u83 Z980 83) 115)⟩,⟨(R u32 Z1642 32),(R Z6512 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z6985,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3859,(R (R (R Z7349 u11 11) u75 75) u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z277,Z5036,(R Z7472 u123 123),Z277⟩,⟨(R u32 Z1215 32),Z5825,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1956,(R (R Z6745 u4 4) u7 7),Z1956,Z1956⟩,⟨Z2840,(R Z7085 u7 7),Z2840,Z2840⟩⟩,⟨⟨Z495,Z5173,(R Z7641 u123 123),Z495⟩,⟨(R (R Z1381 u11 11) u19 19),Z6092,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6832 u4 4),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7178 u11 11) u75 75),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z702,Z5427,Z7724,Z702⟩,⟨(R u32 Z1520 32),Z6309,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6913 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3455,(R Z7282 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z1044,Z5668,Z1044,Z1044⟩,⟨(R u96 Z1658 96),(R Z6616 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z7011,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4733,(R (R Z7374 u11 11) u75 75),Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4850,(R (R (R Z7394 u11 11) u75 75) u119 119),(R u65 Z63 65)⟩,⟨Z1114,Z5724,Z1114,Z1114⟩,⟨Z1818,(R Z6670 u116 116),Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R (R Z7032 u119 119) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z336,Z5072,(R Z7510 u123 123),Z336⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5859,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1980,(R (R (R Z6768 u4 4) u11 11) u75 75),Z1980,Z1980⟩,⟨Z2984,(R Z7121 u7 7),Z2984,Z2984⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5224,Z7670,(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1451 96),(R Z6168 u7 7),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,(R (R Z6861 u4 4) u123 123),Z2171,Z2171⟩,⟨Z3207,Z7201,Z3207,Z3207⟩⟩,⟨⟨Z777,Z5497,Z7753,Z777⟩,⟨Z1570,(R Z6344 u123 123),Z1570,Z1570⟩,⟨Z2331,Z6936,Z2331,Z2331⟩,⟨Z3614,(R (R (R Z7305 u11 11) u75 75) u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z186,Z4904,Z7427,Z186⟩,⟨Z1139,Z5759,Z1139,Z1139⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6713 u4 4) u7 7),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7052 u7 7),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z385,Z5111,Z7541,Z385⟩,⟨Z1327,(R (R Z5958 u4 4) u7 7),Z1327,Z1327⟩,⟨(R u48 Z2044 48),(R Z6788 u4 4),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7146 u7 7) u116 116),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5293,Z7686,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1484,(R (R Z6240 u11 11) u75 75),Z1484,Z1484⟩,⟨(R u35 Z2191 35),(R (R (R Z6879 u4 4) u119 119) u123 123),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7235,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z5561,(R Z7801 u123 123),Z920⟩,⟨(R u96 Z1603 96),Z6476,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,Z6971,Z2347,Z2347⟩,⟨Z3758,(R (R Z7336 u11 11) u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4989,Z7446,(R u65 Z239 65)⟩,⟨(R u83 Z1180 83),Z5788,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1930,(R (R Z6731 u4 4) u7 7),Z1930,Z1930⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7071 u7 7),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z471,Z5149,Z7560,Z471⟩,⟨Z1351,(R (R Z6040 u11 11) u75 75),Z1351,Z1351⟩,⟨Z2084,(R Z6818 u4 4),Z2084,Z2084⟩,⟨Z3108,(R (R Z7165 u7 7) u123 123),Z3108,Z3108⟩⟩,⟨⟨Z667,Z5389,Z7711,Z667⟩,⟨Z1507,(R (R (R Z6280 u11 11) u75 75) u119 119),Z1507,Z1507⟩,⟨(R u48 Z2255 48),(R Z6898 u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3395,Z7265,Z3395,Z3395⟩⟩,⟨⟨Z1004,Z5624,(R Z7830 u123 123),Z1004⟩,⟨(R u96 Z1646 96),Z6538,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6989,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3863,(R (R Z7354 u11 11) u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z284,Z5043,(R Z7476 u116 116),Z284⟩,⟨(R u32 Z1221 32),Z5831,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1960,(R Z6749 u4 4),Z1960,Z1960⟩,⟨Z2865,(R Z7090 u7 7),Z2865,Z2865⟩⟩,⟨⟨Z499,Z5179,(R Z7646 u116 116),Z499⟩,⟨(R (R Z1409 u75 75) u123 123),(R Z6110 u7 7),(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,⟨Z2141,(R Z6836 u4 4),Z2141,Z2141⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7183 u11 11) u75 75),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z718,Z5453,(R (R Z7728 u119 119) u123 123),Z718⟩,⟨(R u32 Z1530 32),Z6318,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,(R (R Z6917 u11 11) u75 75),Z2302,Z2302⟩,⟨Z3465,(R Z7287 u119 119),Z3465,Z3465⟩⟩,⟨⟨Z1070,Z5681,Z1070,Z1070⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6624 u123 123),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z7015,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4745,(R (R Z7378 u11 11) u75 75),Z4745,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4862,Z7399,(R u65 Z67 65)⟩,⟨Z1122,Z5730,Z1122,Z1122⟩,⟨Z1832,(R Z6684 u123 123),Z1832,Z1832⟩,⟨(R u112 Z2481 112),(R (R (R Z7037 u7 7) u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z347 u67 67),Z5082,Z7517,(R Z347 u67 67)⟩,⟨Z1292,Z5867,Z1292,Z1292⟩,⟨Z2007,(R (R (R (R Z6773 u4 4) u11 11) u75 75) u116 116),Z2007,Z2007⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7125 u7 7),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z612 u75 75),Z5259,(R (R Z7674 u116 116) u119 119),(R Z612 u75 75)⟩,⟨(R u96 Z1458 96),Z6196,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2178,(R (R Z6865 u4 4) u119 119),Z2178,Z2178⟩,⟨Z3222,(R Z7209 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5507,(R Z7759 u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),(R Z6380 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,(R Z6942 u119 119),Z2335,Z2335⟩,⟨Z3618,(R (R Z7310 u11 11) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4915,Z7431,(R Z190 u67 67)⟩,⟨Z1143,Z5767,Z1143,Z1143⟩,⟨Z1901,(R Z6717 u4 4),Z1901,Z1901⟩,⟨Z2749,(R (R (R Z7057 u7 7) u11 11) u75 75),Z2749,Z2749⟩⟩,⟨⟨Z401,Z5122,Z7547,Z401⟩,⟨Z1335,(R Z5964 u4 4),Z1335,Z1335⟩,⟨(R u48 Z2050 48),(R Z6792 u4 4),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3060,(R (R Z7150 u7 7) u123 123),Z3060,Z3060⟩⟩,⟨⟨Z651,Z5306,(R Z7691 u116 116),Z651⟩,⟨Z1489,(R (R Z6252 u11 11) u75 75),Z1489,Z1489⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6884 u7 7),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7240,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z5565,Z7811,(R Z930 u81 81)⟩,⟨(R u96 Z1607 96),Z6492,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R Z6976 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3762,(R (R Z7340 u11 11) u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z262,Z5014,Z7450,Z262⟩,⟨(R u83 Z1191 83),Z5801,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1940,(R (R Z6736 u4 4) u7 7),Z1940,Z1940⟩,⟨Z2795,(R (R Z7076 u7 7) u116 116),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5155,(R Z7564 u123 123),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1355,Z6060,Z1355,Z1355⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6823 u4 4) u116 116),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7169 u7 7) u119 119),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z671,Z5404,Z7715,Z671⟩,⟨Z1511,(R (R (R Z6288 u11 11) u75 75) u123 123),Z1511,Z1511⟩,⟨(R u112 Z2273 112),Z6902,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3433,(R Z7272 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u83 Z1017 83),Z5634,(R (R (R Z7838 u116 116) u119 119) u123 123),(R u83 Z1017 83)⟩,⟨(R u96 Z1650 96),(R Z6554 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6994,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3875,(R (R (R Z7358 u11 11) u75 75) u119 119),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z289,Z5053,(R Z7481 u123 123),Z289⟩,⟨(R u96 Z1236 96),Z5837,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1967,(R Z6754 u4 4),Z1967,Z1967⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7094 u7 7),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z503,Z5184,(R Z7650 u123 123),Z503⟩,⟨(R u32 Z1420 32),(R Z6115 u7 7),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,(R Z6841 u4 4),Z2153,Z2153⟩,⟨Z3179,(R (R Z7187 u11 11) u75 75),Z3179,Z3179⟩⟩,⟨⟨Z723,Z5458,(R Z7732 u123 123),Z723⟩,⟨(R u32 Z1534 32),Z6323,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R (R Z6922 u11 11) u75 75),Z2310,Z2310⟩,⟨Z3515,Z7291,Z3515,Z3515⟩⟩,⟨⟨(R Z1089 u81 81),Z5701,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1753,(R Z6632 u116 116),Z1753,Z1753⟩,⟨(R u112 Z2436 112),Z7019,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4757,(R (R Z7382 u11 11) u75 75),Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4874,(R Z7405 u116 116),(R u65 Z71 65)⟩,⟨Z1127,Z5744,Z1127,Z1127⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6692 u119 119),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u112 Z2485 112),(R Z7042 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z352 u67 67),Z5091,Z7523,(R Z352 u67 67)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5871,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2026 u99 99) u119 119),(R (R (R (R Z6777 u4 4) u11 11) u75 75) u123 123),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R Z2998 u114 114),(R Z7130 u7 7),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z617,Z5264,(R Z7678 u119 119),Z617⟩,⟨Z1472,(R Z6217 u119 119),Z1472,Z1472⟩,⟨Z2182,(R (R Z6869 u4 4) u116 116),Z2182,Z2182⟩,⟨Z3235,(R Z7213 u123 123),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5531,(R (R Z7764 u119 119) u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1579 32),Z6398,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,Z6948,Z2339,Z2339⟩,⟨Z3656,(R (R Z7315 u11 11) u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4931,Z7437,(R u65 Z225 65)⟩,⟨Z1147,Z5775,Z1147,Z1147⟩,⟨(R Z1919 u97 97),(R Z6723 u4 4),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R (R Z7062 u7 7) u11 11) u75 75) u116 116),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z437 65),Z5138,(R Z7552 u116 116),(R u65 Z437 65)⟩,⟨Z1340,(R Z6001 u4 4),Z1340,Z1340⟩,⟨(R u112 Z2065 112),(R Z6798 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3077,(R (R Z7154 u7 7) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z656,Z5334,(R Z7695 u123 123),Z656⟩,⟨Z1499,(R (R Z6265 u11 11) u75 75),Z1499,Z1499⟩,⟨(R (R (R Z2240 u75 75) u99 99) u123 123),(R Z6889 u7 7),(R (R (R Z2240 u75 75) u99 99) u123 123),(R (R (R Z2240 u75 75) u99 99) u123 123)⟩,⟨Z3333,(R Z7244 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5576,(R (R Z7819 u116 116) u119 119),(R (R Z934 u81 81) u114 114)⟩,⟨(R u32 Z1634 32),Z6505,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),(R Z6980 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3828,(R (R Z7345 u11 11) u75 75),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5020,(R Z7468 u116 116),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1206 32),Z5813,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1951,(R (R Z6741 u4 4) u7 7),Z1951,Z1951⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7080 u7 7) u123 123),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z488,Z5164,Z7636,Z488⟩,⟨Z1359,(R Z6080 u116 116),Z1359,Z1359⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6827 u4 4) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3134,(R (R Z7173 u11 11) u75 75),Z3134,Z3134⟩⟩,⟨⟨Z693,Z5414,(R (R Z7719 u116 116) u119 119),Z693⟩,⟨Z1515,Z6302,Z1515,Z1515⟩,⟨(R u112 Z2280 112),Z6907,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3439,(R Z7278 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z1027,Z5649,(R Z7846 u123 123),Z1027⟩,⟨(R u96 Z1654 96),Z6568,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R Z6999 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3879,(R (R Z7370 u11 11) u75 75),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z293,Z5062,(R Z7485 u119 119),Z293⟩,⟨(R u96 Z1244 96),Z5842,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1971,(R Z6759 u4 4),Z1971,Z1971⟩,⟨Z2958,(R (R Z7112 u7 7) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z507,Z5189,Z7662,Z507⟩,⟨(R u32 Z1430 32),(R Z6137 u7 7),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,(R Z6845 u4 4),Z2162,Z2162⟩,⟨Z3184,Z7192,Z3184,Z3184⟩⟩,⟨⟨(R Z748 u7 7),Z5464,(R Z7744 u119 119),(R Z748 u7 7)⟩,⟨(R u96 Z1548 96),Z6332,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,(R (R Z6927 u11 11) u75 75),Z2315,Z2315⟩,⟨Z3564,(R (R Z7296 u11 11) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5707,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6640 u119 119),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),(R (R Z7023 u116 116) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4767,(R (R (R (R Z7386 u11 11) u75 75) u116 116) u123 123),Z4767,Z4767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4816,(R (R Z7391 u11 11) u75 75),(R u65 Z28 65)⟩,⟨Z1103,Z5716,Z1103,Z1103⟩,⟨(R u35 (R u3 Z1774 3) 35),(R (R Z6660 u116 116) u119 119),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u112 Z2474 112),(R Z7029 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z298,Z5069,Z7502,Z298⟩,⟨Z1255,Z5856,Z1255,Z1255⟩,⟨Z1976,(R (R (R Z6764 u4 4) u11 11) u75 75),Z1976,Z1976⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7117 u7 7),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z565,Z5211,(R Z7667 u116 116),Z565⟩,⟨(R u96 Z1445 96),(R (R Z6156 u7 7) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,(R Z6858 u4 4),Z2168,Z2168⟩,⟨Z3202,(R Z7198 u119 119),Z3202,Z3202⟩⟩,⟨⟨(R Z773 u75 75),Z5484,(R Z7750 u119 119),(R Z773 u75 75)⟩,⟨(R u96 Z1559 96),Z6340,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,Z6932,Z2328,Z2328⟩,⟨Z3579,(R (R Z7302 u11 11) u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z183,Z4900,Z7410,Z183⟩,⟨Z1134,Z5751,Z1134,Z1134⟩,⟨(R Z1870 u116 116),(R Z6700 u119 119),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2648,(R (R Z7049 u7 7) u119 119),Z2648,Z2648⟩⟩,⟨⟨Z380,Z5100,Z7530,Z380⟩,⟨Z1317,Z5934,Z1317,Z1317⟩,⟨(R u48 Z2038 48),(R Z6783 u4 4),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7135 u7 7) u123 123),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z634,Z5273,(R (R Z7683 u119 119) u123 123),Z634⟩,⟨Z1480,(R (R Z6234 u11 11) u75 75),Z1480,Z1480⟩,⟨Z2187,(R (R Z6876 u4 4) u123 123),Z2187,Z2187⟩,⟨(R (R Z3262 u119 119) u123 123),(R Z7232 u116 116),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5543,Z7798,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1600 96),Z6464,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z6956,Z2344,Z2344⟩,⟨Z3733,(R (R Z7332 u11 11) u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4980,(R Z7442 u123 123),(R u65 Z233 65)⟩,⟨(R (R Z1173 u7 7) u19 19),Z5784,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨Z1925,(R Z6728 u4 4),Z1925,Z1925⟩,⟨Z2776,(R (R (R Z7067 u7 7) u11 11) u75 75),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z452 65),Z5145,(R Z7557 u119 119),(R u65 Z452 65)⟩,⟨Z1348,(R (R Z6024 u4 4) u123 123),Z1348,Z1348⟩,⟨(R u112 Z2074 112),(R Z6803 u4 4),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3101 u123 123),(R (R (R Z7161 u7 7) u116 116) u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z664,Z5372,(R Z7708 u119 119),Z664⟩,⟨Z1504,(R (R Z6274 u11 11) u75 75),Z1504,Z1504⟩,⟨(R u48 Z2248 48),(R (R Z6895 u7 7) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3392,Z7250,Z3392,Z3392⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5597,(R Z7827 u119 119),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R u96 Z1643 96),(R Z6517 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R Z6986 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3860,(R (R Z7350 u11 11) u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z281,Z5038,Z7473,Z281⟩,⟨(R u32 Z1216 32),Z5827,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1957,(R (R (R Z6746 u4 4) u7 7) u123 123),Z1957,Z1957⟩,⟨Z2841,(R Z7087 u7 7),Z2841,Z2841⟩⟩,⟨⟨Z496,Z5174,Z7642,Z496⟩,⟨(R (R Z1385 u11 11) u19 19),Z6100,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2136,(R (R Z6833 u4 4) u116 116),Z2136,Z2136⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7180 u11 11) u75 75),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z703,Z5429,(R Z7725 u123 123),Z703⟩,⟨(R u32 Z1521 32),Z6310,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z6914,Z2292,Z2292⟩,⟨Z3456,(R Z7283 u119 119),Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5669,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1712,Z6620,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z7012 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4741,(R (R (R Z7375 u11 11) u75 75) u123 123),Z4741,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4854,(R (R (R Z7395 u11 11) u75 75) u123 123),(R u65 Z64 65)⟩,⟨Z1115,Z5727,Z1115,Z1115⟩,⟨(R u35 Z1820 35),(R Z6672 u116 116),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2478 112),(R Z7033 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z340,Z5078,Z7514,Z340⟩,⟨Z1281,Z5861,Z1281,Z1281⟩,⟨(R u35 Z1988 35),(R (R (R Z6769 u4 4) u11 11) u75 75),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2985,(R (R Z7122 u7 7) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R Z591 u4 4),Z5240,(R Z7671 u123 123),(R Z591 u4 4)⟩,⟨(R u96 Z1452 96),(R (R Z6170 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2172,(R Z6862 u4 4),Z2172,Z2172⟩,⟨Z3208,Z7204,Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5498,(R Z7754 u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1572,Z6346,Z1572,Z1572⟩,⟨Z2332,Z6939,Z2332,Z2332⟩,⟨Z3615,(R (R Z7306 u11 11) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z187,Z4906,(R Z7428 u116 116),Z187⟩,⟨Z1140,Z5760,Z1140,Z1140⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6714 u4 4),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z7053 u7 7) u11 11) u75 75),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z386,Z5114,(R Z7542 u119 119),Z386⟩,⟨Z1328,(R (R Z5960 u4 4) u7 7),Z1328,Z1328⟩,⟨(R u48 Z2045 48),(R (R Z6789 u4 4) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R Z7147 u7 7),Z3052,Z3052⟩⟩,⟨⟨Z645,Z5303,(R Z7687 u123 123),Z645⟩,⟨Z1485,(R (R Z6245 u11 11) u75 75),Z1485,Z1485⟩,⟨(R u35 Z2197 35),(R (R Z6880 u4 4) u119 119),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7236 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z921,Z5562,(R Z7803 u116 116),Z921⟩,⟨(R u96 Z1604 96),(R Z6480 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z6972,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3759,(R (R (R Z7337 u11 11) u75 75) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z244,Z5001,(R Z7447 u116 116),Z244⟩,⟨(R u83 Z1185 83),Z5791,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z1931,(R (R (R (R Z6732 u4 4) u7 7) u11 11) u75 75),Z1931,Z1931⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7072 u7 7),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z472,Z5150,(R Z7561 u119 119),Z472⟩,⟨Z1352,Z6042,Z1352,Z1352⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6819 u4 4),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3109,(R Z7166 u7 7),Z3109,Z3109⟩⟩,⟨⟨Z668,Z5397,(R Z7712 u116 116),Z668⟩,⟨Z1508,(R (R Z6282 u11 11) u75 75),Z1508,Z1508⟩,⟨(R u48 Z2259 48),(R (R Z6899 u7 7) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3397,(R Z7266 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5626,(R Z7832 u123 123),(R (R Z1010 u4 4) u19 19)⟩,⟨(R u96 Z1647 96),Z6540,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R Z6990 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3864,(R (R Z7355 u11 11) u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z285,Z5045,(R (R Z7477 u116 116) u123 123),Z285⟩,⟨(R u96 Z1229 96),Z5832,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1962,(R Z6750 u4 4),Z1962,Z1962⟩,⟨Z2866,(R (R Z7091 u7 7) u119 119),Z2866,Z2866⟩⟩,⟨⟨Z500,Z5181,Z7647,Z500⟩,⟨(R u32 Z1414 32),(R Z6111 u7 7),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,(R (R Z6837 u4 4) u123 123),Z2144,Z2144⟩,⟨Z3158,(R (R (R Z7184 u11 11) u75 75) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z719,Z5454,(R Z7729 u119 119),Z719⟩,⟨(R u32 Z1531 32),Z6320,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R (R Z6918 u11 11) u75 75),Z2306,Z2306⟩,⟨Z3509,(R (R Z7288 u119 119) u123 123),Z3509,Z3509⟩⟩,⟨⟨Z1071,Z5692,Z1071,Z1071⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6628,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),(R Z7016 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4749,(R (R (R Z7379 u11 11) u75 75) u119 119),Z4749,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4864,Z7400,(R u65 Z68 65)⟩,⟨Z1124,Z5731,Z1124,Z1124⟩,⟨(R Z1844 u4 4),Z6686,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2482 112),(R Z7038 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z348 u67 67),Z5083,Z7519,(R Z348 u67 67)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5868,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2018,(R (R (R Z6774 u4 4) u11 11) u75 75),Z2018,Z2018⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7126 u7 7) u123 123),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z613 u75 75),Z5260,(R Z7675 u116 116),(R Z613 u75 75)⟩,⟨Z1463,Z6205,Z1463,Z1463⟩,⟨Z2179,(R Z6866 u4 4),Z2179,Z2179⟩,⟨Z3228,Z7210,Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5508,(R Z7761 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1576 32),Z6384,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2336,Z6943,Z2336,Z2336⟩,⟨Z3619,(R (R Z7312 u11 11) u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4916,(R Z7432 u123 123),(R Z191 u67 67)⟩,⟨Z1144,Z5770,Z1144,Z1144⟩,⟨Z1906,(R Z6719 u4 4),Z1906,Z1906⟩,⟨Z2750,(R (R (R Z7058 u7 7) u11 11) u75 75),Z2750,Z2750⟩⟩,⟨⟨Z403,Z5124,(R Z7548 u119 119),Z403⟩,⟨Z1336,(R (R (R Z5966 u4 4) u11 11) u75 75),Z1336,Z1336⟩,⟨(R u112 Z2058 112),(R Z6794 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3061,(R Z7151 u7 7),Z3061,Z3061⟩⟩,⟨⟨Z652,Z5309,Z7692,Z652⟩,⟨Z1490,(R (R Z6254 u11 11) u75 75),Z1490,Z1490⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R (R Z6885 u7 7) u11 11) u75 75),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7241,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5566,(R (R Z7813 u119 119) u123 123),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z6494,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6977,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3763,(R (R (R Z7341 u11 11) u75 75) u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z263,Z5015,(R Z7451 u123 123),Z263⟩,⟨(R Z1198 u119 119),Z5807,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1943,(R (R Z6737 u4 4) u7 7),Z1943,Z1943⟩,⟨Z2796,(R Z7077 u7 7),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5156,Z7565,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1356,Z6062,Z1356,Z1356⟩,⟨Z2110,(R Z6824 u4 4),Z2110,Z2110⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7170 u7 7) u123 123),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z676,Z5405,(R Z7716 u123 123),Z676⟩,⟨Z1512,(R (R Z6290 u11 11) u75 75),Z1512,Z1512⟩,⟨(R u112 Z2274 112),Z6903,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3434,Z7273,Z3434,Z3434⟩⟩,⟨⟨(R u83 Z1018 83),Z5635,(R (R Z7839 u116 116) u119 119),(R u83 Z1018 83)⟩,⟨(R u96 Z1651 96),(R Z6556 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6996,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3876,(R (R Z7359 u11 11) u75 75),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z290,Z5055,Z7482,Z290⟩,⟨(R u96 Z1238 96),Z5839,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1968,(R Z6756 u4 4),Z1968,Z1968⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7108 u7 7),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z504,Z5185,Z7651,Z504⟩,⟨(R u32 Z1424 32),(R Z6116 u7 7),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2156,(R (R Z6842 u4 4) u116 116),Z2156,Z2156⟩,⟨Z3180,Z7188,Z3180,Z3180⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z5459,Z7741,(R (R Z745 u7 7) u11 11)⟩,⟨(R u32 Z1535 32),Z6324,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,(R (R Z6924 u11 11) u75 75),Z2312,Z2312⟩,⟨Z3528,(R Z7292 u123 123),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5702,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1756,Z6636,Z1756,Z1756⟩,⟨(R u112 Z2437 112),(R Z7020 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4758,(R (R (R Z7383 u11 11) u75 75) u116 116),Z4758,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z4875,Z7406,Z87⟩,⟨Z1128,Z5745,Z1128,Z1128⟩,⟨(R Z1866 u99 99),(R (R Z6696 u119 119) u123 123),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2487 112),(R Z7045 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z5095,Z7524,Z353⟩,⟨Z1307,Z5872,Z1307,Z1307⟩,⟨(R Z2027 u119 119),(R (R (R Z6778 u4 4) u11 11) u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3005,(R (R Z7131 u7 7) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z618,Z5265,Z7679,Z618⟩,⟨Z1473,(R Z6220 u119 119),Z1473,Z1473⟩,⟨Z2183,(R (R (R Z6872 u4 4) u116 116) u123 123),Z2183,Z2183⟩,⟨Z3253,Z7214,Z3253,Z3253⟩⟩,⟨⟨Z883,Z5537,(R Z7765 u119 119),Z883⟩,⟨(R u32 Z1580 32),Z6400,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6951,Z2340,Z2340⟩,⟨Z3660,(R (R (R Z7316 u11 11) u75 75) u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4932,(R Z7438 u116 116),(R u65 Z226 65)⟩,⟨Z1148,Z5776,Z1148,Z1148⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6724 u4 4),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z7063 u7 7) u11 11) u75 75),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z440 65),Z5139,(R (R Z7553 u116 116) u119 119),(R u65 Z440 65)⟩,⟨Z1341,(R Z6003 u4 4),Z1341,Z1341⟩,⟨(R u112 Z2067 112),(R Z6799 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3078,(R Z7155 u7 7),Z3078,Z3078⟩⟩,⟨⟨Z657,Z5353,Z7696,Z657⟩,⟨Z1500,(R (R Z6266 u11 11) u75 75),Z1500,Z1500⟩,⟨(R (R (R Z2241 u75 75) u99 99) u123 123),(R Z6890 u7 7),(R (R (R Z2241 u75 75) u99 99) u123 123),(R (R (R Z2241 u75 75) u99 99) u123 123)⟩,⟨Z3335,Z7245,Z3335,Z3335⟩⟩,⟨⟨(R u83 Z967 83),Z5580,(R Z7822 u116 116),(R u83 Z967 83)⟩,⟨(R u32 Z1636 32),Z6507,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6981,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3829,(R (R Z7346 u11 11) u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5028,Z7469,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z5815,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1953,(R (R (R Z6742 u4 4) u7 7) u116 116),Z1953,Z1953⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7081 u7 7),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z489,Z5167,Z7638,Z489⟩,⟨Z1360,Z6084,Z1360,Z1360⟩,⟨(R Z2131 u97 97),(R Z6828 u4 4),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3135,(R (R Z7174 u11 11) u75 75),Z3135,Z3135⟩⟩,⟨⟨Z694,Z5416,(R (R Z7721 u116 116) u123 123),Z694⟩,⟨Z1516,Z6304,Z1516,Z1516⟩,⟨(R u112 Z2281 112),Z6909,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3451,(R (R Z7279 u116 116) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z1029,Z5651,(R Z7848 u123 123),Z1029⟩,⟨(R u96 Z1655 96),Z6604,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z7000,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3880,(R (R (R Z7371 u11 11) u75 75) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z294,Z5063,(R Z7486 u123 123),Z294⟩,⟨(R u96 Z1245 96),Z5847,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1972,(R (R Z6760 u4 4) u119 119),Z1972,Z1972⟩,⟨Z2959,(R Z7113 u7 7),Z2959,Z2959⟩⟩,⟨⟨Z508,Z5190,(R Z7663 u119 119),Z508⟩,⟨(R u32 Z1431 32),(R Z6140 u7 7),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,(R (R Z6846 u4 4) u123 123),Z2164,Z2164⟩,⟨Z3189,Z7194,Z3189,Z3189⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5473,Z7745,(R (R Z749 u7 7) u11 11)⟩,⟨(R u96 Z1549 96),(R Z6333 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2318,(R (R (R Z6928 u11 11) u75 75) u119 119),Z2318,Z2318⟩,⟨Z3566,(R (R Z7297 u11 11) u75 75),Z3566,Z3566⟩⟩,⟨⟨Z1095,Z5708,Z1095,Z1095⟩,⟨(R (R Z1762 u97 97) u114 114),Z6644,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R (R Z7025 u116 116) u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4773,(R (R (R Z7387 u11 11) u75 75) u116 116),Z4773,Z4773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4831,(R (R (R Z7392 u11 11) u75 75) u119 119),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1104,Z5720,Z1104,Z1104⟩,⟨(R u35 (R u3 Z1783 3) 35),(R Z6664 u116 116),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨(R u112 Z2475 112),Z7030,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z299,Z5070,Z7505,Z299⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5857,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1977,(R (R (R Z6765 u4 4) u11 11) u75 75),Z1977,Z1977⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7118 u7 7),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z5213,Z7668,(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1446 96),(R Z6160 u7 7),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2169,(R (R Z6859 u4 4) u119 119),Z2169,Z2169⟩,⟨Z3205,Z7199,Z3205,Z3205⟩⟩,⟨⟨Z774,Z5488,Z7751,Z774⟩,⟨(R u96 Z1560 96),(R Z6341 u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z6934,Z2329,Z2329⟩,⟨Z3589,(R (R (R Z7303 u11 11) u75 75) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z184,Z4902,Z7423,Z184⟩,⟨Z1137,Z5752,Z1137,Z1137⟩,⟨Z1871,(R Z6704 u123 123),Z1871,Z1871⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7050 u7 7),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z382,Z5101,Z7539,Z382⟩,⟨Z1322,Z5942,Z1322,Z1322⟩,⟨(R u48 Z2039 48),(R Z6786 u4 4),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7136 u7 7),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5280,(R Z7684 u119 119),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1481,(R (R Z6236 u11 11) u75 75),Z1481,Z1481⟩,⟨Z2188,(R Z6877 u4 4),Z2188,Z2188⟩,⟨Z3264,Z7233,Z3264,Z3264⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5544,(R Z7799 u119 119),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1601 96),Z6468,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,(R Z6957 u123 123),Z2345,Z2345⟩,⟨Z3735,(R (R Z7333 u11 11) u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4984,Z7443,(R u65 Z237 65)⟩,⟨(R u83 Z1175 83),Z5785,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1927,(R (R Z6729 u4 4) u123 123),Z1927,Z1927⟩,⟨Z2780,(R Z7068 u7 7),Z2780,Z2780⟩⟩,⟨⟨(R Z455 u75 75),Z5146,Z7558,(R Z455 u75 75)⟩,⟨Z1349,(R Z6032 u7 7),Z1349,Z1349⟩,⟨(R u112 Z2076 112),(R (R Z6804 u4 4) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R Z7162 u7 7) u116 116),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z665,Z5375,Z7709,Z665⟩,⟨Z1505,(R (R Z6276 u11 11) u75 75),Z1505,Z1505⟩,⟨(R u48 Z2249 48),(R Z6896 u7 7),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3393,Z7252,Z3393,Z3393⟩⟩,⟨⟨Z989,Z5601,(R (R Z7828 u119 119) u123 123),Z989⟩,⟨(R u96 Z1644 96),(R Z6528 u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6987,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3861,(R (R (R Z7351 u11 11) u75 75) u123 123),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z282,Z5039,(R Z7474 u116 116),Z282⟩,⟨(R u32 Z1218 32),Z5828,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1958,(R (R Z6747 u4 4) u7 7),Z1958,Z1958⟩,⟨Z2852,(R Z7088 u7 7),Z2852,Z2852⟩⟩,⟨⟨Z497,Z5175,Z7644,Z497⟩,⟨(R u83 Z1388 83),(R (R (R Z6106 u7 7) u11 11) u75 75),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2138,(R Z6834 u4 4),Z2138,Z2138⟩,⟨(R Z3155 u117 117),(R (R Z7181 u11 11) u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z704,Z5436,Z7726,Z704⟩,⟨(R u32 Z1522 32),Z6311,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6915 u123 123),Z2295,Z2295⟩,⟨Z3460,Z7284,Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5671,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1723,(R Z6621 u123 123),Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z7013,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4743,(R (R Z7376 u11 11) u75 75),Z4743,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4860,(R (R Z7396 u11 11) u75 75),(R u65 Z65 65)⟩,⟨Z1119,Z5728,Z1119,Z1119⟩,⟨(R u35 Z1821 35),(R Z6676 u119 119),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2479 112),(R Z7034 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z341,Z5080,Z7515,Z341⟩,⟨Z1283,Z5862,Z1283,Z1283⟩,⟨(R u35 Z1989 35),(R (R (R Z6771 u4 4) u11 11) u75 75),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2988,(R Z7123 u7 7),Z2988,Z2988⟩⟩,⟨⟨Z605,Z5242,Z7672,Z605⟩,⟨(R u96 Z1456 96),(R (R Z6172 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,(R (R Z6863 u4 4) u116 116),Z2176,Z2176⟩,⟨Z3210,Z7207,Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5501,(R (R Z7755 u116 116) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),Z6348,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,(R Z6940 u116 116),Z2333,Z2333⟩,⟨Z3616,(R (R Z7308 u11 11) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4910,Z7429,(R Z188 u67 67)⟩,⟨Z1141,Z5761,Z1141,Z1141⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6715 u4 4) u11 11) u75 75),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2734,(R (R (R Z7054 u7 7) u11 11) u75 75),Z2734,Z2734⟩⟩,⟨⟨Z389,Z5116,Z7545,Z389⟩,⟨Z1329,(R Z5961 u4 4),Z1329,Z1329⟩,⟨(R u48 Z2047 48),(R Z6790 u4 4),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3054,(R (R Z7148 u7 7) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z647,Z5304,Z7689,Z647⟩,⟨Z1486,(R (R Z6246 u11 11) u75 75),Z1486,Z1486⟩,⟨(R u35 Z2203 35),(R (R Z6881 u4 4) u123 123),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7237,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z923,Z5563,(R (R Z7806 u116 116) u123 123),Z923⟩,⟨(R u96 Z1605 96),Z6484,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6974,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3760,(R (R Z7338 u11 11) u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z247,Z5007,Z7448,Z247⟩,⟨(R u83 Z1186 83),Z5792,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1932,(R (R Z6733 u4 4) u7 7),Z1932,Z1932⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7074 u7 7),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z475,Z5151,(R (R Z7562 u119 119) u123 123),Z475⟩,⟨Z1353,Z6044,Z1353,Z1353⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6821 u4 4),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3115,(R (R Z7167 u7 7) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z669,Z5399,Z7713,Z669⟩,⟨Z1509,(R (R Z6284 u11 11) u75 75),Z1509,Z1509⟩,⟨(R u48 Z2261 48),(R Z6900 u7 7),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3399,Z7269,Z3399,Z3399⟩⟩,⟨⟨(R Z1015 u4 4),Z5631,(R (R Z7833 u116 116) u119 119),(R Z1015 u4 4)⟩,⟨(R u96 Z1648 96),(R Z6548 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),Z6991,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3873,(R (R (R Z7356 u11 11) u75 75) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z286,Z5046,(R Z7478 u116 116),Z286⟩,⟨(R u96 Z1232 96),Z5833,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1963,(R Z6752 u4 4),Z1963,Z1963⟩,⟨Z2882,(R Z7092 u7 7),Z2882,Z2882⟩⟩,⟨⟨Z501,Z5182,(R Z7648 u119 119),Z501⟩,⟨(R u32 Z1418 32),(R Z6112 u7 7),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2145,(R Z6838 u4 4),Z2145,Z2145⟩,⟨Z3163,(R (R Z7185 u11 11) u75 75),Z3163,Z3163⟩⟩,⟨⟨Z720,Z5455,(R Z7730 u123 123),Z720⟩,⟨(R u32 Z1532 32),Z6321,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2307,(R (R Z6920 u11 11) u75 75),Z2307,Z2307⟩,⟨Z3510,(R Z7289 u119 119),Z3510,Z3510⟩⟩,⟨⟨Z1076,Z5694,Z1076,Z1076⟩,⟨Z1749,(R Z6629 u116 116),Z1749,Z1749⟩,⟨(R u112 Z2434 112),Z7017,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4751,(R (R Z7380 u11 11) u75 75),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4867,Z7401,(R u65 Z69 65)⟩,⟨Z1125,Z5742,Z1125,Z1125⟩,⟨Z1857,Z6688,Z1857,Z1857⟩,⟨(R u112 Z2483 112),(R Z7039 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z349 u67 67),Z5086,(R Z7520 u123 123),(R Z349 u67 67)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5869,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R (R (R Z6775 u4 4) u11 11) u75 75) u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7127 u7 7),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z614 u75 75),Z5261,(R (R Z7676 u116 116) u123 123),(R Z614 u75 75)⟩,⟨Z1466,Z6208,Z1466,Z1466⟩,⟨Z2180,(R (R Z6867 u4 4) u123 123),Z2180,Z2180⟩,⟨Z3229,(R Z7211 u119 119),Z3229,Z3229⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5526,Z7762,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1577 32),Z6392,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2337,(R Z6944 u123 123),Z2337,Z2337⟩,⟨Z3620,(R (R Z7313 u11 11) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4924,Z7433,(R Z192 u67 67)⟩,⟨Z1145,Z5771,Z1145,Z1145⟩,⟨Z1912,(R Z6720 u4 4),Z1912,Z1912⟩,⟨Z2754,(R (R (R Z7060 u7 7) u11 11) u75 75),Z2754,Z2754⟩⟩,⟨⟨Z404,Z5125,(R Z7550 u123 123),Z404⟩,⟨Z1337,(R Z5990 u4 4),Z1337,Z1337⟩,⟨(R u112 Z2061 112),(R Z6795 u4 4),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3074,(R (R Z7152 u7 7) u116 116),Z3074,Z3074⟩⟩,⟨⟨Z653,Z5311,(R Z7693 u119 119),Z653⟩,⟨Z1497,(R (R Z6262 u11 11) u75 75),Z1497,Z1497⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z6886 u7 7),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7242 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5573,(R Z7814 u119 119),(R (R Z932 u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z6501,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R Z6978 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3764,(R (R Z7342 u11 11) u75 75),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z267,Z5017,Z7452,Z267⟩,⟨Z1201,Z5809,Z1201,Z1201⟩,⟨Z1948,(R (R Z6738 u4 4) u7 7),Z1948,Z1948⟩,⟨Z2797,(R (R Z7078 u7 7) u119 119),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5160,Z7633,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1357,Z6064,Z1357,Z1357⟩,⟨Z2113,(R (R Z6825 u4 4) u119 119),Z2113,Z2113⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7171 u7 7),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z678,Z5406,Z7717,Z678⟩,⟨Z1513,(R (R Z6292 u11 11) u75 75),Z1513,Z1513⟩,⟨(R u112 Z2275 112),Z6905,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3436,Z7275,Z3436,Z3436⟩⟩,⟨⟨(R u83 Z1021 83),Z5636,(R (R Z7840 u116 116) u123 123),(R u83 Z1021 83)⟩,⟨(R u96 Z1652 96),(R Z6564 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),(R Z6997 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3877,(R (R (R Z7360 u11 11) u75 75) u123 123),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z291,Z5056,(R Z7483 u119 119),Z291⟩,⟨(R u96 Z1241 96),Z5840,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1969,(R Z6757 u4 4),Z1969,Z1969⟩,⟨(R Z2892 u116 116),(R Z7110 u7 7),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z505,Z5186,Z7660,Z505⟩,⟨(R u32 Z1425 32),(R Z6124 u7 7),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2158,(R Z6843 u4 4),Z2158,Z2158⟩,⟨Z3181,Z7190,Z3181,Z3181⟩⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z5462,(R Z7742 u116 116),(R (R Z746 u7 7) u11 11)⟩,⟨(R u96 Z1546 96),(R Z6328 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R (R Z6925 u11 11) u75 75),Z2313,Z2313⟩,⟨Z3536,(R (R Z7293 u11 11) u75 75),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5704,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6637 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z7021,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4761,(R (R (R (R Z7384 u11 11) u75 75) u116 116) u119 119),Z4761,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z4885,(R Z7407 u119 119),Z178⟩,⟨Z1130,Z5746,Z1130,Z1130⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6697 u119 119),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2645,(R Z7046 u7 7),Z2645,Z2645⟩⟩,⟨⟨(R Z377 u7 7),Z5096,(R Z7525 u116 116),(R Z377 u7 7)⟩,⟨Z1312,Z5879,Z1312,Z1312⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6779 u4 4),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z3006,(R Z7132 u7 7),Z3006,Z3006⟩⟩,⟨⟨Z621,Z5266,(R Z7680 u123 123),Z621⟩,⟨Z1474,Z6224,Z1474,Z1474⟩,⟨Z2184,(R (R Z6873 u4 4) u116 116),Z2184,Z2184⟩,⟨(R (R Z3258 u119 119) u123 123),Z7228,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z894,Z5538,(R Z7766 u123 123),Z894⟩,⟨(R u32 Z1581 32),Z6452,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6952,Z2341,Z2341⟩,⟨Z3672,(R (R Z7317 u11 11) u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4953,Z7439,(R u65 Z227 65)⟩,⟨Z1152,Z5777,Z1152,Z1152⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6725 u4 4) u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R (R Z7064 u7 7) u11 11) u75 75) u119 119),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u65 Z441 65),Z5141,(R Z7554 u116 116),(R u65 Z441 65)⟩,⟨Z1342,(R (R Z6008 u4 4) u116 116),Z1342,Z1342⟩,⟨(R u112 Z2070 112),(R (R Z6800 u4 4) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3094,(R Z7157 u7 7),Z3094,Z3094⟩⟩,⟨⟨Z659,Z5359,Z7705,Z659⟩,⟨Z1501,(R (R Z6268 u11 11) u75 75),Z1501,Z1501⟩,⟨Z2242,(R Z6891 u7 7),Z2242,Z2242⟩,⟨Z3337,(R Z7246 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R u115 (R u83 Z969 83) 115),Z5582,(R Z7823 u119 119),(R u115 (R u83 Z969 83) 115)⟩,⟨(R u32 Z1638 32),Z6508,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),Z6982,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3830,(R (R (R Z7347 u11 11) u75 75) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z275,Z5029,(R Z7470 u119 119),Z275⟩,⟨(R u32 Z1210 32),Z5816,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,(R (R Z6743 u4 4) u7 7),Z1954,Z1954⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7083 u7 7),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z491,Z5168,(R Z7639 u119 119),Z491⟩,⟨Z1364,(R Z6086 u119 119),Z1364,Z1364⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6829 u4 4),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3141,(R (R Z7176 u11 11) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z695,Z5417,(R Z7722 u116 116),Z695⟩,⟨Z1517,Z6306,Z1517,Z1517⟩,⟨(R u112 Z2285 112),Z6910,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3452,(R Z7280 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z1041 u116 116),Z5652,(R (R Z7849 u119 119) u123 123),(R Z1041 u116 116)⟩,⟨(R u96 Z1656 96),(R Z6608 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z7009,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3881,(R (R Z7372 u11 11) u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z295,Z5064,Z7487,Z295⟩,⟨(R u96 Z1247 96),Z5848,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1973,(R Z6761 u4 4),Z1973,Z1973⟩,⟨Z2962,(R (R Z7114 u7 7) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z509,Z5191,Z7664,Z509⟩,⟨(R u32 Z1432 32),(R Z6144 u7 7),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,(R Z6847 u4 4),Z2165,Z2165⟩,⟨Z3191,Z7195,Z3191,Z3191⟩⟩,⟨⟨Z764,Z5476,(R Z7746 u123 123),Z764⟩,⟨(R u96 Z1556 96),(R Z6335 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,(R (R Z6929 u11 11) u75 75),Z2319,Z2319⟩,⟨Z3572,(R (R Z7299 u11 11) u75 75),Z3572,Z3572⟩⟩,⟨⟨Z1099,Z5712,Z1099,Z1099⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6648 u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R Z7026 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4774,(R (R (R Z7388 u11 11) u75 75) u119 119),Z4774,Z4774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40022 ok40022)
