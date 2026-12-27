import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s34293 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3457393) (lf 9224435001823744327762) (lf 1138821)) (node (lf 11879686315) (lf 9371873833230728282170) (lf 11879686315) (lf 11879686315)) (node (lf 1486246157188956235) (lf 141303619682414) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 139104127393965) (lf 9224317874148572020756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 7822194185559232315408) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 84671522414618) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 1125993374458789930) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979499) (lf 945840592062660634) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 117658348617874) (lf 8043555121041219354652) (lf 117658348617874) (lf 117658348617874)) (node (lf 34638576050203) (lf 141297177247764) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 84671925698586) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 90167873224740) (lf 3482023) (lf 3482023))) (node (node (lf 270367) (lf 9372062974519473537064) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 141298653577258) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 9530425454) (lf 14967070935) (lf 14967070935)) (node (lf 3440961) (lf 8707809056576439468082) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110510650499205) (lf 3424633) (lf 1126034055449444462) (lf 110510650499205)) (node (lf 1433647) (lf 9371873840927309676616) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 9530572910) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 6272631660065350516762) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220755) (lf 5829873772398985314328) (lf 1220755) (lf 1220755)) (node (lf 103915996881045) (lf 17248092264) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 107761267294276) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578660539) (lf 1125984577426210842) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859676187) (lf 9150422815860589019164) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610995) (lf 1157536165243994138) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072629275) (lf 882798994982993962) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473689) (lf 882798992432857130) (lf 3473689) (lf 3473689))) (node (node (lf 99517145063557) (lf 9150404811357684154414) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548465) (lf 97863917256737) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 9224065672569438814228) (lf 1827033) (lf 1827033)) (node (lf 3162443) (lf 1125997771565678642) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 3288703017) (lf 9298140911126400680014) (lf 3288703017) (lf 3288703017)) (node (lf 5436465227) (lf 738675010411200538) (lf 5436465227) (lf 5436465227)) (node (lf 1675407239156768852) (lf 765696606430642202) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1243039678521868309) (lf 9297870665461944008728) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819292339) (lf 97867340562482) (lf 12819292339) (lf 12819292339)) (node (lf 119311307415701) (lf 9127706728) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067245805) (lf 801730901007810596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 102815008776331) (lf 8043537107742221467678) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124061) (lf 88521021767706) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 97866065297458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227941) (lf 9002956957358282653738) (lf 3227941) (lf 3227941))) (node (node (lf 10920940896786848227364) (lf 9372080992216517935150) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 117111478853765) (lf 141300801011786) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 8707628896098669903892) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391829) (lf 9224317900536851087428) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11611119761) (lf 6862891436130552741904) (lf 11611119761) (lf 11611119761)) (node (lf 1466419) (lf 9372063002007264231514) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 945846090828759076) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 8707745992987516633114) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283269) (lf 9372080980121890029592) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639129) (lf 134149949104244) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 909808498119360532) (lf 14967038163) (lf 14967038163)) (node (lf 2105473) (lf 909817292601770020) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 8855419026968287068190) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091053) (lf 141298250989604) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1126010967047487562) (lf 14832853205) (lf 14832853205)) (node (lf 3522863) (lf 1125993373519233066) (lf 3522863) (lf 3522863))) (node (node (lf 1342130966965370923) (lf 9371927874227233570870) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12101532535098593321028) (lf 115457378861138) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7181262891) (lf 8707745989688981749780) (lf 7181262891) (lf 7181262891)) (node (lf 3309923) (lf 945866980341727306) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1122437) (lf 3178869) (lf 9224471030620763357266) (lf 1122437)) (node (lf 130303739125925) (lf 8855419042361449857082) (lf 130303739125925) (lf 130303739125925)) (node (lf 119860593524939) (lf 141303619698804) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554371571884) (lf 81371780153364) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 927837190414786698) (lf 7527109330774125920272) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 101716973740197) (lf 93467615510561) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211795902611) (lf 97865662529586) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732002875) (lf 1098962979259219994) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1253401) (lf 9371729701549977747484) (lf 1253401) (lf 1253401)) (node (lf 67623924949019) (lf 765696601867165722) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 765702106136264740) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 1125990074984349732) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 7379535393577343860780) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 141298653642794) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 137448483930230) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 9224317890641246437426) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702699) (lf 9150666034429723279432) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 693635715602530324) (lf 130305886871749) (lf 130305886871749)) (node (lf 111225898279995991730552880) (lf 7748371185964799000602) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269907) (lf 7600761203478323494936) (lf 1269907) (lf 1269907)) (node (lf 6936804533563976614036) (lf 17248092278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 1062960571861532746) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144052860663316666) (lf 7748398213060121411620) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1270064576834273307) (lf 9371864809538799108124) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 102816351084699) (lf 1157540563290570778) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 1062942980078141482) (lf 138003542139091) (lf 138003542139091)) (node (lf 3277083) (lf 882798993372381226) (lf 3277083) (lf 3277083))) (node (node (lf 94569275629700) (lf 9371783754641110941742) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515681) (lf 1157562555134066738) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 7748371182666264117268) (lf 1810649) (lf 1810649)) (node (lf 3293515) (lf 7748542345840383574084) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11476885643) (lf 5756068777307456864272) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 9372026966613175435342) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330891) (lf 909811796251590682) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104933028053) (lf 7231925402294775332890) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86321931657363) (lf 9371765728147973521432) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655861) (lf 111060204470305) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206549) (lf 129751499849836) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345131196) (lf 7748515306650433257508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043492070650799079562) (lf 8043591150937750011934) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8389107765) (lf 1157562553523453978) (lf 8389107765) (lf 8389107765)) (node (lf 9224362949183415074970) (lf 107761669832772) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424553) (lf 93465871188010) (lf 3424553) (lf 3424553))) (node (node (lf 11879653513) (lf 9371864822732938641460) (lf 11879653513) (lf 11879653513)) (node (lf 112163609419908) (lf 111058593857569) (lf 112163609419908) (lf 112163609419908)) (node (lf 1621361844068098088) (lf 9224137730163476873236) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3539291) (lf 1062957272118689860) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13758603397) (lf 6198817656675055681552) (lf 13758603397) (lf 13758603397)) (node (lf 168229171806259) (lf 9372081028500401651824) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 1098968478159634468) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 9224254827052323602458) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7822230218758660702340) (lf 7526983236581629083676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 141304022548602) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 81373390815252) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 945846089083928612) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 9372026940224896368670) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 882798990016725025) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 1098993767329726546) (lf 14832804045) (lf 14832804045)) (node (lf 3309875) (lf 882803390882021426) (lf 3309875) (lf 3309875))) (node (node (lf 102266259734699) (lf 7527172404258653405242) (lf 102266259734699) (lf 102266259734699)) (node (lf 972891882211803272) (lf 17247879272) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 59930564993069) (lf 9224254823753788719124) (lf 59930564993069) (lf 59930564993069)) (node (lf 3178861) (lf 111058594103370) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1220741) (lf 3162487) (lf 134148204118120) (lf 1220741)) (node (lf 11879686309) (lf 9150666026733141884986) (lf 11879686309) (lf 11879686309)) (node (lf 119860593516682) (lf 90169484050468) (lf 119860593516682) (lf 119860593516682)) (node (lf 69826572574767) (lf 1062930883839623188) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1225023082331373585) (lf 9297996761853464100880) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 103915996995733) (lf 107762945163332) (lf 103915996995733) (lf 103915996995733)) (node (lf 117661972979858) (lf 97865662644274) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827243499579) (lf 9003074042152501477402) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10268876937) (lf 9297969746852769595420) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 1157522971104264218) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 945846091231412260) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 801734199140040746) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 882803394304573490) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 7231817312605183361044) (lf 14966972575) (lf 14966972575)) (node (lf 3260741) (lf 97864454570034) (lf 3260741) (lf 3260741)))) (node (node (node (lf 756688309946753156) (lf 3277179) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11745452175) (lf 9371900864724097204300) (lf 11745452175) (lf 11745452175)) (node (lf 15906480331) (lf 882786899952435220) (lf 15906480331) (lf 15906480331)) (node (lf 140753663525040) (lf 738675009203240986) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14161240211) (lf 6346391613663047041048) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 88521021964314) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1126010966644834378) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727732084845) (lf 9002776810074652622884) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102815008792731) (lf 9298122869240100470812) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010609527555859234970) (lf 1157554856941944858) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245066907) (lf 1125993374861443114) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 8707773023381373927466) (lf 3440925) (lf 3440925))) (node (node (lf 1433769) (lf 9371873826633658515502) (lf 1433769) (lf 1433769)) (node (lf 2105505) (lf 141300398358596) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 9002749779680795328532) (lf 1777873) (lf 1777873)) (node (lf 3490125) (lf 9002920942854914785348) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11611021451) (lf 6641512492847125954576) (lf 11611021451) (lf 11611021451)) (node (lf 11879702673) (lf 9372026969911710318676) (lf 11879702673) (lf 11879702673)) (node (lf 122059751022794) (lf 84671523045402) (lf 122059751022794) (lf 122059751022794)) (node (lf 138555110105300) (lf 8707664928194223816730) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 117110136283283) (lf 7896107267041817853976) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639465) (lf 10805690472) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406036) (lf 137448081277038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 9002893903664964468772) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 7822257243650597011486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 909817295487451172) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 107761669947460) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 9003074050948594499626) (lf 3244331) (lf 3244331))) (node (node (lf 828759099802157192) (lf 8855274924974350483510) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 647241) (lf 1126010968322555978) (lf 647241) (lf 647241)) (node (lf 8255283307) (lf 801722104512135188) (lf 8255283307) (lf 8255283307)) (node (lf 3473761) (lf 1126007667170328644) (lf 3473761) (lf 3473761)))) (node (node (node (lf 918820095555354756) (lf 6862900443329807499280) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 102266796671155) (lf 17247830049) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 882798994580340778) (lf 14027432137) (lf 14027432137)) (node (lf 66528440295481) (lf 909811794506760218) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282175635) (lf 8855148809891132719132) (lf 12282175635) (lf 12282175635)) (node (lf 1531963) (lf 945837291111456788) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 738675010813853722) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 1062939679261524004) (lf 2105585) (lf 2105585))) (node (node (lf 10671579279) (lf 9371783751342576058408) (lf 10671579279) (lf 10671579279)) (node (lf 4228309023) (lf 945849385739436065) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 9530359912) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 7748542335944778924082) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 9298059835337991585850) (lf 1417261) (lf 1417261)) (node (lf 972891882211803272) (lf 141304022384744) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68726792233005) (lf 909808495971876884) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309933) (lf 9224434997425697816650) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 13221666949) (lf 3309943) (lf 1126029657402884204) (lf 13221666949)) (node (lf 130304812884133) (lf 9372062984415078187066) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 111060204978250) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584177088541573166) (lf 1125981278891261972) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 97316511015049) (lf 9298140877041540218896) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573461) (lf 115459526557778) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972369477) (lf 107761267179588) (lf 48933972369477) (lf 48933972369477)) (node (lf 13946297033705294348346) (lf 84670315085850) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 14564139161) (lf 7527109337371195686940) (lf 14564139161) (lf 14564139161)) (node (lf 138001394393259) (lf 1157532866709061658) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626341195859) (lf 1098968478562287652) (lf 67626341195859) (lf 67626341195859)) (node (lf 3293461) (lf 801734200079564842) (lf 3293461) (lf 3293461))) (node (node (lf 160532187643941) (lf 9298122878036193493036) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564849) (lf 909824989921361970) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 8707556838504631844884) (lf 729169) (lf 729169)) (node (lf 3211591) (lf 1062947376514039858) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1450033) (lf 9372081008709192351820) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 1062930885047582740) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867093) (lf 7453250302382673575962) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 7379409281792660979736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396180759832100919) (lf 90170759168036) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 134704470319301) (lf 1098993766927073362) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658419772) (lf 7453286336677250744356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 102814874558603) (lf 9298140883638609985564) (lf 102814874558603) (lf 102814874558603)) (node (lf 9224218816401005428890) (lf 141297579835418) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855819) (lf 97866065182770) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473695) (lf 9224281857446180896810) (lf 3473695) (lf 3473695))) (node (node (lf 1384489) (lf 9371909855430677545006) (lf 1384489) (lf 1384489)) (node (lf 178125984563269) (lf 1126007669787672644) (lf 178125984563269) (lf 178125984563269)) (node (lf 1712289) (lf 7231889370199221420052) (lf 1712289) (lf 1712289)) (node (lf 3227987) (lf 8707809066472044118084) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13758734475) (lf 7895891089861657165840) (lf 13758734475) (lf 13758734475)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 765702105733611556) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 9224173762259030786074) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117108257235077) (lf 9298122867041077215256) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639529) (lf 9530359841) (lf 8120639529) (lf 8120639529)) (node (lf 7986683991) (lf 738671712278970388) (lf 7986683991) (lf 7986683991)) (node (lf 69826975227967) (lf 909817291662245924) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 85837127663781805736280084) (lf 9297996769550045495326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 1062939679260966945) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1062960572264185930) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 93466408108074) (lf 3391789) (lf 3391789))) (node (node (lf 1342104577880981547) (lf 7896134305132256542774) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1646665) (lf 141301337882706) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 801722105451659284) (lf 7449960523) (lf 7449960523)) (node (lf 3162467) (lf 945866979402203210) (lf 3162467) (lf 3162467)))) (node (node (node (lf 918828892453732484) (lf 7895918111459421437968) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1482805) (lf 10805690504) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 1062942979675488298) (lf 16174948497) (lf 16174948497)) (node (lf 136905641107641) (lf 945840591123136538) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282224787) (lf 7895963154052764991516) (lf 12282224787) (lf 12282224787)) (node (lf 33539064422427) (lf 141297177182228) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 909811796654243866) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 9003074047650059616292) (lf 3318163) (lf 3318163))) (node (node (lf 14966579343) (lf 8855401018067335692328) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 141298653528106) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 129751902437484) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 9002920932959310135346) (lf 3359035) (lf 3359035))) (node (node (lf 11068316686594672508964) (lf 9371864826031473524794) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 58829979623499) (lf 141303082827884) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788191944845393964) (lf 945837292588253204) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3285391) (lf 115456103743570) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1098993765584846930) (lf 1204357)) (node (lf 130304007577771) (lf 7896161328929044070458) (lf 130304007577771) (lf 130304007577771)) (node (lf 1486246157188972619) (lf 17247944814) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 138554573168844) (lf 1062930883168501780) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113811198828687) (lf 6862999522521609830416) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412501) (lf 88521021915162) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505580115) (lf 882803392626851890) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 9224317877447106904090) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117659959230610) (lf 9297933718055750565916) (lf 117659959230610) (lf 117659959230610)) (node (lf 67624193450027) (lf 1125988427461771284) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885013) (lf 1098962981004148762) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 1125990074984284196) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 9372080988917983051816) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 1098971775351734305) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 137448483930222) (lf 14967070927) (lf 14967070927)) (node (lf 3473729) (lf 945853785665323058) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 137447141720174) (lf 92919001325701)) (node (lf 61026184060971) (lf 8855401035659521736776) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323595) (lf 134149949161588) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722695761) (lf 6567779565245240213530) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 6862891440528599253016) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 141303082975340) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 1126007668109951044) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654890217690) (lf 6567806592340562624548) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 50031738724379) (lf 9297996768450533867548) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 945840589646340122) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 909820592747266090) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490073) (lf 8707746001783609655338) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 8043618181331607306286) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548449) (lf 141299190448178) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 6272631656766815633428) (lf 1827025) (lf 1827025)) (node (lf 3195211) (lf 1098976173533069362) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 9371927887421373104206) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806795) (lf 765696608175472666) (lf 61028331806795) (lf 61028331806795)) (node (lf 1675407239156768820) (lf 9002776804577094483994) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10182981059645553180693) (lf 6862999526919656341528) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12819292339) (lf 141299190710322) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771093) (lf 9127772264) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067245789) (lf 801730901544681508) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120409073901723) (lf 6862963501421172195358) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107771) (lf 84671053348890) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 1125997772907954226) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260709) (lf 945849388155682858) (lf 3260709) (lf 3260709))) (node (node (lf 11879653541) (lf 9371765743541136310324) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289221) (lf 1157554860163170378) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 765693307895758868) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 107759522349124) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13758603409) (lf 7822122127965194256400) (lf 13758603409) (lf 13758603409)) (node (lf 32439284441139) (lf 9372081016405773746266) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 90169081135140) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 882790196742488090) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 6641530511650192507012) (lf 6346391615862070296604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622839) (lf 141303619895412) (lf 16711622839) (lf 16711622839)) (node (lf 122060287959250) (lf 945837295138390036) (lf 122060287959250) (lf 122060287959250)) (node (lf 1056895) (lf 9224281854147646013476) (lf 1056895) (lf 1056895))) (node (node (lf 14832345243) (lf 9150566932148176764958) (lf 14832345243) (lf 14832345243)) (node (lf 16980091037) (lf 801734195516096545) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 115458251227218) (lf 14832853197) (lf 14832853197)) (node (lf 3162419) (lf 7453367409167124955186) (lf 3162419) (lf 3162419))) (node (node (lf 102816082665643) (lf 9372026953419035902006) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 141301337931858) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 882786898207604756) (lf 1941613) (lf 1941613)) (node (lf 3342691) (lf 9224317903835385970762) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 10000343173) (lf 3277173) (lf 1126015363751788626) (lf 10000343173)) (node (lf 12684992683) (lf 9150566947541339553850) (lf 12684992683) (lf 12684992683)) (node (lf 981897982156300426) (lf 141304022384758) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1135039063399170220) (lf 1125981278891212820) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927837191354318991) (lf 7822257235954015617040) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716973740181) (lf 97865662087201) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410819158163) (lf 1062947377721999410) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727731871803) (lf 84670315036698) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573028833030774804) (lf 6862999529118679597084) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67623924883483) (lf 765700457674129434) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711884953) (lf 801730903155294244) (lf 16711884953) (lf 16711884953)) (node (lf 3408145) (lf 7231925411090868355114) (lf 3408145) (lf 3408145))) (node (node (lf 1319069) (lf 7527109346167288709164) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 1125993373518610465) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 6051225691885624573972) (lf 17114587351) (lf 17114587351)) (node (lf 3178821) (lf 1062947375842918450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524510351) (lf 9372026963314640552008) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980293) (lf 738671711876317204) (lf 13758980293) (lf 13758980293)) (node (lf 111225898279994892218925104) (lf 738675008263716890) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1466515) (lf 7895909108658213191704) (lf 1466515) (lf 1466515)) (node (lf 9002857885867424759972) (lf 88520619311124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 111059802112074) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555311210682) (lf 765702103586127908) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1270064576834289691) (lf 8043708243428550230044) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001260109995) (lf 88521021653018) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 93468018720810) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293467) (lf 9224254835848416624682) (lf 3293467) (lf 3293467))) (node (node (lf 98967322140804) (lf 7600959373956556062766) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105529) (lf 909834887673495620) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 738671709728833556) (lf 1810641) (lf 1810641)) (node (lf 3342667) (lf 909834883848290372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624369291) (lf 5829855753602429288464) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 9372062995410194464846) (lf 7583703057) (lf 7583703057)) (node (lf 12322920488879407095882) (lf 945840593270620186) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104933028021) (lf 7453286331179692605466) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108257235091) (lf 7379535382582227583000) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655849) (lf 141300801323082) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 1126029658342506604) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345000124) (lf 882795693897973796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618172539944263826) (lf 7379535385880762466334) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094009373) (lf 765702099425329185) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 1062957273729302596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457321) (lf 93466408058922) (lf 3457321) (lf 3457321))) (node (node (lf 12416524425) (lf 9372026952319524274228) (lf 12416524425) (lf 12416524425)) (node (lf 116561655931012) (lf 111061479899210) (lf 116561655931012) (lf 116561655931012)) (node (lf 1621357445551554600) (lf 7231925398996240449556) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3318163) (lf 9224434994127162933316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13758734469) (lf 6346391609265000529936) (lf 13758734469) (lf 13758734469)) (node (lf 102816619602099) (lf 9372081032898448162936) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 90169081249828) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 7748542322750639390746) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 7822131141761518780444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416524441) (lf 725164212334313492) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 1098959682469265428) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 9002956954059747770404) (lf 2105599) (lf 2105599))) (node (node (lf 10551960982613844549658) (lf 9372080983420424912926) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228341791) (lf 909820588183601185) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 115458251341906) (lf 16980353237) (lf 16980353237)) (node (lf 3326259) (lf 9002893911361545863218) (lf 3326259) (lf 3326259))) (node (node (lf 95669055742090) (lf 8043681238323460374586) (lf 95669055742090) (lf 95669055742090)) (node (lf 114362699776136) (lf 141303619682408) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727060930637) (lf 7748542319452104507412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195245) (lf 1062960570116702282) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1351813) (lf 3211639) (lf 137447141654632) (lf 1351813)) (node (lf 130304007577765) (lf 9298239979323086733370) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 93468018933802) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 9224434967738883866644) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1225023082331373585) (lf 9371783738148436525072) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 134702859460787) (lf 141300398620740) (lf 134702859460787) (lf 134702859460787)) (node (lf 119860996235410) (lf 1125997772505301042) (lf 119860996235410) (lf 119860996235410)) (node (lf 67627146502203) (lf 1062934182374506522) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 14563877013) (lf 9371756723147742019612) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 882790193923629082) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978131) (lf 90169483788324) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522833) (lf 8707664936990316838954) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788214909369626001440) (lf 882803392157089842) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 7453178241490100633620) (lf 17114587295) (lf 17114587295)) (node (lf 3293509) (lf 1125997771565629490) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900803498022609028) (lf 3309947) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 105015105904783) (lf 9371927886321861476428) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323589) (lf 909808497716707348) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753663295664) (lf 9224110711864247484442) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14161436819) (lf 6420178589958019465240) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 84671925854234) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330785989) (lf 115457848574034) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732019261) (lf 765702104525652004) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120407194837147) (lf 9371909845535072895004) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029098) (lf 84669777584154) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356811) (lf 882803393029505074) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473693) (lf 909820590599782442) (lf 3473693) (lf 3473693))) (node (node (lf 1499305) (lf 7896161322331974303790) (lf 1499305) (lf 1499305)) (node (lf 9445588753034933305504) (lf 1157554859760517188) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 738671710668357652) (lf 2105561) (lf 2105561)) (node (lf 3457359) (lf 909834884787814468) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13758505099) (lf 6862873421732043227152) (lf 13758505099) (lf 13758505099)) (node (lf 16174686383) (lf 9372081013107238862932) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 1098962980601495578) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138555110105268) (lf 801725403449671706) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 99516339658901) (lf 8043681219631762702360) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 17248141416) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834291348) (lf 134149546360948) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827243729007) (lf 882795694837497892) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 8043618172535514284062) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 945846087204503585) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 1126007668512604228) (lf 8389369947) (lf 8389369947)) (node (lf 3260715) (lf 1062942978467528746) (lf 3260715) (lf 3260715))) (node (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 712777) (lf 1157562556744679498) (lf 712777) (lf 712777)) (node (lf 7315742795) (lf 8707664924895688933396) (lf 7315742795) (lf 7315742795)) (node (lf 3490145) (lf 1098986069137719364) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918828891648376964) (lf 7379409277394614468624) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 100067639189650) (lf 141303082745889) (lf 100067639189650) (lf 100067639189650)) (node (lf 16174948557) (lf 909820592344612906) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950943288) (lf 9002920919765170602010) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429659283) (lf 9150296715071022415900) (lf 14429659283) (lf 14429659283)) (node (lf 33539064487979) (lf 88520618999828) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 765696608578125850) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 90167336304676) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 9371846801737359360040) (lf 14966579355) (lf 14966579355)) (node (lf 8523341879) (lf 1157540564364312618) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 134149948997736) (lf 16980353181) (lf 16980353181)) (node (lf 3424567) (lf 909824988243640370) (lf 3424567) (lf 3424567))) (node (node (lf 59926672416811) (lf 9371846811632964010042) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 141303082762348) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408012) (lf 9002920916466635718676) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342701) (lf 1098989367538335818) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 13221798021) (lf 3342711) (lf 1099008059370274924) (lf 13221798021)) (node (lf 15906218149) (lf 9372080998813587701818) (lf 15906218149) (lf 15906218149)) (node (lf 59929625469003) (lf 115458251489362) (lf 59929625469003) (lf 59929625469003)) (node (lf 13503521126143666798638) (lf 1098959680858652692) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456905) (lf 9371927853336512643088) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 115457848778834) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610195) (lf 1062957273326649412) (lf 64327403610195) (lf 64327403610195)) (node (lf 13946306040904549089338) (lf 1125984577426145306) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7969822190145161560200) (lf 7822257242551085383708) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393243) (lf 909811792090505242) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 90169483903012) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326229) (lf 9224173771055123808298) (lf 3326229) (lf 3326229))) (node (node (lf 160532187676709) (lf 9372026947921477763116) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564833) (lf 1157536166854606898) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 693635713857699860) (lf 663585) (lf 663585)) (node (lf 3293511) (lf 9224434984231558283314) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1171595) (lf 3441021) (lf 1171595) (lf 1171595)) (node (lf 3288719405) (lf 8855401038958056620110) (lf 3288719405) (lf 3288719405)) (node (lf 15906480325) (lf 81372988162068) (lf 15906480325) (lf 15906480325)) (node (lf 68727597867061) (lf 7748398207562563272730) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 7526983234382605828120) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639155) (lf 141298251186212) (lf 12416639155) (lf 12416639155)) (node (lf 117112149942421) (lf 115457848688722) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658288700) (lf 7748434241857140441124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407060603019) (lf 9371927859933582409756) (lf 120407060603019) (lf 120407060603019)) (node (lf 9224227823600260169882) (lf 1098966830100152346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 1062947378124652594) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490079) (lf 945849387216158762) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128485) (lf 9371927869829187059758) (lf 57727649128485) (lf 57727649128485)) (node (lf 178126521434181) (lf 1157562556342026308) (lf 178126521434181) (lf 178126521434181)) (node (lf 9445732885817342951584) (lf 7453250299084138692628) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277139) (lf 945863681269973060) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10537279621) (lf 8043465042451602014224) (lf 10537279621) (lf 10537279621)) (node (lf 11879653521) (lf 9372062999808240975958) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 801730902752641060) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 7453367395972985421850) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117110136316053) (lf 9371909843336049639448) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 9530515566) (lf 8120639513) (lf 8120639513)) (node (lf 7986667603) (lf 765693310043242516) (lf 7986667603) (lf 7986667603)) (node (lf 115457138711704186097745982) (lf 8707773020082839044132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10478164998020239958042) (lf 9371783745845017919518) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 1157554857613033508) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 111060204765258) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 1125993373519167530) (lf 3457325) (lf 3457325))) (node (node (lf 10994736881380318609451) (lf 9371900852629469298742) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 7047028805) (lf 1062964968028782625) (lf 7047028805) (lf 7047028805)) (node (lf 7449960491) (lf 9224173758960495902740) (lf 7449960491) (lf 7449960491)) (node (lf 3195235) (lf 8707809069770579001418) (lf 3195235) (lf 3195235)))) (node (node (node (lf 87420906365067) (lf 8043492064049366286352) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 9530572929) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 93467616067626) (lf 1728595) (lf 1728595)) (node (lf 1153058410180837560) (lf 8707809043382299934746) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14429708435) (lf 8043537106642709839900) (lf 14429708435) (lf 14429708435)) (node (lf 67624059232299) (lf 1098966829697499156) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384969) (lf 945840593673273370) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 1062939679932645412) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 9298122875837170237480) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 1062942977795899425) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 129751902503020) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 909824989183164466) (lf 3350935) (lf 3350935))) (node (node (lf 11068532865974057410602) (lf 8043708259921224646714) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12175328519692063703115) (lf 1126029660020228204) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139104396091597) (lf 8707809040083765051412) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309935) (lf 1062964968163213394) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 1204363) (lf 3506545) (lf 115456640663634) (lf 1204363)) (node (lf 103915460059301) (lf 8855401027962940342330) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 137449758998638) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573168812) (lf 81371243282452) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 783713206245908618) (lf 8043591143241168617488) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987297813) (lf 84671523201050) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 909824990391124018) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 1062934181703385114) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117659959279768) (lf 7895990175650529263644) (lf 117659959279768) (lf 117659959279768)) (node (lf 32439015923739) (lf 738675003700289562) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 84671925764122) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 1098968476951674916) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 6862999537914772619308) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 1157559256062263338) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 134149949014132) (lf 17114587355) (lf 17114587355)) (node (lf 3506497) (lf 9002956961756329164850) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187370117) (lf 3473785) (lf 110511187370117) (lf 110511187370117)) (node (lf 61027123585067) (lf 9298122893429356281928) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027432139) (lf 9530572918) (lf 14027432139) (lf 14027432139)) (node (lf 62129722695729) (lf 7231862351899992031258) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 7379400274593406222360) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 10805641326) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158293) (lf 945866981549686858) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654890217658) (lf 7231889378995314442276) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 50031738740763) (lf 9371783744745506291740) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610987) (lf 945844442769276954) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357895706) (lf 945849389766295594) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522841) (lf 882798992835510314) (lf 3522841) (lf 3522841))) (node (node (lf 810742502202318980) (lf 8855274920576303972398) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105533) (lf 1157559256599134258) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 7231862348601457147924) (lf 2105567) (lf 2105567)) (node (lf 3244363) (lf 9224471013028577312818) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 9150666037728258162766) (lf 7583703085) (lf 7583703085)) (node (lf 6375989323) (lf 801725405194502170) (lf 6375989323) (lf 6375989323)) (node (lf 1675405039931916340) (lf 765696606967513114) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132481045) (lf 7379508360984463310872) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1499315) (lf 107761669537825) (lf 1499315) (lf 1499315)) (node (lf 134705007206597) (lf 129751499784300) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067180253) (lf 9224173767756588924964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120409073868947) (lf 8043555122140730982430) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094074925) (lf 141297579900954) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 909834886398427204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309861) (lf 9224317886243199926314) (lf 3309861) (lf 3309861))) (node (node (lf 12416524453) (lf 9297996781644673400884) (lf 12416524453) (lf 12416524453)) (node (lf 116561924391109) (lf 111058056986657) (lf 116561924391109) (lf 116561924391109)) (node (lf 66527500509225) (lf 9002776801278559600660) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 1062957271581818948) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13758734481) (lf 7895909104260166680592) (lf 13758734481) (lf 13758734481)) (node (lf 168228903354419) (lf 9298276037806919712880) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 1062939681140604964) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 9002893898167406329882) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7822122132367603810436) (lf 6862900449926877265948) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622761) (lf 17248141430) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 81373390766100) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 945846088681275428) (lf 1056893) (lf 1056893))) (node (node (lf 12684861589) (lf 9298140884738121613342) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 801734202965245994) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 1062964970310697042) (lf 16980353243) (lf 16980353243)) (node (lf 3195187) (lf 7748515314347014651954) (lf 3195187) (lf 3195187))) (node (node (lf 96218878664843) (lf 9372062982216054931510) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502109321) (lf 141301337997394) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 9002893894868871446548) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178857) (lf 1062960569982451786) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 11074084997) (lf 3309941) (lf 129749754937448) (lf 11074084997)) (node (lf 130304812884139) (lf 9298140900131284402234) (lf 130304812884139) (lf 130304812884139)) (node (lf 113263389532298) (lf 81373391028244) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574827) (lf 1062930883302752276) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927837191354310794) (lf 8043618164838932889616) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702591025331) (lf 97867340513330) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 97865662578738) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243630683) (lf 1125984577426096154) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1261056277933719577) (lf 7379508363183486566428) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 94905178124558541550665770) (lf 1157518573057687578) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150562459341049888920) (lf 882795696448110628) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3440913) (lf 7453286339975785627690) (lf 3440913) (lf 3440913))) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 1157562554597195818) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 6272586620770541846548) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 97863917699122) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702671) (lf 9372062992111659581512) (lf 11879702671) (lf 11879702671)) (node (lf 130306960629963) (lf 765693309640589332) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057660081) (lf 8707601877799440515098) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1728659) (lf 8043483061248158040088) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759956) (lf 141297177444372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 1098989368880562250) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654822838458) (lf 8707628904894762926116) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 87421711769747) (lf 7896161312436369653788) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001260109979) (lf 141297579786266) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066955) (lf 1098971777097170986) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 7748542331546732412970) (lf 3375389) (lf 3375389))) (node (node (lf 98967590576260) (lf 8855337970971087274030) (lf 98967590576260) (lf 98967590576260)) (node (lf 1450145) (lf 1157536168062566468) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 8707601874500905631764) (lf 2105565) (lf 2105565)) (node (lf 3391821) (lf 8707773037675025088580) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13624500363) (lf 6346364587667236257808) (lf 13624500363) (lf 13624500363)) (node (lf 11879702701) (lf 9298122900026426048596) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 84671522996250) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 7748434236359582302234) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516339626131) (lf 8043618169236979400728) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655833) (lf 115459526606930) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 134149546344558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445872513899808129212) (lf 8707745998485074772004) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618172539944263818) (lf 7527109338470707314718) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107757) (lf 801730896981164065) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 107761669881924) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 1125993373519118378) (lf 3162411) (lf 3162411))) (node (node (lf 97318121808009) (lf 9372080995515052818484) (lf 97318121808009) (lf 97318121808009)) (node (lf 116561924366468) (lf 111059332415562) (lf 116561924366468) (lf 116561924366468)) (node (lf 1621361843598065704) (lf 7453286327881157722132) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375457) (lf 1098986069003452484) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13758734493) (lf 6420178585559972954128) (lf 13758734493) (lf 13758734493)) (node (lf 102816485367955) (lf 88520619204628) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948559) (lf 1125990075923906596) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 909811794104107034) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7822230220957885309060) (lf 7895918118056491204636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622825) (lf 765693303332282388) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 81373390880788) (lf 5973385289) (lf 5973385289)) (node (lf 2105597) (lf 945846089620799524) (lf 2105597) (lf 2105597))) (node (node (lf 10551960982613844549658) (lf 7895990182247599030312) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 909820591874850858) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 1126015365093998674) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 882803391418892338) (lf 3391797) (lf 3391797))) (node (node (lf 102266125508746) (lf 8855337977568157040698) (lf 102266125508746) (lf 102266125508746)) (node (lf 118760746287240) (lf 17247944808) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727060930605) (lf 909808495569223700) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244397) (lf 9003074068540780544074) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1613957) (lf 3252619) (lf 1099008059236008044) (lf 1613957)) (node (lf 15906250925) (lf 9372026955618059157562) (lf 15906250925) (lf 15906250925)) (node (lf 44535388921925) (lf 97866065444914) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 1098959680724385812) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1225023082331373585) (lf 9371864802941729341456) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 99517816152213) (lf 111061480046666) (lf 99517816152213) (lf 99517816152213)) (node (lf 119861130453138) (lf 909834885995774020) (lf 119861130453138) (lf 119861130453138)) (node (lf 13946306041455445885018) (lf 9224434971037418749978) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12416393353) (lf 9371765730346996776988) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648923) (lf 882794047985975322) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978123) (lf 1062939681543258148) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178773) (lf 801734199542693930) (lf 3178773) (lf 3178773))) (node (node (lf 1315079681447624741) (lf 8855364991469339918380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564861) (lf 909824986230177825) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 7748326146669990330388) (lf 778333) (lf 778333)) (node (lf 3342661) (lf 1062947375977168946) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900812294115631236) (lf 3375485) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12819226767) (lf 9372026965513663807564) (lf 12819226767) (lf 12819226767)) (node (lf 14027432133) (lf 945837294735736852) (lf 14027432133) (lf 14027432133)) (node (lf 1153054011597390000) (lf 6567806586843004485658) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1220629) (lf 6641539518842936737816) (lf 1220629) (lf 1220629)) (node (lf 65425170161715) (lf 141297580097562) (lf 65425170161715) (lf 65425170161715)) (node (lf 134705007206611) (lf 1062964969908043858) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329366109) (lf 9224137738959569895460) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 102814874558611) (lf 8855419025868775440412) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 88521021702170) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 909824990793777202) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 9002920928561263624234) (lf 3490077) (lf 3490077))) (node (node (lf 1499311) (lf 8855401021365870575662) (lf 1499311) (lf 1499311)) (node (lf 1613893) (lf 107759522054177) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 9224110708565712601108) (lf 1777825) (lf 1777825)) (node (lf 3162451) (lf 9224281871739832057924) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11611119755) (lf 7526956208386795044880) (lf 11611119755) (lf 11611119755)) (node (lf 11879686313) (lf 9371927891819419615318) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 84671523110938) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136355885252788) (lf 9002812833374113513498) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 117108525703317) (lf 9371864807339775852568) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 129753177768044) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 137448081277046) (lf 1761367) (lf 1761367)) (node (lf 69827243728959) (lf 9224254832549881741348) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 51129237069845) (lf 8855274911780210950174) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 945846092506480676) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 945866981952340042) (lf 6241869853) (lf 6241869853)) (node (lf 3309867) (lf 9224434979833511772202) (lf 3309867) (lf 3309867))) (node (node (lf 32438747504683) (lf 9371846809433940754486) (lf 32438747504683) (lf 32438747504683)) (node (lf 712783) (lf 115455700910113) (lf 712783) (lf 712783)) (node (lf 7315742763) (lf 801722104914788372) (lf 7315742763) (lf 7315742763)) (node (lf 3514795) (lf 9224471022924181962820) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828892453732490) (lf 7526983229984559317008) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 102266662445202) (lf 17247879201) (lf 102266662445202) (lf 102266662445202)) (node (lf 16174948553) (lf 945849389363642410) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 909811795043631130) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282224793) (lf 9297870667660967264284) (lf 12282224793) (lf 12282224793)) (node (lf 33539064487963) (lf 141297177133076) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 801725405597155354) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 90167873175588) (lf 3252619) (lf 3252619))) (node (node (lf 122606218076303) (lf 9371864816135868874792) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 93465468026913) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 9530425448) (lf 6376087639) (lf 6376087639)) (node (lf 3506487) (lf 8707773027779420438578) (lf 3506487) (lf 3506487))) (node (node (lf 59926403964965) (lf 8043699252721969889338) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033081294923) (lf 1157559260491448428) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314407980) (lf 909808496508747796) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211631) (lf 111058594152522) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 84122371432581) (lf 3375481) (lf 1126029657402949740) (lf 84122371432581)) (node (lf 15906349229) (lf 9371864833728054919240) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504266) (lf 9530572904) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503584176538449985582) (lf 9224470996535902896148) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026940553) (lf 9372026932528314974224) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025317) (lf 141301338144850) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995625029) (lf 107761267228740) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204713140443) (lf 1098962979393536026) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1269787) (lf 8043618171436002656284) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 909815645750247450) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 1125990076326559780) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 7453367404769078444074) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 9372080991117006307372) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 945853789087875122) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 9002704743684521541652) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424585) (lf 1098976173398802482) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 3288719401) (lf 9150548944137946316878) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 1098959682066612244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528305913909) (lf 765696606027989018) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 7895918115857467949080) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639155) (lf 93468018163745) (lf 12416639155) (lf 12416639155)) (node (lf 134704470319253) (lf 1126015364691345490) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672121417788) (lf 801730900605157412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073885339) (lf 9372026939125384740892) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124085) (lf 1157559254988521498) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 97866065231922) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178789) (lf 8707809052178392956970) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999397) (lf 9372026949020989390894) (lf 57728185999397) (lf 57728185999397)) (node (lf 178126521466949) (lf 1157540566511796298) (lf 178126521466949) (lf 178126521466949)) (node (lf 2900074) (lf 7748398204264028389396) (lf 2900074) (lf 2900074)) (node (lf 3293523) (lf 9002956971651933814852) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11611021445) (lf 8855121781696298680336) (lf 11611021445) (lf 11611021445)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 882795696045457444) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 7748515301152875118618) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117108525670533) (lf 9371927857734559154200) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 17248141422) (lf 12416639157) (lf 12416639157)) (node (lf 7986733143) (lf 801722107062272020) (lf 7986733143) (lf 7986733143)) (node (lf 1153061709118423230) (lf 909817292064899108) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10478164998020239958036) (lf 8043699237328807100446) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091061) (lf 141298250924068) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1098989369283215434) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 1098971775486558250) (lf 3359023) (lf 3359023))) (node (node (lf 1342130966160048171) (lf 8855401025763917086774) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 7047094345) (lf 1157554860700041298) (lf 7047094345) (lf 7047094345)) (node (lf 8255266891) (lf 7453367392674450538516) (lf 8255266891) (lf 8255266891)) (node (lf 3228003) (lf 945866979804856394) (lf 3228003) (lf 3228003)))) (node (node (node (lf 96217938927759) (lf 8855148803294062952464) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538661834789) (lf 17248141448) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 1098971776694517802) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754200232120) (lf 945840591525789722) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14429905055) (lf 6862963500321660567580) (lf 14429905055) (lf 14429905055)) (node (lf 34638576115755) (lf 1157559254585868308) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 84671925649434) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 9224434976534976888868) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843104910) (lf 9371909852132142661672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 1157554858015686698) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 1126029658745159788) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 9224281861844227407922) (lf 3375425) (lf 3375425))) (node (node (lf 11068532865974057410596) (lf 8855364999165921312826) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1486237360290627659) (lf 1157562559026380908) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091565) (lf 945837292990906388) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408241) (lf 9003074072938827055186) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 9799024772) (lf 3539313) (lf 1126015363751723090) (lf 9799024772)) (node (lf 11611234469) (lf 9371909862027747311674) (lf 11611234469) (lf 11611234469)) (node (lf 120410282221707) (lf 141304022384750) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957301805228) (lf 1098959680724336660) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 927828394321764490) (lf 9371765723749927010320) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93091568025198314593222676) (lf 90170759118884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 945853787410153522) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732002907) (lf 84669778165786) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 117659959279762) (lf 8855220867485170778140) (lf 117659959279762) (lf 117659959279762)) (node (lf 67623924949035) (lf 738678859909857306) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885001) (lf 1125984578768420890) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 9224471005331995918372) (lf 3383707) (lf 3383707))) (node (node (lf 270353) (lf 9371765739143089799212) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 93466407551009) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 1126034056791670900) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 945853786202193970) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261111941) (lf 3506553) (lf 110512261111941) (lf 110512261111941)) (node (lf 1360147564766560303) (lf 9371909869724328706120) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 121509793849541) (lf 137448484044922) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991998988336) (lf 7453223280784909303834) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161191059) (lf 7526974227183351070744) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 141303619846260) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 111059802062922) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144052860663316666) (lf 7453250307880231714852) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1270046982769180699) (lf 8043699236229295472668) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001528610971) (lf 945840592800858138) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733439179) (lf 93468018671658) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244315) (lf 9002893906963499352106) (lf 3244315) (lf 3244315))) (node (node (lf 98967590600869) (lf 9297996778346138517550) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 141299190513714) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 7453223277486374420500) (lf 1826977) (lf 1826977)) (node (lf 3260747) (lf 1125997771565744178) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 9298239990318203011150) (lf 3288670225) (lf 3288670225)) (node (lf 7449731147) (lf 882790198487318554) (lf 7449731147) (lf 7449731147)) (node (lf 1675407238955171892) (lf 9224137733462011756570) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039680132513813) (lf 9297969744653746339864) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564855) (lf 107762945212484) (lf 1564855) (lf 1564855)) (node (lf 121510330671253) (lf 1099008060578234476) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180221) (lf 7453367401470543560740) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6862900449933387776138) (lf 6862972508620426952734) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074909) (lf 1125988427864424474) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 945863683417456708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326245) (lf 1062942977796407338) (lf 3326245) (lf 3326245))) (node (node (lf 11342749833) (lf 7822320306140008218676) (lf 11342749833) (lf 11342749833)) (node (lf 954875284611965060) (lf 141300801060938) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621361844068098120) (lf 765693308432629780) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391835) (lf 9003074065242245660740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11611119749) (lf 8043483056850111528976) (lf 11611119749) (lf 11611119749)) (node (lf 168229171789875) (lf 9372063014101892137072) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 90169081184292) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 882790197279359002) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7822230220957885309074) (lf 7379409283991684235292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 137449759162490) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 1062930885450235924) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 8707809048879858073636) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939732) (lf 9371927861033094037534) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 1157522972178006058) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 115458251276370) (lf 14832853149) (lf 14832853149)) (node (lf 3277107) (lf 8707746006181656166450) (lf 3277107) (lf 3277107))) (node (node (lf 102815948431499) (lf 9372080996614564446262) (lf 102815948431499) (lf 102815948431499)) (node (lf 118761216090308) (lf 141303082745960) (lf 118761216090308) (lf 118761216090308)) (node (lf 68726792478765) (lf 882786898744475668) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211625) (lf 111058057232458) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 13221568645) (lf 3342709) (lf 1126029657402867816) (lf 13221568645)) (node (lf 15906218155) (lf 9371927876426256826426) (lf 15906218155) (lf 15906218155)) (node (lf 119860459298954) (lf 84671925911578) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826572574799) (lf 9003074038853966594068) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 8855274904083629555728) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 97865662734386) (lf 103915996995749) (lf 103915996995749)) (node (lf 981902380739747986) (lf 1098976174741028914) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827243630651) (lf 1062934181837635610) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10330573028833030774804) (lf 8043591149838238384156) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 94905178124558541550665754) (lf 801729254693158938) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 909817294212382756) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 7748434245155675324458) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 7527172396562072010796) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 882803388063301665) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 6567734525950431543316) (lf 17114587343) (lf 17114587343)) (node (lf 3227973) (lf 1098976173398753330) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226795) (lf 9372081006510169096264) (lf 12819226795) (lf 12819226795)) (node (lf 14832738507) (lf 801722106659618836) (lf 14832738507) (lf 14832738507)) (node (lf 140753663525072) (lf 738675008666370074) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 12013756563) (lf 6198817661073102192664) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 84671925067802) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 111059802177610) (lf 134704738771155) (lf 134704738771155)) (node (lf 2072701) (lf 765702103988781092) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769739) (lf 8043735265026314502172) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001260044443) (lf 1062938033081122842) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356819) (lf 93468018786346) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391773) (lf 909820590197129258) (lf 3391773) (lf 3391773))) (node (node (lf 12282355881) (lf 7896134300734210031662) (lf 12282355881) (lf 12282355881)) (node (lf 2105521) (lf 1157540566109143108) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 738671710131486740) (lf 1810593) (lf 1810593)) (node (lf 3457357) (lf 909834884250943556) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10537279627) (lf 6420151563962208682000) (lf 10537279627) (lf 10537279627)) (node (lf 11879702697) (lf 9371909876321398472788) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 1062934183582466074) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664330421) (lf 801725403047018522) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525670547) (lf 7822320290746845429784) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639543) (lf 141301338194002) (lf 8120639543) (lf 8120639543)) (node (lf 8117540287063797563540) (lf 9127772270) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445872510601273245884) (lf 882795694300626980) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618171440365453450) (lf 7600896314765679738910) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 909817289648668705) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1098986070748332100) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 1062942977930657834) (lf 3195179) (lf 3195179))) (node (node (lf 101716168319113) (lf 7379535399074901999670) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839118409) (lf 141300801126474) (lf 5839118409) (lf 5839118409)) (node (lf 7449976939) (lf 7748434233061047418900) (lf 7449976939) (lf 7449976939)) (node (lf 3408225) (lf 107760059269188) (lf 3408225) (lf 3408225)))) (node (node (node (lf 774704907479498884) (lf 6641539514444890226704) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 102816619585683) (lf 88521021857818) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448465) (lf 801734201287524394) (lf 14027448465) (lf 14027448465)) (node (lf 66528440295513) (lf 8707773014585280905242) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10671562899) (lf 8043492070646436053020) (lf 10671562899) (lf 10671562899)) (node (lf 16711622809) (lf 801729254290505748) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 1125981280233537556) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 9224317882944665042980) (lf 2105593) (lf 2105593))) (node (node (lf 1288081174635479071) (lf 9371765736944066543656) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 4228309039) (lf 1157536166317735978) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 129751902421096) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 9224254840246463135794) (lf 3424565) (lf 3424565))) (node (node (lf 102266259726474) (lf 9150485882748046737466) (lf 102266259726474) (lf 102266259726474)) (node (lf 118761216090248) (lf 137449758998632) (lf 118761216090248) (lf 118761216090248)) (node (lf 62129722466349) (lf 8707773011286746021908) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260781) (lf 1062960570653573194) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 11074183301) (lf 3277175) (lf 129750291824748) (lf 11074183301)) (node (lf 12684992677) (lf 9298276008120105762874) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162635) (lf 107761670094916) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584177088541573198) (lf 81371780202516) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9731956873) (lf 8043735258429244735504) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573477) (lf 115457848393761) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 945863683014803524) (lf 1744981) (lf 1744981)) (node (lf 13946306041455445884986) (lf 1098962979259269146) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 14563877001) (lf 7379535384781250838556) (lf 14563877001) (lf 14563877001)) (node (lf 138001394393267) (lf 882790198017556506) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905995) (lf 90169483837476) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277077) (lf 9002812842170206535722) (lf 3277077) (lf 3277077))) (node (node (lf 160531650773029) (lf 7896161321232462676012) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564857) (lf 909824992068845618) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 693635713455046676) (lf 761937) (lf 761937)) (node (lf 3162439) (lf 9003074055346641010738) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969082510) (lf 9372062994310682837068) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 15906513101) (lf 81372988112916) (lf 15906513101) (lf 15906513101)) (node (lf 2007157) (lf 7231889373497756303386) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 6862900447727854010392) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396149973103861810) (lf 90169483231265) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 121510330785941) (lf 115457848623186) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419804) (lf 7231925407792333471780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120407060603027) (lf 9150566931048665137180) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227824150619963546) (lf 84671053283354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356763) (lf 945853787812806706) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359007) (lf 909820591136653354) (lf 3359007) (lf 3359007))) (node (node (lf 12215238824) (lf 9150548926545760272430) (lf 12215238824) (lf 12215238824)) (node (lf 46734412161093) (lf 141300398473284) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 6567806583544469602324) (lf 2105553) (lf 2105553)) (node (lf 3195219) (lf 945863680867319876) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13758603403) (lf 7600743184681767469072) (lf 13758603403) (lf 13758603403)) (node (lf 11879686289) (lf 9150666042126304673878) (lf 11879686289) (lf 11879686289)) (node (lf 122059751022734) (lf 1125984578365767706) (lf 122059751022734) (lf 122059751022734)) (node (lf 138554908508340) (lf 801725403986542618) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 99516071190661) (lf 7896161310237346398232) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 141303083024492) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254355) (lf 693635716005183508) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975227999) (lf 7748542328248197529636) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10478164982626875818004) (lf 9150422816960100646942) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16980091067) (lf 141298250874916) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 111060204716106) (lf 6241820749) (lf 6241820749)) (node (lf 3326251) (lf 1098971775352291370) (lf 3326251) (lf 3326251))) (node (node (lf 58827831877675) (lf 9371864823832450269238) (lf 58827831877675) (lf 58827831877675)) (node (lf 179226167328840) (lf 115459526295634) (lf 179226167328840) (lf 179226167328840)) (node (lf 8255299691) (lf 9002812830075578630164) (lf 8255299691) (lf 8255299691)) (node (lf 3539297) (lf 1126007667170394180) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828892453683332) (lf 7822131135164449013776) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 102266796662930) (lf 9530572833) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027399313) (lf 93467616018474) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955257345633878072) (lf 9224281848650087874586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429905049) (lf 9371657643955939688476) (lf 14429905049) (lf 14429905049)) (node (lf 67624059232307) (lf 81371242700820) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 882790198889971738) (lf 8120901657) (lf 8120901657)) (node (lf 3285391) (lf 1062939679395774500) (lf 3285391) (lf 3285391))) (node (node (lf 12819095695) (lf 7896161319033439420456) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 93469293740074) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 137448483930216) (lf 6376087631) (lf 6376087631)) (node (lf 3522871) (lf 909824988646293554) (lf 3522871) (lf 3522871))) (node (node (lf 59927477723179) (lf 9298077849736501100602) (lf 59927477723179) (lf 59927477723179)) (node (lf 58829174317131) (lf 129753177571436) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429734148749316948012) (lf 9224281845351552991252) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3244399) (lf 1126010965705211978) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 92918464454789) (lf 3408249) (lf 134148338385006) (lf 92918464454789)) (node (lf 8707709976289488486564) (lf 8855365006862502707272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285802504260) (lf 129751902650476) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1974385) (lf 1125981278891327508) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850312) (lf 9372080975723843518480) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702591025301) (lf 10805641320) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045651) (lf 1098986070345678916) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105067032763) (lf 9224470999834437779482) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 32437673631771) (lf 8855274910680699322396) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 909811795781828634) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072694811) (lf 801734201690177578) (lf 67626072694811) (lf 67626072694811)) (node (lf 3424537) (lf 7748515309948968140842) (lf 3424537) (lf 3424537))) (node (node (lf 95119098552453) (lf 7896026214343152943150) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548473) (lf 141299190399026) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 693635714394570772) (lf 1827037) (lf 1827037)) (node (lf 3457353) (lf 97864454619186) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 7583703087) (lf 9371909873022863589454) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 81372988227604) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 8707628899397204787226) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1243022086335823893) (lf 8043492068447412797464) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1515703) (lf 141298653839402) (lf 1515703) (lf 1515703)) (node (lf 134704738771141) (lf 129751499767912) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792886373586534460) (lf 8707664933691781955620) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102815008776339) (lf 9372080982320913285148) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 84670314455066) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 1098976175143682098) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195173) (lf 945849387618811946) (lf 3195173) (lf 3195173))) (node (node (lf 1333122668064800809) (lf 9372062977818008420398) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 117111747322053) (lf 111061479784522) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642313) (lf 765693307493105684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342675) (lf 945863681806843972) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13758505093) (lf 5829873768000938803216) (lf 13758505093) (lf 13758505093)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 909817293809729572) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 882790196339834906) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117110136348821) (lf 9372026936926361485336) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 134149948997665) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 882786900355088404) (lf 14564384979) (lf 14564384979)) (node (lf 140754602934462) (lf 9002920925262728740900) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 10537361557) (lf 8043735266125826129950) (lf 10537361557) (lf 10537361557)) (node (lf 12684992669) (lf 1157559255659610148) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 111060204830794) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 9224471008630530801706) (lf 3457327) (lf 3457327))) (node (node (lf 1342130966965354539) (lf 9371909859828724056118) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7047159881) (lf 115456103563297) (lf 7047159881) (lf 7047159881)) (node (lf 8255266859) (lf 7748515297854340235284) (lf 8255266859) (lf 8255266859)) (node (lf 3260771) (lf 9002956974950468698186) (lf 3260771) (lf 3260771)))) (node (node (node (lf 113810124972175) (lf 6862963493724590800912) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 88520619261972) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 93467616133162) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2056315) (lf 9002956948562189631514) (lf 2056315) (lf 2056315))) (node (node (lf 100066162573458) (lf 7895981168451274506268) (lf 100066162573458) (lf 100066162573458)) (node (lf 67624193450035) (lf 88520619114516) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 1062934183985119258) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 1098968476817408036) (lf 3449251) (lf 3449251))) (node (node (lf 1318945) (lf 9372026945722454507560) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 93465870680097) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 134149948997742) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 945853785262669874) (lf 3408193) (lf 3408193))) (node (node (lf 97318390292645) (lf 9298086856935755857978) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246156383649867) (lf 134148204118049) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132507057627309) (lf 9002956945263654748180) (lf 132507057627309) (lf 132507057627309)) (node (lf 3441009) (lf 1062964968700084306) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p34293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac37789e513c61b8486d896f05b209242cd80250cee208437f87ff0c56119c0328886804b166405a86f10dda180c30286eb0dde27942d983b1075613ac27784f309ee277c4ed89d51192122408d802522cd166e2cc80b50de21bb430281f10c06458c37586ef13ca279c2d985ad07560e9431b86390c76276c4e184d3055a0abc21480b304ee42841788b791782178483545998dd61bbc4f290db12de0b6423d86ed22c6279c370917b22f2166455086eb0de2278c12486ef13ca0b648b185e30dc207043a4874b0dfe1c043ff87210c56166c2318467021e2754443802b1191166637086ed0dd6279c37789e522c611ec86d896f05b245ec8bc86f113c609242f185990c561ffc37f8749038145ee31c84ef0ab219dc25487c1103d45e637886ed0c06104c30281f122c61bac37789e513ce276c57a84bd09762fac5d8863b22ef45cc1de51758b7a42ec3ec51738f2a43140cd50db8de21bb430184130c0a07c48b186ef0372436c3288653092e12e413c8747833a1d1a8b6c74522d31f2c3c950db8dd61bbc4f2916913aa13cc37886ed0c0a458c4f383ab074a45b44e1819d055e02d45f5863913b6036c06f88c922e624523a3cb57176206543a390db077945ce37686eb13ce0d3c2af86ef13ca0b6c8b8c185021e1c7437e872f02b945b637586ef13ca1bb48b189e70c762faa8b4c6eb0de21bb4302860322da458c37789e513ce0eac5f5863b1386441c0599168a2db1bbc37685b70b6645b28b7c60322db19448b5c3bf07cd45a637886ed075e0eac3028603033a0744013916780b2001a8b1c6f10dda180c21d9162a2cb208c41d51638dd61bc44f186ef13ca16fc81289d48e4b1c143925161804e001a8afc1230d162d228aec55f02b9456e0b39159815e001a8abc3b90f1716f43c5915590561f628a9c0b1000d4546196914f815e09da8a6c5d90b79452e2238c06a293010c0a8514782e205228a2c0030002016c0a45143816245060218006a27f0a140cd513d8de21bb4301513b86fe05040be513986de0b241c9512584aa4492481d13906860cfc481513991fa0d3449151378dce13ac2ba859c82730e742d2817c826b04e409a8006a26b00f403940cd86b6062c066813702cd44ce0c5835506f60eca898c03d000d053628084d082970534002814a88a711ac2c1912b08a616ec202912f8a020f32896c5a50b4e0eca31ac6f10c6944ae2b08563079944a63bf8392a05b16f481681dca24f188430d445388d6114a88bd117072544960ce81d0a24700f403751218e0a1f5a88fc6ff104144762ce872f10721f3a88dc8390eb11f0641c87c08fa71c0c3e9859c8f631f543d851198eb6200c41e51178efa211442151159dde147477151138a0e19f2393c8150e4d44461848f0aa21f0c841608270a21b132c155510b8642442616082768edf0574143873110461dba883c19d06b20aaa882c35904aa0eca881c56f0d9d44061bd8330a1ff0a6c87ec1c503551d4e3fc8752a1f7085c10883b2a1f343343dc48338f9620ca3bcc8450ef143de19581eea1eb20e43974801872620044018782a1e71b9437485f4a1e312ec24950ef90721ff2876c7b921d7205441750e9807e081c03750e7814a001a872c7bd0c8e1be440647e990561fa2871c6f30fd217ca870c2a70359437e3ed85bc8d1f16b42d280b3015e1512346c009000d1a1e37686eb0d0e1a24347869314c51a1e37686eb0d1a283c3438a1a8d1b1a343408a0c8f371f2c3cd50dd82220392867c6f10dda100c1fe85d30826180c5be47578de21bbc86746fb8df61d5a86dc6fb0f2943662f0840320ba078286bc00d0351435600783c8a1a7003c00350d1802e001a849c3d907b62edc554800f21260f2a867c5c30b8a295a866c8150f49432e3c5882b0ec54326140819aa18f128485350c58df61d1a861c5db206d430620983bca17f1bc4376909ca17b005421583cca1771bcc39e819a8e9b066c83f874ca173120c85bc3bd216b41243da50b38032001a850c6f10dda4282070c0e101a2001a38ac82b0e2942c626d909aa15f18ec31c90ad84ce426424150ab8f961ef2854c01b0799429685285bca14f16f424190a58fbe428e3fc87baa1430824302509f8142001a84ec4290c05183630685bc880f101c003509b890a09a484cc7bd0f961da284bc447180541be2de906f04d1425600a8006a127122c003509181762bf2847c01701d542360568490a117006c0d5508989721942843c7df0b79421614090792107066c840c76320ff20ac39e507da0f241ee83785bca0eb1bbc37683ab074a194c83a82a8a0f30a041335077a0561e9283ac6ef0dda12f43285073850641c62de826720df1f7c836c7f90ecd41ae81781dea0d300ec04450678826415a4dfc661137d419637786ed052e194a831d051080541862de84470fc2417e82d8402a097412c1dc505d8eaa416e3e587a8a0b310642005057a0a2100282ac015207d414e04b83eea0a340cc3d247a3a0761e8a827c419209b10041de904b8f424126415878aa08f00ec04b8088a08b111c30d50438156001a820c009207f00ec003503d8fb640ee4168798a0731d440ef50378b7a40b40f05035902a1d42819c6f520631f742de502f8b7a40b63a8902b902a1f72814c4470805409e13586528c53118c12485c30c5140962db85b307cd) (ReplayFast.packedGroup 6 0x23e00981910dde1bac51b86ed147216dc2d983b1075e0eac0478895013e00ec143892900ee157c1a7819d13920b543b780b5016e279a3b7c1830edd0a1e89e86eb0dda28e43788a3500c2264c2f68aa2811f004c89e86eb0dda28e43788a350b5a0ec41d2808f050e06744c9807900e617b401e8bf5054e059a143c6f10dd628d4233824b030e06443778a370dda28e42d983b1075627241a482d50eda235408d80b5050d1db637580130b5a0ec41d2876d016a02dc494816720ef00f48c4476d8dde1bac51b82d50dda28e41a486f1146a119c125818703220a1e143876d01231bf4385809094670a9c00b81ac93cf046c46a49e58f160ef24f1c7d90b791bde37686eb0b7a1f7c37b87670f76099c24182f10d161a945f849db8b7a41dc1ff49d7877227568b6819693871bbc3758a370dda28e41d583a50c6e18ec31c89c914620abc05a80df01b624a446a81830abe0d3c0ae84f705b6261e087896f8e5e20e438e49138cfe1bac3768a390b5a16941d2839d066e151c464c9f90d1628ca443c009000e1e7c0ce805100691e7e1d783a5007e087a3a3ca9307b62a822cdc67707c22094401879e81a71bbc3768652819702ec05c8912804b1bc437786ed0dd61b842d985ad13ce278c4f280cb13aa118c27985bf13b61d1c2cd88c9030a0b6c0128987048a17b431587ff0dfe1c7c3ce810f110e0f82012c6eb0de2278c37789e5019627542df80250dda279c0699162922b00fc0034887876a02d426940d38dd61bbc4f2859b11920b6c0c280cb13aa13cc37889e300ca221c12580d701a5166e4ed86eb0dde27944b7917d13ae036c06a89c3122a0b542cd49d78dd61bc44f186ed13ce1d1c012917d17ea17ac4eb896f13b616cc2d684d309a200540569166a2fb25bc3a389db01961bac37789e50dda279c2d985ad07560e9431d89c301b6134c1568015208601641e4496f8dd61bc44f186ef13ca032c4ea85bf004a1bb44f389870bda2f9a2cdc6eb0de2278c37789e5019627542df84f30dda279c370859b22fa17ac443806513ad1d1e31b89db092e1bac37889e30dde279406589d50b7e13cc01286ed13ce2f9c2f685eb130e275c8c08065110e45f416c82d512de1d1c4e151818dd61bc44f186ed13ce009437789e5019627542df8be70bd6275c2f689870c6e276c27985b307620eac1d284cb00ca0164443917d0ca60b6416d896f1192067408d82a901561a324edc0cb13b600541e549db8dda1bac4f386ef13ca276c31c86f113c6032c4ea85bf004a16dc2d683ab074a462c4eb843d0082461c5fa85ed130e0194035888723020b6416a896f1386441c0ce90e7055d462e2f583b7176546260548006a30f1bbc3768650a3070104003517d8dd61bc44f184670496061c37789e50dc245f28c0c6ed0dd6279c37889e308ce092c0c386ef13ca1b8431c84ef22fb19dc06cc8210dfe1c3404840cb804a1bac37789e50de2278c37689e70b6e16cc1d783ab019617044b780d915460fc40e885ed0bd6261c4eb819d077e270c32c863b154d036637586f113c61bbc4f280cb0b8225bc0168887005e23248c080d922f945fe0258006a2fb1bac37889e308ce1bbc4f28bbd89ee06144efc09501af1c3437f871f0219032e01286eb0dde279437889e30dda279c2db85b30b5a45fc2f685eb130e275c06b918322fa10f4020806500da221c48a81870496157c1a780d30e161bf4397815b02ba02d45de84cf09d613dc4ef88c909121a3406540d78dd61bc44f186ed13ce17ac4eb85ed130e1bbc4f285b307620eac16d82d5230223244e1811b01ae46160509166a3071bac37789e513b61bb44f386392306194455351838dd61bbc4f289db09de1bb44f386390dc219dc41086ff0e1a1bc44f1917f0bd6275c2f6898701b2034e0328887030e034a3cbd0490f2d460616c82db12de00bc464517f804a2f9a06cc249049625bc01688868197009437586f113c61bb44f385b307620eac08d8aa301b2032c2f685eb000e261c02c89d6a2fb009437586f113c61bb44f383bf22c7275c2f58be6977b047437586ef13ca1bc44f186ed13ce1b842d985ad07620e9405a84d302ce18dc48a86770b3620842f685eb0dfe261c4eb870d00ca221c3a5c24b01a7119c04a40258dd61bbc4f286f10dda16cc2d68603004a034c27784f309ee276c4ea88c9077e133426780db0ca5034e01286f10dda180c2f186eb0dde27944f386e10b6616b42d2874b016a034c31b86390c76276c4e184cd01b6037c21488c9122a06142af834f22c61bf4397883702b21af408e854313c2147c2908bbca2c71bac37789e505b6061438e810a81a71d2c05a85e30dd61bb44f386e101a6245486dc1830abe0d3c35f883f0e061cd40ae40d38e9602d48b185e30dd61bbc4f286e121b619dc40f88270dfa1c0c41b872301a623248bdc185021d45e612584670c55034e37686eb13ce1b8406a80d313b6270c2ac83490d7d436e16d82d51192034c4e1474b804a1bc437686030c0a1bac3a590db00da245286dd1630bc61bac37789e50de2278c37689e70dc216cc1d883ab0abe0d3c35f859b106e0e4416c82db0dfa25bc46487fd023618ac017846313a91d2e37586ef13ca1bb44f385b30b5a18dc31c84d113b5166e1a7855f0cee1afc40f8599907220da012c6f10dda180c30291630bc6)) (q (ReplayFast.packedGroup 6 0x13dc0c286ed14d216b41d883ab074a032c003801300220aa44e580fb02ce1a9e49e855f016e261c0ae40fb8df2032c003801102e203ec55641338f020e4a07dc6f10dd61be40658007074a00441d580130552272c06488df0dda29a405b893d00ce01a40988133011e182c50a8a5f0d4e1db434582631f35032e37586ef0de2299c065865f01f6296237cc3b100761be2065c0a9019504b62d683b1074a04b40b340cb8dd61bbc3788a670192237c16d84f70dda29a437085ad07620e941ce80a10196059c31b893d0cea157c1a7881d103e1c1c37e8771106e0ae435d83670cfe0cd450a40cb8dda1bac3788a690dde299c2d985ad07620eac1d280a1015602b405482ad09a2059c4e58a51019618ec57e46f789a60abc52886f7139515f61f4879e89d7061408780950e3e208c38640c981922f7437886eb0dda29a43778a670dc216dc2d683b1000e15f401f803b007a01045d980b5027224f44b481830abe0d3c0ae87310e6a1bfc38187c3107e1c1415b8ae30d7e009406885e301ee10f452c83b5099613ac2558a508e0b1bb437586f114d21bbc53386390c76294406d89ca81931bc437586ed14d21bbc53386e101de032407980f1015602b40548969127a296401284eb0cbe0b3c1b88b4517ca2e9c090811f215e19d441482b90e0a1dda2becbdd0de21bac37786ed07620e941ce8007007e00ec01e8041176604e449e896915462b8c15b802501ee29642be9039023e28548138330a0731bb437586f114d20d3c2af81830dc20e941ce815b0e5a1cd438387030e6e20fc0b586bb06d619fc19b8a14856f1bb437586f114d20d3c2af81830dc216b42d28371056e056c39687350e0e1c0c39b883f02d61aec2bd867f0a8e297a15bc3710dd61bbc3788a67059e1bb4534834f0abe1b842d685a5074a0e74090811f14be28542a383310cfe098435d82b7106a21143b84aa38dd61bc41d881390dda29a43778a670b6616b41d583a50c6e18e431d8a51139613441568aa317eb0b140834aa38dd61bc41d8813912d2121c5518a5e97bb16cc1d883ab0022002408d40c98b5a0ec41d280c90152059a5d9c6ed0dd61bc453486ef14ce16b41d883a5007a015c02a8167011e182c068899b01aa17c4528863917e92ebe2f88bf496b7060c090857b223a056a551c12115692a86397815c94e70f6c5db84db175d29c602380069493028c8a0415d869e057251bc6f10dd6117c22c8a489327029c24849738de21bac4b985bf132525ce37886eb12e628aa380c7010e1d28d64228736946345943e14a1d80320f324fcc76511ab20b440940d181a2461a3c9c1c703551c2e240909904c91be601e813881a31c2c2db85b307ce0342379c1110142040a068c08f0e16235489e80d3097a125c00582a701b6034401b81b904f2221c3b68bb317ba2d6c0cc873d0e8a1bcc37c87b50f26279e24089c987a60eea46ac08f0de21bb43a386030b6616dc1f488d51545270e5ee84db17f1235637886ed0dd628bc2f58a2a8edb1bc437686eb0eda2354534499d8dde1bb414c8652932717144bf49738b8225ca4baca2f125316fc55049138dde1bb432980df0ca123562f7899c8edb1bc4375876c8f3f1bc437786eb14ce25fc51585c515411db62f585f113351c2e26591868def18ec84846b987560e9488682a885ab45b40cc40cf8e0a1c4a047c6ef0dd628dc3788a35019e25d42e0808f048b0024550408f85aa023c89e82450f3e001a16ac0ab01421bbc3758a370de228d406789750b822e7c0478b5707560e9457a82a90ded033e047913d048a1e7c1d786eb0dde28dc3788a350756074400480070d7228742df80cf01562e7a067c245011e0ebc1d581d1227a0e94004879f000e098406780a10551033e047913d075e09141d581d113861bbc3758a370de228d435c8a1d0b7e2fac5388b5709e600243cf80070dda28e437089c90cb20d2416a827f0cee2bd440f80cf0dfa24a4397915c8def09fc4e446b98dd61bbc51b86f1146a00b4017889511aa0a1e0c3824b01af119c04a84f705b6035a122c08f227a1bac3778a370dda28e43788a35075e0eac4c985ed17ce16fc2e08a1d12ea074401680270de21bac51a889508ce44f43768a39132617b4539834d048a023c37080731386025401f8041007a1c2c48986fd106e1ae2047c013011e0a1c0d446f587ae40f42de4287850e1bd4832820704f21bbc3758a370de228d404789750b8244f43768a39074a0e745bc8be7173e175432884970eda1a9435186f7066214f45ec476d973e2de437583a5073a2fc4199830713f11bd610381f10dde1bac51b86f1146a023c4ba85c1227a1bb451c876d16f22f9c2ea86b117e21bb437586a50b7a0bc43ee86f520711db637786eb146e1bc451a808f12ea17045f54287811e004c0d5408f83221bac3778a370dda28e43788a350dc2023c50e84630b7e0a1c4c9819d139218ec0698bea850f09142f6834d03fa18ac8778758811f064437586ed14721bc451a808f005a22540c3824b08ce025438586fd0eb20a1c4e4819d132617b41a681fc850f1bac047802f11aa00b444a86ef146e1bb451c863b0ed9023e00986eb0dde28dc3768a390b6616b41d883ab074a023c31b863b0c722724518819d050e037c0b384d1055a00f43b7c0b3000d0a1e2db83b1075e01e403b803b013d) (ReplayFast.packedGroup 6 0x27541dd471180222452279c02909e5118e0148beb16ae1bb437583ab074a118a339cae315a619b457242d9952600a455386ed0dd616cc2d68a9d099a128452941c185b20702315c42b008201c206bc0d714f913ce1f08aa681af1bb437586ef14d6032456985bf0b8228bc4c18249005e00b4470889f030a035a231caf5055e0a144e6424981921bb437582490496260c016889e87c300a437686eb0dde29ac2d985ad07560e9415784d3139a18f4529410d8a76138a068c7d50e2102460c2810c80531bb437586ef14d6032401489750b6600a42db83ee80530e9404885ad076200a40b38095807a00248c440298dd61bb42db85b3005202541f88747145d025601486eb0dda1bbc53580c90b6e16cc04a85bf07ce28ba04ac6ed0dd61bbc535809509ee0b6c339893e812b00a42db85b307ce024437586ed00521cbc4e686370dde29ac06486e10b6e16b451784630b7e13cc04a80ad01a2260c12482d90cee208441187ff0c56178c443876d147210f406cc0410d19034637586ed11c2008c003803b15a5025637686eb0b6616b426780d114a500a637586ed127e060c31b86ef14d6032437083b501b228bc23185bf09e61c8c2cd83e107220b6416d879d1306238441180290e1a025444f472381921bb437586ef125229aa06cc6eb0dda24fc2db85b307de1bb437586ef14d6036416c82db130600bc47040d98dda1bac3778a6b0192036447084f70e4617044c1802d113e092c233818313bd1c8e37686eb0dde29ac06c88e109ee19ce0c186370dc219dc41387d50e46043206cc731030618dc37686eb0dde29ac06486e1005600bc44f89830496119c2e08bd90f3e0364339479f8dda1bac2d985a509b6138c52e459b88c616fc279859a8e5f1bbc37682790ca51be601e915281a32bd45d884a317b102463cf899d103a002c87090750dda1bac0688777016a1bbc2d685a50e5e244c02086f900a624fc2a1896b113e0244531481d8dda1bac2db85b307de28bc3a38801899600641e5479f81a200448c2472f8ca6038432840918192119c12581870aaa04840ab80910e5d1dfe118808c8eef00f407d4735907e1f5439a4771974e426c5f247598b321dfa37fc6ff1276249409288f68dff1bfc4ad8121141d1c7e59c862116591c1e383871f06120c2c5b3471f971a0c145d44707961a2d241838b108e0b2004315470381921bbc3758a190b8225c237fc123023e259a35cc6eb0d72242237ec30b03bd1ae637686eb138226ec8af89a88d4f048c5a4463989de060c16d80b9021e25bc0ac43758016001a15bc487099d057602680068217011400340d380864622065c0a90669032637686eb0de229a43778a670192237c0c284f705b6042c4e586a701a61bac37880cb12d2032446f81850b5a0ec41d2815d02ce047401e8135056e001c50a8835026e0dac3838a5f0e6e05ae2bd816a82bb034c0ae909e856f1bb437586f114d21bbc533810b139618ec1a480d30dc200f409a8007142a04dc52f85530d161aea0aec6ed0dd61bc453486ef14ce042c4e5863b00aa015c4cd860b011e03445d7410b8dd61bc41d2815d0b5a0ec4069810b06ea02ac003803d02ce24f4020803f0c6e032c4b482b7058a00921bac10b01a60dd4821803b15c50dd6085815d01a61bac37886ed14d21bbc53385b30b5a0ec41d2863914a2134c26880b3000e415401e8167154624f20fccb2d0cda2d120aec10b01a61bac37786f114ce032446f82db09ee06143768a69016a02941ba8007021e1c7438f86fd0dfe1cbc386815d127a0154027805713362274047824308c20252085c1f90b6e1c0c2d983ef0e0a07e406980c90062042c04b86b90e6207e406986eb0de2032c4b486ef14ce032446f84f70dda29a437085b70b5a16940d4805100c20194003893d011e157c1a784570152103451b854316b6297a382c1f9204a1c0a085c6eb0de207e44bf83ab074a042c156470381a6032401b879e86eb1bb437586f114d2157c2ac893d01be2942085c0b501a61bac37880cb12d21bbc53380c911be0b6c27b81850dda29a437083a5073a028408580070e3e00fc01e86ff06621e0450a834306d60e4c1238241113a01444cd41f98dd61bc406589690dde299c06488df05b613dc0c286ed14d21b841d581f9016a1c0c883899b069a028408580ff0e3e06bc37f89bd0f020dd411d83928e071c0c0fc46b98dde1bb435c86508e07034405a80d30dd61bbc3788a670192237c16d84f7030a1bb453480a10216001c38e80570dfa24f42af8aa083f31bac37883ab074a0aa41568191038e06744cd870303f21c12398c6ef0dda4222382c0cb01921bbc37685b30b4a194425c84e3020907e637686eb0de229a41a680d3019625a43778a670192237c16d81850dc20e941ce81af137a0dd411d83930efe1bf43ac81f903a6075450a907706611c0e37586f10b6e16cc1f8874714551bde1c9810d0f0215f6411871e81a7004c06940cb8df2032c055800700221be437586f1019602ac00380150026032446f86ed14d21bbc53385b30b5a0eac1d286f701964194069c3af075600240e88015001216dc2d9857c81971be437886eb0dda29a43778a6707560e9406580f9000e004c00882a9139618ec0698b5f15fa09fc5d240fb8022028c00340cb804a1be437586ef0de2299c06488df05b6))) (q (q (ReplayFast.packedGroup 6 0xccc31e8171010e02a431e8709000d208640e863d0f490fb637786eb07d91fee31e87f584421e923f1ca3f0c2228ea1f6c3ed0fc6197432d899e8fc71bac37783ed004a197c4dc47a582e2023239bc82d0fe9115637886ef0dda1bac2db85b3075e0e74574845515ba2b9411b86d301921cdc35c8a4b15a619cc31085bf0ca22b5c510916b0c051cde37584471361118e31e80b108c51cc66048be50e622eda397c2f1206d1c7e3f185bc8e1f198434d470980b6051a353c63d0b6e16cc1f390d307dd118e0b8815083f3004c0d4405f8b5a16941d2839d066e151c02f81f9171a2dbc586852117022dbc37686eb0b6e169422884470e12290c3428a4083f316b42d28547074a0e7419b86ed03f22f4c590830b1782118c3fd802688c72f1c0d8870f0e0507e637886ed0bc207e43018605082607c40ee87550f961ea41ff8401088e1cda0fcc4630bc216942db8451206e1cbc1858b31088e1c7c0fc44638bc21bc4376846317fa180c302841303e207743aa87cb0f52452c1ff4463980e16dc2d28451229607e43108bf083f3178437886ed0c36118c52387f50be220b43a781dc80bf017c5c68b6f161a14845c086b9219e1e9440a87dd170245345b7408fa0a2433a02fc221074a0e7419b86f10dda023c2f0805f0c061814209806d20a21a9a047c5ad0b4a151c5e98b21178e0c2c35c881d0e11017e2d685a50a8e0e941ce83370b6e07e402f808f10421ae4228870890431bc43768bf30e6e263450485ed1419207e00a83c88e131bb437589fb14021a0c4ff408f8de21cbc0ea830b1662207438f84471329017e0fc8221074a0e7419b863d15d21c2440e808900be023a0fcc5e1074a0ebc0f8821f00261c2483586f10dde1bb4383830b20ca2cc459e86b103f21c7c5324709874a0e7419b863d0de2301c5fe881d000e2fc48a5862101561c1c4fe46878bc2276a047c5ad0b4a151c37685b70b6620841f38709106a023c3438bc117862eb41ed89890be227c2343c687103e41aa047c6ed011e27dc34189f4903f1bc4377881f0a42282450589eb0bde16fc5f3481f903e2cc241ac5b30b6e0f9c5e98bf117fa2eec20c83db13d11c262d685a50a8e075441a830b16422cc458c84190e12023a41ac5b30b6e0f9c5e98bf117fa2eec20c83db131d208631e85b70b6600541e4905300e5207e20c8b188f3f175483540278dd6009c4dd868b135118f631e879f008e20762db85a508a11ffe185906a8f3f18f43cf83f3007611562db85a508a918f601d863c8ff7268c34189a68c7b18f43cfc04115951e761ed83b88c7b00ec31e4759838e06a2384c98b0d22264231ec6f10dda1d64302803f0c7a1bbc37583a5073a2b7456b803d0e121a941988ad30c42111c52289950ce607d48328aba8eb300fc37886ef0dda1bac1d783a5073a00ec01e805915ba180c10f8ad70eb21a94198906515a619cc310844714891d6601d8709807a2ad41f9803f0c7a16b42d283a5073a0cdc2a38ae90e120c2c29089fa8d4f0fcc2d685a50a8e178420083ff0e6e1a9c35cc6150c260322353c6f10d72183c4d289070d221a9a39bcb390a42301a397cb390616301a389c44707fd1c3e3698bce8e13111c56e463d80762afa313c9ab09e728843088a1e88c7176430d83ff20b61fea20fc5850dbd0fb64d089bf136d0fae161827706fe03fa1f0c3eb0b620fb21e0c3630d990b6623885630b75092611f86268477193c2b586ca82d702cc24a40ed869e1af2073c0ed0006039a09ac4fb0b1211ac2dd412d876e117420f410f86921b9411d85f122721d6437285590c7e1afa07dc0a7097a124a06bc00d2085009e06b813501f6011409680270053002c84f402781ae04d407d8045004e00a40878afd000e00341f0412d816a04b209ac0d701f601140138463025a001c05382d881f704b423180d700761bb437583a5073a03ec1e08006825b118c06b803b0dda1bac06483b10b5a0e942798097000e227c12481870496119c049893f0e12059c09a812d026e211408e8a1b12d6298c39b836b02d513ce37686eb08c6035c01d84f3127e092400344f380520eac1d286eb0dda16cc01385ad09a6294c3778a6b09e618f44e682ad0762118c06b803b22b513ce0148aa688c7009c0048013002213ca1e0c0a50662286c35287068493009c01486ed0dd616cc2d683ab074a134c529810f017a273482182ac821f00a437686eb0dde29ac1d583a515fa043c529863d139a02ac156410f805216cc2d680ad09a1009e01486ed0dd61bbc53580c9076216dc2d985ad07560e943ce83c114a613bc23185bf0b8228bc4c183ef005a009c0178249000e227c470818708ce024c16d870f10061c8408780b5017602e44e6893f055a02bc0b344638f3a118c57a8019213d118e37586ed0782294c3778a6b00522fac31e89cd0f3a0eac1d280b5094a118c1568bd900361dba1e0c79d07821c4c39784630036001a397c3c10e261e7485947138e26028457a471380522fac37686eb0b6616b41d583a5016a1344059872e87831e7401486ed0dd61bbc53580c90b6e16cc2d685bf0b8228bc4c183ef077e0f040168249005e28e4003889f11c2117c0c382db09ee024c389870f0f12200c3eb8721021e02d42688489091629745318551226d1e7601d80d68edb08c40f7472f855a2e7c14189cc8e47) (ReplayFast.packedGroup 6 0x8c40f783350196001c2d985a509c605c412440c9811e009437886ef0dda2ba45618add15a62b942eb86d30192188456b8605214207c455d917504f20a043298ae28197023c012863d074a0e7411880cb03dd023e01286f10dde1bb404780b30d1e2ba456e8ad315ca175c36980c90c422b5c30290a103e22aec8ba85bd04f21f6c3298273105a19cc15888130cc91a3e04780b3004a18f42db85a504621a9c0f586b308a21a3c202913d058a0eac13981b7110e4492347c5b70b4a0094118863d0d66114404780b3000e07ac035840e834316f48aa873c811f009431e85ad0b4a023c3478545065207bc0da8276811f16cc2d284e30dd616dc0d08ae915ba115c5728acf011e1b4c26d8a548343009411880ab03411ace05586b28e63173c84347098a1e1212383c63d0de21bb43018605080a078c04647038c7a16dc2d2845100ba0222370c6f10dd6189a32fc8150fed19762eb86d309111846369869a8c1b148483144f38bba148420144898d361156819882e848b147c39741438b9e1c7a047c63d0a1e146c2088aca80bf1bc437587e3135d009637686eb074a0e7401286a50d46143c02f8abf1712050c198808f16e6136c24287bb0ff21f7c0558b8916e6136c2d985a509c62e045bc86a7034218440da860d0911023e37586ed17021a8c287853916de1764223808e82872e245c08b790dd61bb435186a50c7a16cc2d2853f028614f440e8b7309c6023426d81b50489017e012805f08aa02ac27946118dde1bac0648a5b0b7e289a122c63d0dde02340d882450912183c4ec865d1479122637886ef14ae19744ee41a1858a0682231c5c308c618443788488834318f400386ef0dda16cc2d683af07560e9413981b70342197a279c4f30c7a001c2d985a509c61b82279c6eb0dda1a9435182f10b6e169429c80b308a213cc2ed86b3044240da359c63d000e0ebc1d58089058a09cc0db81a1003e0742279c0b30d4e13cc31e80070d661b861628bdd02051ace37586ed0d4614e45e385e117d202cc28786a505e21bc43778487058a19441398c0104f216f433687e10fba1f643e5881510561ea43a888090802077c32184130be21fea279c5b70b4a1bac37686a30a72114428786a505e218f43788bcf17da425c601909309e6436222ac6eb0dda1a8c2878ae515ba176c22a8acb0a721fd456744558bb61bac37686a30a1e418202fc6eb0dda009435186a50b6616941d2839d0662050c0a2853d09c61152013d0b117b1009602f802517022e3437886ed17121b4c0648b790c422df42188602804b009c1628024891325e43ab8a22804b009401380af0c7a122435980068b871bbc37580c912e61c242e18a2c8dab1a6c87684848d6705c45ee80fe8cbf0744005800f099e19441574489804a017c31e86eb0b6e16cc2d283af073a2ba456e823715ca115c36984110a762b3c27184db07da1ae451f44638de21bbc484424997ba0402086c53b2289009e1d2839d0666009402f86eb0912009c0da810d15ba2b94561865f0da60c1c4d4402780be00941d2839d066612242d985a508c61acc12483af073a08dc0138ae48d67017c01283a5073a0ccc24484630b661694124865f8b6e169422b8ac3060e237a231c5b30b4a2b74124c24908c512265748489036a0432244c2490b661694231c4e307bb02a40b88106848b1bbc37580c914b617044be410d815218f412240278b66169436983ed021a009a124c53b08c509160b88007047f051c02d8084804b0e941ce8337113a23842ef8707206e238438385df048a0e941ce833700be009411f88f703661c0c369906f174d08fe46f86b90c7a1bc437685b70b6616b42d2823f0da61844509868314121514849840508f627b430183e717f20ed43588730847f1bbc37585b70b66032450c86210b7e27cc2de83e70fb642fc4168bf90f32197c1eb402591c21c1c2ef8ba310422e8c6018a7504421c1c47085df048a0e941ce833700be16dc2d983af075606dc01286d5120e08fc11387610ebe1e2440188070f0609241f383ef0d4e42fc0e380a117e62d74154821f15f207d413f8984849308fc36a86ef0dda1b8424482b30cba0e4c50b89ef0d660f74124448993a616fc4e7402598061bbc37686eb0b6616940648a19004a16fc336865f13e6300450386a70ca2122427148e1848a0e941ce833700be301c44e88e0921326dc4b685c1136923862ed8c0b074a0e7419b8707175223844838611206d241e37886ef1422197483748e18de21bbc37686eb0b6e16cc0648a190c4216fc5fe89f311c2180a47bc6f1004a18444e848e188520f9a46fc6b90de21bac4fe8611140109161d2839d066e2fc4122889d858a20de0558276848b2cb418585df173e0914410c2b120dd091637586ef17da2fa43698a190c7a16cc2d280250cbe281c27180ad048a001a3fdc60317e51fd626d872fa14a121222ac63d02022f7400341db8bbe40da02fc6f10dde1bb437585b70b66017c5c68b6f170220745bc8b89088e1b4c0648a4b0c4216fc3368b7d144245bc5c2405f80be18f437886ed08aa2b2c5e98bc70bbe20745e08bcf0da603243108bc30c0a07c43fa87a5036a16f43ee88150ea2076c1788307229e2e6a384c6ef0dd625cc4c044558bc2017c22a881d0ff620840da8709015e1cbc13b48358da61872384c3a5073a)) (q (ReplayFast.packedGroup 6 0x28c00887d502be0bc419680eb1d82238613c826691bf128c76782c9815220820cac9e320fe40c43cc90350b7a42ac86f88d50cfe07d487981df03ba0bc411084db0f8a1c3c15881b70372065413c8263059209c45d048879de60c3e0fa90df0b7a40c44f188d5215640d483f81df03ba0bc411084db032e06e418781b6908f06e40cb4845880643e43e2484383be1f1e0cd82f10f8d20e68558744906b0d84367483384fe20aa418c22103b920be25187d6905b0a04415d08304c9208e1629150904300f484a481d860a202240bc66d21be2354333481589421202312c62503e617da409c7d3108d202e35786a89013099c0ef8279100f07c40d648038d5e0bc428786aa8ff719b425286448ff310641de45eb8cda19042f585c68fef136c3ef47ed865a1f9e05782748fcb12943f1c5bd09b61f8685584808fbf42943e247dd803606b23d1c7a307fd1f6e1eb83ff0fb30f6420983c88faf42dc24047d5807a028c0af814e8fa31dac3d547cf802641da1b7c41907710c3e158870e85930dbc164833d061e1de438181bb032d1f3628e84028f9709e40cd47c784f209d23e2c51d09091f0e28787528b371b9c2cd46398ab618e21f5c0ab07d504b62ab812c81db1b94076477b85ca441233bc6e70ced056e0c1815a82b3060c0ac41578306055a36dc6e30db519d637386748d771b9435d46bf8dca1afa35bc6e50d6d1af637286bc8e771f5439d476b8ef61daa38dc77b0e351cae3e5872a8e331f2c38c47b390061eca3d7c8030f5d1d6e401875a8f7b208c3e1477390461dca3ddc8390f8d1eb641c87ac8f5321143e247a58ff2202a394c7f90e511c5e3fc87168f3320543f64793905a1f9a3c4c82b10111e1e41587e48b7b1f842de459d8fae16723c2c7d10b391e0e3e7859c8ddb1f342ce43938f0a0e4a375c783072505b60c0816c8127061c049416f830205ba2e1c5d70b85107e375841e84771bb411d46ef8dde444a1e0c6ed078118ae00a862a8f03006c1e5474b830e1d2a3bfc6e922f11df600687928ee3062489d4767802643a23b0c6ed22051d7e17291068de3005c87f409f831e027a0b3c18b02cd18ce37886328c631bc4318462f8de218ba3aec5e1080118a637486288237063408d46cf8dda1b3a36fc6eb0dbd19f6377867c8cf71bbc33d417d831205f236ec6eb0db91b3637686cc8d971bb436546c98dda1b220cfc03f033d03362b380cc8eaf013420841bf837e0e4c3c0874990461d223a9c6af0d551d461c9859d22421e1a3a3c4cb14391cf626d870f8cd21214368850f0d591c1e368850f0a2e1ab436d82f11086077c42281f70e071df41c946e187261e243c346b98ea61d9a359c171010d1a9e01d809700e51a3e054867382e2452231ec5bd20de1f843ee87cb102a1ef4417870f0909170e2ed85cf1ea916de02187a48b67136c2d6c51b0b4b100c231d0f909090fb62de902b0fed0ec62eb8834875f21143ae43ab808a1dfa1d2c0450ed90e7600783ee8493147483141a38d3620cc3d4419f841e07b200fc1d1003e021209cc04904621e92086c42b0819032e336866681931fe440b408f8ff220c202fc32904ed00960fa81de80471bb4375808f0d46143c0118add004a14e456580278bb24182012c025011e1bac37686a50656008c561832f15ca0ec409c86a30a1e0bc437785b30b4a138c56784db090a426c3de82b10f961da4133810704f202843298aad05062b8a011c6eb0dda023c35180250c7a08c40f5805f000e008c29c8702804718f402f80070d4e009411881eb0dd61bb404786a30a1e1a9419582f10dde008c15881b3004e42840d18017001a006c3298747021a0322013c02305621694012808f0dd61bb4352832f0b5a1a8c2a1805f0d4e143c19582f10dde16cc1d583a501960aa4013865317da2e9c5f28b0116c230243b884d104fe129485e8a73138d032e31e805f0022001a013c0cb0dd61bb404786a505e2009419586a30a1e008c15880c90366169419785ad0a8618f402f86a7046207ac37785b307560e94154865309a242f43a3820f004d032e02f863d0d1903266018ba321622f8a011c5a5004a16cc271863d00be001c11881eb075e0eac0db819f03a2008c081405f815a18f4012823103d61bac376808f0d46143c352832b05e2032402f82b1036603e405082070b4a009404786eb0dda1a9419785ad0d46150c31e8231011a1014383850f06560bc437785b70b660eac1d280cb05520fbc329881f0e8e04360138ba716022fe460485cf20e5009e0868027173d04362d985a509c61bc437785c308c6270c32d86211451017e0128231036e017c08681c715510436012808f0dd61bb4352832b174e06e431e823103d607c41788b6101422c0413f819701df4204133405f804a08c40db86eb0dda023c35282f106561a8c287863d03d603242d285b309c60fb435c8207004a1bac376808f0d4a0bc4195832f0d46143c31e823103d603242d285ad0a8616cc27180030dde16dc1d783ab074a074406580ef01420aa432984d1217a0f9c019807f00be1b8426d8a7317b1032e31e80250462025c04240c998062e8c5f184db090a1ef43e587690142099c57c820704fe2d72047c0250c7a16dc2d283a5073a023c0648231019607bc0038335049205c43d28085021a1142124c08f074a0e7431e80250192) (q (ReplayFast.packedGroup 6 0x40fa168c41307990b3e4c887aa844f19ac3284195844e40c4866871305a206541678419015a0da462e459b888e13761ff85ef0c350b460ca80ad05a10ebe25c89ae85a3089c16782d1088e06541139031219a100c2878493097212cc32f85e30c42185c36889d3075d1366059827685a341546894195859e089c0ca844712fa3b2481885bd219a197c3cd80151dca188430b8d1120aa034c0558e291d760c1483786610fb50b3e16880ad044e0b4481890cd03ea1e6481a81dd130610640ef82f121be23542de879b0cbe178c22384030a1e124c24a86ad0d561354368858b0dbe15ac4c286170cc619a41ca82cf0d9e18dc2cd43af8926125435586ad096612e4367858b13790b461139031219a07d43cc903503ba260c20c81df032a0ebc16880ab01521892168c3af0006089c81890cd03ea1e6481a81dd1306105c20d8223044a077c17890f313c641fc2de879b032a111c201850f0fb61aac26c84dd0d5e065c0cd85f505a20cf43108bd50ea10ebe1139031219a07d43cc903503ba260c20c81df05e206541d78d47088e100c287889d0d1e18967b283051cb90ebe1139031219a07d43cc903503be0bc40ca84470806143c35586af0bea188482a8d62844f0ebc0568227075e189476790551a2d189620c90310b7a43348b4875d0a1e124c24b87f88bd715ac3674369a08234321a4d0cb077901e603c800100e9089e0fa83af0cfe0d2481889e3206a1e6483f81df03ba43cc1b485eb1f862ed4113819a8bd707d4818903503be0bc44f1878920fe437c3c98799219a18942098015079a0f2425c83d90bd644fc0cd827904fe273c7ce45eb897212ec2f58e1493b3162c36f49d58d561a941c3841e93a71a8c1ab86ce93a30d7436749cf816609d21d7c195075e3ba21b7c3db06dd0ebe7fc8bdf17c207d481889e3206a41fc0ef81dd06d245d4113c19705a20cf40dd8703075e089a4e6c1df0d731ae413349cb860a41ca31fc4010a1e124c24b83bc896f029c25b84928c5312e41e64349883240c42de89e3219a1e648b4907f080217e42fb83b9077a066c0cb854f069218fc31449c789aa12524e1c0ad092526be4d78492937f14a429785ba847b02b424a4227832e08f411349bd872a1b7a4dcc7e913c526de2b586aa8bd7125c25d85ea936b12e44d8c491135f000c1e645eb8bd638124c4c44712f90c3e14f8654832b0c3c4d58194861f262420c830f09b6065422388451c4a0c3c4c48419032a104c2f1803d088e074c81890cd0806143c62e8d0d001205c404b868f010a01cc18d822d043d26260ca8989135740c486687129313065426d8988934b18842e549a19cca12946c841638292062c0b185ba933f1294240499d84fe41b413348458a3a21124cdd0f90805265628e90a69017188486f85bd20621cdc82d90350f32186420081e10be61b4428782f11015264637d81dc931f0b6c3a8498b8a2e112420146d9844a1b6430c4989a1be40ec20987e1092e0f141ec8984930f0f641eb4985888e0f5a4c1c3ff0c2617da312c1f50c49260639d83928f671ecc3c2497f892e1f824bec41913b51ff6178868e8c5318a435d85990ff925be088800b006d22f614082648c4b25e428784008c4707d40cd436593c61e248188799206a16f48b490df11aa0d94311866d0cc61b4435189790d5e07c432182790359188e3ce8fcc86cb40c43cc8625206a16f485590df11aa241c011897903e207dc51981ad03520a8c0e18481117a204c1d988df06ca1ab435586d10d5e198c2f986e70cde19c431187509027062c0c7912286e7199c33186e306e6204c36d48bd95ee128c5da47078832004c24283f507ae0f6464e8d4d038e11fe04b8034811b06543ef90310f3240d42de90ab20b6437c46a8793207619fc00d8975117a2ccc59b84db0fb610fc680847f08021894287808d1d2e19b4333866312f20dcc38381f1059625f40d6408d96722cd400d90310f3240d4483897903e206b40d482a3038606c401d83b302ee023223fc01b08260fd41e6849708fd22f60ca87df0b7a006c843906d20621e6481a90ab20b6437c46a879309b625bc20083ff0c4a143c28b8511117a25e40f881f7035a06a413c81b9036645444be86e70cda19bc3388bff1f3a11043a882fd04cd25f633185cd0da20f6435183c906ba1d8245ed0310f32189400d90350b7a42ac86f8793120e008c4bc81f103ee06b40d482a30372070c0e38481092e0f343c0847107b20fbc2e585cd0b6a139427d85090dd2188c33883b311be0d943568751071a06040c288bc92f3077c2fc82f10ea525d600d90ab20b614743ae8973890625c62098497079925be00d8413127a0f324b5c01b03e225ac4b6c1b9035125ae20985ef07920f642e549698036104c1e683c9092e0f642f5495b8cda19123efc7df03291f863f085bc8fbf136c3ef84db12d240442de90ab090212844ad8fc292d3136c2de90ab0902125c4ad8fc30946381400b80a3054e1bc407486550a1619f24adc01b01a635c23efc7df1d0d24fe14b8907221e43ec0d6493d892e1202494c31704e9244e8189087206a41b440e49098832147482b48df8636237a483c29d21f923de141826491bf0c9c1d9488787fe100c20d84170a2e1d423eac2f103bd065644385bd210e42ac836819509b61f147178481090a125c28788df1b5e) (ReplayFast.packedGroup 6 0xa140cc42cf8bc20b3c1ff4a1787da0ec250ac4db0909284e336866293e3175c2de49d9a2e60ee24e3c1b903e2065a4e1c4a10fc126de2eb871e9317083c01f81ea930716643c1423f808608fa3c5c78b077525e682f875492d7104c24b90a892d30c1c837493f8a361212443c51b0e5d1996332880b8192421a3efd07b04c91c3e024832f03dd1c1e19481ee8db3437c3c985cc8ce3143c35145eb808210c420645c987b6455a2cdc2e30cf9144600d83c888930e240be4443805e0bac08d441b8c4226e42fb44178a7a02c424943df8cda1722112d031206a433432f85ea81c302344c48417011a038411290310cbe06547db8e5d0c424114843906d206240d411084470fbe00340e381b7058a20747b2422581c2065420b8013011a40c48668195044a0f7c38990310cbe433420c844709ba0884201851d1c920b1462381c7036d0f7e0469031219a1e6481a81dd03be260c1788419088e100c28e889d1c91089604690310cbe43340ca82250b3607c4843906d03aa2852112c08d21be23542de90ab0f3640c43cc90cd206a07740ef90f3044a088c4c182f105e60c1420c8e5f1626136c22389850e1e0f7c1598886882f03840ca84170026106c04690310cbe43340ca8713088e17bc20c81f10806185c28786d1004606b40d486ad05ca070c1968b9111bd105e0ca8013011a40c4866908720da197c0708195082e106e04690310cbe1e64866903503ba077c4c182f10832111c201850f0d5a1b4430b862101a6352217ec1a9035607c413c89cc83ef08d416381b683e703fc093c4ff02350386046903121be1e4c32f8799219a1c9c0ca801b05fa1c1c07081f103e607dc0d481b90152106c288862112d6172440586d90be60ffc20086e70ce219bc0ea85530892110c3a881810306049c5914511a10e41b481890350a21106e81890cd12f21c4a070c707000a0bf404689e30f12437c3c985bd0e3240c43cc90cd206a065400d867f21e6077c0ee82f1044a088c4c1841308360f341e4849707b202a44bc893f0c4226944b485c70bea06e433883430d7606ac420827901c21b840c180c715e124fe00d8f7f17ae2f64052893f029a44ac4db493f803624fa4bcc01b08260f241ec83cd092e437c3c985bd215640c432f89750902120c1fa84d70156393a383c2fd011a437c3c985bd032a006c003870703e206b40d481b9007a00ec4bc89751ac634dc31085c9052e19b46b4497999ea33f414b86210b9219b46814707832a006c00382fd011a00f401d90310f32433481a81dd1306278c3c490df0f2606544bc8d631a6e25a438382971ad125e600d841307920f641e684972062437c3c985bd2156197c4ba8481090633f41fa84d685fb0234818908720da197c866819500360bf420bc1f1035a09e413381d50b350bf60ca808d0cfe105c00d90310f32433481a81dd1306104c1e483d9079a125c20d822303be0bf417990f3210e41b440e89e30f12437c3c987e31cf22c8c31089690b8e17d433886bb0d3b16648944417832a006c20b91888c7f125c3f144d78c42171c32d8616882f02340ca9031206a006c843906d103a278c3c490df0f2616f48558799219a19fc01e803b19f62abc5598cfd1316188431f81df0bee17d417984130836105c4b483cd0d76125c41f848109ae1f4a31fd08720da437c3c9801b03e225ac0d6880b04f2075413345eb89ba077225bc4190c7d0d9624b850f092502360ca8013032a023450b9031206a433486f88d50bc612dc0ef81f1035a06a413c89791386100428789c701660a3c1b2869d092a17ac19089d8938f071c64649c393c61e2486f8793206240d420c89c712d617c41b289e91f9925e60ca9031206a12dc0ef81f1035a190613c9070896f06540468a17206240d4866879913c61e2486f88d50f26178c17884b70d3a271c200850f0c8225e47ce81f1138606b24e3c41914251a760598365139e09dc4f882b113aa1b4434e89c70cd1284e2098f6912d20f3425c8f9c896f0bc40ca808d142e40c481a90cd0f32278c3c490df0f26178c13083051426100428786ab12f207c40d681a905ca270c25b4a138832284c37c8e62942f004c8189087206a41b437c8e87103a3e340598007007635c250ac8e10359284e2098969079a12e437c8e96942309e43be4a0183e206b413c84130be20f3424b86468c8319b435686ab0da21abc331864109aa125c24649ff8a7a02c424a45eb8d4617ac24949fd900e077a4e1c9eb13850d960598364896f0d744e884b7055927ee17382dd02fa03fa4fbc0ad20a909361ac824d076527ce35789e893e31ab4352856513a127be5948b25076527b633685cc93d7193c35549e98cda190a4efc4e302010a3e1478928937b096431a436f81fe13fc2714365852e26f2046c08d06ca0dba4eec11101d11f7e4be8c9686df16f48b48ff906de3eea1b2c08d06ca39f40ca90311ace421c836903500364154055881d1f051c1e00d89bc8a23006c6b1851101564152288ce79103a3dfa1b2c195003641da046c08d0b7a0d948b490ab09b61f14743836f1cc50d9604684db0b7a42ac3cd9031219a06543ef87070eba143c28b851100260d92046c5e30119274e26d84808db7445c36d49bd835a09d40f887d493230a5c13947db853a06aa330c7a120921fe2312c9750eaa1da440e43698026))))) (q (q (q (ReplayFast.packedGroup 6 0x282a84bc5b9075a18d2375c0930e021baa4c0c5b90b4e08c422b42cd859a26040b750938312062c348868514a526a60c4818b0d0625664d48958a123063c0c583a3075a087c01f801500e1422626d899ea1071764184852109e61b4c0d147a3888e0f2c1e683d908261e8c4c2508187161b7a83ad0751b62128c7684b018ace2c0283ac4a1094a3692832c183030e060442f802b11cd1936282811a898b0ba4326867a897f12fc26283b2a0bf10a420740258baa0092829d13f050a16f42f3c5e70c8d414620784690821411636086aaa07b11b43195039818e40ce0918266a057000c0009146a04f164c36e50258bb616f2119c23304560e527fcc65105d2195a7e1c0af04ea0b7413b440b8856102a7dbc27f1d83066c605c26703e20bc40f64b7986f606b45bc81aa964b11a41268495164a124a604c4a30905301e2e789e2950f2ba42c1840e94ff1b0435586a50716107a486c18f03160e8c2dc85af075a10f403c890d043d28e60018070946b0bc4856490d831e062c00980708837173c20d48d38bae28e2467c18f0312021a465c5b5031e16e40c680310072003c1f348c5831e06240c5800300e2101404348b984fe099a396c6b1137105660ac816d146a1cb215bc57d026502f6004801114fe0054486818d031222e40c588a50012000c00080bd028e232c08f8a82817b00040018013002200240c681891172062c45280bd0292234c0908a82817b06340c588a5075206241d1810101fe0adc46780bd17fe2312486c009002a2a4448680b907761e3481d8003031a06240048101000213540c7818914f2021c21f83d6921b000c009801100122a1c52383a903160e8c4868a8c980706240c78c01810a29e2486c2a904fe243215bc5b50b5e0ada5ffc26b05512ff6009821b035929a62b0858114d12fe628f848497eb0b740d54bf3806e00c427d847707651c4e2ec8712977b0b6c5de4bf189f6138a33ac2db0ce92fb60598bed04ee2fae1bf817d09c22faa5f6c0b3070a03f40be8beb8b0e125240fc51f09050866215881e84270864109839497d3084410b839497cf12845f2c481216a0eea5f1c03f040e07b25f0c38d0b2605f25efc5650d992f760f5800103512f663668656840b07b40f7820503fe08bc1ca4bd79a7a111c69a4ad3840e2b4a5d9c46d167207ac0ff82090c692b4e0f581ed15a62eca350c5850d421b725eac38306f628a25d0c38b17412f4e00d83cd081e144428085830ac211ac1d94b818b022e025e7c6210bed2f061048608889316342244bb38026081c0fc8bb3178206b25e3c51b09052f0e0f681eb035206b45dd835117852f061a88bc097870df45e0c24f07292eee0d682e503512ede2418aa712b52ed600681cf03552ece103801303f20b940d64bb188ea18ca5d7c35d166d2eb600681c7174d2ea62b483b2974f06a41ac81aa974b01342064ba386aa01ba3b9c77302652e862c786de973f072c0db4b9b87b60eea5c6c4db10892e2629c8494970b07bc1a981ea970313ec16c420d841a291618c81ec80eb083c0cf8075148a0d5409e801102cd2de616f8b7896fb07bc0f58b7984aa0d4c1ca4b73894e0eea5b7c71b0f7d2d9e0db837b03dd2d860ff81ea96bf063c0c6800d16bd291e0c4818d148d2d7e0e3803096bb063c0c48b5b846202125abc333028d2d262098070968b062c0c680a501c92cf6302860706ba15bc3654b3988da094c3194b378c122cc63028b2d88e618ca594c0a7001612ec50e83cb0922124c1f2858105b118be23a862e964b13e4590c589076525a62ef8968963314e42074b1188320ffa138c29704e12c3601d809700121a9c0388b0186be059a57ec047081d2be627e867c95ef0bb433d4af58abe166487a911b0d7a056c18581fa95e317540ee4ae988521032572c4fb0a12040a571c1650022038a3b8c58d0ee12b7629c840f000a124a56bc43b103d2b4e01f81eb06fa07b2126c5630ad2124a011c0230499058e0118162937f008c4df48df8046237a16cc02305b104d6011813488a7008c229477b80461dea2ddc02322650ece01185ba872b008c1d9433b860e0c2c6c7433986720e5419d4a678012045c5334acf89b60f5a565c6330c5e094c561c20303d52afe287843f08212aee2098775887e103239dc73b0ee92ad650d864294a7294c4b249a98242248a4d3c30703b5268e4d389a90d06268a557d16910192ab613c86469553191c2418aa7a1562032551c83909052a8684c8266953b1dac13342d585aa0eea549c1f103d509be137910094fb12843eb4a7585061f7a539d0df0f2626924aec92712ba047c4fa4945855a06b24a1c0b10a7a0522070c5d301c1238e47189450246250a534c4870a85299e04b803294cb0cbc0f6474b82b61d2c380873294c7006c0d44a5da1d640d40ef85f10d31295e0fa819720fe17544f146b380861aca52ac3ed224d294e506811f127129460b380789497029c8784a47858a03fa522c03f00e51a9e00486a6948714742414a1f89420eea405c80b143d29068368264947f00448734a3d8f3217da51dc0ab17e928e636986d4946f012c29d840e945f01340f64a29809a07ba086c04102191bd626a83d68cb7196c37a41f9840e07e2513c0190791288e00681c7006d1d6600687589443002437c4a1f8da6198a4dcc9b90bf1286e3c489e29433) (ReplayFast.packedGroup 6 0x1924587830710e221fc4298861111615ec30085fd0aaa13c405c85ed111e117c3c190f502ad192613c83a30b5e06240c5814b168e063c19e82cf0d9617e42ef829722ea2c1a19ec1890316052c5a3818f074616bc0c6886710b6223444d83070d0a2c3c44c86cb0c9208ec14c833d112d19260c6818f10b6062c43381890296221413a80b7014a2baa2fcc1f10312062c0a58b4701760ea40c783a30b5e0eb41cd82cf0d9617e4583807908622c7428d89ef01f62bac3218b0f05520c1c13f88828c8702cc4e7823b092517e60c4818b02962d1c0c782cf03e20daa2f6c8890d2222521b5c0bb074606240c5814b168e0ea40c783ad073601e45fe8013086208ec0378b1d000a146c24989ee859f0b3c345868311250b3e4488691113d02ee05d81890316052c167836b163a13ac0238ab089d7104c207436b88262cbc0c7818b08322c5400a84eb00e10b3e0c4818b029602ec597836b1616063c16781f103ea2c1c00984eb00dd0b3e05d81890316052c1b58b0b031e17b458e82cf156117b60c4818b029602ec541836b075a0e8c2f68b5f043d17b60c4818b029602ec0c7818b008201bc0048a82848f011c0c78189048d13ae01d8ab086d70dac2f6830d8316063c186436b8312062c0a580bb165e13ac58e85d306d6190c5a386ab0d5e17e43f8905b07fe10fc0c781891562011404346438312062c0a580bb09d60dac5978b1d0ba626e433f85ed0312062c0a580bb09d60dac2d3839b0dba2324341868513e918ee2d3839b0db918e624b863584f2195a2f6c1890316052c05d8b2f09d62c742e9836b031e16e42d7843d007e005403781f10bda2d1c35686ab03de1b443578221166a17e459587eb0c42186639b86188bdb16bc27585b9087a17b40c58015031e00fc03781f10312052c05d8b2f0ece2c1c58e85d3074619fc3668635161e45d413c827f0cae132c57546358b5e0e8c33f86cd09d616e421e85ed031600540c7803f00de07c40c4814b01762cbc3b38b07163a174c2de89e3215641fc3e583a907460eb41cd8657139e125c5e389ee8bdb062c2dc85af09d610f400a818f007e01bc0f88189029602ec5978767160e2c742e9836b074606343678b3b0d562d1c35885f90fe61fbc86287a5227e2bac2f68b45014a125c55680e28bdb2cec58383a903160e8c0c68b0f05560a0448889c5118e0d0432386390c85118e23184008b83146c82b44eb8eae260451443938ba21cb21b5cb1d165e063c0c58413083201e43b3909116290b3e01d88cf087e091c16741c18442063c0c4843f03810cf605c8aea861b07c403c4247844202120e0c08b156102ee2d3839b0dbe062c05d8247024a0624091909711e2424c35681c0848f063c0c485b9075a091c438833d0b720eb431a80bb114642d449084f702fe06240c5824711ca155418681330dfe15e42ce818f10e242c4067c0cf01250c360c482470b720eb4374830c867b119c186c63512a9091e1d185af02661d440c580bb0242425c48f813321261aa40e0cbfb180a18845f740e78d9e1aaa05dc0bb0b720eb485080bb216a282c0c7888d0496119c0c688cd031e2ef444640bb8312426405d811f01ce13dc18640e7831202ec08f818f10f642641d483a301ce250412382d7212e258423390b512c617042758093016a02dc3868949223e1d2433b81c10c6e064415740e7831202ec08f909901ce0b6c186d0b512c5039e0c4818b01ce0b4e1b682b78dfe04ce2d3839b0dbd039e05d811f031e062443d85b9075a039c125863512c1039e05d811f01ce06241a090930b6a05fc3708841061a2524099896315ee18dc325909f0d762592099c0bb023e06241868949213205fc0738341026615f484b89610e061de43708841074616bc15b86cf0c9e0b4c4af430d82fe02ec08f80e7068204cc2be9099016e45ea169c0b922f50ade05d8341023e424c0c4818b07460eb484f896501da1aec31d85ed0c6e2524471875f033a098410f81d3061906c6232809281cf0624374909712c102ee84c818f031205fc0c583a30b5e0634477886706d61ad449c86cf0362192c324890f01ce24bc19e82d3017613c45369097126a092c15b917a836316bc1d1818b0d6a24e43678637031223bc1b5818f10ce42642dc83ad126e0b6c27b8635126a092c2338393067e0cf4480890f036223ec2e08677104a1d4e380809283630e8c1d6819d043e00fc0d881ee8727062c0c7886708ce092c16d86e702fe0e4c068818b031e024c43347518d5a1b3235ac189031623bc1b59099068642d449b82db09ee1d4c372818b031e219c0c488ef2126169c0bf85b9075a0e6c5fd86dd0dfe15fc35a8635126a092c31086da8d6b06240c588ef0afe1b940c7886702fe425c49a824b08ce1b843a888290d6a19da85ac5b5075219f2849c5a7073619fc36e9092a163063c0c4887104962552490c1890316255c090892092b306240c58958914706240c5818d1146048445b50af926e047c4b1509f823e157c4b250998312062c0c688bf023e22b2849c5af074619fc366818f0312062c2dc83ad0dfe424c4d4888d2132092c8505099831624742d783a30cfe1b34506855f069e06244a9857f06f21b8c2dc83ad213e4264850c635141142660bf818d119a063c44685b50752119c3a884f72131427e0c688cd0b6a0ea416d90998cfa)) (q (ReplayFast.packedGroup 6 0x62c45184f7012618dc82280cf02421554438863b0dfe15e40688465059e04cc3e9838f048620fc35f88e30bfa2562068c11f0312062c05b80bb0126411406781210c761bfc2bc818f10e2155431b823b114613dc37385e302fe034423082fb0fa60fd41fc88270cb619d2068c11f016e033c0908189129616d42dc894d01a20ed41f341338312063c438817f12aa42c414340d1831202dc05d8093208a047c06781210aaa18dc11d88a305b613dc0688951077e2ee429081591755034605c917b09561f0438e40cf8312062c05b80bb0126411431d86ff023e23942bd818f10c218dc11d88a305b613dc37385e302fe0344099891f019e0e3c12188fd0bfe17f448c834912b1033e0c5817f031e21840c488e50af604cc48f8379019e11841238303123104ce125828681a306240c588e5016e02ec04990450c761bfc1bc811f031e2184451823b0dce05fc2a985510a9e0b4c4ac89191236247c300864f049623f448583450681024e05d80b7023e0cf409981210316154448c854f12360b3448f823b1146178c0c7818b10c2119c12582db09ee16d42d780930e1a03442be880522f61dfc05a85bf09a60efc48b433d831e062c08f80b70266048443082cd123e119c125857b0476228c27b86e702fe033a169c18b0aa615444ac85fb1231091e0c7818b10c2178c0bf859708c224642ff85fb1206256437088410d7904ce2dc83ad048e047c0c4818b11ca15540c78871047602dc45182db0dce02ec2f1817f02661bfc169833d08c2119c22d894d12aa253c2ff85fb1672238c4ac894706961af41bb869c867b02dc08f818903161bfc169857911ca155411d88a309ee1b9c05d85e302fe0e8c2d787d3107e03b41b5895885a70e8c2d7867f0d9626a2167c465019d0a1e23380cf819e1672123c633216108ee08f80b7047604840c48123216a255a11dc11f016e42d40c4818b12420494479411f8b6a0ea408f867d0475047e08f82d303160e440c688ad09ee024408f82d3067a091c0c5818f10ce090c48080bb016e247412582cf0bfe249c2ae838f0bc61c742cc82870d790d0627b82db0ded0b4e1a7818b031e047c43382d3031a2ef445642878cfe169c1cd8189031602dc123811f050e2472169c18b023e24740c78867016e0eb4233845b059e40f449542878d0a1b7437f411f816e0a1c22f811f068206240c582d2823f063c0c480b7050e047c05d818b0dd21b9416789650bf617f403c445f831e062405b8287023e21ec12582cd059d0d0605b828721320d0416d834e86d71ab4365434182fe0a1c1a0912906d6063c0c480b7023e1bac43d436b831e062405b8287023e21ec1a080bb0bc6062c230846712ba0b3c2fd85ff048e2bd44714287831a233485a823b031e2234166828714110d3e85a823a86931afc2308982868f092c2338704867b062c0c78867123a02dc05d8243049624042fe82ce860717ec4d442fb88c21e0c3d6841c859f06240c58935023e258211dc0b70476282a123c0b70312062c529423b8312062c85741db8502439424041c18082103a0b6c3e7006502de05b81330d59056e11081578bae285a05bc1890316052c55881890316052c05b83a5161502de0ab81890316052c5a385a7074616bc1cd86dd016e1b2c0ad81c113461a440b641c18b4e063c0c485b9156208ec045416d93461a2c4e0415b8312062c0a58b350bbe2d0436989bb0382418c55882471639055e0c4818b02962d1c1d185af0c7602dc365815702da06240c5814b167616d41d48b410cf6076c345815b14c1076e0c4818b02962d04535815b8cda2caa0abc1890316052c5a3822103b502de0ab81890316052c5a380b7031e06240c5814b1562022c167815b13750b3e2d385b90477091c228415b8312062c0a5816c816f06240c5814b168e02dc31b815702b60bec18182cd059e08ec2ca857f12761d2c52f430d875a0e6c11b42cf8312062c0a58b4702da259a11dc23b059b16e41d68632847706240c5814b14de05fc0c6823b11ba297c12582cd036a278211dc1890316052c5a3816d966a1b4c5a0415b8312254c507857f06f2056c504824b08ce05b43a9873882b7062c48e80bb0bc608ec4c685fd141a157c1a7815a8477062c48e80bb0bc60c341a585fb141a157c0adc6bf0e6a056a0abc1890316052c0ab8b0f168e02dc167830305f61a4411d8a6f0b6a169c1d4817f074616e41d6839b031a27bc2898519168219f431984e309b6296452d88db0496119c27b898e859f06240c5814b0b6a169c1d483a3075a0e6c11d89ef16822cd427186d309b6281a11dc2c509b107f6369866882af06240c5814b168e055c18385df20d505660208431081d055e0c4818b02962d1c1838261016e02ec2f183a907460eb41cd818d03e2090c1868413086210ec58e8b150a2a146c4f780fb15d6055c1a5815b0e661d6c0fe819104fe0aa4461826701720d220abc1890316052c5758261168e0ea41d189250d06248c1b58b07055209fc48540b7874616bc0c4818b02962d1c0c7833d059e17e405d85b507520eb41cd8157016e2c3c321827513de0014052851b15d62c74207905f0c022c5426784a3110102de0c7818903160634183887110a6218444988830af615541bc80b7068e05620abc3a30312062c0a58b47031e0cf416785f914de02ec0bf818d0476) (q (ReplayFast.packedGroup 6 0x28c73d4961815a25824c7c0ad1dcd2576056895c931b02846d349898152364a4c1c0a11b7926062508a4292fb174c20c85c892cf02ac75d4965814202ac6e745c5894e17124b1c0ab1f0125860548e7a92bf02a40558e4c92bb02840548d949217128c250890a92b302a47284957815637424aac7150ec51e8e18484558ba211543d149478946251a4a9c5cf1e91254625184a11c0d1c96392884090cf0f6c433494f850209fc6e2494d89422e6a4a5c0a91c6d25260548d90928f12846e2473985061ce24a0c0ab1e1d24ee2ea81de9273431449a45bf894e0a142df49378a7e104249ac27f0331173633585cc925f000c002842f0382159c03b492b8246031a35ad0c50d69249e0fa91748fff17540fa87fe924b17540fa830520d5248e7958e69060a3dba490c30504fe009248fc1a11235246648c8f230bb63f1248ec27f0af9246e13f86229233173c2ea8f24922f17543a54911812e00c2487ce870b9e3a12485c0a10156375a14dc1cf05360692484ce0f0b9e3852481c0a11b7d24060508e0691fb02846d548fb8152363a47ac30503bd23ce05080a91b1523c60508db091df02840548d9c91d702a471148e9815238aa473c0a901423662472c0a10152365a471c0a10152366a46ec0a91ca5236e0508dd0919302846ea48c7918e3e542ed8f12918f173c2ea8f14918b028470148c38142374a451c0a11c29227e0508e0e91370f6c6314899815238ba440c5d71101225e44b85cf0bae3bf244bcef70ba23c0a44ac30920e5224e118898a91230284702488f814230e2446c0a11b5d222e0508c3c911300cc01883d90372275a442d06d20fe3eda441c5db20f92206184907c90ff0c242e8907c9017025c00180050382202c586486789460eea430c32b03d9217e2e988449053167c2d58450904f28f43c748258b9e176c79e480b8ace01c2402c51f0bae429a278c003000a0a1427847f383e21a9a2fbc5f70c2607723f8c4a50fc11fbe1ed907f20921e1c0cb879d0bde172a3f5c4f9099d15c603780730ae2059a3f3c41313c9057e0af80e48fa7004427f84fb01ca013c0194075886201d42f545ed8bda35842ef8d228f97062c0c7806e8f830f6c60e44d389f2134a3d6c1b9033101d62c180750b56115a3d1c6b10d311dfe1c184d88ee30e0c01140cd819a01da3b3c5db0e3d1d7e83687308eb70c140124753827a1d422a9c37b0729109621285528e5b1cb40b1475186aa059a3a6c69f06ae1b2a3a5c30520f91d2639b8d5b0bb6348a39cc30504cd1cde2ec85e11a551cd62e789888e6710448288b208e5b16ac2d884d28e3b173c2eb8d7c8e1b111c84147078b9e3562382c5cf0b791b7636e8ceb04fe34fa105c03f04151bfe0cc86f794821d0a10ec21d042a0e5203ac58300ea11bc22b46eb860e0c1468346e783e20bc451746dd85020a1466e45c5a0fe41243c48199077617143224675882619d235fc51d08011ad63b58fb68d5314742f090a68d430b1411d4691816609ca342c5610ad2103a1fdc41907f51a0e28e8c088cef178420146758a1e0702334c01101d1196e26f84908c970f6c4f646498656273a321c539163218ee59284108bfb174c48445fb86521f9a2f4c32f0d59179e2e9841913c916fe2fd85bf077a1e543c890c50f4a179c0cd45bf8bd217940cd85bf0c8d17ee843871f13ca1e9486286470be2066a2fcc0a70e2117b62ee85e11a6116fe3d287428b3b0f6c3c545998b3217742e88d588b3335842e98d7c8b2f146c2ee904e8b2b146c2ee90a68afb0c1c012457b860e177c83e402583ea1d34012455fa0fe41b4760420b841629122aac3090a3e426a2a9c42f0765153e2a280928a970a0428a45498142336228ccaa70c891456184851f2159144e2d085448a13103420884130a1e42e227bd0a713ca13ae28784ea89e3031c89f84dd82a607c403b44c58ba61372255c5d90f45119e2e78a5488cb175c40544618baa297222fc01b1401116e2e78a72811b178404642258ba60892221c5d312f9058e01e816280eb00fc03a440b97a610320cac5d30329092e234824a87ff0b7c5fa43f988522a1a1e0c00511890e461178b66871f174c588436d84522d821b5c04108150d3e0228b5c869302ac5234347808a2d6a1a2c5e107fd0d06024870681db157c076433d8a061312181c38d204d0bee0248a6485a702cc24842cf87021a82166c50908850ade2b983c084e30a5c138827305e2000c4fe4287809a103a125c46b0791091e00183ca84870c4c119423b815609ca099c54b0b3e1522092c00502221bcc3b880fe82431594365411f85ce036c15640d184ba40f2067c013043606a205dc3a707422ffa05bc421079211ac2064093816e062c0c482b7047602dc08f8093024606240c6818b024a228416d84f7031e217c37380bb0bc605fc348857906da033c47a855306861af441f88410fa61b842308467048623a447885ff11c5033e049836d023e08ec05b8123031206340c5812511420b6c0c7885f0dce02ec2f185b502fe16e406785510a9e23a447585fb0c0223c4471833f068e16fc8b588e6819f02ec05b811f0126048c09280cf0af208ec0c4818d0316228416d84f70dce05fc2ce8725031206340c580911141033e0c5818f0312217c230846711d217ec478409384761b9c08f80b70176178c0c7818902fe) (ReplayFast.packedGroup 6 0xe941188b8503d60cd40f88847072101d603a81589fcb2b2c3014bbf800a2f0c104913294072efc7f28bc31db120fe2ef90ee8f63177c59d45138ac2144a344c9e30fc241244e4468189b6179622388448a27144c267441d949a24b484385e5083a1ec441f80ed0d021a2452782cf1405469e2b28544a34b37b42eb88dc8bd317a438751a38d82180a4cacee30bae3b7234ac6d30d2920164ca8f7d100a3dda4cad19f1329468673b85dd1d35467e2ec85dd1f4103360ac8431043603345fe409f84b6027a8cec6c1083f41143528b370732107a8cdc5e10bb23c528ccc0a115dd465e0558f98918702ac461422b83d608ac59b51958bba1c7a87ec6c121f9464e253895aa32310c4304518f841e067c8c6c1590862462e34f8608a31317642f08f3ea30f02a473a5185815239128c0c0a11c1545f62f085d917a5387e0508e1ea2f3028470b458f8d82362c2c786a2a2e714742ec90a694ff001453f81eea1fb195c329868521f918e638f863909ed203e250828112b63b0440746398c723b028b7c20f0862181a308c5d70c2145b60508e1aa127175c849516ba0da176c84351658142368a6c5c6c11b16411285bc4a3081a1044209850f216d458e3608656a2bf176c489515d8142339a8adc3090a3e234a8abc0a91c79455679b85db1fe92d9e5b38f30a2a737c42ed8a5ca16f42dc604514f815239ba5fbcbf715a545360548e3ea29702846e3514981423832708c0a11c21451e0548e92a28b02a4745513d814237ba579c8c512022f0c1048a3315e544ee00189891226297289cc003000a2f0c10487caa26f150c049513387360e8c19a81eca24f175c640494584ce1dac5b043a980062f0c10483a3075225125b7cb6f090125564aa8264a247448c7a285d71e7d448e2ef85db200d44868908f2d0bba3d12890c5df0bc23f8a88fc5df0bb6406288ecf390bae3cca88bd1170bba176480c51179fe2175c7f546e785021b9a889c3091ea9443e68385d71a0139de2ec85d71ced443613c85cd8b9a19522a5c4a10a95441e1838266a20b2624477851b09420a048568483060e1efc7608a58a20709fc25185149787000c0028209178544064c488ef0bba146c863454f873616bc1d183350a9d43fe1418514a1fb140c26750fb81563e1a87ac0ab1f3d43ce36f86a2a1e306e449a45f381563dea113c2270be543be25184f6a1db173c7fb50e98e3e1c6c251892b214d3b0600290c50ed63b02373d0c50ed6066c37382669223000c48846f78dee24d2541c0050d69255e0558a8291b7236c0528956a1cf0c2c32e50e5815602846db50e1894213da6d5c0ad1b5543660508cee99d7028467550cf81423722865c0a11c312c0e0508b02a17f02a40508da08afb0a042be482b84f220aa85ccbcb15a63cda85ac0ab0142376227bc00509ed42c60558f7695ff2bfc56948c9815623226f8c0a11be138260508e08a15f02846764df5814237d2850c0a90156395a46ec0ab11b9427e05480a11b3d42660508db2a12f02a471842db8a1e0b6a849d087019207f2848c0a1186d41ae0508ce4a0b3028461d48e191c2195a82bc0a9014230a2827c0a91c71409e2ea89129dfb02a47364e0f815238826fcc0a91c8137b605480ab1cb1374e05580a11bb52ac60558ab0903b1ee440e87be95eb02ac57a4dbf840e28ca6d8c0a11b6936ae0508dfc9b3b148420046c38caa194c36184ce9b171a8c602c3810dbd2ffe56982070f952fee15181ac844f1abc1134bef8cae194447dc2e915f1207681a876b103918d6357863491d714742e9904e8e4302ac47d4645850a256a27ac0ab11d50b6e209828682ab02a40568e7c818b02846e04091894e0a0c13387690ec61c648b48789018a031c1dd83bd0c8a055427a845d05b6024420e87af0e412f4e0508dc2977b02b479d4bb9815a3cfa5d5c0a119d12e8e04d839497372e6c05880b319e92e6e67d80af1a6d2d9e2ed8fea8cc30c1473e462f800618c4317825f039200d21c7c661071d05960b2839496c3176438f4b5d894e36f251ec5d314792c462ea8b1096b714fc0ac4b478bb217847a74b458bb216f25a0c53f081d2cee28f90a6966b10c427845e9974214fc2f44b2f88f60382595c09700e12c9620990a30e12103a40cd0ab103128f62ea8a3c964300148b490ab09d70ef42758482962b104c20d46598d5e1962588c1f511e92c3e05580a11b952c2e28e85d320b1259e056896692c702b44b146838f22428c34148fb814223ea583c4a509052bde0568f7095eb02846e64ab18152392a556c44709892a1e05580a91c91257e056895e950702a471a4965815a2592539c0a91c9d29be05680a91c5129b64148a6b88262c32532c0a91c4929860548e26930702b44c14a5f815a02846ef4a0b815a282a52ec0a11b75296e0508dec927324e438f4a59814202a46c64a55814236e2529c0a91cc9291e0568f1e948b02b472e4a4381423712520c0a11bb91d2e2f0874a947b173c7994a178b9e3fca507d049129928360568fde941702846fc4a0987b6281e251878a940302b40548e78817f060c0c280be93eb02840568dea93df066c0eb82668ae32e8c2b849ed814237ca48fc5d5123d27862f089d78a3a27162de9063215627061ea87c4931302844c449bb814202b46fd49a9814236b24d1c9a30162029c6cc49a39bf6)))) (q (q (ReplayFast.packedGroup 6 0x107426d800507b62f9424b88e10d3e103c2088413087e1e743cb83d691c3195c333877b17ed1d964f1906f20fe0ac489981968e4718e42a681db000a240436880a112111b4626d8671a10e2c942e4463983b619c48bc8e110b9e40c44f1871f0c7238243cc87ef1d821abc3108b1c8ce315348b641db883a19fc2f1872311c2136c0ed86370d823f9424b849d0932195c333865104f20acc33582e90e4a0c1413387650ed223548558663090a1b443384725920619f457c86ef07b6142c51288d10d6e1c948bd4fe5883a1b0400287d708261034301860904b240f20edc8e10e4600140ed84a11486228c4808afb8bb640941ed8abb8b921e6c55d8ace83b7238426d87230a962c843eb90c508262bec14081db03362cee3578b3a95f7290c81288a291c31c8c20e914b060a2bec8b686c122f2176c843868920da238257dc4a120f21dac2a547238322098420e8005041a2bec36087231c3f125c4fcc6570ca20ba4154867d0b6a2842391c41d15f61c8c26d86c1000a1f5c5f2841307b641ac4fc840c9ba71d8c0f890ba95f7153420e8005041a028457d8ceb111608c41d281eb064a080c1ca8db1857e2e7a391c41d000a08342a6916d0d8229fc1788325215e38241a7823104560f6c0f88203072a1c8c24b8ff88e47152c391876b037209a45fbc2b1036d238624b88e097a31efc3ca84a109d52efe209863d11e92cee0f88608963b064c2fa499d975a2d7c0e3875903fe26723d6c2790f59089e31082270b8d2c0e8128f8c95cf2f0c7f749f9889a3f92333c6570ca209e4335826513f2199a508c00514fe083436083250cae0a7c1ca89fd84522b0a31ec1f10b2f1b04304441d883a165c85f84a30c7a0f6c1dd87912146120426d80a91d41279e3bc83108c7b02a47464597883a165c31e84a313ce165455849e7883a165c31e91a521dd1a4e0c18692912f128c3444693830a03022cbc6930b2e0c1c2ef863d083a000c38f883f0df61dac133827904fe27f4530483f89461652349c63d107e165e349863d0946107444b89e70c7a128c20e80ab000a02a4508859714c22c745694a118b2a29845df914e912f1a4c31e84a3083a225c4f3c595209d225e31e884784fe128c76087bf0f2a279a349c693108e107431e90ef0bae37e2423c63d083a02ac87785d70ba202a444c8bbf1d1d1a4e31e84a304fe152c590871b218a1dac13385bd0d26201660487b5209219641de4513894609fc28946598826000c002827f03361374063463d8cb2177c20e8721060e001484f863d0a1e146c4c4840f082617244724659883a000c0028847100a196452c88f311ce174444b905716be071c5d6836d120e26761c88394912f107447790e12201211e055841d108e296447980a9177d211e32c8805883a1c8232cc41d14b2201447185d720621c7c8758ec104f2427c26d90930da611943f082630d2e19ac24b8658900b4414477854d89420a04289cec10a951076289841d015615346e984a30d12176c7d0454d8a260c14402841d0a9a176c86584a31e06408c26d84810f7e1dac6688a1104cd20162a68513083a000c4eb89131b6243bc771454d8a260c142a684a304fe099c3b491692156279a2a6c513083a15342ed90ca8a9b144c182841d0b7a40c486f871f0f3640d43c9876b11ea0784133819304fe432c8c08e1f07b62b3c30985ca8a27107428990cf0946153479c91731eb5153620e85131eb6107428990cf21de15342e14555838e033a2a6c0b5083a04746988c810862202a289c0ab023a10742a688050aaa144c5818bbf1676445a289c41d023a001423d90b70a26001468e8ae715a5144e002834f15a6144c44b4555a19636c42e78bbf0aa920162a680ab023a10745e88bf70946384c1d2884705e21d0c4ce88049c27360c2ec8d6097ef028486585d91bed2f465e8841d015600140508bf70946152c862876b1f6e350a5fbc41d19dd2f4608e80ab108e2f443a284a316412f4620e811d0156001411883a5108e2e1419a837f0e7e460470f83ab20760f6c21f8ace8a9b107408e80ab0e3e275c8628bd1108e15325e8cd6121de4362423c005108d2cee2e990ec96073c0c2ec8ee28a27144c0ac45558142384a2a6c0050a9a43bc7718bd115a515360028db116062b4a2a5c7950f7e00142754515a1d2099a20ec5150bae107428f80ab1192128c60487b520920eec1ed8f8c8a2b107428f90a518122fe426d90b48a27160c8d391ae883b152c20e851309461ec2289c5df0612147c001863d1226426220ec54b0aaa175c2e88b3b0946145413c841d1d5e2ff47a7441d8aaa175c59d84a30a3e30243da904907760f6c05583bd08ba104c85180b50ba217742a5811d000a11ec1da8fe7216e103c2c185130a8a15342d485650ace138c5fb84db08392cee2aa85d10bae152c08e80ab23622f4a2aad1b30aa9271e26d88d28aab2cec28f90c72369152e881854b0bbe175c5e9854b2206175c28f800522f2136c24285550f6a0ac483f8bab046206dc4e381ea8a97440c2a591b3236b147c184863d22d946ce184851f23552cee2518b3a97ef00148d98bf71df546ce5df91af1dc12bce57988fca36322345df9148a35f083c8c851ad8c6a120a8d5d1ab214d18d624b8634a357125c8438635a0da023c31a8266a3530ac4899c1b9036d18d631a8698908f) (ReplayFast.packedGroup 6 0x1b4487a422b8122031400290b509b6236c1b688c8818b08ac0628091069e128c4f08af4869f024411580c50d521a242ed90b0845702ac11580c50946024400290b709ee2c8421f85db16060f6c1dd878d20762b3c7cf422b84560312066c003000a0332115c09111b608ac2ed88c88457024431c90b4818b02ac048834f21ca0314786868309461e5c115434f8cd608ae062822b069d15260558ea2869f0314055809121ca128c786868307760f6c788422b8156024428a84a304563dd48b98f94845714542518091069e1454251841d012200142a484db09022f943da83db20fe08ac69c4549883a024400285f30a3a30243da8d4120fe08aa28ac09115ea275c2ec88c889e3083c30440c58156031404890e509463c643688f10818b02ac062841d012213c405a83a9094614521d4c20917860ea41d686c1166d13c64619199178503160558091018a43942518f131d463c642a584db0e3643143eb8fe5082613c478b40c58156031425180910a9214568cb86d11f150d3e76186d11d7908ae106834f04620e940f5832503e2080c0cb839503720afc0db40c5883a024400288c3216a083426d88db07b62f9424b890b0d8229fc32b865106560ba48cc8a110551024600180c5094608ac048851511d6409c001800521721b445ff8f2e8a2b024411580c50946000c32c85150e461b448af8ff48e473fa426d84811fce176c40e4659818a08ac04884a30e461a0c32c879787760f6c7a3855518ed1c8e3918f370e4b1b4479747238322280c36887228a2b08ac06280030a3a178428a466b800619aa391cbcb15cd145640e8c088123031425180910a2a196439186d112a643ba391cf4b07b6281c2e78f588a2b02441158003204d02461f980c5016a128c28a830501221074002847b076a2c843b4902504ce09e439190fd202e1b448064723a03e1b448084515818a128c28a86591ea61b447a3466b800a2ffa28ac005018a107485b843f04c202d411584a30a2a19ac26d86d1105e12045bb8d2708261edc227844d081e40ec63b852b159e0ecc1ec8117144519ae2aa8c7e8a2b00145d985148ccf143c0ac4659800a000c5ff822a8a2b0ea4104845b8d821812115c5150456116c06284a30cb21a242f085db1db9196628a822b08b603142518ea70d060eec1ed8eaa8a2b08ac22d80c509462c8428a86d11d6640947804515818a128c590822b08b602d408e8515204a3bd426d882f082619aa28ac22b1d56116e22d80c50946145432c84db22aa1a0c4e44659818a09fc33384a30cb1145613f871f0ed6145232cc82f09021ed438a86588ccf128c3a287430e3242ac83680c72066302222dc0c504fe128c590854b0e8a1da438d8267018e048c402422b818a128c22d822b0cce1b443918ed911d645cc77b4723818a128c33386d10456116c76c91730ddf224c68b46678456116c06284a31dc21a0c1dd83db1de908ae22d841d023a031405a90ef0456136c4178413231e199c2e7866b9a2e202c63346679a2a202c63245fd85e20e92115c0c521de116c1158549a31e107222dc84701890fde3b48fb684573bec2e78f00818b03141fb822b08b645f4333445b84560fdc062800314ba457c6f8422b84560fdc8be89d684570fdc11584db018a107452e898d124a44f452d915313861c7c2e489ed0df62efa1fbc22b018a0fdc22d85fd0a92183e2ec868088b7000c0028a5b0da212844f68907133a44e422d913c87ef08ac26d80c50c1e1f144eb87b70f6a40ec82485d911220f6c3ce83f7159d183e130841d000a26343078a5b1be2203c36885cf13da125c89e820d0d8227e2307c4db13861f8438f908721be27b424b8ec1019240ec3c982790caa296c6f8866b07b6198c2e3860f159d199e4eb913a8a9344e48a4449d9be2173c89e422b818a45e46fa81db8bb2275a062c549018a000c0ed89070456127420e8913204e176c44891490da21b0424b86510cfa1bbc2858a2320b1127620e863709b619fc0018903120e2f4c31c87230b9e1b043688497093a1264333865105661c92368c3db0ce3136c5f2463987b6001455d85bc8a93031411581db0006152448985db09b6224436888a28a93136c52186d11205031611581db018a00148b288fd15f62232115c1db018a42648a5800322be45e20edc003000a076c1158549120e2674848845b87b6116c82c454983b618e426d80c5000a23f4446836d8b9e19c2115c1db0c72136c062822b06da1524368c4a10902283c3da454980060014675888b0462071c4ce8bf5036d0db626d89011212270a115c8f11386173c44641db83b603144d48003000a08ac483899d111d08ae31c81db09b6227c25084810f6a41244a688c483b7107431c80c5000a076c31b86c114fe0c9457983db045608241b68b368457107436084db000a15241a782310456238424b8be483b7107431c84db018a098400281db09421f5c24084130f6a103c824894d11fa08248c581ec8c73031431c909888b7116c0dc81f88c7300140508afe83b723c405083a8818b001431c8797018a24945e989030b9e1b42062c1db0c721e5c00280c522922bec46247978c72076c8a589251c211c8e2ed85cf018918e60ed80050c721c8c3cb8bab20d61b442e7915c8f2f1074002834f04620e940f582f1064a07c43b28797118a24262e788908f2f)) (q (ReplayFast.packedGroup 6 0x6040c2884b00c6074c45880c3116e0754459838304a208da15bc193160a0c145a640c3830206140c3884b00c6074c1aa826f00b6013c0034063818600fc03140e380620b7c4284021915600841e788a480c7018c04dc0f90d19018e37f8063030a038c0c1818111420d540c3884b02fe025c04d80610b76154c45882df116a2ff44578193156d018e0c280e30306060445086ff06aa061c42580c302fe17c42b982b70d9e1a7c19788bf02ce026c03180611b7e03ec2dd8553050e22c416f88b5115e064c5828b4f0a3a2d4a2f8c18501c6060437f88c1030a060c0c088a106aa061c425817f00b6026c03180610b76154c45d88b105be22d40d285f1115e064c5ac46ff830a060407180c3030622840c3884b00c207b2071c0e301850b660028274854b002448a40e38012038a14dc0f1000d05961db8ac481c703c448a40c381c62dc40b284971192030c08880f515da128c5b4800f07960f341ec906500ae001a061c185030e060414d80c310c2212a061c2b101c62dc4061829b02ca125c464800b01d20a645b18279054e2d2c16e817f070a1bfc0dc82a500610a6e0718b7102ca125c4648185030605fc57684a316d2003c1e583cd07ca25541c280fd053622ac23e88ad0b0e0b6214dc063053600c24aac1850306061c0c088a100c6212a464c1850306061c0c08003012203e40788b691142212c03183cc852f0a5c464416582ca0b145b1429b830a061c0c080331096458404a904100822c240be8b6b0b0e147442d41658012030c0c2818302fe061c15882bf058e25545a5829b15da028408882a5006221240e4816492ab071c5f481a891ef03e40034861830a060c0c089c911410a9604d88f7054a0e52428c35f072a0954428429b84fe255434940c381c62dc45c1829b000200344308b4b094a0a145c381850306030c38a87b5211123de5718ba285372e0c0718b71030a060c15882c5057e0b1c5b1829b15da129447b82830ed21c64061429b970e2e0c05081111356136c14d8480935705fc24b80e901ca0d6c1558395038e1d64428c25700610a6e3db88d501962dd2071c851135626f45b180e315da09fc3be8b4a81c702b442889ab137a2d8c005811101d2038c25e8b8305022d2c86889c313f20e145019041009e01540be8031053607348964a0380160d7c0d649f981c606140c38181009e212a4e1d1431579214615889bd16c6270c576800b014e26ac0c281870222038c42889c9809e00a24d5c9bd16c60ac413c89ab15da270e4aa80be9357029c4d549bd816626ae8208abc829709ac0b588fd01be03f40a544b5896a124a430caed00522a222a9c2dd0aa51ae618286b911e91dc616e88610ee243da4d4c6c1208a1a942c285610a8526762528a19227e031c3238241069a07ec88c80ec92b3129487f4953892e03a249bccfb1aaa14846b6490f921638cc714851b1c4d242e88a85210a3e3b5a484c04d063a08bc0f7490389c21252480c2c1036d23f60598492911f1a1444748f3809a07aa478c2bb015623c411d45ff8bfe26f2478c2bd11df0b9c07f48eb870a09da0ffc1c303fd11e623c863291d315b40b348e1858a06da46dc04922b107fe0ff822917b923265bc8274918b0e0c12983949187195c328850705d219f2451c11b01fd227e303860306c215ac36548918972124231dc63b081d223e27c8732911b06ec0cc488b8ac213e42c083b2901b20341e5484785ba0b8c329482f8bb226aa40ec7c521f21afa407cb81084e04d4208480d879a2e04249480b87960f2427c8ba8900b10ac1e447d789422d722f4c5e90cb11f4e15381aa8f2f13e43e9423f800608fa341c68316cd1e361f991a08e4702a452247218dca436a37ec5df0df91aa62ea911e8d07174c5a3429b802e0a6a335c04b16811966025893688ff002423f44b78ba612da31cc80d20a50d4e1a983308a9b1b04351454b8bb61d9c37d88f48a2b173c69444eb882610fc204441d807e2b4a1d4c00b02150db63df879509d5099605589588123099428a84a301220db426d86d109ee10721b6c2650a2a02448a283a906d9099628a84a304ca024477e86d1230d145604882651312427c26d84f711c5144e26d84f78bb2111c2de87e10f3626141db89da883b02a474343a987b6176450342658122099439084a32142136c5f283db015629ca1a7c221036d0996132834f094610740488005164240941d484db0da220bc2098b411d0d0ea6132834f0122128c590902506d909961a784a304ca02448c286d122ad09961a7841d012209948778005094602d413084f709b61b44417841316820ea448744f789ee173c1b644f7a28e09841d4436d81523a62132c34f0946024427b8265069e128c13f854b218a1dac1b64265869e128c048826509ef425c36888e884cb10741a784a30122001413f854b0a2642dc862876b126a066c132826721de06e40f882b105e237e40db85cf17422ce48a686ad080a181a1b6c19b04ce075c877434f8122427c1a78a5911ca238c2ed8638869f02441a788e7213e239447185cf0c710d3e048841d069e08245e182fb01422baa1a7c41d000a0834048826111e6153447786c1213e239470f86d0845702ac75c40c5822e2442048c22b018a02441a784a311d617cc26d87e10b9e42c21a7c515045702ac11580c50946024487785cf1f1a) (q (ReplayFast.packedGroup 6 0x1641c2464380b2223a31dc0590e6518ae02c863a8c4f01643b8461580b2222a2a9c0590aa5184e02c880e883b016420e460b80b2190a212c0590849087602c821c897f016425f424380b2090a2ffc05917d1081602c82048427016410945f180b22fca119c059046517be02c8b788b73016459445b580b22df2205c0590815008e02c80228b5f01644df45ad80b2237a09ac0590269114e02c84528b4f01643bd43b380b20eca1cac059072915b6000840c8ad310841e4454f8c061824292c2591761118e2ee851b08c513fe02383f8898f0024898443d82e20f741f8c10105c30b8408d43e988522ba400083c88787003c53843c1971214e40028410875b09e43ee43a397421a8a1cdca3d0d050d2622384f2861b000c1e1421f8006122c1e6418f801603920c6c5dd0b59062e2ef85bc831302bc8a0416d841206a20b1c32b04ed02f619584d88127174c88b408b89462f9202cc34900b101ae2ec87cc80b306240c6818f00b20d1c560405980b201ac05e834902c501ae1a48059012606240c583a307360cc421e83f080b30d2410f80a90116063402c8b9100d60054409408b8a7614fc0454059831a087c0548b650a1e063c0c4818b07460e6c01e814702da01641998b9d002214fc577806b172e128c03c85e10826413210fc18d031e062c10f83ad008218ac5c8805900122a3202cc18f03161f2c02c8070843f0634546818d015a4104560418d878202b40c680070b7216d410f83e7061a00ec53c418d878202b40c78189031a000407f83e9036a02121f4c189031a0f0405680ff056229e4465800d001606e41f4421f878202b40c78189031a087c07f800f036600c221ec3a30736012c026833087d32aac55c83e90ded087e10f85b50b720fba10fc3c1015a09840c78189031a10f40008101006629e4000818f03120e8c1cd8043068e0cc410f83ca891f10a41e4443d878202b484a43c38786124a1f4caab04fe2ae2113c5cf044d0f062da85a7031e06240c684e3020a0f0400281b3036a232c60043c18b6a169c0c483c08117022c0c4818b07460e6c1f483330096051a045c5a70a9d01ae03585a7031e06242dc818d087a0014228808b036a03fa21ec4ff00d701ac5af8a78880b06cc84543f18152052205ec0ad01790fa62d383a30b5e0e6c199854101250eb62d383a30b5e0e6c1f4416d8312062c1d1839b0162250c5ab40bd8b4e0e8c2d7839b015602a41f4406b831e062c03580bd002a01c401d8a79031e00540b68189031a00c40d980fe82db063c0c58005147102f603585b5031e062c2dc818d017a01c401d816d14f1079e4bc81dc817b00240f385b50b720fc426380bc843f121c04941e780d6079c01d8ac683cf063c0c5807100122a42035c1e7075a0e8c10f843b00d616d40c785b9031a05b454843e9866244da1e7c06b22cd079e0f8841300b2081c0f38091079e02b454c43cf8122000c1e780ad16a9079e02c81e707d2013434643c1831a277a0f3c05907d2079c202804d031e06241e043e980b20ed42dc85af041e10f20f3c0590126079c0f18c028783021c53c430d831e0634019405980b20ed4247821b121a01ac5af830d14e20f04048809315320e8c1cd914301660cc2186c30d07d1131e1ed8a9e87d316e4247821b0bfe16e45af85a70736115c55286df15aa2b442dc83b50b6a0fa41ed86210c4e26b430a8a2a891f01ac263841307460eb410f8431091d131e0358059098d13fe2d3818f031216e42288086898f0fcc2d385b908a2233c0038091015a2b320b1c5b50b4e06241d185b90736024c0b18330891f07c45a88a95079f063c0c688888227044c26180e4870b130426383b2856f1b4c30b429b8ad21342098c1c5051204c40d5426f836609ca0d7c0a504ee0e641be83eb11c204440e841818ada1d420bfc0b306fe23aa0b2c6c90d9e14a42b588fc827719f457c8503092104de27f8505092104c6001827281fb0f9c1f7800f0799038e27d83e68187067432b409b86160c1c711407b870a040a031c35d0d950186055810280a70fd42a8802f8f061eec2924021804203d4017802120ca0f4c010802f0306060407a80f711d900860c18185030e00bc4248181114203e40108009000e0e1404a8053008205f445385870b2222b445483f5159100860c18185005e061c4248181114201fc03d88a901f203f40108006809f1b04329402f805e03d4004802f009e00ec47b404f805e0184027809a80c30024017838500c6074c0c2817f030e038c018884d05be06bc42781d510a604c41aa826f0b7605f4003825d0b0e164402b804110ba216c42b88550c260fd45e24055827604dc003402f812a01540178185030e060400480970536212a02ac03b005f0184017801d009e0a6a017c187030200bc43a805700120a6c030402f8012061c0c0805510d6018403181d3082601cc00280c310e20dec1aa833104d621bc0b280f70ea221e42b6856710ee123c43d802f08fa21a40d2819316a505960888060805f061c0c08877082600bc43983c702c9030e02a8009082601cc002806100c604440c0818710d6075443681af10d20b8407b80c306b621bc0d282c5056d030e0c0818710f2104c435817f118a059c43e856d0ace15cc2f78877091e21ec305847d17b50156030800900aa0a6a030c185030e06044258061030e) (ReplayFast.packedGroup 6 0x19448b182e90cfa458c360865111662914360865109fa141c28584e50b2e158c30284730bc618dc33f82cf0d4a1d4c319823904ba094c12f80ed0ab6060c4cc88d912f624c416b834b017245c20c1c6e50d6e20ec41e88410f7a1c042548183115623fc47c8905030a0d3416b86e106ee24ca0c1c0b911a206c442c40ed949a060c527899712ee26cc46b892d0dca0d3416b83770d3a03b2522c2e9148719f42d08d8a916722cc2cb86c10c0a11cc3288d8b0ac60ecc28584fd13260b3c3528a39147b10c42a1455b8ab6156449843318c660e6456583309473051409e801101c90b3e167919c9167165c360860508e619442abc5a10aad210e4c583308aa715642a947bb814a1eea399c5cf179d192605987ab0df61e8483f85d503ea210a18ac0bd0c4e19220f6c04906520d0445981ec82c30b14021817111e20584399831f072a23b4116825b010905860b08315028d28c6005914294570a341498394944b14f420b87ed065a27aa334c299097a19a2511c5390811286e214912f091d0e162148ae907f20e124ecc5cf180e1884871484990922cec4ec4385943a289c235838493b32a8c89f40cd8082004c0668006934b0c941ca4863854e423a3d7c3db13491e1623b83c88dc7298c36dc94311c11496008801305510b6619582d921ed0f4636083c90b2e14943014033822200ca1c7c38f03ea10641e889d8830f0014000877080cf01240338006806700040194183830e060c43145578cfa0e9c31944ed8dc61b6a177c50b05de19f2096c55709da1e143d7812c909b0a0455a484b909a212c7a04a119b9e375c2508dca941f36a46ff82811b9d280e34f8bde93f31e3c866871293bf04d41e449c988420eca402c3db16e5022e1ed808a877f043440290bd08d60efa19ec503067a166c13944ff8972124a25fc4ff008e12fc2268ae89387449c63d44d78b9e135a148c2911251256e023860a927b12cc1d948659436256a424c4a5050a2aa2039c071160201ca05dc0bb06a51e5e13f90388f2310ac33546f7889a1032186c4b9078a0c341e54021951200845b88abd015a4102349c0ad09be045c081439d822203fa079c5dd0ded00863c88b6908f603cc576839d00422a24260c0a100321bcc088885517e20f2a1cec39d00430084544439d81e62bb43c88b69098211ec1ce811115110e76050810310ae03fa079c849073a1c543da893d0f222da43cb8b4b003621240c1818721522a240e3875900ca01b41e7803101e621921cec79716961a4c24b879116d202d43c0839d15111e5e4248797092e12945c18b7f138602fc13c827f0d422d8a4e1c79116d21c5c38c8731168a27c45bd8b6b17161b0421488c30789212626d8b86873b0f941f181850306061c05f80c104f2125c84587dd073a0b34016806d109126f6020886a8f2f06140c18b6f01811e46544809108f600843c8858d8016044437980ff0b1a001c3cb84e28f232bb425189bd0e2e1e441dd83db16e926fe14c8272937b128c34949ad89421b424d5c29510e925e614a86a092ab16042a3495380f2182489a8362928f352c6a88d45165e351a098c2bb0261250e1448022921b0e541098baf0359154e35d8a3109510d4e1a8855283c7078c136835291ef010430543bf897e0efc299840e91db08b40db4639894a120c3da90ab20fe18e2475c32b119709d44658276861f19e4261830e91bf262c8b78b390bd512c6258865a919f012c29d862a8db319b436c48cb85ba28a45178bd50045232613589d48fa7005c3e9424f841205b40f681eb035a2eec1278876918b0f6c62645f1801604440a742ab809a182a0a7c037006211dc1f340e98222002c249849101d20394270835b0ace0aac17285f080cf012429e82fb065e019c0a7412f8016044407280e902c204bc15582dd01fd230615f8394917f37fc0148cb8917712f420b48b7a092416c25b48b58a72124a321c16b0c8623f2459c0af04ea3f0c01148b18092454431385fa915f02a48bf486f89f621ba456c3210d5a0e1c13b48a9896626ba1cec3cd073a0f12453c3570729016602c8990914b0ce419a837d1315228625e8992913709745d8488f80060f22445c0a11113004481f487d8b12041a43dd02b01a521e6004803b0d4e0d7c038467b8a160bbc33d487786a20df41ca487584de06aa439c27912a521c6574905f08a6123a345c68b03bd21be23583ee90db114c207486b8856102a434c46b076521866338c8d0502333242ec3db1905216e44d8c5c90af163427148558b1a03fa0bec43b079901ee03d817c90a7025c5a44851a0ea3b2477584a71b51213e295840e909b1f5c78f84a51b71212e4a38f26902737cc13f8f78901f203c13f82851f1d203e70382811ba120366ed82811c39112e22c83f50895202e8b5826680a715dc22c80528f9b0e841d382ac8f97029c3ddc01909761b220a5c53d22a2052c3f646df80020444028803085c30404083850505c118660b881008b27161c2c6816a871b164c1c686de8ae7188430c90de839707240e5839486c715cc1b181668f071dec62d8c69050630aa3bdc77b191e0a14617477b850209fc61e477189721b223a8c0170bdd1cce05282768dff13e427146f78a36418a37ace83060e3932364c6c909211b3e0028088852f1bd4248405980b20a5a364c05910191a0e02c880a870b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a605684bb01d1265e05686c8928739ac0568943189126460e38759027a06da3b7c1870edd250e8208cf88bdf1a442f789ce90d30b144c8452989b6205a25ac52909691e162e990868eff0f9443443599d3239142ed8359072a341441e8c5486b30b9c145828d06b2367c74e84d50fe10d2e1a58ce88d4b0f6c64e433b86160cec1428e5480f701ec080447588ea1a948898e3e8d4b0c1c1828e9488eb3c4c7cd830b1ca111b63bf894287d311b423a83e8826b12e44da8135078918ee18482668243427482f81210c0d0dae02084b306d612ec31d89770f0a01ca31dc4ad096618ec0b5436b8a7605ac4ef836a889b11343524361850e0e1c514412186c204824c9c0850b221142318d03d07d218c2454c015008221c2366c527115110265d28453050d0ece259842d0766103c204800509290fc61f881068cfb3df43588f74873f02b417042e98ca219f41cf82e917b1194632a86cd0ca125ee007914292ef12b4216493d9aca18846b146cd86ba1b32499c4b9091924c627c893c925b00548c149298026460a2b7cbef0ade15941d74923872e08da482c3a104aa294211cc6ab04721a8a434c3e30765184e48284b3144621a41e4430d830e0ebc309830c877f00541df4905884e2722481cf6f0da63da2204c5810b12102237bc0470ded15b61e283cd08d615b247fc43307c6435247dc4b900c123e621c84b30a5226ba46cc3b30b5e240a3cac7ab0f291b5618585df0a3e1b52413c27706a209ca292c827077110b62968524884710b421183b291af248c46b830b060e392246bd1111c6d21e60e181c507291f5604b887889a3011c2148a1b20be0f3489584bf09a11e3e1de91770f1e09e481a87d5139d234614c827485370f2c14d83c8916716cc6f68e4d0a362ac2456c0b312b5024e04991170ba243b21fdc41920960fea40ac4970b390c4e1148313072915ce36985728a33128428c8814810f1624043418f8222063a338c4a10ce122ae189804515860e52453c805155e464a40cc8151032032a44dc00b13b921b6515874c82cb02cc0b2835d125121662ea90de908713541ee424589b6091241ec1c911d920ee2da831d074917c602580b10c15080e20f85f083d3080c0f447bd89421a223cac795096d1ece13c89f311911d461be88a685bf0b7c17286908dcb043422686e48caf195c30484972181199633686648e9b24a413982bb07290a46148839505160af413946698cd23b2c380c003000a02dc10c842b021a21b4372c005217a086408686b78d0a1404352c44f0765122e85e842b09160a1a34ac09112cd19a604880ad1dc9186618584548c2b175438f4605942e3fb22e0ca191072267a2b9c5cf0ae516ce2d98f890a423dc22d9c51d0a3e3df2232c66d08c916b60548e608b3702a4733458b8bbe17847da4587886201da2c2c27f153915fe3988fae8aef266c58345718a3a2c1a2b4c0ab1e15156e00180050ae1155e04889608a4b149c1d9450b892e018442545038ca6195c281859a8a0f00ec0f7820b0465139605289aa899b26a403041af858606ba198c63706610efe02083be896317742e0443d815210f20b0c0ab02c112a62eb869488f302c446741e386fa078a1fdc5d307f5044e050811286f317742d9416f86f205ba239c2e52249112e0538668883f029c258405f815e017a203c0a90c310e2e153875081270fcc04940e388d6038a148c0a505210e1e1ab8a0286f715943a6437795ae10ec10d80cf013f226c303402d88ee00b404f435981560b1408140db8476036c07f434d915a43ca1a5c27f1a2d09ae1358c62859f3bdc2238eda85530aa4167861482df15fc0b741e78bc2079a198ca11094a129c7b242ef89461f8a16bc5d50b910b3e27c848714d215a426642a9890e053212cc57704b109b612f847884d732fc0fa8c7684b3112c2a887b281db279c38140e58b5e1252030c6c122c6018432882e901da0392129c38b06fa1a9211cc58b180906c62a6858b1b15061635585850d4904f61be802281cb1b0430191630ca20bbc47d813d030a10c48b186c10ca20ba403080e5070208720c2d1630d82194447d82ef030a09ac1368102830b1b04301806122c6194447d82e9027a19f42d085a90d5610c4169854322a20e1c10e40e5a2c601841ac86c10ca20ba410d852500da0aa44c980e50146061209ed1630d82194417480610c0623ec33e85a90b421a942a6813d0d821a948b180610ca20ba410a85ac827b10c409e89930a85061635586a50b0a150c2d4867c83070964319413d86b2086c10e8321055103b612c86330b6219f2030d1630d821944174867d0b2e04f42a691630d821a941a8860508e60184002826d028a0cc2030c6c10b42165c09e854d0ac61a94030847b01da0cb451e40ed8d8219442cb813d0a9a458c352835100c20ba429285a10ac60d4423d860508e60ba407682a9035209742d684070a8503b62d0856301da28f209ec6c10ca20b3c2cb86c10c0a11cc2ab8d8a81db14dc09e83b30a160392030c6c1083e1b0432882ef01da01840c1837f06f613540824183a2c60a641a886c10ca21814174839504a6290c51c884280c3458c36086510c0a03b426a859708e629142b1818304d609b40c284d500c1061628581070b0e0eca0c1c59722c61b04328860506a20ba415484730c66097406740ed8d82) (ReplayFast.packedGroup 6 0x257c0488a872142223c1ec8ace852328040298595136a02fc885833f0522227416286a1062e0d62148c053017e18f419f910b21be40ec81890cd0a26111c26d8713159e104c1ec87e1092e0f1467b8c4713420b1441e82908c7b442c43683a1074e18f4322868d058a0d64350468d80a6032e86f903b2062433428984470e26136c567841307b21f8424b83c500c2032a322c0532062433405f8e81032a1c4c73d8c4b0826133435081cb0b2e04f4470463d99e6310c162883c8963005421d83d0867f312c8208cfa8407143c4f540bf8c7a02fc029899b0f1a0cfc843906d04063a8472b86451cce1f2c6cf827f04ce34141788307074a3912101c0ad00a602fc31e899b067e1a343c689e30f12080c42b84b08ef329d4381c22117ed080e84380c91cd2392473184470da6055c62382210e06364410181110366040c83184d50a1e284c07d8e648e07278c83f827f126a46a43ef468d8f1a191219fc0b300a602fc3c6863d1336278c19f87891262399c45b84b0867f02cc31e899b017e014c4f1907f12620cfc45b8a4e8d070884470433f9cd2398c22381570623088415ac6a10f5a238205fc0530d06266c3468a43140211ec52280bf1cc631440078d0102aa042a05fc47b16c21e3c5b0876b218a1c6c2ec81d30cfe1c4407682b504fe02fc49a9175111a1f7c13381bd05e20d9c19f8311074a1de45598702856b30a4007810b19ad03b658b8b131cce364413f893522ea22343ef8267037a0ad40764a459cae394c72485d90f96363c0568a4d1caa0a1443284971489293625c889109fe33d45f7869f074903b619f80ec94870c5423d8a43149a05545b0878f8f1e3b02526c9310bb226d2521c47b1ca617644af8930862b00fc18a4a17897a0182346c68d0d052806195889c8d1b11ec01f8a010d1a31324cdc47b19e2310453790408d07014c3418a17148602b44cd85e1113629342f08a4f93c61e242584a4d897213fc364850f001e418c2238c50933738dc056899a948b1b240078c4491b302b446c4a4388f6397c5008a42942f18f42ca8645815a24c231ec47b140218f2258c7cb0962003c3648497142e410466b86451a0512c63e58c5318aa30a414280150961290e82a8cfc92630f6c2de859d0f36125c24884d5130a26d244dc89b188d1a0e0298e2b1c6238842f0847b0d0616f43cd8e2f088e418c537850f092a124c26a84e1130a31041ed8e2511fe24c23b7c00f0edd28f67348e5d110e398a51cc03f005125be6838d01110e33ea400ce951d1e221c73d42b7888e0ada238c43b0d4d044e24b84aa80af006440084cb014242cc4b783cd08e20fbc02b81128fcb39543f28d8e93f3176423e4689a0c642ac1eac3d5127d0fd61ed85c907ea2b3a23ec44709ee1a2423e90628af3133417885788f3b27e43ce4a17a08234124dac9b518a1068e2ee81a30ced12ee85384970975280e3c387e9092e0f2c1e689e787b2104c11349df8d6a1c7a313c62702c5277622380f2939310ec50e4225888e08924dcc5d90ba63a3a4dad0411a01266e82a8cf292ab0a0425090ac9287428c8d6489ba08233da31ecc4d208233f22cac5d90bc239022bcc061092e40c44f29035082618f40ef44ed80c23a5a25dd06707990d0e14084db0cda437c38f9087102e213483e87e311aa431485182b3056a0d0c24b8a13111a1214255857909d912c644d8864878f365c8448e8885a712c44b88594849b02cc00c84bb14960b4c26f84e10a8e16ac1268567078e43741f748b78166215a44dc4970d91221e223837890af12e444884ff0ade255240dc49710c91a2e0fa868b137120662ee87b29023125c44d47b389b6221a3c7c27f12b919260fa84190c91189e195862704e91926324878f0802125c28788fc8b8317044f146839c42065471645c1916e16f216cce8f032a3902065ce61032a38da029c053019639c42e785db1cde38e410487591891032e02989431c4e206473985c1056239d40da8e6d1ce2136c2ed8e77019638e4408881b0f121dac45e8e4b0f660b622e0ce27103239cc3418053128611ec73a8e7109b6173c6248e6f001e23fc42b81b90b8226d46c948579ce2014c2ed8e39036e08c467c481980a6215c02986831cea389c4a1847b1ce2266c2e78e4b1cde0184266849709960bc44e98d930b0a1efa341c9431cb639d434182b1139239cc26d88191cd9272673a8e5b1cda39c402989430b9e39dc73789b38da2262624b80608d071a0c72d444981fe112408148579cee39c2341c94309b6024423d8e6d0116364c2c68c488a5308d4011405380a6250c73a89b31ce639b484390a30a5242241588c49001e364c4a1847b13120444379839d10aa215c5f885b10d0526d64c481110de621545f886829367250c73a80531cda40c44f187990f0e312400787e3092e0f341e5841307b226cc73782271ce126ce21d805380a6396a436d10b10d926ae1ed871f13c61e2c8628787092e44340cc49a989421f8a029ce751ce231244a18b1b163e26a484385bd21461e6c26d8e6d0b3a0f6c2e48499159e014c24249a99286024423d8e6d09b6167484984a3056216346c9463f8c7e01824b7c00f0052028426583cd00ae4372455c00f12de00dc08b829a8487090c18e88aa8e1709fc251870a9337250c23d8e770b9e176c7378e39065613324ccc2790d41)) (q (ReplayFast.packedGroup 6 0x100670a8e1900c23832168c2d108012b3667e877719c92b1e616877718851c8634c8721025121ce3ef88730f151b5e25186d6958b3b444288da505062192383c7071ab50ea66d383a91a1d2b0e2ec85d31f2928d60308a3509992b062ee85d9200d2af62ec85d31ff52aee7998edd1fee3fcc2be8fea957317742ec8fd0947b176451e493b83ea1bf23e3d0310e3e40d486287c71275157e4f1855f210d2656605917486bb0d744ca4ab7832a3afa55ac5e10bbe3df24f9c9f3166d2ace28781b1092907360e690d6956317844df44898a421222557c35b05592aae4ff853d036126fe4df911d0bb63fda554c53b0096190a552c50f0cb92a8e4b48d60953f09fc31d4a9984fe0c2483849cf8ed61ce24dfc5df223924c66128c2310ca3072482c273104e0abc1cb83368c33148430c489f8bc217642ee8f5a85830fcc160435d8bb2177478142c18bba384a15dc2bb05821b341ca835d1191206e3648279103522361408864910b174c2ec8d78901b17842ee8f1a8df31b4c32f86168dbf004c37c46bd8dbe435a1d6c7690eaa0c1c0ef826703e20eb234ec6bd111a1a72309c27f094e219222cc4ad0c250ece25683b284b3116412c478d84c2203214cc3b51261029605282988c931784324474d84b62412204c40907910dae00a836a8c6310a444f456f897215ba090c4290241171614285c4835f25e40d7420d808a08322b6c0ad110911b63c68a6e884311b44e7415f8146057a189c4210ad908be11783128b5b2ec431845578aae16b2366d10b0e9918262148608884f109c366439d81420e72468c5dd1b39226e05289be9093029446847538ace1d4a2c6c4a510911586050858c89830b14260412f800a04ba154c5610551036e05080da87070bc444d81ea83db017c0f6838306812a5629090e6901b09fc406460d8bc218324f2c49713c92a460308efe951b412c1a24a4980162922544c5d3097529fe0558ec291d302ac62d4071879a23a40384a7981563ada033c0b100cd29ce04c80848ab7025c2ad4a699e82018479e4a59a08231e2528d04118e1293e8208c9893274104655424b8496264a526c0a11bc528d624b8a34948b000c25d4a438a3a12ea238c20f08e128f62e98fc487db125c1f64a27a0823222512d041194d288e8208c76943b26247bc4a138086434a508d041190527ae24b84a500c23ec24dcd041185926d61ba8c84933717842ec8f2492df02ac57b49398bb2174c66249339fde173c7fa493194220cc42518f8481bb034c06e887a91f3010c29b8175029123760218374913707c484247ed9956173c65446c799362cbc6504627a0aa3d8a30dd0551e51141e10589a50a0d13a6022862688bb143c013402fa2d242ac1de83bb0902120c2ba855109d2117401743ed98f2018463e432d87da186a0b2c6c104a5052e29e8a250fda4544196814b0d560b7415786c702c901ae223806a911f02846f34885801e23fc47c86c9095a23623f2c5e103c10b86170849085330a644df86c10a0504b622e812c8f930dd460947ad894612846f9478f8b12115a1e0c3c11446137c27084228a1b034c034887a88a70ee41de83d9092e143210cc01508a6086205bc015016d1e360488a64846702a4869420d841a0e541198ac28ee700a463546d79b5a1ade24b806110a1070620981c08d6b010435a840d082214cc21246b58082113c2268425109d19de0148c888c8b128c35a836c89db12847ab44d18022460a1fbc74507ed0e16023838509a112fe25f8060878f43141b6435997e200e21a1c00f10e102de05b833f84320054215810d08a6070205bc041043242f408680b70d6d0c363608597042b180c10a903c85e70c3449942d997d61ab20eac0ad055503b606580bf00a603b44ee8ea118ae144c51e800f0c3906ee28d84ba81db014c2ec80cb017e39e474184471d021b4c818865f21d6185c30f8621100203b471d89db0826180c357896f0bfa1a5a076d03121d63a0c34384130c061abc34b82f1113a1bd2065c05305220cfc0658e8701da38bc72981bb0bc239044dc8e9911c609fc76087bf13a6422424b84ec8377421c83689e320fe02447318003000a19fc5998e990fc60d0c47184971d2e3edc03082d881db02fc73e80cb867e000c00282910cfe02fc02985d90f1a0754048835916c243143b580cb03a603b430e8e571f6e427a076ce49188e00a407640cb96c21dac5a2879b0bb202440018005078e032c30e8e451686427c59f893904fe06ec0de87df04ce0d9c15c82f30ee518762ec868c819717647338c470fc600a406589a086b3014c148833f0f1a17640028e4f0c8a0d620eac4470bb239e45918b271c9a2d147408b612062416c862876b0cbe257413f89350fbe3b04133819b111a06f41b38e3b05e6075437086870cee18743e485510dae148a3c6c0530bb20cfc00180bf1c5202447128e310d1b136c08987e28c8b278c843888511c918f626580608b2b07c458a433f936a014c19f89f90b2a399c82a8d048b2b27e42238b4520b61e6c2ec8acf0fc60f6424b871308260f1444d433f817e0cfa1e3c5d91c9a38d422386871cae032c2098acf0a261f941ec8a271c910d6605f8e791d16136c02984470bb238f42de87e309ee1a1c06590ab092e397c2098a1d078d0a460298261052223741308b450f36416c22387130826) (q (ReplayFast.packedGroup 6 0x2c37988550dfe057a13ac5d907e6225c306418d904609d2097c12f07ba17640c689d71c410636097822b031a2374684418d825e027c75283dd1b46128c75985d90fc504be04f822b07ba111c2ec89f91d6e03a47698845031a16947128ed50a1e0654766831b092e1adc030812f00510c6e0c68ed509021ee43df90350ed6343434782f106360c9c3f2826903961c0a1eec09f07ba0dbc7638ea70bb60b1476c902522d2253444b8edf1136369a2a4ca2b04e513fe0b8808684eb0b14765827504e60a341498277063e072c1ca88ed1a190f7611583dd1d4e3acc04f8ea509fe368c0058a711a1113fe25186d11d550f761b78eb9013e3b1c2ed822b112e369c088800b1db20f6c43982b10ac1021e07f8107022e007404384e286df0364115cc6718b208ac1b785db08fa31821b7c09f18b908ae04f8c5f1822318462e80470456136c635422b8bb6318c42d85c9204a104c3cd877507ad05ae0b8836f07b90506335853f0a1903a676484db1da5027e0a080ad013e03a48208d168283027c77480b71dba3abc2f081410006290c44c4141813e3ba405b8edd1d5e178407481411c5e147400784ba8283284c68b40e998ce027e04f80e90a92027c0748ea3028205ac3ea8ea882d702dc0748ea70bb2111c0b580ed171a3aca0b5c14101d2284c684414198b203a604f80e908f6259c27f8447045603a40a0800f0bb616f434380270f36104c287816b0792206e26a89868fab1dbc35082c5104e1eec1578397074e2e7c82a823689ff08ac0748141016e1dbc76f800f0bb63b64770881b0d41050605b814101d208ac04f8eb9017e13fc7618a951d8913fe75c856d156e3b0a0a0c22b01d213fc3b790d30f761a8416284d9104e050447882ae89ff03a4115897b013e342a115c0e9013e02dc1158c5b0f96176c16284d9104e0b7c25c84ff112222dc34f8bee85bf0b1426c82f10d420abc16f86838d0640da115c22b02c23042115c09f18b503a604f80b701d208ac47487d501da259c05584470bb62e3476147d5815e2162115c0e9013e02dc11587d5084d1306162811109821bcc42a86fe90b3003c0698d0a8fab111c2ed87d501da2e3482a8d1a8fab434c0218d0b1046346c167c8871a3908ae1158c6083e703b4777890f0da6068e18581a282c305840f9422b81d202dc04f8c5b088e176c167822b0c1a1f540768b8d1a351f5600c882318d6176c37c460d888e36cc4438b8d1b6a208c076422b888e176c3068161045518362238db303e62e3407642cf816e027c62d85db182202d41628447059e07cc076851d171a15dc78241f3858a05c41ee88f103e50b3e223897f045703b45c68c6a81d3027c05b822b20aa343a04fc0b7013e0b3c30680ad001e3a9c2ec844704c2434c0c38eb101d23aac6d18eb313b60a0c4b888648c1b3164167c2cf013e02dc30640e9815a434c0c380e88c1b02b422385db04c21f5442c80bf1822434c0c3860c90b302b441047d5815a111c2ed82610faa434c4bd8187017e1836306885901d236d46d9856d032a36b242cc0ad21a6061c42c856d13963be40ca8f0490b3272c78347d5888e09843ea80bf060a31ac8418c6d032a319447d87cb0f0625123eac4470bb6450c00c8c2b0faa31a483982f1060e1a3c29e8c6c8fab02b425c84ff082e143c636868d98d60c1c36981a2859f02dc04f85db18be1c7c3b58d0f015a434c0c38edf12f6014c39c85b91b4d027e05b809f1d4e3aa422385d91d662e3471082cf001e034c68442cf816e3a9c2ec8858813f1a3416780b71dae22ac2238d11001e3b5c2ed80d301da0c14343903720de152c2098221056207c41e4809f036d01c600780d30876222c01d80970faa01c2455cc610d1b176c05b868d088e234c00788ab1407111c26d84ab092e274c3db87b92076433456787d90689234e2ed8c6b10b3111c5c680ed1822005406946f9888e221c5c680ed01a63472346c5db059e02dc7708c5f02fb003c3f1849702f91166836863a859f02dc1678ea71d5a3aa4382905b00d638847078820859f02dc22c8ad50df2116405b839b059e21640ca868d001e111c455c8d31406418a42ccedf10b21e4c62f8ed90c423b841ef866d0372171c1ec88aa8df3116405b86f915ab3b5c77381951dd91be622c80b707361be4167c2cf18ca003c77d8edb171a032c0698d148df31be40078977032a234c5448a038a3a03b24bbced91dc2301c50187e291a7034c68d46f998be1a360ca8c6a88b302dc1cd886f001e116476b8ee71dde3b9477684470c421be4818445988b23b8c3468f0888b311644ee8ee090df31846368c5f110e31aa22cc30709b6234c443890f01a6343a1e2d0d318b50ece2148b1915ba0ecc00085a308b1087e1ad842915d2417c090821f07d225dc1e2886f09212b4e023844d08212b4625c90bc83fb136c0fe4905920a09da4bfc171015e08ec1ee80ff051a049a433c003000a0e14438475392fe0f32256d0d318c1119636986d4884f4154688435b8852061c213835a884702cc48284d881cb12b407243eb87d63c0c2ed8eb487d7177c2eb8eae86d73b4c6d988671de90d6e09a8ae884eb3b547698ed109b611920b3c42b06d642f2080c047089a108c206407f808e190c29380b3147e17ac218844d09be04dc1f5810302020af403f821d00f2059c3a9835b04e9) (ReplayFast.packedGroup 6 0x9542eb8d1c84ab0134608889706ea3362124c249013e0a94630401d803a101a124c24904aa027c0228231074a07ac5c2870f064a03b400382df04af072c02e81b701120d1c0bc80f508a211ac01c42558492026404f835d10de225c23e83a88493027c0228099076a0924090825522d21dcc1b542558e0a3bec2048c6a8493026406c8c630da2128c4458c2a824301141188b8511e60e940908bd5057e0cd41ca817104ae0d1a090c04504622e1447983a514e20d940db833504aa0e5c1bf808703a1026604c82491dd2048418d8ece86df000c521431b9132000c04f8edd0a3a2a243778ef68493026468b812101321b9476741218132345c04c8ecf013e01148698c66813302640908a7901563aec1248eb90bb2111c27a8b8d14fd09263728d0a8243026404f81211d923adc1248d0d1d8e13a476a88871da509260908d0d0242027c04c8eb70487242411882c511e623842d3827282430264090809f14020264685809f008a0f12090c42702420dbc04f4181874a08c412188e105ca09ba090c09f024201348698c6b18da147c4e385fd1821048604f804d21a6310404f804d21a630440b08c5a8133027c04c812103023b1c2ec84471d920924236418183023b540018d0d074a317418c83250d6a025c0e5811700610606764846d0a3e0c244e38ed28243026404f812106363b5c05480a10bb2111c001800513b6104c68883cd18c20e940c08b2a8637027c18d83eb07ba176422383e900d614745c680a10f4e36cc85185770906262478243dd87d629841ee8c5f08130e9411883251b6208321f5c3e903b6263476d85cf00063b8426d87f112ee3b7a1f4c0a901d90c6e1ae809f06360fa47778a6f1dae242c18483490f4e023c34c86af087613c21f4c09f063602a407683dd08e221ba18dc35d063629bc76b890b20c10c6e1ae8003015203b4487831b0df20c8c77d431b9dc20c6c771432380062a22090c0990dca344443386e50242173c68a4121813e000c37284090826346c68a8d130142136c4ec8cd90fc61abc3f884971a32230c12340e995d20fe409083e908ad026604f8099054a317204cc09f013203a425680451a2103a649680e901da0c8c02280ed07bb346c3078d0e8647434c16fcc5f0c1e31aa074c049065e434c1d28c108133027c16f8ec901d23b4c76a809922b6389204cced31d92221c763804d1a1a31741188171074a0d1c1b28b850646026446043658272113c0b542df813e0b7c1b2836f073f3bbc776870d1dad0dbe437800f021607ce0f98d1a86cb0b7c04f804d21a631846368c6b06ab147c18dc309138d0b7e04f892d01da0124869886e859f16042a085a909c507ce1678d0e82bf0ac40b5409f80fe02b403f809f0636027c03f815f0d2a29e20afc09f00fe0b7c0f9835501220284054815f012202a405085db1a22318435a8ee50b5229ac2e44355813e03a4764807f05be176c53283550bca3b1a1aac09f01d201fc16f8a651a1a0c1405480a11da63b242ed81f3000a31747658ac506aa3b3431786210a9607c42ad86b5140a13ec5334355a1fa1adc13c8aa113a507ce03f80ad00fe027c0f9831b9d9e024477441f3813e01fc16f83eb03e50b7e75280911d5107ce0f98261015e1a547648ed501d23b4c2328e2483e70b7c0488eef1dda3aec054831b1dae111c0f9431b81223bb41838ee50b9219d432e42df9d923b540748ed30da61b54532428d9a2e4104633407f80fe345c820807f18cd068e44d88a101ee112a03fc07f1a1201fc8208c58822312bc32d407f813e044403f81a31a1a176c115cd1307b606be09d80268347410408881a3045601fc04f81af088e176c44582c5104e052c42d82df151a12d443684130e9a23b20d7c161058a1a840d784d9104e108c146833707320df40e8890083474104115807f0222027c0d1873518ca222c22e81b1892a124c0d882390ad6134a0d1c44707e631b418d80bf034631aa18dcc6d088e09d4287868d18b509d604d80d283471b4c29081a28457027c8208c5c80ff08ac687904100fd08ae06c807e82770d943c5407f80fe317a04dc17100761a3c43d835500b60ccc1be808480ff044404d8c111116063403f895b008e0b14350862b09b2209c211828d0276149c19b865102fe121c1cf41af858a1a8426c8827051606bc19b409b82223044023822b0136063629d818c8137026c635422b92b631b204dc09b154a18aa0c6c50d146d04460888ee91d5e08ac04f818c825f04bc77b418d9d9e3c0440c8f03011a3bdc097818c845704441b78edc831b1b44779412f892e1284548411182223aa413a8e29025e176c11582c51dda063476b8a951dde09dc413910b05e2072c341418d825e044475485db0456027c0c68ec91dca0f6c18d8d11064f0b140238a71107a021c0bb854886373b24428878a84eb04bc0888ea9013e3b2413a82c51dca0f6c812879b1a22210c4c24275825e04441158ed7009645fc16284ff1a2104be088822b025e0364754809f02be222c688415f9d923b5c22385db1dda1cd40f9815f1dcd06360058a711a2104be088836f1dae3aa4115809f025e08ac0888a491a2104be75d8ec90bb61cd47738d111d9204bc777815f8d6e1e2c1ed8ee4825f010c0b8896922820ac40434111825e0f74115809f07e604440ed80ec82230b140c682750222)))) (q (q (ReplayFast.packedGroup 6 0x7600e815107e211842328f2d1e8a0ca479f446582a200741f8846122420264232904108d911ce7c4830508e309fc405446d997a32ec54a8cb688cb32947f18fe106163f743698149058a20f43b390870df6023c37e869703e207d43578b371fb511860768e7c87e300740a883f10896116e22d889f0fee3d644ee8f6088b73cdc79c89bf0489112e0768e4087e3054400e8ab120820fc2213c0ed1d321ecc74d43f1884e0fc43fb8cd513ba333a213c053195e32c428f830b138e32aa203cb8d088e32321f8c0ed18a10d960298caf09b616f48558bf919610b3e6ef8f6504fe441a0a4cfdd1fc637ac7b8827f060e202a00ec01d0086058416284ff031100760b8815100860d941f5914109fe0afc0da8149010a0b3c00e43eb845a29ca1b5c4db01150d960b8815106ca0dac13a43339ec63dec1778dcc82bf380480089211f1105460af815101b232da0a8c15f02a2036465d415182be448c0a8804720aa0ccc71d8f3b1e3e3d142ce85c91096104c207850f18ea197419383091e1d0ea68208c74866741540af91230556054419990df20760fac82081590bd6143c21f865d06160ea472e43eb81b232f2199d031206a0ccc8208c4b0dfa0f760fa8cb48667410465e415f82a24154199815f1eb2408c2ef842682bf136c203815f07d6022c1f84333866641541ee84270bae176c7b04427a082328461f84a307890f7626d83dd09b6421c851870902b10cce82a82ab02a20ccc10e9031206a101c74c8f59204624ec80b4407880e1f8c2518fd1048a398a203ce19048a366a199d055055605442e190410666101c6e38f4b14123ca2203c5c3080e109c6644407a06240d462a8cc903ea2c4437e8fa68667410482a82ab02a2011c19985c3080d0cce2e18443084e0cca221cc9b197e282461c44278b86108e4f1907f03ea26640cd43338b86421c85184db0fc612142878333081e104c4f1907f206240d40fa868b0336106c7c9827f1c15101e621824519010cce665851f1cc2128c6cc4151866605421f8cdc30bbe38621f5cf490bbe404a1eec5d70bb637247a6808b1e550e7e0fa87c68667011c53882c502e2021c0b0421d8d520f747a7415f9fa2177c792415182a205c402390410bd610c41b2844f089a05ac1cf82c7043905460a882ab14e241548208c8d070e026c287853502be0cca1eec6a90ba23d6a199c33307ba136c385909b1b860c1c70c43dd9fa2378c792891d1f890e1e6fe8f831e7e3fec48e90068667385c7ac9017123a408a0a8c2ab008e29c40b8809b0a6a05ac15f82c702a210c410ec21d036a181c136808482a329c404d853502d60b1c82081710562143c0da823f05e20e1c19983510a06170c1ee81510cba32ea1eed0872146121426d83dd1f32376431c8fa287d320f41ca43dd8fbe41bc3c68307129d0f163c587e307b6330a1dec5c912a20ef20a8cf891c0229d4804414982a216ec0a443a9918a2b3c625439f857e046407f436b859e15042d0843c86cb167c2d484e307e1097617281d10b4e0abc12e845a86bb11843dc43418dca256a18ec2f10a1e19ca16dd0a30f090b0e35784a885570aac04c822b013e07b45f680b3058a23c426c8827063a0b0c1ca81c9182106061cb818085872384478822e85570264115809f051b08c4059810b008a1a84470800908e607aa02fc7bb01661a8416284d900be209c5f58a3b11e203fc26f82af0ede046a115c099015a08ac14642498132027c0ea822b1a2e027c09780988457026404f824905b60aac05685d904560b0c0d7c3db0bb206ba161cc6308121cd477842ab813202b416d8099013e0aac68782ab05850b6e04c80ad05b50b7e287862a85b70b6c04f82a518210b6e124809f05b60b7c44987351d7d0ca6290802685bf0b6c820809f088e0fcc04c825101da31b48418c6a85b7026404f812f0587410462f4249813e02641618d0d008a02b412480068587027c04c89f718220af605682a484ab122c155425182e2034c1d5834708de016c228853110f509260048c5c8487013485941f38c56149c29681110201056e00a8914828f13f4328412f808a0e941188b8508f20cd41cb839901e30e441bf81d1012e0d1a04cc0f11e02056c0788ee9028e3b7404c8ef30da225f4097415b81e23ba40a38edd10323c0a0a3c0f11e0203c404c8ee9013e02440268ef30da2319c25183751b5d03c60a380ab01e202640a380911d760ed40ad839f08d9056e04c8147012203c476b8447013e34442218c610812263a078c099028e027c0488ebb1dda03c477785d7076a11b418486690b920b6c32e40f18122344404883a504620c641928c61039606dc0788910828f051c0f98249013e28047768ed70bb2111c0ad890f20c5056e22388b11dde056c1a041f3828e027c12482431a2106061d382bd0a91051e12a82490132027c500835d140207cc0a380ed030208c447089d721be06e476c8edb0f261eba0a3c04514020ca40b8868f028e143c2b390c70a82160c1288edf1e0a221c783425180be17ec35985b70586094451542558492095404f8d1b11d6347446581ed05e233c428f89c684ab0924121809e8493092468882490132027c16f82550132343c2898d1a84ab09542e7804d076a346c60883751a261b5c36842df849207cc12482de8637115c2d085890b220fc216fc099013e) (ReplayFast.packedGroup 6 0x431c604848509b6386a0a0ca71003a004406c8141028a421c8518149082605ba0a4cafd0a1e3024616414180ee110c48f8925028101de2ea80768057026482a8a71003a06ec00880d916b605642f584310a1e0c34528814900560c1483e8c9e84c7018424b8685099e429c2d0850f1b1506ee53889190022036422181bb14a10856209850f15f906ee84390a321be235438f90c503ea156c0cd82f104c61cf4650416f8b9231da0aacf690bb63c2a0a0c141185105262ed8ccd0b1a30ea0a2cc790b9e31ea03bc5db1989019680b85db1ea500ae84390a3142a315200ec01d015600ac00e806509d201dc7c485bd20b614d44af4077805601dc03284e901320074002813f84620e940f582f1027d019603b8065003904fe0f8876480ef00ac00e809900ee02ac7a291231e1e421c836898301522a7c71d4077803a02ac03b412982b210c4287813e80ef00ac8918099003a01dc0548461028a028400180050616052429085bd0e56416c094853111a2054c4294145a00e02840a24077803a028400e802b013215040b780771c9a3e0c1858f870ab619743338f8080ef00740158077013215040b79123005600740dd821502a906ee01580990376085600e802b01320c1c83789a7210e0ac4110906d036e0b3c31d8a9f0372283c4d58a0a83770c1c2388d9482df401c0508e83028b11cc700407780ee02ac00e4077805600742a0814508c201dc04c415f8a422344209813e80ef000c002815f1e1e3e2429a85b306161e9c3d587290df604a437e815303e207d403b843b1f01057e050815f1b7a3d1479f8f2d153e1f441a4415f82be44842de905b060a156c0b781bb069201c465b41bb80e232920b7cfdb06920e1a0afce0108e6401a0a2c541005600740018385013205147878e4d1f121ffc7c041458142448c1c3814502be36f471d8f3d0ebe2a7a0afc3070ab639ec54c8dfa828b057c7a24133860e156a078c9031ed901be795855b1f9500ae00e80ab01e20074048806f05a201bc01580f10266007404880050556051455c816f13be29320b7c2ab0122221c2cd834902de1e9c13d8458828b0aac00e8091000a3ebc2eb89df148104ce037802b01e200740488fb5157213fc0488fb515723b5400284f10146277c6f4406f81e2007403781330b6605140dd919f148906ee7bb85d7048a3dea0a2cfa11efa17641c8413380de0074099851f037605120b7c5dd0612147c44383490f4e1ca4836808f025609a434d837102de1cec15c414580de04cc04c802b01e2051400e8df106aa37d20a2c51f04622a7c3b4906d2156121426d8ff513161cc421e413381e201bc04c802b003a04cc28e8231028a262c0494145828a009c8654145800a09fc3b682f1017104ce0028133014237da099c23104fe1db417881eb1ba6099a037c0f1003a04cc037814483771774522406f8bba01ba015c0f100560aac00e809103763c747858f2b0bba02a446b83f114a906ee00e81bb01220854168c46d1ed10856048858b13ae3ed47d783551f6506ee00e8091150e0074048858b026606ec18384dd07e225220ddc091015239a2099c0a900a502e60018267215a1da424b905b05a100ae078802b08b600ac10a80f1003a413c171806f800606ea015c21501e20b8c04c8427023a0ce4015806f08ca1d5437e81f50fee3e640388c9080df0c2c28f80f109f500ae00e87b1092e091c2de90ab17f2136c00e89d7023a04cc00180051bea16f428f830b0e5604a40a989d70f62047413f80b90d7223340f88365005601ba213c0f105c6109a26ec091014613d2213c0f1003a02a4213805287e3146c13f82670d121da210ac0f1003a08541f880a90895085607882e3013200740a2850d042a3df41c8c447171a3e9a10ac92513ae3fc408e807106c9051605484f081e3007405580f0827f000c002830b0dfa137409440f1803a026410a85490a9602440788f691eda175c1228a8681e308c447981f114520bc40028b85012202a419a8391037203c47318fcf09b6065c41c8bf881e3175c3b24065846200145c288f3145208040328335072e03c2032c23111e628a409f8145068e0194143454b842a152411888f303e228a41788099003a02447e88f6f11be3f2c2a2c5cf0ec9085604c801d012208542a48f251e163cac2eb80a911ae38dc83e851f23563c9a10ac099003a02442a585490152235c10a8e491ed2147c4e38f6c842b02442bb81590bd610c42278545125e159410a45778ab639847e283551f91156e0fa879e8a97026400e80910a923f447b785db015239a42de90ab124a3f2c0ac850f090a136c7eb45498dca00722a0c0a9003914d67c183491ee114c66528349196d14364eb8ff689ff3ed47e886811fad0076444801c89fb3ccc1aa8f3689f73dec4e38f7689eb014c0768e630a36006425d44f181da3a6a274cac11fc6175c7ee448b901a122a256c59d1911122e55a8f0c88db3dbc7b688871ec50bb62eb85db1e350b8e44f89be82430bb417181b6803b007409080450462238413782e51075048600e81210273042c00fc0450462007c1d24121803a048409c443d9fde0d547ba4399808a08c45388a29003f2e1419a839707320e441bf801e82730114118813902e2021423784510b42162404b843c82bf057c7414465a0b642ac4e084f287e33ce40a8c1db1eb5)) (q (ReplayFast.packedGroup 6 0x252a038c01d059e098c111807122fa2972038c01d059e09fc18085d900e231ea180c5e30cfe3cdc26d8301133e1ed438a907f0f122672180c4b11e69088e08e90310b7a433485582151e6e2974111908905e2133479a42cf8736000c81885bd21be43343cc90ab0f26098c10a8f311e663cdc52e84db0fc61fc424b8f35048e0f344f38f2e84c7000c8278df90c3a461206ac00b003a041404c80910dca3ca406a80910006001452a80b504fe142c4e987b50e2a41fc063819b02a607c42c340d58122001448c85bd13c61e6c83f8a5501aa24d41ec8c71037211fa10ac0030d7e14744b94105820a002c04c821504c60b3a17cc5e10bb63eba167c091003a06f418289e11f5e176c1114263803a06f418289e10446176c0388caa84471c7c83e876b04ce09fc6fa863f13d90856082839b0016026400e81bd060a2784492871f0b0a44f20dec0a901950416005801d013202440828867037a176c7e782151f9a024452680a92112398c4e787be842b02444338fcf0006001415c80611bc6125c34289d3099e1ed42808505193a41fc8788036837b007443381bd01221c7c3b58215060a099c83e827f0142379210ac5bd215602442cd8a5321120c3433688e4837b219c00282b904c5041604886e51232024438f876b020a155c18280a104ce09fc6f04105812207d4492891f0b36238c47287f5042a106a06ac7f5157e2b3a017c6a7190d002e01782cf005e0ea4017809900160074082918920aa035438f876b037a032c182874b04ce09fc01d88be837b06f411182f9208232da17cc11d0b7a1e6c81890cd0cfe009c3898551082a0edc4c284e70aea148c3d49041152e2a6c37640d5a0aa002c01780d5020a462400e8061092e06f4111c59d208232ca0ded041192d04b64ea81b6820b410465240d5805e0264005812d01aa0e6c82a81051e7a3cb478f8f410bce22243eb41058e3e43140828fdb1fbe07d4864412d9f063dc47c090551eca10643ce8f7e81ab00bc04c800b0736415406a8f3d1e5a3c7c4be8f3a81ab0354082c01d020a3ffc80287351f7d041607090411969035631b801d0cfe3f747f08fdb1f52278c0fa891f20fe1e1c3f4819b04fa3f6431083db0b3a17d42e3866f0aa500be01781052336035482a812d1e2a11f4785412d8446466c2f1812d1f3e3da44d48f9c825b111c01385bd0d0e145c3cd847d17262e3c7b681bd025a2b3a111d0552336088a11fcf690d023db2111c01d00c2125c0de87e30b3a3e420dec7e31ed9041601780d500163c347bb85db020a3c347bb85db003a018424b87e31ef50356017801d001603548208c6e81ab035482a81751f2a02347cf417582ea3d9c2898f9882eb2cbc0a4c7351ed903561cd80d5020b3de43de862681ab3ae47868f751eee0e6c33f863701aa032c0fa8b99172a185486f89e30ab61bec3c987e906020be40ee82231ee6188420d85f50aba1aec42086e1037a1ebc31340d58736010c82a89b5066500be0058099029200bc06a801d0196278428e8105004e3d647a48f5709b61fd433682810a3241544cd4105803a032c4f08061092e41540ba40d5808600bc0a48099003a035482a8175092e142c030823f06ea041211fc99b0bb213b20bac175133617647ac86d11e9105d63f18f290b3a3d2a0b5c5d918f5035601781490132415482080d50bc2041600e810520fa0bc40b54105993e11f466640d58bc2007403086c1092e41543f090a709aa143c6c5859f0b4223e40ba84cf01be03542818104805f0524005801d005e3cdc82a823e861b1fd483e8803109908fe78e823f1e6a1284392423f80c2125c392402f8016052404c801d005e032c82a9041047e0c1483e8cad0af23252017c1490016007433f811d008641541868375067200bc8aa85db1f5e1b447f34339892e01843d689eb1bb90c3611f811d0cfe00bc24b8061192a1ddc3d6402f8fc62f245e68fb31fea00bc812423f8bb632aa0a4c1490016007411f80cb20820e6c639851d0fea009c7ac423fa08204740a4800b0736026400e908720da05ac178826704fe2b1a0b5d07702e21a3c11f8537036a05aa0a4c00b0736026400e8149019624944eb82d1a08232a20a4d04100160e6c04c801d20aa05241688ccf004e143c66487fd0ab50b460708c9b08fa33120a4ccaf0fea143c3fe855b1951002e0058149059f410464341498016026444481488573018426184c9020214cc569414982920ea400e80d916b617ac218830d04f60ae40f891910c0e0d8c136807884f741fc13d89e285731dec0cd427b8bb632da0ddc06121fa1a1426782790b42066c6c5874320fe14fc83689e304ce176c33041838c12060c84e414991120ea4820814187ba30d413f819b20fe278c4128f3f123e3fea015c5d51ff5002e00e9055005629c40a48a110282002c6378c8d0bb612b424b84a100c2323a0a0c1d704f606ec2ed814084f737547c6836b1f3d05062ce814083af125c03082988293284444488c7029106ee7888f1906d636da0a4c0d9095a128c6174141912e3742015c09920aa29c400e802b0282178c00880d9029231fc63b84db07b61b445f383ec8293178c023867f0292176c0dd827f094605bc1b681d7153906ee7028e1707b61b443388497080105be13f84a3078e066a0a4c04713c6421c131904921460ef42098afd0a1e) (q (ReplayFast.packedGroup 6 0xe9417882ab054a324466785451991006600c800a80d30afc33c81b705ca194a00cc231008a00740f58b8521ee042c02e80890e1e0e94192843f068e05a40f882f109b601ac05b802f0a1e14ac226801900d2072c08b848500721edc1ec903b159d00661558019090a0dd43da880f217501ae118804503d62e1487b810b00ba022438783a5064a10fc1a3816903e20bc41df802f0a1e1a7c0358069003101ae0e58375036e02ec281406989b612143db87b920761c9c1eb812b07b6311a017c3cf15f9006615580190cee33042a28cbe8033289c527816f186d002e00c800b04c200bc4a0802f00320074005806918e900be00580ab003a002c017801900d20074885889d0d420bc418b803b147e09744708221218632da034d10b113a1a8418b807c805f002c05580190752002c00c8099003a442c44e86a1062e09e403e8cb504f6188a00cc0190156002a00cc00b003a0064017910b113a1a8418b807d18fd01964cd8f1c805f006400e800b005e019488582ab113a1a8418b806900d6020c03ec2c5107a072c1ca81b705ce23c4081817900fa0d62041c16b18e501ae2de90ab014901a6350827909b629c4023806b0e8a1d0c85587a5090a1204287849715fa104482f8069089e212c1a6818f0d5e31f44f48c7680d7011c3508279113a0ad40cd822d10ee07c44788b3701061a7c208402f8016006400e8087073600bc7ac8f370b7a416c0358823052100be00e800b05560064043839b0b7a42ac01780a4820b415478e40a589b6208c22587c50fc63cd425284a11b763c742608c72805f278c83f802f10d9021e0058019055600740438f591ea63d2c0528f5d0e0a45a44a6861a814b0c9c63f4087820a0294885889d058a0c5c0a28a71008e0f0c0e58375010e212c48c81b701061422082c0a5064e0512052c4db008e16f44f190ab20fe00bc43686cd057609e44138199037206dc242850f15fa10443b083a2805f08b415a401980160aac00e802f0032029408285e122a9029603284db020a17842ed8fe71fe619b4350905504f214647d74065a21621b403086c1014a0e8419e8653119220f412e88ec803300740328019020a176c06c8cce8033041453880472216227435082f1062e00640f8918c82eb0364666401984f2176c0cd873f0e8240ec81a81d90442238417281cb03a20abc12d8019011210fc56786a51981019602380610d820ae425f8685099e43f43f585051192040a017c00b055600bc032839b020b1c7c862889d0d420bc413c810480cb05d40dd85d500c906ee3508279124e406c3de90551f9105d626d889d0d420bc413c807102ea176c80a900d0cda146466283c3123105d638f90c5020b06640dc8682805f002c01782aa816b10643ce402f803a21b4116889d058a1a8447082f1107a09e40dc855b005d01c62ea839e805f066486287671989002e038810500163e1c7878f830bb63aec00e80b51ee2111c0ca8f8102ea3e1438f89db218a104c4b2913f03e200ba0bacf0f1f06176c00e8061092e3dfc2ce84b11ec902d62ed81751f0a1c7c38d90c512ca02d489f81f50dca3e041988b3482eb176c0018f7f02ea0e1415c8f6503ae16720bacf7f000a3e0464381f50836104c335884f01422c32082c0710016026400e81051e7e3d0c0ba8f2d231206ec79e81bd1e820a0438f90870fbe43143d289830562286489f81b903e223b44f98f3a837b3cf47969189003a18dc53484971e7616742588f1e83773cb42238705180e40c482d907f0cbe260c13f89350fbe066c0dc82b1069e13120bac1751e821b9478f89830502229c79d41758006001479d86e51e3e0f6c0ba82b900c2142c6de868504fe133c16a85010a0a31d40dc803682eb1b9478f8f3d180e1fbc0dc81bd18e9050658a83cc820b04140ba8141060a079c0dd82670142283a0f3c27f0376099a0bac105003a050408e830502ea12c40dd826704fe27d452f917d0af106ee836876b210e1d9c8c48fdc82eb24941cd8fdb1ff616f4223905b068a26ec209827f196a1fcc35c414181521182082c00302820414182892502ea0e14182892502ea00140dd8dab0bb641f445f41bb84fe099c3b487630ed61c6483f876720063eec2538b3482eb3fec4418ffc820b000c00e8105070a05d45ad8e8082eb04144ae8b5b1cfe39f473c8e5d0bb6184a082c10512b9050600e8003000a05d40a08305124a3fec3b38585137505d61c282b90d8206ec0f89190828305d40dc895d016a05040dec0c50d6905d60828a571345041648f896080e3002c03881051e2a05d478681db12ad05d604886e51e15055631085f4820b01c40058091003a04140aa81e702ea3d8c11f81bc83cf466c2ed8f7682eb00740aa81bd02aa0dbc7bd8af50fc6129450e41558122219c0aa8f6d0fc616f424b90ab161e01848448f6a820b01c404c800b0122007408281e71ed205d47b141e7801601c404c88c7020a00740de8223023a43d485a8f7b1f3202d4223851d00d607d40f387a104421fa46488f91208e29b4399422380061f8c81885bd092e40d486687990f3642ac12383cd042a0f642098f771eea2b3c0fa85f6820b231c048801d0dca3d9c7b68f6903ea409430a873121561bec06481df03ba295c1788221037203565fb873c80e30414005809901aa02440388f251e3a111c2ec8f29171a) (ReplayFast.packedGroup 6 0x289a078c637050a0cec32e8dd4818b3e847b78f9305da167204cc249010e002c14080470c56149c2968101026e137c08184910562125c45e882d0ec607c43c486470d5e4642043c00b015a002c04c808701b2323a04cc0390492026400540398072002a04cc099010e0364669409988f2021c04c80c51ebe175c7ab40c58bb6177c8104099808e1c7c3b580c51ebe390c54f8098818b1c7c3b580470c56143c293852d02020314183865d02e9031674f830504ce107c3c64087808e07ca03ec04721a6087a01cc4790731006601c800b010e006403e822b01e23dd47bd8f77180e41fc3c380c51e1a02947b982850cda18846e685c714721f2c42e40c5818a3dd2078c0f10e3e0e6c1d28231008a0e0a078c281001618dc862876b014a03c47988093111202fc39c8dee81e30a04052862301e222246dd40f18b7e0412049c9ff082e14f40b884e109be037482a872c810f002c056801900fa08ac049903121d6021c7be8f7b1eee19f4369869705e20e9400c807d0456021c0498f750e3e431478680c583ea44fc4448dcc810f024c38f876b218a0a0405280871fe23cc41839078814b01141188a930335021e0498637157640c487580871e723cdc43f86b10da6014c254831d0d2d021e48f8133111237da03ec00b00de002c056807d010e03646454087801601f4124812f00d2011c81890eb010e3c6c78c8f150d621b4c34b818d18de0f0c1ba88d70b7e36da043c00b00fa092409780690e3e4314818903503ea44fc04380a503ea011c37e8ddb06ea324a052c8891b1d021e23c800a80fb002c097824900d201f4034847908ea41f203ec2810e3e43143b5819b03ea11e403e88891b9218ec6c6407da0e616fc05b88d68033002c056801900fa3fb476f8f79014a3cd43028086814b3b7c48f8083911237ca00fc251003d01f600580ad0016256c0978069049201f47d28f971e2e40c40fa90350dfa11e472a407d8016256c034807d01b2331a03ec00b12b6011c03e8083124a02666e2837518f9020e005808308f2390a041c95b026611e474f407d8e3e1dac13f891f04ce11e47af83091c85006600c8039815a002a00cc2ab0072006404c805da082321201cc019013201f41cd8231008a0e940f58b8502160c9402e8347011205e4228846b0072020a03ec01901320294043807d01774104639407d801601f405f892505a101f603e8416814b002c25a80a5046201141d281eb170a042c192805d068e02240bc845108d611a401c8135192902961cd90310e3e40d48628105001602ec7d680a5162222ec06540bb8016061c25c90d3082e02fc4928ca8814b3eb448d8ddc8133002c037c0ad12b50066005801900de024c056801d00fb125c3c583db144900762498491003a15945f7406f801604bc03480ad008e18ac293801d092e12bc22687e70819007600e849080d3170c10e40198456002c00c8093005e3eb47d78fb51ec63ecc7d586d30ae6188481882210cbe185c21f81331e3a01141d281eb170a0eac044837f00ba450c19a402f897200bc248848d136202c42b185470b420ba2017c4b90ade00760a382e88033002c23d8047025e11e456888d700323cac7928f290cba291c16f401988f2235c48c8019206201bc875801d0a1e02b4315401d8d3618440788fc5124a398a00ccfd71eda04cc7e4400b801608c44c5802f0016006400e8231008a43dc1d28325170a02946438019001602641188045003a0e940f58b85064a00bc05280bb03e20bc43b2807d0d6a08042838069210a400c84287650b9e3ff2034c231024216a402281eb03e20c3c15f8069023206dc1b081b905ca104c0cb86550e8a1fac8b48453192d02ee0058231008a00741d281eb170a0c9401780a50032026487b81f105e21b9403e8765190d02960e581b7057e03e41f58394805f002c118898b001608c400e804521ee042c00c809903d60174044802f054a321a017c231008a07ac0f883a505e242143b2807d005e3ff42e7900280fb2af47ee85cf1fb500be118804503d607c41d28325005e1a7c295844d00d216d40db82b11056140a027c409009d01ae7b485d9047d013e11883a5064a0834090806b053e013a035c231074a0c941068121008a2e1436088470ca609740db40198032224c005401980160064035801d04621c3c155807d0196029404885bd20b602ec7d98fcf0a3a40a205dc5bd2156416c04382150be5029649985d30bb2405a043c045027d01f600e82ab012208c402290f70dca3db47e78fc90b9e277c447406b8032002c048801d0462011487b81eb03e20e9419282f10e1e2e14155806b0196021c0e581b7056201f40528f671ec6174c11f40a5a0de09a451e906d0afe3eb203ec4db000601f405280bb0a3a2b0c25d40bb9eee3dd420d85cf08261d4a052c4db20de20cc84d851d093901f626d807d1066426c28e8a5a810f08c402290f70106011409f84071909020e49c87ec80fb3dcc7c68f8b088e217a035c2ab003a0e941928231008a43dc5c286e50d6a01ac0e580c480d702440228c83193a326c2e7813e8033002c1188045003a07ac085805d068e1c3c0bc8089003211442d88829071a150c351883520aa01aa01cc1cb007203d40db406b91160114118801d03d6080428382bf024206dc17286c28033002c00c8231008a00740f590f703e2))))) (q (q (q (ReplayFast.packedGroup 6 0x30433584130096308c60b8c1b050212845e88a7d218a1dac1e989ef0f1503060258c130182308c37380c517a2306a062cd53136e3532060d18f0cd610bc29f820b065e039a05dc01d009602ec3c880e91846307c2be8c268177012c3c880e91826308c60f8c270ba21b9c38f401d803a305202bc0a704850076607801d00ae304c05d80c1183202b42f085bd124a416c60f8c21088e0d242018ab3184d03066098c1b13c2306205dcc230e96306202bc01d00ae304c05d8c270bbe02b42688a99181902ee05688f680af02ec00e8c1300ae309c60d818b21562fe426d8c2480af015c60d8c1d124a30944d98c1e80af0c1460b80c100ae1dac45c8c0c81831d9c61040bb803a02ec0608305184602b447b907d0bbe309a060c01d182502ee60983050176308c60d891712aa199c60f40bb982e308c48b88a9183d007600e8c0e810703b4680401d810600742fc8c211832009c28e8c1a810701f400ecc0d003a303c6108a9f0bae41ea00ecc27181a007404180cb1832306c6108c1d088e17640568b4516c206bc4ed90630e321dac60b84130a1e1e5c24b89ae8107075460d401d981e007460c8c210c1e309200ec04d003a308460b83f70106277a052c15b1a9d020e2e790ab0106307a04dc04906e902660168952810b0a040424093803e0362044c0ad01b1021e13f80858bae157a041c429009a2e9414383f90a1e115c2418497062501fe026834280fb0284268405b96221bec3ca404f874e08da022c5db0baa35e201cc2830ff500be69b80911a65008664380911905007e002810d08560864207401d809a191200cc00b015a007c010801907e600740178231001641544c58ac3191616f48b4905b096e320a010c01907e6007400f8021005f08c402281ef064a07ac5c282570215008600c801d003e08ac0108231008a07bc178802f009e04fc04985d910c100be118804503de0bc409f80930e22176413f8e0c804301142e9813e803f410400f8c6f0032007c00e9055004206540a48f9e8043002c82a801f003200744448c8b03621174646401fa082007400c8021003e178463d401f87e6002c00f80bf00fe1c7c37d8c7b0e96249418281df199a33140f88061096a165c257843711b1008600c83f30016007400f80bf0bb2111c843906313b61c5c836850f0826124c24b8021111201fc0d8803918f231dc4be8c708043143c52583af0f06099c1828123018e30b200fc3f30016105c29e80432286021c24b839b02e21a3c43d80dd00b60bc40a98085044206d407f8109210e1c7c38b86fb0fca03044dc401d801602b4005801d00320fcc00f401d801602b400c83f3003a002c01080bf20820fcc24585bd1926416c1a48c8c8043410400c801d001601f4646401d801602b400e81390016007400c83f304a1007600580ad003a178c00c822b0106227c0178021208231ea010c71f218a421c8368021088e22244dc827f117224d40cd87df05ee0bfc0dc82cb048207ec158911b036e44a411086e90659020e00e85e30032227c11583f3001616f4843871f0e5641b404786fb010602fc182874b11ea41bc133903703e20ac413f8221036e02242908720811302642de905b0e26104c303826d01a241a2041c019113e1c7c37d9087011e16f482d801d0086020c18389a703be08840f882750a1e418c3ae8699087e104c3578089166e097c3014083810602668208cd081070064005807da286009c287809a80bb117407d4039924a0c14843906d010500764448019113e0174818865f0e3e4314115801d129e06640dc802f00fa3d4c7a78f511b821de401c407d929e066c82a904104d625f4528402fa082320200ec05d001600640178a59113e01f4818865f13c6412400e84970ff23c847928f290c420ada017c01907e600bc005407d87e63d547a6897d005e3caa02ec8890032227c115805d210e1c7c83690c500fa0c1c09980839172410461c407d8f1a066c0fa90411995017600c800b113e08ac02e83070ab6421c83688b91c0638340d7904120aa326a02ec00b0032227c11583f313c640c482490cd003a00bc24b805d1f961674807405d923e12dc6f44039888e0ec200cc00b08f6006401c807d12de006401c805d00fb002c00c803900fa11ec1158083046201140f7804f03d60bc40f88099210a283204cc045210a024c40983751959024e07780a48107002c056800b003200e403e822b012602fc04180bb0bb6264a049c00b0032021c03e40838e3e1dac4f1878920fe19fc2f180831e6e2db40108f2f01263cd414088bd111a41f44f483670566156417a869c812723ec03088151e39020e38f876b0df6278c824830511ea41f413381f104f209fc0418a1711f61b0432b8ddc810f2aac049407d801602b400c803900ba006401c800b00fa007e00f810a80fb41540058019007208ac171807d0502278c38f876b010e3ce478e863b00a63cbc2e28dbb146231ca043c71f0ed60a048209107196101f600c803905c64154005807d1e6a3ce479b8f331e3a40c48758f2f0b3a125c24984910a1e0b0c5f7407d803200e4171822b2082222438f876b19620c1c45c8c328073002c037800b015a021c124800b007211e404c807d01b2324203ec07d008e18ac28785270a5a040420f84df0922125c06280f11e2a3c2c78885d70b3903c62ef80f110ca) (ReplayFast.packedGroup 6 0x182c5c481b10f1e038c2378032803f353467b801f1a8a33dc2ec84471aa235244f1871f20c61c543b5850f015a124c24b888d0f2e353c07d8cde803f14e400f81d51a41007e6a685db060a41f46a780fb19be09fc3ad801f1a95019624b80611ab900be6728ce112fa339a014c0930052007400880651a7a33d469b802f00ce347c2ed80d913ae34d2033cd3d00ce34d45eb85d9171a3502033c04d06ea33746a084db011634e2032c0290022019c032808300ea01fc6b38d55126e009a03fd087214641b404889d71ac22a7c31d881f19c209e440840758582384c2eb8d5a80cb01946b38cfb1ada0c242eb908720de41b41588a9f0ac2338a039c0731a56177c6c140738bb6175c698406780520044033808300e61d2403a8d551a4a1d2c6b48579010901d64eb8d230f7a24946ae85791ab101ce0398d671aaa176403f8075010b359c39a8d6480ff17646b480d10e3d01ce04882a480cf00a4008806700e601946b38cfb1a4a0c142ed907d1ad201d603088151ac501ce03a80678052004403380731aca021467d4073802201940144067809a19fc0328d671aca173c0a189e30ed61b9c3c387e91ac624f41ed859d0f5e26542e3827d04fe064c27785530be9019604880d88053004400e8d33012a351c67b80291aa635341aa8d508053351c6a680291a96076c6a280651a420c142ed907d0b7a353c8558061092e274c6a84065805201d46a540299a9a173c0a189d7124a43143b58d451a4201347db802919bd015e17c8064803f002451080410bd60564218852d08ae0274039401d803a004400780571a6e007c47f80671a6a34f45eb8b4520b601fc043ca21010501fe279856d1a85015e00f8011003a015c03f808300ae34d40078d3d0466012468f8a031a8101fe69a89d70bb234f202bc8ff001e123c50d842900fe03f468f849700ae176c69e40578fc6350200fc01d00ae34dc69d80111a72003c69e87050286173c3108c0720b61bec3f4801f1a6a288467a83491a8602b40ad8d41032a347a00fc0cb003e33d468f81f50ab61bf42fa82f11a861abc29c86aa80af0044060801d002233d469d8d39001e34f405181430b9e18846038d350df61fa400f8d1f03ea295c578855b0dfa17d40dc822105e2350c357812c803f007c0ae401d80220074510805707e6004400e800f017e021c05280c50e6e03743a5907d061215b469840c5801e031406e828113c61c7c3ef8ec120fe1e2415886c90332066c24b81b903e2191c0db86af04522cda06ecd7f1b0a111c841856d1b0d03162b682c0810f003c04380a5815a1dc2043c885210e41b4818865f219a278c83f80870f961b743ef82670332066c1588305037206dc6958d2904422ab2043c8850e3e021c1408ec102b5021e1da80ad0149015e008801d1442004400e800f00ae23fc0338d5b017e021c6918767060a1dac13385b904fe3382043c0c51aba1f2c47d818719c2021c6b040c58ada22046b0405780220074007805709721f2c1e583e507c6031406e842d05e5031625c83cb07b218a420980c515a2278c6ad8d591aae1e1c3f4822680af004400e8057016e1f2c06ecd591a46247c6704045808a14546954057801e031438f80571aba03461408ec10549015e0ae80570dba3b02062c70704aa013438e80c4819702c48bf406787660d6c2478a1b0852060c07e856b0d9618c41d085ac803b004400e8067001e032c6b3844707e6034483b808281a3358c6b385d92062433427989db1ada104c1e683d11ad6125c4468d688197359c1f98d650196349448f892519c61ddc04140cb8bb21c7c15280a11506338a033c011003a003c03380c1801e41da033c3f30106028c1f980830a3a009c25d8ad91ae217741608d8109b612143db87b92076235486680c1088a11040658d7f00ce28d2065c2810cda2edc24f849b06e5030656787d907f9028e28e88851389007600e8093812a004200ec011003a024c6aa401d801e024c0418d5b0146356447f843b079a125c00e87490fc6357a00ec03f0039028e2e789251a4600fc01489df19c102164928d2480734224553803880cf18f41a5401d841e2b2c3034011982a028c042801d0196030406880670582309c183908720da22e483b8011181903460608067182e309c60985dd0e3e4314843906d14ee29ec610805d181a09fc45c89350fbe066c17882ff05ee0904165819f037e25f460f4067882e22ec24b80671556305c6068c1f04fe0e3a033c067182503060608c1b182e178423e8c208183306c60b8c130122012461085d913be1c4460640a38146007423c8c188147028c042801d0196306460d80c1184e305c2ef830701221c7c3b588b909a23032060c0c10cd6104c60b8c1d05ae307a065c2c90039028e61080cb1826007406e80a301a2306484380c9183601246138c2503fa1fd4158850f0eae414422b817310f9037602480d113be3032068c5d7184d032e00e8c130bd23062062cd831ab617444388d78818314fc2c786588177177c6684085818202ec00e8c19184602142f080c4818f1ddc67640c5818a41f41838c26818b0a0420b84971261030600e80bb0182306c60c8c230bc21ef41648c168183007405d8c23010b306461082810bb2278c83f819b03e2304c02482fb010a309a05dc01d08f202ec00e80c1018a308c2bd8c26818b)) (q (ReplayFast.packedGroup 6 0x24a2032d0870e3e41b437d880880bf005c1508217035901765f080fe80b7029c25e8862809f3c742238f24809317fc0d440338086014a016c0df005a01e2017d05b21561d744b58bc6805302a40b0401980320042007c191001d002e00580118556003e0078011005200bc0198095184100ce162804f09b100be008800f005e00a455480b3006607b46958d23035e349a019c1ed1a4100a6008800f00662fb4059802900ea0b1447884d9104e0122014cbed01660b1401488f109b2209c039804980ba016a019c00f005e0044059910b17da012402f806500ce192403f82c5113a28ec4788033104e137c34f83950b5e18b421b860280ff02cc04e406780ce356a032cd451a9a1174019405f8022003c5f6802f00bd0126008800f005e2fb402f807f00ca02cc041804918260b143508a3b11e200cc1ce8827090e01841574083862a0212024c0b3009101fe18a8d2280cb0c54690405f8a7200ca024c0bd06560aec0da81e8805f0044007802f01662082017c02f00ca017c0e98049001d00be02f81d30022003c0a58bed016600ba032c01102ce003a02fc011001e02cc032801100be003a032c7d5182501761be822f066d00ce0198a3a80971a4403284d8806723f40198238809300445f680b30faa0b1451d88f101fe137c126811a806715ac16286a101b6193c269402f8faa0b1451d88f101fe1f2c26f811a801f0044024800f1aaa359c6b58447005e35b48ca803302ad00be16280ab113a058c178803f1a49003e008804b001e00bc02e8d890a361774162883f218e33b444d8d8480bb20642898d82809700bc024800f0122004402e8749058a058a017c049009635846af802f0bda09140418095183100be00881ed00ea00ba025c00f0122012400882c5113a058c1788d23007e356a024c0110092359c0258d2500cf2274027c2f1007f176c01f8766809702ac014c1ed00510126007804b03a6012400880730122013c0338d05018e128c06c83c480cf074c039804f0b7a42ac86f903b09b6274c24284a30a1e019c566404f8b7a42ac44b82c5009e2fe412284d519da1bcc612404f984e1584677404b8092003c0088091009e01cc6988d2f0fc609142518cf319b6012c3e4404f8122013402781ed0122341488787e3181e128c1ba8cd6809f0474014c2c500510126008800f0122013c03f8d8109b60b1444e8d71011630840248ce880ff024403f80d9184901fe2ed90250f3642ac26d87e3090a128c2878067183a3394162856080cf0f6c2e484eb159d013e04888eb1a5e136c162889d1a4e022c6098cdb009304941ba403fa06e00ce8628310805324244658273006623cc2d381b6801f003c6a38029001e35446a28d4d002217642238887171a354c4118cf6805f09140414029801e004405580d9182d00762ed85e11955003e014803f1ad6003c692801d002209846b388a91aaa00bc6b68a9519f62e6c263402f801e007400880ab058a1304350910b104e072c25888e1009e0aba00ec00f1a4a35940fa802b00920042007c011001e236c00e8d671ada33ec4f8905b069200bc6aa406584f20bc4012402b904a00ac79f405b83420ad2019c2c5015600ca01fc029183500ce11782e7089100a6014803f0066016c03280671b1236044ee8d5e80cf00cc02d874902f901963a4801102fa357c02ec9d71046020a02dc0330022016c04180af1041016e3a480a31a46108c6ac404981561f1a01fc029001e004446d803f0106280403a89d71abe09146b0403f80520044007802f809a410a014c02f006630943a480290022208c04189d7183100ce00880ab125900be05b801d184a00a66108c27003f221c60c401d94020046155801f005e350c0088029003a34cc0198d350bba16f482d8087069234f2019c0331a3e350c2ef85bd20621cac81a803f08f233d201fc30b0ab634ec09480d88067350c69e85d70b7a1e6c69c83db0b3a172424b8413174a02b421f8296805f004400e8029003e00cc017803f144217b4041804920621c7c81a90eb0ed6016c05a874b060a40dc47a906f04ce08840f882b104fe06dc0e48b370d5e0174290869880bb361c6c1805d19dd016e2f6871f0ed640c487590351ab62b246b08d231abe355c5518307134e18ec47a86d30b3a172408786968093020c2f680932062278c04290cd20922494056805b065235e201fcd531aa234845108d4501062a546a6402f80520044510801f005e00fc0cf820f13fa22941ab8b36805f004400e8029003e00cc0248599005d016e6b084b71af9012623d8d531aa235146a684472106055c8ca808304421c8c3b5804903de026c17888b919bd00ce01480890021007e00f8011005200740198d351a7202b469e81af1a6500ce69982bd1a3e14e469e8d3907b6016c0198d3a80b7176c0fa86210382149200fc01100522884014801d0022007c033808300fe1d2402d8065016a1d2c05683050e3e41bc81b86fb0562088447a81b703e2072459b86c11afe06bc6b940b59a56349c052c0ad035d01966918d57060a0f6c83e80650f15016e0498085015a016c04ecd6f035e35e2049cd23124a3562042cd271a5602d4694402f854a029c38f8a83005d01fe01480ad054a0042033c011003a00a400f853900ce03640028b1908224144209878f13ca1232033c1d5008a00ce29c80ad0782) (q (ReplayFast.packedGroup 6 0x4404980cd1a89024e00e84db0022111c2d2850f012e024c60b40d9805a004206bc0111ace360406b802d1a99035e00e8adb15b2030c6b8406180c20052068c01d13c502ce00e85bc814f306400e808f009a02c403f85c1182d026600e811d011e017404c80b30022013400a80a701a2360c22381430e6a009c4ed871b1aa6143c20990a91496125c6778283125641ca068c0990166023c08e8011009a005405385210f45029e047805d1a860ca469e4099823a023c05380990029029e008801d00ba023c05380d102861dac06b8d4319de41cc39c82f117c634c206bc01d011e40c487586b101ae0c2483986970da633b206bc70522d2337469c880501ae006c69940d1803a023c02e8d3d19d222546c140a781a2029c06c8c2081a3029c068805d01b2309a068c017011e034469c80d7803a1ac44f187890fd21e1c31089d90bea07c422f8d3312da1eba068c01d13c61fa40a1876b0df6005c184863b08aa09e42878807003a1ac437e83930bea104c31082871a4d02ce00e811d011e017469a8d611ab60c24059801520e61ac439889e30022338483687e9002e18ec13c80dd034a07c40aa8d568167023c04cc04d0021023e1628011011e006c2f784d90262264400e8011011e006c2f780b30d92125c13c80731261023e008813100e60054162869109b2264414a808f0f8200743c584a71819023e16284d9002204c43488991182d01ce059886900210136056804d003a350402e807f1a66350c69c908707b6023c3c58497092612442878bef058634f2026c01d00ba01fc0268d051a0e33dc67e908707b6023c3c58497092612442878bef05863402026c01d00fe01740398d531aee309c0068913000e34c46c1804d035e3582039c01d00fe0c2403986410ef901ce00e8c17183a1f0409d8072802b007403d801501ae35a40688a4320ee340a016c09917fa033c56b843b043600b44e440d780f6035c69f80110036308c2f781310eb2071c470813d0841035e02e8d8701a201ec6118011038e00340328a63040e34b2068cd5d067e01ee00e807b1ad2361426d8d4f01222b8456f8c231ae6030c27b80d91ab901ee00e80ad1a9e004438f86fb1846071c0068d73000e0f6c3c584970922137c0a780f70eb206dc0f8822103ca07746964075803a45d2039c01d07b6421c31a878a80d3007403a405d80220074068807300d214e42f880ad00f622d45c484f90472035c0dc81c7038a06cc02e811b01f6437c3c980de80bb02b402e82d901fd035e2b581a903562e9c32789d1023e032c22481b681a30074068875903e21df400681c7083a02b403c8007019e01441088031006a04dc08a83d907ce17fc06d85a3058e06dc11090810d5a143c06b81dd1a5234846918d2b088e0fea06bc01d205d034603c80ad010f307460b8c19035e308203dc0ad17da035a03cc0ad00361f2c03f86c9096603442d186df086a144423b8079042e01ec0ce80e322161b6a03dc0ad00361b2425980d1086a144403f8377010e1b7c3e5908b059a01ec154823881c70ab41cb89fa80f3006c3ee8a63177601e404a8aae80f702b403d849481bf30946118c1d0c96305a06ec011038e306206bd10b051e21e409886a1113a25e416288e10046264406040d1815a236426f80d0818303fc083812705ce0302051c23708920e5c1c480a281970afc06f40838106241c87e8213033a05940db40bb803200a4008407785ce0bac0d5406f85ba23ba034c9bd06820042007c191001e22b4005401d803a019e20e80ca80c707fc10488f3145e019c3a881c5034e0a74031406784122cc45e04045840a0c644d2402b815a044200ec0bb00d2007405d8044803b02ec00e804700ce00ac45680d70015019e03b81448057007405d806f0056006403380dd1231019e033801c81bb00744de80188177007406e800b002202ec45680188177007406e800b0022011c05d80190c86149c2968101058a1a4a06ec0cd003902ee4e185db0175025605e889d0d420d4443c401d803a0e6c06e80e30bba17642f080951eb503961ff80de81bb0e6c06e80e38bc205aa06fc2c7042500761cd801d05c6037404ac0950156410400840dd8aaa006206dc3531321007600e8c7281a3039424840cb801600641468010818f006c483821314c61f741518878810f20d44e887dc805f021c28d802e80b302ac02c40c387b6136c84385bd0fc2428c3cd9169093212141eb8259077101ee297807a81170d7423140138026030c2ff8bfb011503161ed878b0946349204bc54d07024112049c00d0186024a044c309011100ee04b803b0496411a049c21317f6024a061c1cf0fb500de08a801b039e1dfc01b40c185d6069a04cc013019e086c21d809915ad02fe056836880cb0c1c02bc5e100c9013e78f8f1d00ae013a04ac095015602f41478092809f3ca471b804f171901260098048817b0c8405a409d813a30c205ac0ab221102be5f886ff0795028e0938106813b327c8448ca081370f240a683cc812b0a245da4093872a084c0e6408b872a17fc0e640898a3e250a043c5df0759021628d8b06810710a4205407f80361dc203ac4a70b3901ce00080030c15016e1ed8c7680ab015425e8a330fa603ec450805b01860d7c2c0856717be03342a34055802e03ec02a805a80c72cf43198b2d0b56018c5e040678122) (ReplayFast.packedGroup 6 0x315c06381c703ed00ee0548053015602b401080130006200401d88b31512257a01dc0ad0042004c00580ab015a02a4001805700ca1bd430e8e9a806f044c06d4021802602b4005800301520084022877d038e1d6401b827903e21c04041803b00c2042c178805301c23a3c73d8e8511ce111c26d8039022212ac1018e908077020c0098045006e1c040108003015202340298e931d320894110803b1a090236056800b0eb207c43be82790215020e0098045006e02b4005841d0e021d640f88003012e020c8c281191e6d020e0468082812f004c056800b008a107401b870100063cb479e8bb9177a111c692813508cd023604b808d1e5e183c7a440979e62183c7a7408d800604bc06d8f33092e0502041c0a9015a000c0298e3b0c3a3902022c013015a002c0548005010601144358052808b0284056800b0042020c04680130e02000c0028caf1866329c01c8cad120e04e463981ff008902360418013015a002c002886b1949020e0568083011a32ea048c0ad196d0236056800b0106004c1bb841d196a038463a40838152020c046860f189a020c046860f09b6111c0108013015a002c05480671886415c5978039189e044462980c70a1e025a046c021002602b40058003000a023428e812118fe2a241278cc8811b02a462a4083802602a4041813318a9020e00980ad0006028426d8083021a104c1e483cd0a020fbc04d812f1989020e0548c508043004c0568003015202ac0108083188a04646434083804202b40058013083a00dc041808d015609947cc860f1f29023605580911e2a023487a40918006187408c90a08107004c056800b083a00dc87d894101c2258a010c013015a002c0558005004221ac7b84021802602b40058003015600842f98f73190a1d640f88f77006e3dd420d897101b500de056800b0eb2071c3be80a10152032c09281b70872180412981e30046061401b40218e02004e05580ad0106008405680830156039407c86fb21460324062809100263dfa062c0ad00161d640f88137038e02a40558f650ad23db407780ed05e2235c11080d4802702b400580e50df61d640f88137038e02ac04180a101220f6c4a0811501da0a6411081b7058e004a041c0ad001602a40418091018a039437d8c4b0efa071c3ac813704f207c471d81010e0603b2062c067015a002c00181090106031404880f5815a31d2062c083012202b4005800301421df40e38759026e09e40f8810b13062ef41ed8101018a0454158884b036e241c294408380ce02b40058003014202a400280f501f6291c71b8a551e4231c43ac80cb009e3c94794803906aa3c9c0418f2a81f704f40548c47015202b400580031cba03d405080ab000a1df43ac827903e2032c2cd811b09b60bc446b80fb0106133207ac0ad001602a4055813b027a397472f855701f2034483687e9027e1df43ac827903e2398c2cd82670c42047417888d70f8603d209fc0a9188d04f60568139001504ee056800b0152291c71b8f231e4203e485180051e52136c08e87c50a1e3c7463887591e4a165420741398006042209bc1c703f103ee4d080fa81b307c406c4135844200ea099c003023104be28e832281bf147406f412d8a3a0472044c08901f101c605580708257005c084409b8b5610cc1e8809a824b006c1e88511024a153a05dc01b0166416c3cd80270e26143c20983c907b2261426a823c80ff04ac0c380ad21a601fc05d8ad110ad04ae4fb805c825302ac0c041278692417437e41258d8a026a00ec01d0911048e00e82ee818700740614089803a0222062c01d0189048600e8624823f00744d440b9803a02e208ec01d0fe9046e00e89cc823300745214117803a0fd208ac01d0f15044600e85a4821f0074122410d803a2072085c01d0d71042600e8912820b00741384101803a1f7a07ec01d20c503ee00e87e081f3007484340f7803a40c207ac01d0be903c600e869681df00740ef40ed803a0772074c01d03c1039e00e8a0681cb007438f40e3803a1ef206fc01d0e5d02c600e89d680eb07c403a402d802200b4043c13101560b14350899104ed00b60088979015621a400a8c1b003a421c8518c2521123032000c0010022023c0168015009a02c446780df00fe021a030c01d05f90006030800101be007a031cd531a9a35144438d508003039400880e3002e000c00080df005a00540318869184e304c6108c25182a0c1c4e3850f0822414418d40e581be306a071c06101be0394071801f184e22bc6108c1b184a0d54607401f984e308460d801f18490396008802d00b20052071cc1501bf155400840d9803a40b2016c0110aaa0074016805d0c6e307484380c9184e30840568c250da619b4332866305621354083810301b20c0c33d83e1182e1f04516402d802200b40088555182e00742de916918361f0450f40dd99da35d44028d5081af1f0460b4093803a437a030c09301ae037403083db1ae9018600e80610f15037603080db803a1f8a030c4970942018206bc0111ad6035c0068c1a81af00746b183db13c640c43c3903501ae06e436c85cb002a187c2e484132345035e00e801102da06a469281f101ca0d3c0ee4093812603646a34093812603646a84093803a136c06b801101b235240498015102e40c460b82b1206a071c3ac841d036e07c44188d208127)))) (q (q (ReplayFast.packedGroup 6 0x354c0258d50804b0064008802500e61f3c02640258032004400f801d001e00fc0128447204a009c417879b0a1e104c11e881b0a2100fe001902501ee45a48758111002a03746a5804b1aa5009600c808f0032004400d801d20ee011402981091a6900660108025018a0062012c01d001e031415580ad00060b1435084d904f20bc40128c9a803f007c01f801d00de008469e80210036042483b8d0080df01d400f403f8102007e00e800f00063f1401f8f69003e01e201fc2610032007e0628d4c803b019c01f809f003a0314697401d80ce00fc04f806f0006006c00e8f4f1a5202e405d8f30803b019c00e803f013e01bc007801f018a34aa00fc0f70cbe03443c380b30f36006c03f80670c42007c2e380710cda111c79a80b90029007e310806707b21444209841b03e2298c3ac81b907be007a038c4d707ad01be033803f013e003c0628d20807f019c0078191002203d40c88080803b019c0078f210042019c693400f803a019c007803f01e2004201fc067018a349a007c01d0006003c1308019018a1f3c044400f801e00fc1558071003100fe00e803f018a34e2025c6b1060e0232015c00d01a60424029401d80ce0074025804100de01ec03e8009182600ac08084250c861bdc216407b801e0074037810700f301c4155406f8096011400c404b803a003c025806f003203144be80671a4501be0838011015a25f40338c7280970074007806f020e0aac162804a80df00740078019018a013451080a6803b003c1da801d00de031403d406f80ce0aac00c8011015a01c463e401d801e007415580190022222c05680670b7e01c4616401d801e031402287cf0132340439a8052801f0074007803f818a023a00ec00f0006019c00e80c51a5100760078003003a031469d401d801e03140018d7900ba35ec6be80450f9e0c1c3698d59003a33fa007c019000601bc0078009197d003e155801100f20f6c04d800f0012000c0338c79189e332c185803e813714ec47e8497022901be001806700de3d3c7a380a51e6101be15580030022026c03780ad197d01be03780788137000c0568ca880f3000c0568cc480df0f6c16284d905e201bc3a28755056a0884074406f8f3645a408689848007026c03c801100de000a03ac021011d000e00880ad1116026c03a8067058a040c04d807500ce1a84162802b02520a4c26c800302fe0cda037c0b50d420b14014817100de03ac1f440b5863e02d205fc21310f206a2030c1c7001a018204dc01900f30314000407580ea01e4040c021002101e603a801b00f2001c04d808080eb01d405f805c80eb006405e801100ea0e8406580c70396222c12e40cb8032004403a822d11c101d600c80bd01de039407d827901d613641ca828b055603fc1bd8075166d02060d48ba70356032c0db8113010201ba04dc1c70386071400d87cb132e19340d9890d02ee026a024c8790091044e1168235072904062c984e1020104460478d32821b135408683ba80b3006c02c410f8036001a086c4972119000e00188a280df000c03740c180060302051c0030145041e00188688207000c482410180060b8207fc003036103ee00182ba81eb000c52840f18006288a077c00310d903ae001882681cb000c36640d5800621d2064c003079d031e001826e818b000c1b440b9800629c2056c003208102ae0018ae48153000c14740a18006040a04dc00301fd025e00181068123000c075408d8da603c2044cd6f013233f2041c4a1022900260048003230501160018928805b023c016403b9092226c1c581a3001500be02e89468043000c82a40078006001a00fcc7d00fe31c2009c279020100161f7829a8007004c05b8021002602b4005802f0076007c02280031e8a04dc65e400382a21474056800b00060014127808315124062041c005000602b4005824f0a3a183c544901c808b02b40058f39026e32c200fc03b005e02b400580ab003e011409b8f2d09fa3c32022c0ad003e3294050803b003e02ac6428c3312b20224656401f807600bc022801f0692416c4ee80ad0016000c00280f5049e02b43828cb4803f011404880450076008400980ad0006020c667837909b610fc086841307920f3428083ef003e11dc11886ce810701140178c7a808b00ec290802f002602b400580ab0efa04dc13c80451e2a2ee418480b8808b0d243d3906d0c763c3c3078f18807700bc01080ad001602a4029803b008a04dc71d8e41110e4612022c0a9015a002c010803b0026000c1698c4a8077391c09b8c56805f0084054803b01063a8404680a9015a020c02980130016000c183802f00890236041803b2141020e01d80210156020c7d3808d010600ec056800b0eb207c487a81270be50236041803b01563242041c03b002602b40058003060a01840e38083024232ba041c0ad0016000c1828013004200ec0418061038e01946524083815a402c18280ad0016000c0908061038e32c201dc0ad001600ec09c80210076020c0558f7d021e25ba041c0ab015a0084009800b0006020c09084db0c1e25d43e287550f721c9c866815f1f41020e05580ad004204f47c48a951f0500ee05580ad004202a400580030076393437a804580c2071c625403b807602a402980ab0042004c0228e59110e394a022c0ad0002002c05080a9005e368474680391d3e) (ReplayFast.packedGroup 5 0x328465184db0a360c1c045893e805f002401583f3005e018a013c027006500ee3638008804f0024001802b020e009c7dc8fbd1f7e03847e086190f9e3972013c1070056009c7e48fd31bce0b6c04285711fae208c73340278012041c01580f9214600ec7e38b2f004e3f5201dc00901f2428c01590891bc22cbc6f486190f9e3642015c02b04c20064016402b806601140154033803234ca015cd45192a00ac004401d80120aac00e803b001a001c3be875904f207c4021810b000202e401940438032000201dc2ab003a033464a401d8556007400480030f9e39740218f6500760422021c00900061f3c72e803b00863efc7e08a951f750076155803b0f9e00740258555188d012e0848008803b1f3c00e8979008f01ac7244043826202f405480be803b1f3c0588e491cbe021c00e403b801a1f3c01d80b1188d00ee0018c96806f04ac004c067009600dc0238009008600ec63b8093022a039c3c98497185a1f4c15381b90b99012e004805b0075011e00480430076011c02d8082808f31f4004c003001602b400480b3008e010c26d90ab0f3600ec2428d27022e348a023c03b038e00240678f371e9625f47a94043800631d400180ad1a4900fe08981b68077000c01d8f1f0042349201dc03b18e2000c01d80291d4a00340038d210172010c027403b807600fc05b8d22807f00dc00d80b120ee33ca01dc0c5006f000c005402980060644005402787aa03ca012c0510eb10066001800b004e009400c8029015a32bc64280370036016465680db01aa129414a8c32806f321464a89ad024632b401d8c3280530094056803f006e02c40148c54806f009426d80df004a00fc01380ad006e011c0148a81150a030c623404780360624628403789b6011c00d8036808f136c06d84f70052041c4bc89a0807f009401380ad19222a2c547812d188a010c0878c8313f2030a013c0ad004a00646448cc11986329c3078029189900960018019015a321c6528cb30006002c65b81070006111c0058cb901fa00a41628979189630d42908069197a325c05e80950dc608ea00fc003010e002a007c003001e002a00cc0190006011c00580b9002e043c006801f190e30d464b8069020e32e200fc0030016003400b801d8006002c00e8c911942038c0838cd2803b000c033801d001603dc0599035003e048c4d68c2f187a0b14082401f800642ac0058c83020e027200ec00318fe30b4638812318e9006600180b90032006c00540198006002c00b800d186e330c659812319310046005801b09c9003e023810e8007006402e80190022007c00e800f000600943e5805501ee43ac08880151a96)) (q (ReplayFast.packedGroup 4 0x5400b8005015e028200ac003001a002c00d80d50262298c0db802306fa20da009c0210006004c00a8c1b181a307460a80391849006600180090036306c60c8c0f0242305200bc2cd0c9a1e02002c0030036168c2d080048027000c033800d00161df400f8017173e1f34491400d8026003400c401d8dd60022009c0030016004c3be875905ba0b1c2ff4013805a3054006c2b10026000c202800a80030aac00e8025001a000406b8003022a306c2518c0c804b03141554017810e2eb4156877c801b003400381c7002e009401a4017801a001c01281c7001a00c45d680770092000c16381b701560f9c1c485a309c6025a000c0c5000225e4013802b002e1ddc01780370076038c629402f8fa6071c06287770056002400b8109181d00ae0228009004e00ac1108777005e00cc06c8a32806703dc07c90cd214600cc58589811f2d00ce72a811f1cad00be0048f731ef603dc81a80ed03e228cc4d68f7880571bc402f8049018a0b1c0db81c71829009e0018027018a34da013c07d0eee00dc0018009002e39ec0298e8101c21bd402b401d855600740138979006600bc0158777008d00ce00b80330077071c35e80068067005c0178009005600ec0328ca2804f009c017c003192e02b46a34027855600740138009005600bc0568c9b0076) (q (ReplayFast.packedGroup 3 0x19c00180090016001c0ce801b000a241c2ff8211004207c40078059001a41dc0648045036e42a411080a30712193c076809704a61d3c26a903b07ae2f5c00e8060800f000c005801b000e000c005803d00821df401080030016001402c8018801f000c002800b00361d1c2658a33054e01b404840058006002c00680050de2007c009801b01a6003c00a80110006321c64280b11889007e0018009002a002c0028011008a1f3c0598d371a6a25d467a40158012000c0058005003600dc0108377008a1f3c029806519fe341c0708d048027000c00581c7175a00fa008c00300210016001800d0016006c0098131010e) (ReplayFast.packedGroup 1 0xa400080030016001c53180050fba0a8c43c800f0eb2006c4838017001a0304050817b015d001e001800b000e0f640648510800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34293 : (runProg 6 (evenMask 217) (s34293,get4 s34293 0) p34293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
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
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u83 Z2605 83) 113) 115)
  have u119 := (R u115 (R u113 (R u83 Z2614 83) 113) 115)
  have u123 := (R u115 (R u113 (R u83 Z2616 83) 113) 115)
  have good : Claims4 f s34293 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7826,(R u65 Z20 65)⟩,⟨(R u70 Z1124 70),Z5731,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6692 u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2780,Z7277,Z2780,Z2780⟩⟩,⟨⟨Z340,Z4806,Z340,Z340⟩,⟨Z1316,(R Z5969 u4 4),Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6828 u4 4),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3107,(R Z7472 u123 123),Z3107,Z3107⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5097,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1480,(R Z6228 u123 123),Z1480,Z1480⟩,⟨(R u112 Z2279 112),(R (R Z7078 u7 7) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R (R Z7562 u119 119) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5416,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),(R Z6480 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7168 u7 7) u119 119) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3616,Z7713,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z180,Z3860,(R Z7850 u119 119),Z180⟩,⟨Z1148,Z5767,Z1148,Z1148⟩,⟨Z1951,(R (R (R Z6744 u4 4) u7 7) u119 119),Z1951,Z1951⟩,⟨Z2841,Z7399,Z2841,Z2841⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4904,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1350,(R (R Z6008 u4 4) u116 116),Z1350,Z1350⟩,⟨Z2144,(R (R Z6846 u4 4) u123 123),Z2144,Z2144⟩,⟨Z3147,(R Z7488 u123 123),Z3147,Z3147⟩⟩,⟨⟨Z622,Z5145,Z622,Z622⟩,⟨Z1505,Z6320,Z1505,Z1505⟩,⟨Z2315,(R Z7108 u7 7),Z2315,Z2315⟩,⟨Z3436,(R Z7646 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z923,Z5529,Z923,Z923⟩,⟨(R u96 Z1649 96),(R Z6517 u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z7201,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3661,(R Z7729 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3879,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1212 32),Z5830,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u35 Z1978 35),(R Z6779 u4 4),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7430 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4935,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u83 Z1397 83),(R Z6126 u7 7),(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2177,(R (R (R Z6870 u4 4) u116 116) u119 119),Z2177,Z2177⟩,⟨Z3189,(R Z7518 u119 119),Z3189,Z3189⟩⟩,⟨⟨Z658,Z5203,Z658,Z658⟩,⟨(R u32 Z1522 32),(R Z6342 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,(R (R Z7126 u7 7) u123 123),Z2342,Z2342⟩,⟨Z3491,Z7670,Z3491,Z3491⟩⟩,⟨⟨(R Z1015 u4 4),Z5586,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1753,(R Z6608 u116 116),Z1753,Z1753⟩,⟨Z2646,Z7233,Z2646,Z2646⟩,⟨Z3708,Z7753,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4757,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1254,Z5867,Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R Z6799 u4 4),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z7448,Z3018,Z3018⟩⟩,⟨⟨Z505,Z5056,Z505,Z505⟩,⟨(R u96 Z1445 96),(R Z6159 u7 7),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2228 75),(R Z7045 u7 7),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3264,(R Z7544 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z703,Z5303,Z703,Z703⟩,⟨(R u96 Z1560 96),(R Z6396 u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z7151 u7 7),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3543,(R Z7687 u123 123),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5701,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1844 u4 4),(R Z6639 u119 119),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2700 49),Z7252,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3773,(R Z7801 u123 123),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3842,Z7831,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1128,Z5743,Z1128,Z1128⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6704 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7281 u116 116) u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z349 u67 67),Z4850,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1335,(R Z5981 u4 4),Z1335,Z1335⟩,⟨Z2113,(R (R Z6833 u4 4) u116 116),Z2113,Z2113⟩,⟨Z3114,(R Z7476 u116 116),Z3114,Z3114⟩⟩,⟨⟨Z565,Z5114,Z565,Z565⟩,⟨Z1485,Z6301,Z1485,Z1485⟩,⟨(R u112 Z2286 112),(R Z7083 u7 7),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3392,(R Z7566 u123 123),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5454,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),(R Z6488 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),(R (R Z7172 u7 7) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3620,Z7717,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,⟨(R u83 Z1175 83),Z5783,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1956,(R Z6749 u4 4),Z1956,Z1956⟩,⟨Z2865,Z7404,Z2865,Z2865⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4913,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1354,(R (R Z6024 u4 4) u123 123),Z1354,Z1354⟩,⟨Z2159,(R Z6858 u4 4),Z2159,Z2159⟩,⟨(R Z3155 u117 117),Z7505,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5164,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1509,Z6324,Z1509,Z1509⟩,⟨Z2327,(R Z7113 u7 7),Z2327,Z2327⟩,⟨Z3446,(R Z7650 u123 123),Z3446,Z3446⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5541,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z6532,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z7208,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3668,Z7741,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1219 32),Z5834,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1991,(R Z6785 u4 4),Z1991,Z1991⟩,⟨Z2984,Z7434,Z2984,Z2984⟩⟩,⟨⟨Z486,Z5001,Z486,Z486⟩,⟨(R u32 Z1414 32),(R Z6137 u7 7),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2181,(R (R Z6876 u4 4) u123 123),Z2181,Z2181⟩,⟨Z3206,Z7524,Z3206,Z3206⟩⟩,⟨⟨Z666,Z5242,Z666,Z666⟩,⟨(R u32 Z1532 32),Z6348,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2346,(R (R Z7131 u7 7) u116 116),Z2346,Z2346⟩,⟨Z3510,(R (R Z7674 u116 116) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u83 Z1021 83),Z5624,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6621 u123 123),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7237,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3741,(R Z7761 u123 123),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z4768,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6803 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7452,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z509,Z5064,Z509,Z509⟩,⟨(R u96 Z1452 96),(R Z6168 u7 7),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),(R (R Z7049 u7 7) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7548 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5309,Z724,Z724⟩,⟨(R u32 Z1574 32),Z6453,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R Z7155 u7 7),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3560,(R Z7693 u119 119),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5708,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1866 u99 99),(R (R Z6660 u116 116) u119 119),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2744,Z7256,Z2744,Z2744⟩,⟨Z3810,(R (R Z7806 u116 116) u123 123),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3850,(R (R Z7837 u116 116) u119 119),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1133 70),Z5747,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6734 u4 4) u7 7),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2796,(R Z7285 u123 123),Z2796,Z2796⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z4857,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨Z1339,(R Z5990 u4 4),Z1339,Z1339⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z6837 u4 4) u123 123),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3121,Z7480,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z593 75),Z5125,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1490,Z6308,Z1490,Z1490⟩,⟨Z2300,(R Z7088 u7 7),Z2300,Z2300⟩,⟨Z3397,(R Z7637 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨(R u32 Z1636 32),Z6494,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z7192,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3637,(R (R Z7721 u116 116) u123 123),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3870,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u83 Z1186 83),Z5801,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u70 Z1960 70),(R Z6754 u4 4),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7409 u123 123),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4922,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1360,(R Z6110 u7 7),Z1360,Z1360⟩,⟨Z2166,(R Z6862 u4 4),Z2166,Z2166⟩,⟨Z3163,Z7509,Z3163,Z3163⟩⟩,⟨⟨Z647,Z5181,Z647,Z647⟩,⟨Z1513,Z6332,Z1513,Z1513⟩,⟨Z2334,(R Z7117 u7 7),Z2334,Z2334⟩,⟨Z3454,Z7662,Z3454,Z3454⟩⟩,⟨⟨(R u115 (R u83 Z969 83) 115),Z5565,(R u115 (R u83 Z969 83) 115),(R u115 (R u83 Z969 83) 115)⟩,⟨(R u96 Z1657 96),(R Z6548 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7212,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3677,Z7745,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4738,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u96 Z1235 96),Z5849,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2024 u99 99) u119 119),(R (R Z6789 u4 4) u119 119),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7439,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z495,Z5015,Z495,Z495⟩,⟨(R u32 Z1424 32),(R (R Z6146 u7 7) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2185,(R (R Z6880 u4 4) u119 119),Z2185,Z2185⟩,⟨Z3211,Z7528,Z3211,Z3211⟩⟩,⟨⟨Z670,Z5261,Z670,Z670⟩,⟨(R u96 Z1546 96),Z6370,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z7135 u7 7) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3521,Z7679,Z3521,Z3521⟩⟩,⟨⟨(R Z1041 u116 116),Z5659,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u35 (R u3 Z1772 3) 35),Z6626,(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u49 Z2686 49),(R Z7242 u116 116),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3761,(R Z7765 u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 Z295 70),Z4773,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z5930 u116 116),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R Z6819 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3061,(R Z7464 u119 119),Z3061,Z3061⟩⟩,⟨⟨(R u75 Z541 75),Z5069,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1466,Z6205,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R Z7068 u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7552 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u75 Z761 75),Z5372,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1578 32),Z6465,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7159 u7 7) u116 116) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3572,Z7705,Z3572,Z3572⟩⟩,⟨⟨Z1095,Z5715,Z1095,Z1095⟩,⟨(R Z1870 u116 116),(R Z6672 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2754,(R Z7268 u119 119),Z2754,Z2754⟩,⟨Z3816,Z7811,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3856,(R Z7845 u119 119),(R u65 Z70 65)⟩,⟨Z1139,Z5751,Z1139,Z1139⟩,⟨Z1930,(R (R Z6740 u4 4) u7 7),Z1930,Z1930⟩,⟨(R Z2809 u51 51),(R Z7289 u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z385,Z4896,Z385,Z385⟩,⟨Z1343,(R Z6002 u4 4),Z1343,Z1343⟩,⟨Z2138,(R (R Z6842 u4 4) u116 116),Z2138,Z2138⟩,⟨(R Z3130 u57 57),(R (R Z7484 u119 119) u123 123),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u75 Z601 75),Z5139,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1501,Z6312,Z1501,Z1501⟩,⟨Z2307,(R Z7092 u7 7),Z2307,Z2307⟩,⟨Z3418,(R Z7641 u123 123),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5497,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z6503,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),Z7197,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3644,(R Z7725 u123 123),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1201,Z5816,Z1201,Z1201⟩,⟨Z1967,(R Z6759 u4 4),Z1967,Z1967⟩,⟨Z2958,Z7426,Z2958,Z2958⟩⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨(R (R Z1385 u11 11) u19 19),(R Z6114 u7 7),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2170,(R Z6866 u4 4),Z2170,Z2170⟩,⟨Z3180,Z7514,Z3180,Z3180⟩⟩,⟨⟨Z652,Z5185,Z652,Z652⟩,⟨Z1517,(R Z6336 u119 119),Z1517,Z1517⟩,⟨Z2338,(R (R Z7122 u7 7) u116 116),Z2338,Z2338⟩,⟨Z3464,Z7666,Z3464,Z3464⟩⟩,⟨⟨Z989,Z5576,Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6566,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z7228,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3701,Z7749,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4745,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R Z6794 u4 4),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),Z7443,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z500,Z5045,Z500,Z500⟩,⟨(R u32 Z1431 32),(R (R Z6153 u7 7) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2197 35),(R Z7039 u7 7),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3229,(R Z7540 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z694,Z5266,Z694,Z694⟩,⟨(R u96 Z1556 96),Z6381,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z7147 u7 7),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3528,(R (R Z7683 u119 119) u123 123),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5681,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1818,(R Z6632 u116 116),Z1818,Z1818⟩,⟨(R u49 Z2693 49),(R Z7246 u123 123),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3765,(R Z7797 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u70 Z299 70),Z4778,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1307,(R (R Z5958 u4 4) u7 7),Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R Z6824 u4 4),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3094,(R Z7468 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z550 75),Z5082,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1474,(R Z6220 u119 119),Z1474,Z1474⟩,⟨(R u112 Z2269 112),(R Z7074 u7 7),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3326,Z7558,Z3326,Z3326⟩⟩,⟨⟨(R u75 Z768 75),Z5404,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1582 32),(R Z6472 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z7163 u7 7) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3589,Z7709,Z3589,Z3589⟩⟩,⟨⟨(R Z1116 u6 6),Z5724,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1879,(R Z6684 u123 123),Z1879,Z1879⟩,⟨(R Z2759 u50 50),(R Z7272 u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3823,(R (R Z7819 u116 116) u119 119),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7827 u119 119),(R u65 Z21 65)⟩,⟨Z1125,Z5732,Z1125,Z1125⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6696 u119 119) u123 123),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7278 u116 116),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z346,Z4827,Z346,Z346⟩,⟨Z1317,(R Z5970 u4 4),Z1317,Z1317⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6829 u4 4),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,Z7473,Z3108,Z3108⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5100,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1481,Z6230,Z1481,Z1481⟩,⟨(R u112 Z2280 112),(R Z7079 u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R Z7563 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5417,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),Z6481,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),(R (R Z7169 u7 7) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3617,(R Z7714 u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z181,Z3861,(R (R Z7851 u119 119) u123 123),Z181⟩,⟨Z1152,Z5775,Z1152,Z1152⟩,⟨Z1953,(R (R Z6745 u4 4) u7 7),Z1953,Z1953⟩,⟨Z2852,Z7400,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z437 65),Z4910,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R Z6012 u4 4),Z1351,Z1351⟩,⟨Z2145,(R Z6847 u4 4),Z2145,Z2145⟩,⟨(R (R Z3152 u117 117) u121 121),Z7501,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z628,Z5146,Z628,Z628⟩,⟨Z1506,Z6321,Z1506,Z1506⟩,⟨Z2318,(R Z7110 u7 7),Z2318,Z2318⟩,⟨Z3437,Z7647,Z3437,Z3437⟩⟩,⟨⟨Z926,Z5537,Z926,Z926⟩,⟨(R u96 Z1650 96),(R Z6520 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z7203,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3663,(R Z7730 u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5831,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1980,(R Z6781 u4 4),Z1980,Z1980⟩,⟨(R (R Z2968 u50 50) u57 57),Z7431,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z482 u9 9),Z4980,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u75 Z1398 75),(R Z6128 u7 7),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2178,(R (R (R Z6872 u4 4) u116 116) u123 123),Z2178,Z2178⟩,⟨Z3190,(R Z7520 u123 123),Z3190,Z3190⟩⟩,⟨⟨Z660,Z5211,Z660,Z660⟩,⟨(R u32 Z1523 32),(R Z6343 u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,(R Z7127 u7 7),Z2343,Z2343⟩,⟨Z3493,(R Z7671 u123 123),Z3493,Z3493⟩⟩,⟨⟨(R u83 Z1016 83),Z5597,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1756,Z6612,Z1756,Z1756⟩,⟨Z2647,(R Z7234 u119 119),Z2647,Z2647⟩,⟨Z3710,(R (R Z7755 u116 116) u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4761,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1255,Z5868,Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R (R Z6800 u4 4) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7449 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z506,Z5058,Z506,Z506⟩,⟨(R u96 Z1446 96),(R Z6160 u7 7),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z7046 u7 7),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7545,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u70 Z706 70),Z5304,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1561 96),Z6449,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R Z7152 u7 7) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3553,Z7689,Z3553,Z3553⟩⟩,⟨⟨Z1070,Z5704,Z1070,Z1070⟩,⟨Z1857,(R Z6640 u119 119),Z1857,Z1857⟩,⟨Z2734,(R Z7253 u119 119),Z2734,Z2734⟩,⟨Z3774,Z7802,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3847,(R Z7832 u123 123),(R u65 Z63 65)⟩,⟨(R u70 Z1129 70),Z5744,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z1919 u97 97),(R Z6712 u123 123),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2786 u114 114),(R Z7282 u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z351 u67 67),Z4852,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1336,(R Z5985 u4 4),Z1336,Z1336⟩,⟨Z2116,(R Z6834 u4 4),Z2116,Z2116⟩,⟨Z3115,(R (R Z7477 u116 116) u123 123),Z3115,Z3115⟩⟩,⟨⟨(R Z588 u11 11),Z5116,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1486,Z6302,Z1486,Z1486⟩,⟨(R u112 Z2287 112),(R Z7084 u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3393,Z7633,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5455,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z6489,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2433 112),Z7188,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3632,(R Z7718 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1177,Z5785,Z1177,Z1177⟩,⟨(R u70 Z1957 70),(R Z6750 u4 4),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2866,(R Z7405 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4915,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1355,(R Z6102 u7 7),Z1355,Z1355⟩,⟨Z2162,(R (R Z6859 u4 4) u119 119),Z2162,Z2162⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7506 u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5167,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1510,(R Z6326 u116 116),Z1510,Z1510⟩,⟨Z2329,(R (R Z7114 u7 7) u119 119),Z2329,Z2329⟩,⟨Z3447,Z7651,Z3447,Z3447⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5543,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z6538,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R Z7209 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3670,(R Z7742 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4734,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z5836,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2001 u7 7),(R Z6786 u4 4),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2985,Z7436,Z2985,Z2985⟩⟩,⟨⟨Z489,Z5002,Z489,Z489⟩,⟨(R u32 Z1418 32),(R Z6140 u7 7),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2182,(R Z6877 u4 4),Z2182,Z2182⟩,⟨Z3207,(R Z7525 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z667,Z5258,Z667,Z667⟩,⟨(R u32 Z1533 32),Z6353,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2347,(R Z7132 u7 7),Z2347,Z2347⟩,⟨Z3512,(R (R Z7676 u116 116) u123 123),Z3512,Z3512⟩⟩,⟨⟨(R u83 Z1023 83),Z5649,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6622 u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7238,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3756,Z7762,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z4769,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1281,Z5872,Z1281,Z1281⟩,⟨(R u112 Z2061 112),(R (R Z6804 u4 4) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,Z7461,Z3052,Z3052⟩⟩,⟨⟨Z510,Z5066,Z510,Z510⟩,⟨(R u96 Z1456 96),Z6174,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R Z7050 u7 7),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7549,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z747 u11 11),Z5312,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1575 32),Z6461,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z7156 u7 7) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3561,Z7694,Z3561,Z3561⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5712,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6664 u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2748,Z7265,Z2748,Z2748⟩,⟨Z3811,(R Z7808 u119 119),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3852,(R (R Z7839 u116 116) u119 119),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1134,Z5748,Z1134,Z1134⟩,⟨Z1924,(R (R Z6736 u4 4) u7 7),Z1924,Z1924⟩,⟨Z2797,Z7286,Z2797,Z2797⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z4858,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨Z1340,(R Z5992 u4 4),Z1340,Z1340⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6838 u4 4),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3125,(R Z7481 u123 123),Z3125,Z3125⟩⟩,⟨⟨(R u75 Z595 75),Z5126,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1497,Z6309,Z1497,Z1497⟩,⟨Z2301,(R (R Z7089 u7 7) u116 116),Z2301,Z2301⟩,⟨Z3399,Z7638,Z3399,Z3399⟩⟩,⟨⟨Z894,Z5480,Z894,Z894⟩,⟨(R u32 Z1642 32),Z6495,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),Z7194,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3639,(R Z7722 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3871,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1188,Z5810,Z1188,Z1188⟩,⟨Z1962,(R Z6756 u4 4),Z1962,Z1962⟩,⟨(R (R Z2891 u116 116) u119 119),Z7410,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z452 65),Z4923,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R Z6111 u7 7),Z1364,Z1364⟩,⟨Z2167,(R (R Z6863 u4 4) u116 116),Z2167,Z2167⟩,⟨Z3167,(R Z7510 u123 123),Z3167,Z3167⟩⟩,⟨⟨Z648,Z5182,Z648,Z648⟩,⟨Z1514,(R Z6333 u119 119),Z1514,Z1514⟩,⟨Z2335,(R Z7118 u7 7),Z2335,Z2335⟩,⟨Z3455,(R Z7663 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u115 (R u83 Z971 83) 115),Z5566,(R u115 (R u83 Z971 83) 115),(R u115 (R u83 Z971 83) 115)⟩,⟨(R u96 Z1658 96),Z6552,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z7213 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3684,(R Z7746 u123 123),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4740,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1236 96),Z5852,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u99 99),(R Z6790 u4 4),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7440 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z497,Z5016,Z497,Z497⟩,⟨(R u32 Z1425 32),(R (R Z6148 u7 7) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2188,(R (R Z6881 u4 4) u123 123),Z2188,Z2188⟩,⟨Z3222,(R Z7529 u123 123),Z3222,Z3222⟩⟩,⟨⟨Z671,Z5263,Z671,Z671⟩,⟨(R u96 Z1547 96),Z6373,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z7136 u7 7),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3522,(R Z7680 u123 123),Z3522,Z3522⟩⟩,⟨⟨Z1042,Z5660,Z1042,Z1042⟩,⟨(R u35 (R u3 Z1774 3) 35),Z6628,(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u49 Z2687 49),Z7243,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3762,(R Z7766 u123 123),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u70 Z296 70),Z4774,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5934,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2070 112),(R Z6821 u4 4),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3074,Z7465,Z3074,Z3074⟩⟩,⟨⟨(R u75 Z542 75),Z5070,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1471,(R Z6210 u116 116),Z1471,Z1471⟩,⟨(R u48 Z2259 48),(R Z7070 u7 7),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,(R (R Z7553 u116 116) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u75 Z763 75),Z5381,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1579 32),Z6468,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R Z7160 u7 7) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3575,(R Z7706 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z1099,Z5716,Z1099,Z1099⟩,⟨Z1871,(R Z6676 u119 119),Z1871,Z1871⟩,⟨(R Z2755 u50 50),Z7269,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3817,(R Z7812 u119 119),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3857,(R Z7846 u123 123),(R u65 Z71 65)⟩,⟨(R u70 Z1140 70),Z5752,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1932,(R (R Z6741 u4 4) u7 7),Z1932,Z1932⟩,⟨(R Z2810 u51 51),(R Z7290 u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u70 Z391 70),Z4897,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1347,(R Z6003 u4 4),Z1347,Z1347⟩,⟨Z2139,(R Z6843 u4 4),Z2139,Z2139⟩,⟨(R Z3131 u57 57),(R Z7485 u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z617,Z5141,Z617,Z617⟩,⟨Z1502,Z6317,Z1502,Z1502⟩,⟨Z2312,(R (R Z7093 u7 7) u123 123),Z2312,Z2312⟩,⟨Z3420,Z7642,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5505,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z6504,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),(R Z7198 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3649,Z7726,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3876,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1203 32),Z5824,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u70 Z1969 70),(R (R Z6760 u4 4) u119 119),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2959,Z7427,Z2959,Z2959⟩⟩,⟨⟨Z475,Z4928,Z475,Z475⟩,⟨(R u83 Z1388 83),(R Z6116 u7 7),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2171,(R (R Z6867 u4 4) u123 123),Z2171,Z2171⟩,⟨Z3181,Z7515,Z3181,Z3181⟩⟩,⟨⟨Z653,Z5186,Z653,Z653⟩,⟨Z1518,Z6338,Z1518,Z1518⟩,⟨Z2339,(R Z7123 u7 7),Z2339,Z2339⟩,⟨Z3465,(R Z7667 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z1002,Z5580,Z1002,Z1002⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6568,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7230,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3703,(R Z7750 u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4746,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u96 Z1244 96),Z5861,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R Z6795 u4 4),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,Z7445,Z3005,Z3005⟩⟩,⟨⟨Z501,Z5046,Z501,Z501⟩,⟨(R u32 Z1432 32),(R (R Z6155 u7 7) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u35 Z2203 35),(R Z7041 u7 7),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3235,Z7541,Z3235,Z3235⟩⟩,⟨⟨(R Z695 u6 6),Z5267,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1557 96),Z6384,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R (R Z7148 u7 7) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3531,(R Z7684 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R Z1064 u17 17),Z5692,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u35 Z1821 35),Z6633,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 Z2694 49),Z7247,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3767,Z7798,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z328,Z4779,Z328,Z328⟩,⟨Z1309,(R (R Z5959 u4 4) u7 7),Z1309,Z1309⟩,⟨Z2083,(R (R Z6825 u4 4) u119 119),Z2083,Z2083⟩,⟨(R Z3101 u123 123),Z7469,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u75 Z551 75),Z5083,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1475,Z6222,Z1475,Z1475⟩,⟨(R u112 Z2273 112),(R Z7075 u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,(R Z7559 u123 123),Z3328,Z3328⟩⟩,⟨⟨(R u75 Z769 75),Z5406,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1599 96),Z6473,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z7165 u7 7) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,(R Z7710 u123 123),Z3613,Z3613⟩⟩,⟨⟨(R Z1119 u6 6),Z5727,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1892 u33 33),Z6686,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2774,Z7273,Z2774,Z2774⟩,⟨Z3824,(R Z7823 u119 119),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R (R Z7828 u119 119) u123 123),(R u65 Z28 65)⟩,⟨Z1126,Z5739,Z1126,Z1126⟩,⟨Z1899,(R Z6698 u119 119),Z1899,Z1899⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7279 u116 116) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4833,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1327,(R Z5971 u4 4),Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6831 u4 4),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7474 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5109,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1483,Z6293,Z1483,Z1483⟩,⟨(R u112 Z2281 112),(R (R Z7080 u7 7) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R Z7564 u123 123),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5432,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),Z6484,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),(R (R Z7170 u7 7) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3618,Z7715,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z182,Z3862,Z182,Z182⟩,⟨Z1163,Z5777,Z1163,Z1163⟩,⟨(R u70 Z1954 70),(R (R (R Z6746 u4 4) u7 7) u123 123),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2853,Z7401,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z4911,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R (R Z6014 u4 4) u119 119),Z1352,Z1352⟩,⟨Z2146,(R Z6856 u4 4),Z2146,Z2146⟩,⟨(R (R Z3153 u117 117) u121 121),Z7502,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z634,Z5147,Z634,Z634⟩,⟨Z1507,Z6322,Z1507,Z1507⟩,⟨Z2319,(R Z7111 u7 7),Z2319,Z2319⟩,⟨Z3439,(R Z7648 u119 119),Z3439,Z3439⟩⟩,⟨⟨(R Z930 u81 81),Z5538,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1651 96),Z6524,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z7205,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3665,Z7731,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1216 32),Z5832,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u35 Z1988 35),(R Z6782 u4 4),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7432 u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4981,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u83 (R u75 Z1400 75) 83),(R Z6129 u7 7),(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨Z2179,(R (R Z6874 u4 4) u119 119),Z2179,Z2179⟩,⟨Z3192,Z7521,Z3192,Z3192⟩⟩,⟨⟨Z663,Z5217,Z663,Z663⟩,⟨(R u32 Z1530 32),(R Z6344 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2344,(R Z7129 u7 7),Z2344,Z2344⟩,⟨Z3495,Z7672,Z3495,Z3495⟩⟩,⟨⟨(R u83 Z1017 83),Z5606,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6613 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2648,Z7235,Z2648,Z2648⟩,⟨Z3733,(R Z7759 u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4762,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5869,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6801 u4 4),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7450,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z507,Z5062,Z507,Z507⟩,⟨(R u96 Z1450 96),(R (R Z6164 u7 7) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R (R Z7047 u7 7) u116 116),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7546 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u70 Z714 70),Z5305,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1572,Z6450,Z1572,Z1572⟩,⟨(R u112 Z2377 112),(R Z7153 u7 7),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3555,Z7690,Z3555,Z3555⟩⟩,⟨⟨Z1071,Z5706,Z1071,Z1071⟩,⟨Z1859,(R Z6648 u123 123),Z1859,Z1859⟩,⟨Z2742,Z7254,Z2742,Z2742⟩,⟨Z3793,(R Z7803 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3848,(R (R Z7833 u116 116) u119 119),(R u65 Z64 65)⟩,⟨Z1130,Z5745,Z1130,Z1130⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6731 u4 4) u7 7),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2789,(R Z7283 u119 119),Z2789,Z2789⟩⟩,⟨⟨(R Z352 u67 67),Z4854,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1337,(R Z5986 u4 4),Z1337,Z1337⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6835 u4 4) u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3119,(R Z7478 u116 116),Z3119,Z3119⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5117,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1488,Z6304,Z1488,Z1488⟩,⟨Z2292,(R Z7085 u7 7),Z2292,Z2292⟩,⟨Z3394,Z7635,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5459,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),Z6492,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z7190,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3633,(R (R Z7719 u116 116) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u83 Z1180 83),Z5787,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1958,(R Z6752 u4 4),Z1958,Z1958⟩,⟨Z2882,Z7406,Z2882,Z2882⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4916,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1356,(R Z6104 u7 7),Z1356,Z1356⟩,⟨Z2164,(R Z6860 u4 4),Z2164,Z2164⟩,⟨(R (R Z3157 u117 117) u121 121),Z7507,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z645,Z5172,Z645,Z645⟩,⟨Z1511,(R Z6328 u116 116),Z1511,Z1511⟩,⟨Z2332,(R Z7115 u7 7),Z2332,Z2332⟩,⟨Z3451,Z7660,Z3451,Z3451⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5547,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z6540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z7210,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3672,Z7743,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4736,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1229 96),Z5841,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R (R Z6787 u4 4) u116 116),Z2007,Z2007⟩,⟨Z2988,Z7437,Z2988,Z2988⟩⟩,⟨⟨Z491,Z5007,Z491,Z491⟩,⟨(R u32 Z1419 32),(R Z6142 u7 7),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,(R (R Z6878 u4 4) u119 119),Z2183,Z2183⟩,⟨Z3208,Z7526,Z3208,Z3208⟩⟩,⟨⟨Z668,Z5259,Z668,Z668⟩,⟨(R u32 Z1534 32),Z6357,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,(R (R Z7133 u7 7) u119 119),Z2348,Z2348⟩,⟨Z3517,(R Z7677 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z1027,Z5652,Z1027,Z1027⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6623 u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7240,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3758,(R Z7763 u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4770,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1286,Z5887,Z1286,Z1286⟩,⟨(R u112 Z2064 112),(R Z6805 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R Z7462 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z511,Z5067,Z511,Z511⟩,⟨(R u96 Z1457 96),Z6185,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R (R Z7051 u7 7) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7550 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z748 u7 7),Z5334,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1576 32),Z6463,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z7157 u7 7),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3564,(R Z7695 u123 123),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5713,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z6668 u116 116) u123 123),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2749,(R Z7266 u116 116),Z2749,Z2749⟩,⟨Z3813,Z7809,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3854,(R Z7843 u119 119),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1137 70),Z5749,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1925,(R (R Z6737 u4 4) u7 7),Z1925,Z1925⟩,⟨Z2807,(R Z7287 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4875,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨Z1341,(R Z5998 u4 4),Z1341,Z1341⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6840 u4 4),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3126 u57 57),Z7482,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u75 Z599 75),Z5137,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1498,Z6310,Z1498,Z1498⟩,⟨Z2303,(R Z7090 u7 7),Z2303,Z2303⟩,⟨Z3412,(R Z7639 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5484,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6501,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),Z7195,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3641,(R Z7723 u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3873,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u83 Z1191 83),Z5813,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u70 Z1963 70),(R Z6757 u4 4),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R Z2892 u116 116),Z7423,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨Z1373,(R Z6112 u7 7),Z1373,Z1373⟩,⟨Z2168,(R Z6864 u4 4),Z2168,Z2168⟩,⟨Z3175,Z7511,Z3175,Z3175⟩⟩,⟨⟨Z650,Z5183,Z650,Z650⟩,⟨Z1515,(R Z6334 u119 119),Z1515,Z1515⟩,⟨Z2336,(R Z7120 u7 7),Z2336,Z2336⟩,⟨Z3456,Z7664,Z3456,Z3456⟩⟩,⟨⟨(R u115 (R u83 Z980 83) 115),Z5573,(R u115 (R u83 Z980 83) 115),(R u115 (R u83 Z980 83) 115)⟩,⟨Z1712,(R Z6553 u119 119),Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z7214,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3697,Z7747,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4742,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u96 Z1238 96),Z5856,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u119 119),(R (R Z6791 u4 4) u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7441,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z498,Z5028,Z498,Z498⟩,⟨(R u32 Z1426 32),(R Z6150 u7 7),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R (R Z6883 u4 4) u123 123),Z2189,Z2189⟩,⟨Z3224,Z7530,Z3224,Z3224⟩⟩,⟨⟨Z678,Z5264,Z678,Z678⟩,⟨(R u96 Z1548 96),Z6374,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z7145 u7 7),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3524,Z7681,Z3524,Z3524⟩⟩,⟨⟨Z1044,Z5671,Z1044,Z1044⟩,⟨(R u35 (R u3 Z1783 3) 35),(R Z6629 u116 116),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨(R u49 Z2688 49),(R Z7244 u119 119),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3763,Z7767,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 Z297 70),Z4775,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z5938 u119 119),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6822 u4 4),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,(R Z7466 u123 123),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z544 75),Z5071,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1472,(R Z6212 u116 116),Z1472,Z1472⟩,⟨(R u48 Z2260 48),(R Z7071 u7 7),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3322,(R (R Z7555 u116 116) u123 123),Z3322,Z3322⟩⟩,⟨⟨Z765,Z5389,Z765,Z765⟩,⟨(R u32 Z1580 32),(R Z6469 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7161 u7 7) u116 116) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3578,Z7707,Z3578,Z3578⟩⟩,⟨⟨Z1102,Z5720,Z1102,Z1102⟩,⟨Z1873,Z6680,Z1873,Z1873⟩,⟨(R Z2756 u50 50),(R Z7270 u123 123),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3820,(R (R Z7813 u119 119) u123 123),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z3858,(R Z7848 u123 123),Z178⟩,⟨(R u70 Z1141 70),Z5760,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1948 u6 6),(R (R (R Z6742 u4 4) u7 7) u116 116),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2813 u51 51),Z7291,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u70 Z392 70),Z4900,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1348,(R Z6004 u4 4),Z1348,Z1348⟩,⟨Z2141,(R (R Z6844 u4 4) u119 119),Z2141,Z2141⟩,⟨Z3134,(R Z7486 u123 123),Z3134,Z3134⟩⟩,⟨⟨Z618,Z5143,Z618,Z618⟩,⟨Z1503,Z6318,Z1503,Z1503⟩,⟨Z2313,(R Z7094 u7 7),Z2313,Z2313⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩,⟨⟨Z920,Z5508,Z920,Z920⟩,⟨(R u96 Z1647 96),Z6506,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z7199,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3654,(R Z7727 u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3877,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1206 32),Z5825,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1971,(R Z6761 u4 4),Z1971,Z1971⟩,⟨Z2962,(R Z7428 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z478,Z4931,Z478,Z478⟩,⟨(R u75 Z1389 75),(R Z6121 u7 7),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2172,(R Z6868 u4 4),Z2172,Z2172⟩,⟨Z3182,(R Z7516 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z654,Z5189,Z654,Z654⟩,⟨(R u32 Z1520 32),Z6340,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,(R (R Z7124 u7 7) u119 119),Z2340,Z2340⟩,⟨Z3488,Z7668,Z3488,Z3488⟩⟩,⟨⟨Z1004,Z5583,Z1004,Z1004⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6604,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7231,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3704,Z7751,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4747,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u96 Z1245 96),Z5862,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R Z6796 u4 4),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,Z7446,Z3006,Z3006⟩⟩,⟨⟨Z503,Z5050,Z503,Z503⟩,⟨(R u96 Z1440 96),(R (R Z6156 u7 7) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 Z2206 35),(R Z7042 u7 7),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨(R Z3260 u123 123),(R Z7542 u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z697 u6 6),Z5280,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1558 96),(R Z6388 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z7149 u7 7),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3536,(R Z7685 u123 123),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5694,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u35 Z1824 35),Z6636,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2698 49),Z7249,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3769,(R Z7799 u119 119),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z334,Z4780,Z334,Z334⟩,⟨Z1312,(R (R Z5960 u4 4) u7 7),Z1312,Z1312⟩,⟨Z2084,(R Z6826 u4 4),Z2084,Z2084⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7470 u119 119),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R u75 Z557 75),Z5091,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1477,Z6224,Z1477,Z1477⟩,⟨(R u112 Z2274 112),(R (R Z7076 u7 7) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,Z7560,Z3331,Z3331⟩⟩,⟨⟨Z774,Z5407,Z774,Z774⟩,⟨(R u96 Z1600 96),Z6476,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R Z7166 u7 7),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3614,Z7711,Z3614,Z3614⟩⟩,⟨⟨(R Z1121 u6 6),Z5728,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6688,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2775,(R Z7274 u119 119),Z2775,Z2775⟩,⟨Z3827,Z7824,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3832,(R Z7829 u119 119),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u70 Z1127 70),Z5742,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1906,(R Z6700 u119 119),Z1906,Z1906⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7280 u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z4848,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1333,(R Z5974 u4 4),Z1333,Z1333⟩,⟨Z2110,(R Z6832 u4 4),Z2110,Z2110⟩,⟨Z3113,(R (R Z7475 u116 116) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5111,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1484,Z6294,Z1484,Z1484⟩,⟨(R u112 Z2285 112),(R Z7081 u7 7),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,Z7565,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5453,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6485 u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),(R Z7171 u7 7),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3619,(R Z7716 u123 123),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z183,Z3863,Z183,Z183⟩,⟨(R (R Z1173 u7 7) u19 19),Z5778,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨Z1955,(R (R Z6747 u4 4) u7 7),Z1955,Z1955⟩,⟨Z2864,Z7403,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z441 65),Z4912,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R Z6020 u4 4),Z1353,Z1353⟩,⟨Z2156,(R (R Z6857 u4 4) u116 116),Z2156,Z2156⟩,⟨(R Z3154 u121 121),Z7504,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5160,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1508,Z6323,Z1508,Z1508⟩,⟨Z2326,(R (R Z7112 u7 7) u116 116),Z2326,Z2326⟩,⟨Z3445,Z7649,Z3445,Z3445⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5540,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),(R Z6528 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z7207,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3666,(R Z7732 u123 123),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5833,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u35 Z1989 35),(R Z6783 u4 4),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7433,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4989,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u83 (R u75 Z1403 75) 83),(R Z6130 u7 7),(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2180,(R Z6875 u4 4),Z2180,Z2180⟩,⟨Z3193,Z7523,Z3193,Z3193⟩⟩,⟨⟨Z665,Z5224,Z665,Z665⟩,⟨(R u32 Z1531 32),Z6346,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,(R Z7130 u7 7),Z2345,Z2345⟩,⟨Z3496,(R Z7673 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u83 Z1018 83),Z5610,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R Z1760 u97 97),(R Z6616 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7236 u123 123),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3735,Z7760,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4763,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R (R Z6802 u4 4) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7451 u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z508,Z5063,Z508,Z508⟩,⟨(R u96 Z1451 96),(R Z6166 u7 7),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),(R Z7048 u7 7),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7547,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z720,Z5306,Z720,Z720⟩,⟨(R u32 Z1573 32),Z6452,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7154 u7 7) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3559,Z7692,Z3559,Z3559⟩⟩,⟨⟨Z1076,Z5707,Z1076,Z1076⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6656 u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2743,(R Z7255 u123 123),Z2743,Z2743⟩,⟨Z3794,(R (R Z7804 u116 116) u119 119),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3849,(R Z7836 u116 116),(R u65 Z65 65)⟩,⟨(R u70 Z1131 70),Z5746,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6733 u4 4) u7 7),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2795,Z7284,Z2795,Z2795⟩⟩,⟨⟨Z353,Z4855,Z353,Z353⟩,⟨Z1338,(R Z5987 u4 4),Z1338,Z1338⟩,⟨(R Z2131 u97 97),(R Z6836 u4 4),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3120,(R Z7479 u119 119),Z3120,Z3120⟩⟩,⟨⟨(R Z591 u4 4),Z5122,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1489,Z6306,Z1489,Z1489⟩,⟨Z2295,(R Z7087 u7 7),Z2295,Z2295⟩,⟨Z3395,Z7636,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5464,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z6493,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),Z7191,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3635,(R Z7720 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z187,Z3869,Z187,Z187⟩,⟨(R u83 Z1185 83),Z5788,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u70 Z1959 70),(R Z6753 u4 4),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7407 u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),Z4921,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1359,(R Z6109 u7 7),Z1359,Z1359⟩,⟨Z2165,(R (R Z6861 u4 4) u123 123),Z2165,Z2165⟩,⟨Z3158,(R Z7508 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z646,Z5173,Z646,Z646⟩,⟨Z1512,Z6330,Z1512,Z1512⟩,⟨Z2333,(R (R Z7116 u7 7) u123 123),Z2333,Z2333⟩,⟨Z3452,(R Z7661 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u83 Z967 83),Z5560,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u96 Z1656 96),Z6544,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z7211 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3675,(R Z7744 u119 119),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4737,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u96 Z1232 96),Z5842,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z6788 u4 4),Z2018,Z2018⟩,⟨Z2991,(R Z7438 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z492,Z5014,Z492,Z492⟩,⟨(R u32 Z1420 32),(R Z6144 u7 7),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2184,(R (R (R Z6879 u4 4) u119 119) u123 123),Z2184,Z2184⟩,⟨Z3210,(R Z7527 u119 119),Z3210,Z3210⟩⟩,⟨⟨Z669,Z5260,Z669,Z669⟩,⟨(R u32 Z1535 32),Z6369,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7134 u7 7),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3519,(R Z7678 u119 119),Z3519,Z3519⟩⟩,⟨⟨Z1029,Z5653,Z1029,Z1029⟩,⟨(R u35 Z1770 35),(R Z6624 u123 123),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2682 49),Z7241,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3759,(R (R Z7764 u119 119) u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z4771,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1292,Z5895,Z1292,Z1292⟩,⟨(R u112 Z2065 112),(R Z6818 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3060,Z7463,Z3060,Z3060⟩⟩,⟨⟨(R u75 Z539 75),Z5068,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1458 96),Z6190,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),(R Z7052 u7 7),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7551,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5362,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u32 Z1577 32),Z6464,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R (R Z7158 u7 7) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3566,Z7696,Z3566,Z3566⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5714,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6670 u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2750,Z7267,Z2750,Z2750⟩,⟨Z3814,(R Z7810 u123 123),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3855,(R (R Z7844 u119 119) u123 123),(R u65 Z69 65)⟩,⟨(R u70 Z1138 70),Z5750,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1927,(R (R Z6738 u4 4) u7 7),Z1927,Z1927⟩,⟨(R Z2808 u51 51),(R (R Z7288 u119 119) u123 123),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u70 Z380 70),Z4884,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1342,(R Z6001 u4 4),Z1342,Z1342⟩,⟨Z2136,(R Z6841 u4 4),Z2136,Z2136⟩,⟨(R Z3127 u57 57),(R Z7483 u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u75 Z600 75),Z5138,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1499,Z6311,Z1499,Z1499⟩,⟨Z2306,(R (R Z7091 u7 7) u119 119),Z2306,Z2306⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5488,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6502,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),(R Z7196 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3642,Z7724,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3874,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1198 u119 119),Z5815,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u70 Z1966 70),(R (R Z6758 u4 4) u116 116),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2946,Z7424,Z2946,Z2946⟩⟩,⟨⟨Z471,Z4926,Z471,Z471⟩,⟨(R (R Z1381 u11 11) u19 19),(R Z6113 u7 7),(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨Z2169,(R (R Z6865 u4 4) u119 119),Z2169,Z2169⟩,⟨Z3179,Z7512,Z3179,Z3179⟩⟩,⟨⟨Z651,Z5184,Z651,Z651⟩,⟨Z1516,(R Z6335 u119 119),Z1516,Z1516⟩,⟨Z2337,(R Z7121 u7 7),Z2337,Z2337⟩,⟨Z3460,(R Z7665 u123 123),Z3460,Z3460⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5574,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1723,(R Z6564 u123 123),Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z7227,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3699,(R Z7748 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4743,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u96 Z1241 96),Z5857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6792 u4 4),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7442 u123 123),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z499,Z5036,Z499,Z499⟩,⟨(R u32 Z1430 32),(R Z6152 u7 7),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2192,(R Z7038 u7 7),Z2192,Z2192⟩,⟨Z3228,Z7539,Z3228,Z3228⟩⟩,⟨⟨(R Z693 u6 6),Z5265,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1549 96),(R Z6380 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R (R Z7146 u7 7) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3525,(R Z7682 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z1051,Z5679,Z1051,Z1051⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),(R Z6630 u116 116),(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u49 Z2692 49),Z7245,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3764,(R Z7768 u123 123),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u70 Z298 70),Z4777,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z5957 u4 4) u7 7),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2074 112),(R (R Z6823 u4 4) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3078,Z7467,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z548 75),Z5072,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1473,(R Z6217 u119 119),Z1473,Z1473⟩,⟨(R u48 Z2261 48),(R Z7072 u7 7),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3324,(R Z7557 u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u75 Z767 75),Z5397,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1581 32),(R Z6470 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R Z7162 u7 7) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3579,(R Z7708 u119 119),Z3579,Z3579⟩⟩,⟨⟨Z1104,Z5723,Z1104,Z1104⟩,⟨Z1874,(R Z6682 u123 123),Z1874,Z1874⟩,⟨(R Z2757 u50 50),Z7271,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3821,(R Z7814 u119 119),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨Z179,Z3859,(R (R Z7849 u119 119) u123 123),Z179⟩,⟨Z1143,Z5764,Z1143,Z1143⟩,⟨(R Z1950 u6 6),(R (R Z6743 u4 4) u7 7),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2840,(R Z7292 u123 123),Z2840,Z2840⟩⟩,⟨⟨Z404,Z4903,Z404,Z404⟩,⟨Z1349,(R (R Z6006 u4 4) u116 116),Z1349,Z1349⟩,⟨Z2142,(R Z6845 u4 4),Z2142,Z2142⟩,⟨Z3141,Z7487,Z3141,Z3141⟩⟩,⟨⟨Z621,Z5144,Z621,Z621⟩,⟨Z1504,Z6319,Z1504,Z1504⟩,⟨Z2314,(R Z7107 u7 7),Z2314,Z2314⟩,⟨Z3434,Z7645,Z3434,Z3434⟩⟩,⟨⟨Z921,Z5526,Z921,Z921⟩,⟨(R u96 Z1648 96),(R Z6512 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z7200 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3656,(R (R Z7728 u119 119) u123 123),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3878,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1210 32),Z5827,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,(R (R Z6762 u4 4) u123 123),Z1977,Z1977⟩,⟨Z2965,Z7429,Z2965,Z2965⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4932,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u83 (R u75 Z1394 75) 83),(R Z6124 u7 7),(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z2176,(R (R Z6869 u4 4) u116 116),Z2176,Z2176⟩,⟨Z3184,Z7517,Z3184,Z3184⟩⟩,⟨⟨Z656,Z5192,Z656,Z656⟩,⟨(R u32 Z1521 32),(R Z6341 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,(R Z7125 u7 7),Z2341,Z2341⟩,⟨Z3489,(R Z7669 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5585,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1749,(R Z6606 u116 116),Z1749,Z1749⟩,⟨Z2645,(R Z7232 u116 116),Z2645,Z2645⟩,⟨Z3706,(R Z7752 u123 123),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4751,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u96 Z1247 96),Z5865,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R Z6798 u4 4),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z7447 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z504,Z5053,Z504,Z504⟩,⟨(R u96 Z1444 96),(R Z6157 u7 7),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2219 75),(R Z7043 u7 7),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3262 u119 119) u123 123),Z7543,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u70 Z702 70),Z5293,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u96 Z1559 96),Z6392,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R (R Z7150 u7 7) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3540,Z7686,Z3540,Z3540⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5697,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u35 Z1826 35),(R Z6637 u119 119),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 Z2699 49),Z7250,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3771,Z7800,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z335,Z4802,Z335,Z335⟩,⟨Z1315,(R Z5962 u4 4),Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6827 u4 4) u123 123),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3105,Z7471,Z3105,Z3105⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5096,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1479,(R Z6226 u123 123),Z1479,Z1479⟩,⟨(R u112 Z2275 112),(R Z7077 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R Z7561 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z777,Z5414,Z777,Z777⟩,⟨(R u96 Z1601 96),(R Z6477 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),(R (R Z7167 u7 7) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3615,(R Z7712 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z1122,Z5730,Z1122,Z1122⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6689 u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2776,Z7275,Z2776,Z2776⟩,⟨Z3828,(R Z7825 u123 123),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34293 ok34293)
