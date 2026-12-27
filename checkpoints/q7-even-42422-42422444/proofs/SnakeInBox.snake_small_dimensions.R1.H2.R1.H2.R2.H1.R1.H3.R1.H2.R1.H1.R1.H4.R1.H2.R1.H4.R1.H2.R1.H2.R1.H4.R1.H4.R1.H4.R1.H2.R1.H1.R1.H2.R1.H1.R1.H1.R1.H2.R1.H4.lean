import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s13822 : Store4 := (node (node (node (node (node (lf 1204363) (lf 516157) (lf 139104127393965) (lf 9298140883638609985564)) (node (lf 828750302635278472) (lf 1695823) (lf 69827243499579) (lf 88520753512470)) (node (lf 1053944579064422538) (lf 8120901717) (lf 3211559) (lf 11006967912)) (node (lf 12282290327) (lf 761945) (lf 981891931754414110) (lf 1107993271882137642))) (node (node (lf 774704907479523466) (lf 1614019) (lf 16443662547) (lf 7600878300367170224158)) (node (lf 34636696870927) (lf 5436416017) (lf 114852675792889672658288700) (lf 1062938032812687382)) (node (lf 8707709976289488486564) (lf 52232909840411) (lf 3506497) (lf 90169483788302)) (node (lf 12416622745) (lf 1925349) (lf 7600770210677578252312) (lf 1107996566927294538))) (node (node (lf 1187857) (lf 117661570228418) (lf 139104664461525) (lf 8855392005370522796062)) (node (lf 99517413531813) (lf 8929206032956583854226) (lf 1153061709118423230) (lf 141298385141798)) (node (lf 3288702993) (lf 6241869853) (lf 3440993) (lf 13154238490)) (node (lf 4094124077) (lf 974959) (lf 8855148809891132719132) (lf 4094124077))) (node (node (lf 5704491033) (lf 8043708269824413548682) (lf 136905775308983) (lf 8043618184630142189620)) (node (lf 101716168335525) (lf 65426780905495) (lf 3326223) (lf 1107996569813041226)) (node (lf 133053390700724) (lf 6376087583) (lf 3187075) (lf 134151425392744)) (node (lf 4228341807) (lf 1941613) (lf 7379535384781250838556) (lf 4228341807)))) (node (node (node (lf 110512261243017) (lf 499761) (lf 8523751535) (lf 8043537107742221467678)) (node (lf 50029859676187) (lf 61028197523471) (lf 139105067032763) (lf 10805674094)) (node (lf 97318390292645) (lf 14564384969) (lf 3260715) (lf 13154451560)) (node (lf 135801968320663) (lf 1056849) (lf 8043483056850111528976) (lf 115461875155026))) (node (node (lf 918828892453732493) (lf 117111747322053) (lf 2023667) (lf 7822257243650597011486)) (node (lf 855771900802154638) (lf 16174948559) (lf 139104664527037) (lf 91270269943834)) (node (lf 61026049810447) (lf 121510733439179) (lf 3195211) (lf 1107993270003089422)) (node (lf 1531963) (lf 133056612303042) (lf 6198817663272125448220) (lf 1531963))) (node (node (lf 79724190736521) (lf 110514274869385) (lf 9298276040563618513076) (lf 9150566932148176764958)) (node (lf 125355869667493) (lf 134704738771155) (lf 1056889) (lf 93469293740074)) (node (lf 11879702697) (lf 8389369885) (lf 3539297) (lf 91270471860262)) (node (lf 8389107765) (lf 974887) (lf 6862945485923151052828) (lf 8389107765))) (node (node (lf 47830836387863) (lf 1679437) (lf 1144050661371822262) (lf 8043735281518988918842)) (node (lf 97318121808009) (lf 122609976631495) (lf 3457297) (lf 17247879272)) (node (lf 12416622757) (lf 14967070927) (lf 3416479) (lf 909834888009039910)) (node (lf 8523341871) (lf 1639371844329504812) (lf 8043618171436002656284) (lf 8523341871)))) (node (node (node (lf 109962438312073) (lf 1564849) (lf 62129856946281) (lf 6862972508620426952734)) (node (lf 1270064576834289691) (lf 113813078204559) (lf 9372081034555501002938) (lf 747686058359308302)) (node (lf 97318390243469) (lf 16711885013) (lf 3522861) (lf 135249057988712)) (node (lf 3825541145) (lf 1826977) (lf 8855220860888101011472) (lf 137452107808872))) (node (node (lf 43433863553039) (lf 1026937276696404162) (lf 2007157) (lf 9150422816960100646942)) (node (lf 1318945) (lf 16174948553) (lf 9445872510601273245884) (lf 765703206922960934)) (node (lf 105015105904807) (lf 138003407855819) (lf 3490125) (lf 747680008897871894)) (node (lf 67623924883483) (lf 16443547845) (lf 6715326497336932417564) (lf 67623924883483))) (node (node (lf 7674566190327676371080) (lf 972891882211819656) (lf 2023543) (lf 8043618180232095678508)) (node (lf 1324087980348211239) (lf 9003002018649834406084) (lf 2105593) (lf 13154656366)) (node (lf 16174686381) (lf 14832853149) (lf 3482023) (lf 135253084897398)) (node (lf 12685107381) (lf 7584161833) (lf 9297933718055750565916) (lf 12685107381))) (node (node (lf 118209782161559) (lf 121509793849541) (lf 113643749955258445145505848) (lf 9298140900131284402234)) (node (lf 1400875) (lf 118211661586583) (lf 3375385) (lf 1126029660020228204)) (node (lf 16443154597) (lf 17114587351) (lf 3383707) (lf 891803992664358950)) (node (lf 12819325087) (lf 139104127639725) (lf 9371783744745506291740) (lf 12819325087)))) (node (node (node (lf 11476787339) (lf 1548449) (lf 140753663525072) (lf 8855220868584682405918)) (node (lf 120958896832669) (lf 999913480378728590) (lf 2072701) (lf 765700457405693974)) (node (lf 130304812884133) (lf 1794139) (lf 3375425) (lf 1107976777194455078)) (node (lf 12416639145) (lf 1777873) (lf 5829873772398985314328) (lf 1107994367903989830))) (node (node (lf 96216999387275) (lf 118211393167559) (lf 134706483601589) (lf 8043699237328807100446)) (node (lf 1319071) (lf 185823505596499) (lf 115457138711704186097745982) (lf 945847192018108454)) (node (lf 792729753094504590) (lf 1126020867820241098) (lf 3342675) (lf 1107967979624972310)) (node (lf 16845889723) (lf 909417) (lf 7600770212876601507868) (lf 16845889723))) (node (node (lf 14161207443) (lf 181424653697099) (lf 140204444672243) (lf 7896134300734210031662)) (node (lf 12215238823) (lf 1098999269653364932) (lf 3482023) (lf 945866983227408458)) (node (lf 12550856885) (lf 16980353229) (lf 3424633) (lf 111061681160266)) (node (lf 12685058221) (lf 16846250187) (lf 6862999529118679597084) (lf 12685058221))) (node (node (lf 963870386017198226) (lf 121509793800333) (lf 1153058410180837560) (lf 11007172744)) (node (lf 163831125229611) (lf 9076798002144061571222) (lf 3244315) (lf 11007000712)) (node (lf 11437512784544570728470) (lf 17114587295) (lf 878288799225069596) (lf 91266847932454)) (node (lf 17114325175) (lf 139104396091565) (lf 8043735265026314502172) (lf 17114325175))))) (node (node (node (node (lf 1597587) (lf 516153) (lf 8855504637150434525356) (lf 9371927859933582409756)) (node (lf 972878685320454294) (lf 61028197556295) (lf 140204713140467) (lf 93469294034986)) (node (lf 1417261) (lf 5973385241) (lf 3424553) (lf 11006967918)) (node (lf 16577388711) (lf 761937) (lf 981891933633462330) (lf 108864805339206))) (node (node (lf 918820095555379338) (lf 1630403) (lf 2007283) (lf 8043600158137004769310)) (node (lf 52228882915343) (lf 7583965201) (lf 114852675792889672121417788) (lf 88520753266710)) (node (lf 8707709976289488486540) (lf 50033349713947) (lf 3522881) (lf 90169483837454)) (node (lf 16711622837) (lf 1990885) (lf 8043492068447412797464) (lf 135247849963624))) (node (node (lf 10035389090458612408334) (lf 1646665) (lf 139104664461493) (lf 9150539910550412492830)) (node (lf 125905692598437) (lf 8929206034056095482002) (lf 1153061708849987774) (lf 1107976778603741222)) (node (lf 3288670225) (lf 8389369941) (lf 3473761) (lf 135253084520474)) (node (lf 4094124061) (lf 909383) (lf 9150296715071022415900) (lf 4094124061))) (node (node (lf 5704687641) (lf 8634004080183119200394) (lf 140204310421719) (lf 8043618185729653817398)) (node (lf 92919941079177) (lf 119311441748167) (lf 3375377) (lf 1126010968322555978)) (node (lf 133053122248850) (lf 8523604055) (lf 3219847) (lf 135250937036904)) (node (lf 4228341791) (lf 68727060930637) (lf 7527109337371195686940) (lf 4228341791)))) (node (node (node (lf 92369178460297) (lf 96718788214909369626001440) (lf 69826572574799) (lf 6862963501421172195358)) (node (lf 50031738724379) (lf 114912858300615) (lf 140204578791611) (lf 137449759146106)) (node (lf 103915460059301) (lf 16711885015) (lf 3309867) (lf 13154451566)) (node (lf 9076653869361651826838) (lf 106390194915959185433296928) (lf 6862900443329807499280) (lf 13154238568))) (node (node (lf 1171471) (lf 8412670172896167502018) (lf 16846315731) (lf 7896044219945569435678)) (node (lf 999887088878010510) (lf 14027448465) (lf 9445872513900345131196) (lf 10805379098)) (node (lf 61026049777679) (lf 138003542139091) (lf 3244363) (lf 90170020659222)) (node (lf 33539064422427) (lf 16443613413) (lf 6346391615862070296604) (lf 33539064422427))) (node (node (lf 114908697059465) (lf 114912455614601) (lf 9298276040563618382004) (lf 9298140884738121613342)) (node (lf 125356406538405) (lf 121510330785989) (lf 1056881) (lf 1062942981353209898)) (node (lf 11879702673) (lf 14832853205) (lf 3178861) (lf 93469495066666)) (node (lf 4094009373) (lf 581671) (lf 8043537106642709839900) (lf 4094009373))) (node (node (lf 47832447000599) (lf 12249124504285802504266) (lf 1117028513516011702) (lf 8043744288718243676218)) (node (lf 828759099802173604) (lf 135804653068499) (lf 3490065) (lf 135250735710312)) (node (lf 16443187381) (lf 17114587355) (lf 3506557) (lf 107763280445478)) (node (lf 8523341855) (lf 132507057873101) (lf 8855274910680699322396) (lf 8523341855)))) (node (node (node (lf 9597722763) (lf 1564833) (lf 111225898279995991998988336) (lf 7600842271570151194654)) (node (lf 1286173) (lf 122609439662223) (lf 9372081034554964132026) (lf 891801246435426318)) (node (lf 130304007577765) (lf 14564368537) (lf 3359031) (lf 135249057988718)) (node (lf 8120639529) (lf 1810649) (lf 8043618164838932889616) (lf 135253084520558))) (node (node (lf 43433863667727) (lf 1026937276964839618) (lf 68727597867093) (lf 9297996769550045495326)) (node (lf 270367) (lf 14027399313) (lf 69827243729007) (lf 1157518573862993958)) (node (lf 96218744414351) (lf 9224371956933029675210) (lf 3539277) (lf 107762206703638)) (node (lf 11585104751533025091626) (lf 16443547813) (lf 6862900449926877265948) (lf 11585104751533025091626))) (node (node (lf 7674638256168252850316) (lf 972891882211803272) (lf 8523817079) (lf 9298140892434703007788)) (node (lf 100617059377319) (lf 990910679573217476) (lf 2105585) (lf 137452108128378)) (node (lf 11879653521) (lf 14832804045) (lf 3506545) (lf 108862657855558)) (node (lf 12685107373) (lf 66528037642313) (lf 6862972507520915324956) (lf 12685107373))) (node (node (lf 118209782210711) (lf 130305886871749) (lf 113643749955257345633878072) (lf 9371927876426256826426)) (node (lf 32438747504683) (lf 135804653068487) (lf 3424537) (lf 135250735710318)) (node (lf 1098981675520925860) (lf 14967038111) (lf 3408255) (lf 891803993067012134)) (node (lf 17114325179) (lf 139104396091621) (lf 8043681221830785957916) (lf 17114325179)))) (node (node (node (lf 13624270987) (lf 1515681) (lf 140753663295664) (lf 6862999530218191224862)) (node (lf 17044242358287) (lf 999913480378695822) (lf 68727329366109) (lf 909815645481811990)) (node (lf 130303739076749) (lf 51133398212635) (lf 3408193) (lf 13154484328)) (node (lf 12416639129) (lf 1777825) (lf 6862891440528599253016) (lf 1107994367904038982))) (node (node (lf 113811198828687) (lf 963883583378350274) (lf 139104933028053) (lf 7896134291938117009438)) (node (lf 1319069) (lf 120410953392339) (lf 115457138711701987074490430) (lf 91270270484518)) (node (lf 855780697969082510) (lf 6241869909) (lf 3318163) (lf 11006705690)) (node (lf 16845856939) (lf 974953) (lf 7822131141761518780444) (lf 16845856939))) (node (node (lf 1728659) (lf 181425459003467) (lf 136905775538359) (lf 8043708253324154880046)) (node (lf 1384489) (lf 1098999269854716100) (lf 3514795) (lf 111061479784522)) (node (lf 12282405011) (lf 6376087639) (lf 3449251) (lf 115459727622226)) (node (lf 16980091061) (lf 16846250155) (lf 8043591149838238384156) (lf 16980091061))) (node (node (lf 963870386419859607) (lf 130305886822541) (lf 2056315) (lf 93469294002218)) (node (lf 102816082665643) (lf 9076798002144061472918) (lf 3277083) (lf 13154484360)) (node (lf 12416639143) (lf 778333) (lf 878304192388087836) (lf 1107976775717945382)) (node (lf 12819226783) (lf 132507057627309) (lf 8043744272225569259548) (lf 12819226783))))) (node (node (node (node (lf 13020315786) (lf 516145) (lf 9298240007368015970476) (lf 6862945487022662680606)) (node (lf 972878685320454280) (lf 43435743043599) (lf 140204713140459) (lf 111061480079434)) (node (lf 11068532865974057410602) (lf 8120901657) (lf 3162411) (lf 91268592762918)) (node (lf 16577388695) (lf 1056857) (lf 5829873768000938803216) (lf 111063828594762))) (node (node (lf 918828891648401546) (lf 1663171) (lf 16846348531) (lf 7527109338470707314718)) (node (lf 52231030431771) (lf 14027448525) (lf 114852675792886373586534460) (lf 1107974029086474262)) (node (lf 1433647) (lf 67626072694811) (lf 3547567) (lf 107761669832718)) (node (lf 12416524441) (lf 1876163) (lf 7600842268271616311320) (lf 12416524441))) (node (node (lf 10035389090458612408334) (lf 114912455614661) (lf 139104664330421) (lf 8043744273325080887326)) (node (lf 125906229502117) (lf 7852433491) (lf 1056895) (lf 891806195512819754)) (node (lf 7583703057) (lf 6241820701) (lf 3490145) (lf 107763280936998)) (node (lf 8389107771) (lf 909351) (lf 9297870667660967264284) (lf 8389107771))) (node (node (lf 1237015) (lf 8634058123378647646346) (lf 140204310192311) (lf 8043681238323460374586)) (node (lf 97318121824393) (lf 135804250415315) (lf 3408145) (lf 1108000967859552338)) (node (lf 133053390684306) (lf 8523603999) (lf 3375485) (lf 134151425392750)) (node (lf 8523341883) (lf 68727060930605) (lf 7600896313666168111132) (lf 8523341883)))) (node (node (node (lf 109961364504713) (lf 1564861) (lf 69826572574767) (lf 7822194193255813709854)) (node (lf 50031738740763) (lf 114912858267791) (lf 9372081034555501134042) (lf 725162012908371982)) (node (lf 95119232770189) (lf 14564384921) (lf 3326251) (lf 135253084668022)) (node (lf 3825655833) (lf 1827037) (lf 8043492064049366286352) (lf 134153572876392))) (node (node (lf 25840603766799) (lf 954875284611965122) (lf 2056435) (lf 8043618172535514284062)) (node (lf 999903581619609742) (lf 14027432137) (lf 9445872513900345000124) (lf 10805428250)) (node (lf 97318524510375) (lf 122610245066955) (lf 3293515) (lf 90170020708374)) (node (lf 67624059232283) (lf 15906676933) (lf 6420178592157042720796) (lf 67624059232283))) (node (node (lf 97316510998665) (lf 114912455598217) (lf 9298262528114529304756) (lf 9371927861033094037534)) (node (lf 125356406571173) (lf 134705007206611) (lf 2105599) (lf 93469293789226)) (node (lf 16174686383) (lf 14832853197) (lf 3285391) (lf 13154680936)) (node (lf 8389107757) (lf 8121098345) (lf 6862963500321660567580) (lf 8389107757))) (node (node (lf 1252047977422454807) (lf 1495254456089575501) (lf 1144050111280234678) (lf 8855419042361449857082)) (node (lf 828759099802173576) (lf 122609976631447) (lf 3522833) (lf 141303753916520)) (node (lf 12685058213) (lf 14967070879) (lf 3539325) (lf 107763280494630)) (node (lf 12819325111) (lf 132507057873069) (lf 9150422815860589019164) (lf 12819325111)))) (node (node (node (lf 11476770955) (lf 1548473) (lf 111225898279995991730552880) (lf 7822203200455068467230)) (node (lf 4093878299) (lf 999913480378728646) (lf 9298289549712696230074) (lf 88520216346638)) (node (lf 130304007577741) (lf 16711885001) (lf 3359035) (lf 13154680972)) (node (lf 8120639513) (lf 1810641) (lf 7896134284241535614992) (lf 1126035159927177334))) (node (node (lf 1216014782356914191) (lf 1630279) (lf 68727597867061) (lf 9371783745845017919518)) (node (lf 270361) (lf 1728595) (lf 115457138711704186634747966) (lf 891803996489564198)) (node (lf 7010555477762724118670) (lf 999920078253867210) (lf 3195219) (lf 107762206752790)) (node (lf 16845873339) (lf 15369543845) (lf 7379409283991684235292) (lf 16845873339))) (node (node (lf 7674638256168252850312) (lf 1663051) (lf 69827109511255) (lf 7600878309163263246382)) (node (lf 11678318759) (lf 1098999269854716114) (lf 3350935) (lf 909835987185123398)) (node (lf 16174686377) (lf 16980353237) (lf 3539313) (lf 108862657904710)) (node (lf 12685107357) (lf 66528037642281) (lf 7600842270470639566876) (lf 12685107357))) (node (node (lf 819742003801809042) (lf 112713566560397) (lf 9445854497302812229816) (lf 137449759055994)) (node (lf 163830319906859) (lf 135804116066455) (lf 3473689) (lf 141303753916526)) (node (lf 1499191) (lf 17114587343) (lf 3506559) (lf 909818391173873702)) (node (lf 12819292335) (lf 132507057823917) (lf 8043699236229295472668) (lf 12819292335)))) (node (node (node (lf 13624500363) (lf 1450145) (lf 1153054011597390000) (lf 8043591150937750011934)) (node (lf 34636696870935) (lf 5436465169) (lf 114852675792889672658419804) (lf 88520753217558)) (node (lf 130304812884109) (lf 67626206978075) (lf 3440961) (lf 135249326424174)) (node (lf 16711622839) (lf 1712289) (lf 8043483061248158040088) (lf 111058057232458))) (node (node (lf 783713206245908618) (lf 113263121064130) (lf 139104933028021) (lf 8043708244528061857822)) (node (lf 1319065) (lf 8929206034056162730178) (lf 1153061709118619838) (lf 141298385092646)) (node (lf 855780697969049742) (lf 6241869901) (lf 3375457) (lf 11006754842)) (node (lf 1126004373065261226) (lf 860231) (lf 7895918118056491204636) (lf 1126004373065261226))) (node (node (lf 237593) (lf 181425459019851) (lf 140204444672215) (lf 9150512897748741242926)) (node (lf 1333122668064800809) (lf 1761367) (lf 3547567) (lf 1062960573539254346)) (node (lf 16308953269) (lf 6376087631) (lf 3506553) (lf 115459727671378)) (node (lf 16980091053) (lf 15772246187) (lf 6863008536317934354460) (lf 16980091053))) (node (node (lf 963870386419851410) (lf 8707854109071898132676) (lf 69827377979483) (lf 10805641326)) (node (lf 1053937981860438154) (lf 5973401685) (lf 3326235) (lf 90169484050446)) (node (lf 135802102669479) (lf 778329) (lf 981891931620196380) (lf 1107976775717994534)) (node (lf 17114325167) (lf 139104127590605) (lf 8855419025868775440412) (lf 17114325167))))) (node (node (node (node (lf 110512261177481) (lf 499769) (lf 9298240007367613317292) (lf 7822176178857304195102)) (node (lf 32437673631771) (lf 61028197556239) (lf 140204713140411) (lf 10805674088)) (node (lf 1351139265865973805) (lf 14564384981) (lf 3195179) (lf 91268592812070)) (node (lf 135802505322663) (lf 729121) (lf 6862891436130552741904) (lf 115461875105874))) (node (node (lf 918828892453707914) (lf 1728707) (lf 16577880275) (lf 7600896314765679738910)) (node (lf 86441664369572614550765582) (lf 14027448521) (lf 139105067245805) (lf 1125988427595989014)) (node (lf 25841409253391) (lf 67626072629275) (lf 3211591) (lf 107761669881870)) (node (lf 16711622825) (lf 1990891) (lf 8043618169236979400728) (lf 16711622825))) (node (node (lf 1225023082331373585) (lf 119310502125765) (lf 9298276040563618513108) (lf 8855419026968287068190)) (node (lf 98967590600869) (lf 119311307530437) (lf 1056893) (lf 909820594022334506)) (node (lf 11879702701) (lf 8389369933) (lf 3514795) (lf 91270471811110)) (node (lf 4094074909) (lf 974919) (lf 9371657643955939688476) (lf 4094074909))) (node (node (lf 30238650343447) (lf 8634058124478159274122) (lf 1144050661371822294) (lf 8043699252721969889338)) (node (lf 101716168335497) (lf 135804250415303) (lf 3440913) (lf 10805428328)) (node (lf 133053390700690) (lf 14967070935) (lf 3391869) (lf 135250937036910)) (node (lf 4228309023) (lf 68726792233005) (lf 7822257242551085383708) (lf 4228309023)))) (node (node (node (lf 109962438246537) (lf 1564857) (lf 69826438094895) (lf 8043555122140730982430)) (node (lf 1270064574955225115) (lf 122609439695047) (lf 9372081034555501134010) (lf 90170759168014)) (node (lf 130303739125925) (lf 14564368585) (lf 3506477) (lf 9127706728)) (node (lf 3825639449) (lf 1827033) (lf 8043564121643404345360) (lf 135253084520552))) (node (node (lf 43432789811215) (lf 1026932878649893058) (lf 1990867) (lf 8855274911780210950174)) (node (lf 8191210140627843072142) (lf 14027432081) (lf 9445872513899808129212) (lf 13154680993)) (node (lf 97318524477583) (lf 138003676356819) (lf 3342667) (lf 747680008495218710)) (node (lf 34638576050203) (lf 15906676901) (lf 6641539521041959993372) (lf 34638576050203))) (node (node (lf 114908697043081) (lf 972891882211819716) (lf 9298276040562678857908) (lf 8043618178033072422952)) (node (lf 1368103) (lf 134704470319301) (lf 2105597) (lf 13154656360)) (node (lf 11879686313) (lf 16980353243) (lf 3457393) (lf 13154680942)) (node (lf 8389107741) (lf 7584161865) (lf 8043555121041219354652) (lf 8389107741))) (node (node (lf 1252047979033116695) (lf 114912724082885) (lf 113643749955258445950812216) (lf 9150566947541339553850)) (node (lf 828759099802157192) (lf 135804116164807) (lf 3211543) (lf 137449758998632)) (node (lf 16443220149) (lf 14967038159) (lf 3359103) (lf 1107993271613702182)) (node (lf 12819325103) (lf 139104127639757) (lf 9297996768450533867548) (lf 12819325103)))) (node (node (node (lf 13624254603) (lf 1548465) (lf 111225898279994892218925104) (lf 8043564129339985739806)) (node (lf 6241361947) (lf 8191291231262545068174) (lf 9372076526007534436538) (lf 88520216395790)) (node (lf 103915460010125) (lf 14564270233) (lf 3350935) (lf 91268861198374)) (node (lf 12416639157) (lf 1810593) (lf 8043708236831480463376) (lf 108859033976902))) (node (node (lf 1216014783430770703) (lf 1468220762757857351) (lf 139104664576213) (lf 7822320294045380313118)) (node (lf 270353) (lf 185823505580115) (lf 115457138711704186634616894) (lf 909818394999078950)) (node (lf 855780697969082534) (lf 1126021967399051466) (lf 3227987) (lf 1107967979624923158)) (node (lf 138001394393259) (lf 1099008066820014244) (lf 7526983236581629083676) (lf 138001394393259))) (node (node (lf 1237139) (lf 50033081294923) (lf 69827109511223) (lf 9371765740242601426990)) (node (lf 12215189671) (lf 1098997070630109380) (lf 3449251) (lf 108862456578118)) (node (lf 8855234388183685070992) (lf 14832803997) (lf 3252619) (lf 111061681111114)) (node (lf 16980091067) (lf 16846266603) (lf 8043564128240474112028) (lf 16980091067))) (node (node (lf 963857191877664914) (lf 114912724033677) (lf 1153058410315055288) (lf 88520216608782)) (node (lf 163831125213227) (lf 8191327264458147414166) (lf 3195163) (lf 137449758998638)) (node (lf 65424633159703) (lf 14966972575) (lf 3539327) (lf 909818391576526886)) (node (lf 12819292319) (lf 139104396091597) (lf 8043708243428550230044) (lf 12819292319)))) (node (node (node (lf 112709673787531) (lf 9445588753034933305504) (lf 16846332147) (lf 6863008537417445982238)) (node (lf 52228882915351) (lf 5436448785) (lf 114852675792889672658419772) (lf 141297311350806)) (node (lf 6936768500368374268044) (lf 52232909905947) (lf 3473729) (lf 909817294212382734)) (node (lf 12416622761) (lf 9445732885817342951584) (lf 6862900447727854010392) (lf 1107996566927245386))) (node (node (lf 927828394321764490) (lf 117661167575234) (lf 136905641074869) (lf 8043735266125826129950)) (node (lf 1319057) (lf 8929188018558074372242) (lf 9445881521099733975230) (lf 91270270533670)) (node (lf 855780147877691534) (lf 8389369947) (lf 3408225) (lf 13154189338)) (node (lf 4094124085) (lf 860199) (lf 8043492070646436053020) (lf 4094124085))) (node (node (lf 3557007385) (lf 8634058124478226456770) (lf 140204444672183) (lf 9371873826633658515502)) (node (lf 97318121824421) (lf 47834326425623) (lf 3211535) (lf 111061479833674)) (node (lf 12550856851) (lf 8523604059) (lf 3539321) (lf 11006754920)) (node (lf 4228341815) (lf 1126029664986939562) (lf 8043600157037493141532) (lf 4228341815))) (node (node (lf 10330573028833030774806) (lf 8707854109071898132620) (lf 69827377979451) (lf 135250735857782)) (node (lf 1053944578930204810) (lf 5973401625) (lf 3490079) (lf 111061681373258)) (node (lf 12819292327) (lf 778321) (lf 878304192522305566) (lf 107763548880938)) (node (lf 17114325151) (lf 139104127590573) (lf 9150566931048665137180) (lf 17114325151))))))
set_option maxRecDepth 524288 in
private def p13822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x204636a83cb0d6d0536154814d0835203e1588418901b0dcc055480b885a0592404c17102c1201e2168162900b006c1ec82649007067423c4801861611da15dc30705760be23efc1d903a61f3417c438787020e141c3847f03ca1f7a3ffc1a708f11ff617a82408ff709ec11747f9869a0d4c16047db82fa035a2c8c5910fb51f262c887c8855b1644156439f8b220e7a10fc591043d1fde3f9864a8c7302242f7460f81c6035a305c4250f5517d62fa8639010e199a2d5c5ab0c1e022c30547f5836203e23f9c671010e18023f8c2f1058514f60c0807489ef135c29e406f8136024427b806e8fdf007407f47ed824200823f5c10d01911fa622884b48f7f0304090453b8a7609623d9c0e301911bb61d583a88d7b1efc12c45918b221ecc35e415f82be0012374c05b05851b061d783a88a43159c29046bd8d821af437446c187720efc36045918b220f041dc86ec8d7b0f1435e47e781c60352029c19d08ed0146029805102a600423f2c34b066d07ee0fd80ac801300240d280848fc70c3c183823a8d3f056c063469d8d3e1a7410f47e1883e1f5a3efc4a10fbb159c28d454181c205ec06b40f78a8203da3edc1d9028e087a3e7c497091e0d3c3e740ed849203b2329c42d02da194a0a8c15108391f66154823c8a6314c424f473580ae1cd23ebc17102c51efe3df852e8ad30f042b447d587761e5a3e9c495091e07e41b547d1892e12340eb84b08f9f076c25847cd80b605923e5c249047d1f26195832f073d1f1e24a84b1041a130a3e2c3c907761daa3e1c2cf04651f0621582c28f5b1eb415b47bf89aa03d2249c2490a891246122823c874f124c1d3849089ff13fc10547bd824e03d237ac0e3018d194e0da81648c9b0abc02a463589060ea22c7c0df01a909e613c82328ad30eec3af456185ba156e14082408a930c8c11e823f05020b7412e87ad0571151e124822c8a8710b402b818102cd150608180cc8a4b088c25c451787ce15d225cc41f0ac10ae619182b8896f101c29f440f881e163a118c221046109fe263827e88e713242394471899211c225ac4c5096d127e26284b888df131425a4417899211ba05bc4c7093d011e05b8046816b132c20b407f816a01fa250c4c70941129626384a4893b131c24e44a3898e128a209c4cb08251446292851089ff151c27f44fd8a2e13f21c5c549071514fe2a1838a8a7b15041c545218a7e0e2a28fc53d0715082e290820a899b147c10540b384421e92022c0b70089029e05980a686d713341b544cf899e1ef22acc0bf0f7d148e113864c8a33074c2ac44d3844218d2021c0b700851346265856880a302fc0284055817e0152117c221045d014e05f805284c7089413140af817202ba20dc4d3083510662698418845b08841164233844208ca15fc227057d0af611382bc84570884115423f844608fa11ec22304790b0611382c08587089c161425f844a097a133c22504cd021605e8084810702f40414261844a0982132c22504c912c626784b088f3134423c44c3899a130a23bc4d108ed11d62688474815b02e405644c1899a130225fc4cd097d12f626684bc895f133c25744ad899e12b2255c4cf095501c605e80708a07156c28144db84160e2c26d852284231464105413f8416149429140498026012401241398272084409f41938032064a30cc13301b1164637483bb0de9138628b84e08b1f102c2c8802f0c3100ce328847f0ca500c6018858d0066163a018c02f0062185a21bc43708820ea21b5c36b09850ab6156834d073d105626584148f7f0acc02947bd888a0d542564673899e068c21e84748ab303ec2ac464d8852016c161427f839e128a038c071033609fa31ac3ad046509fe1868082846308b411883ad04fd064e099810081bb064c06e427584ea005c01144eb8a8e13aa021c1450546010a301c2f100ed17c61118249045d171e31a86030be202342e346358c9a18d404486728f77088c1d445518aa2105a326c08b010e19323dcc24900191ede00c80048f6b0ed411847b389a213340c187b28a3b082c03f851d09e7156c27945718a3a082a2a7c4f30ab6139a289c5710a2513a61c584f30ab6150226cc4d909d113b61d980ca89bb1374276444f80b60012203c4d90a9d101620383a10809112e22783a308951ece21484688ba3005c0024569828a0a8c20b45678ad2159a2b7c2f104810d5e2668375073d07360e681c5038217420e6c5cd039a17ba04cc0bb06ae02622b1c0d3027915660a38122883b134c20e451b8a36082a2a2c221046114c62b1820a815702e405544db89ba152226bc4d70ab10f9e26d8545071509b60e6834707ce041c136850f0a8e14c22b1c5190aaf15c42b744f789ee13be2b184ee89f3155c27c47b1802a0012359c1b9085a05fc0b046b1837205fc216816688070f5c2014081817a02022a6c3d70751142635886b3043d13ee27d854d0a11142e12c850b01ed1ebe21683a8815302e40f880a88f5b14ac29b47ab87b60ea228ac5710a2908ee111823a8977131425d45518416153c2a8851e8f53005408680208ac30ecc1d4454b88520ea2120c2230481141628285610a95143609380f889ab1354286453b8a1603e2296c09b012200dc27b84df8ac6137a295c5570a55142e285853b0a591e9e02d81668f4b004c00245278ac6149a280c5630a01) (q (ReplayFast.packedGroup 6 0x188c1f285c681bb02e40bc8087017e16340e184bb016202ec0d986090286080c2e388410c8e132c151836303be188c1f2864907aa011c273850301b90d8e0c88143041613ac02342038976064405f80b9010e16340a181c301620e7410e84c503ca082c275804705460f8a0d9c0b902f2021c05f858d097600cc05880bb04320e5c24d81b3040606340ca818f0c46192430e88410c8e0a8c1f285c708be1144230864506c612d42ba83e709fe11be21e84b088bf0e6c10d847687cb0e44109845f098506ce0bc80870172160405d81b303c2077c0f286170c46171c069846f0722087410983e488df034c10d8219072e087425784b1090a11ba1f2c4c3098204dc21283db092906ce0bc8087017e02e42c6839d043a06cc0a283e2836705e4043849b0172070c019839b016204fc2b683e50c3a06cc32487ff086210f427f84358942192a0d9c179010e02e41f2861d097602c424d81c31082191c1088515027e15b410c8397036612c422280610c7d0f960bc805f097506ce0bc81c3010e00cc05c80bb0432087427f864b04fe128421a83e50c3a16ac060812101e206ca150c2a1008d126e05c84cb0933210432343e3883a191a0bcc4bb017608641cb81790c0212c41f18471887a10ec2ed80630bf10f8e1cb8219017605e430084af0962107c05c85bf03c615f425d839d043a17fc20e85fd07c6121423881bf0bb6110c1d44471817602fc2c48145060a06542648431016204fc2af83cd08e511be25c80ea87c702ec05f8589043a0e740bc8601097617fc0ca841d0bfa05142648397043212bc258841f017216fc0f180330162125c2e383db06ca0b440d5813f0aee0c0622984b485a31b3436484110d9505e605c80bb0b7e078c25d81c502f217fc24c8195060a0b441d384c7017602fc2c4839101620e7410e8213083a17f40a2813f0abe0c04238845109850c0605d821d073a10741e685fc85a3131c05d80bf0b1202e42df8033072202c41ce821d04261bc416884bf0b8e0d94180841d0bfa05142088530860302e405d85bf06ca131c05f8589016221042fe8145054604fc26d855f093611ca168c45100661bc426380bb017e16241cd80b901620e741cb821d083a1bbc2fe8411028a0f4c1f1813f0be617d42bb855f08de105c18085c7086217e411482d10852016c0b384650a4505e60e284c7093202e405d85bf03c602fc2c484bb00660e6c10d80b1073a08740bc83a70b8e1bc420e847708f21bbc2fe8451086210440a2846f0ae615dc2b3813f0942063c1a185db0a2710fc2fc41798722084c26181c5098e02e405d85bf03c602fc2c484bb01620e7410e845108be177c033818d083a17f40a282110a2605e2019c391042611ec26080328c7302fc05c858b028a18ba2f6c0b9017618c404485ec8b4702e405d86388b3702e405d80bd0b3602242cf45178bfe021c32444ff810e0d2432544bb817202ec05e85a3010e167217ec4c9032a0c1427b847080670e5c10c847b095e02fc05c80bb073a171c41f847d0b2613fc17e8141028a00cc0a8866c85fb02ec2f48397043211ec25786710692073c05c862d06ca07ac26280b1073a087417e813f0aee12ec22885170cd710743364517816202f42d380bf0b260e6c10d82a309b60c1423b866e85fb02e4316836503d602f42d380bf0b2613141cd821b016206340ca818f0cc619bc33088410cda0a8c23b883708a2118433484bb0cd60bf428b4841873a087420e44ff817202ec2e38397043211ec257883f08fa0e7410e841d081219b2053c067031a13fc053483f817202ec240847f0fed11f605c80bb08fa18e631c8632803b0e441ce8019003a0a6241ec197031520ee19c839e8fdb087410c80bb017e1fb23cbc3bd07861d7a1e5c3c507960efc3cb483986260212180c3010866105a41bc1a3087e11e241ac23f054e0902276c42507ae125a253c3d7083e129c24a437383da03341b984ec8dd70bbc12045a18d860efc375427d873a0e5c13e85a0906704dc01e45a1817e02ec011406b817202f42d0806b0c7500fe05f80b9007d20c605f80b9052200fa417c3cb0d2120b641683cb07861afa416c6d7078a1ad2415c3c30d25180e05c80bd00b2180a2a7c1cf0941067e0cf819701ad105608d80cc82ef1adc0bb869a86f30514151841485db0654182807f0a9e01120f8c195082d02be1bc80ae80e7016c217807302ce02a40f880ad05da20aa039c42f00b607dc03980ad10570db41614339861e0c1c11f411986720cdc1b482e90481045e1c683950531044e08c8113043d04460888117043d20a60fc837108ca130a267c1db099d209e00d829104c51f6615887d908350aa61548418904b0ed406544ab895612c41c6834f0986125a085c34f095d042607f810102160424098c131043d1ed618a83110f69208e1d38497083e12c2410c23d04820ab61b382ac903f148425042b18562106a40ec0e303b1206e1a9839e83b303240ec80ca8fdf11a4236830b08f10dd61ba84c08f830dd426141938fde064a376c3310f810ab618482ac88b70674029847908b61bb207ec0d501fa040240cc271048e0e7a3f7c0d501fb03f40f683738332053a039c1f700e60dcc05743dd87ba1fba0a7c14f03a6087a40bc0bf017a205a29ec0b9017a14f240bc0e30015205605f80b9026600f2409c42f057d) (ReplayFast.packedGroup 6 0x19b41f683f5017a169c1cd839700c219a416a842f01b9064626380bf0b2602f42d380b90c5a010c1cd821b0162064423c82fe881b00cc10c839707e212b41ff85830f5d025604a804287fb129414f852087c705141518550870f0fdc23e41b3854612dc2684179808605e42cd8033094e10c41f080b9017602842e381b3017202ec2d981eb06c20e6c10d85a308fa0cfc1c3849c82f300cc253843100860f841cd821b017202ec045808d0142171c240835f03ca05e42e281c5016e0e1e2b28557096a114423b4179817202f405d8599087610f40bc4385817202ec0218033094e02842e384bb08e220fa043c0b9017617f4043864686fb02e405d85cb010e18221bcc39d043a106a17fc04305fe19ba1a2c043017202ec3fb42ff817202ec28b42fd808602e405d86630c3e02242ee42d180660f5c24a849704070f5c1fe8634839312541d384250f81071e05f80b90c7a165c016865a8357109c17782c281bb089c1d440a18722084c260409d83060362031c28702521af2019c03300871aac1dc86ac806702ec06e809d011a02e404588410b8200cc10c8397008612c405080bb01ba027404680b901160e5c10c84b10b8a0cfc0e380bf0b0a21042e082a3028a132c0588063008f14fc26c804680c702ec05c80bd0b320bfc18285bd0406170a021c1c70176037404e808d017e02e40458585108217041518145099602f42cc8033016210c402185c5067e0714250856b07ce0c0c17f83050b7616f42e1843f040616bc2e3818f070d010e0e380bb01ba027404680bf0172022c2c288410b820a8c0a284cb0af202f42cc80b104320e5c257841f008610f422284430b8616ec1d487ab032a0c1419d848507ce171c0f2820b03560b42021c397043212bc0e380bb01ba027404680bf0172022c2c288410b82051426580bd0b3200cc058821d042616bc0df818f00c6171c41181e507b6082c09f84eb0aee127c20685ad027600ac0214063817602e42d78397043212bc2bc80bd0b32121421b80630b75071e06e809d011a02ec05c808b0af202f42cc839104320e5c109835b06be0c8418f835d0b7a171c2dc84c30982118c0e783d9075212542588441088605e62dd80630b5d027605f80b9073a087404e858b03920e7410e841d01ba166c0bc85ed060a02c405c80bb013a16cc1a081c705fa171c1af83e70aa602fc2c5862f068a10241bc43458172027406e81790bda0f3431742fd81ba166c0bc85ed017202ec04e85b306820e44058839d043a084c1a2841d098618bc22883cd05f90d2626e8046868b037405c809d0b360d6c190831f06ba18ac31380b9017616cc2bf839104320e5c10984c30982118c0e783d9092a0ea4258844303cd073e1c8839d052a0bbc36c4179838e02e404e80dd0176073c1a2817906b60d7c31582030b8d071e05c809d073a087426581c6868b02e404e80bb0b6603742cd839b060618a441b81e780be186a0e7c0b9017e162c1ce821d03930a8c0e3417981ba02e405d809d0b660d0405883e70ad605e20e3c41d0c5d05e606e80b9017602742d983410b3600cc1cd821b02f210c423c4179817202ec2d98219072e153c31984b108760184314409d81ba166c05d8219072e02240bc84b1013a17b40d9c43b087a179c03185d8813b02ec06e8089108217ac1b080b9013a171c26280bf0b0e0a8c1cb821902f212c421884af10460f642cd8195060a0f3405886db08e60c6c27b41798176037404488410bd6027401980a1874e1bc437b84110ddd027605d80dd01120e7410e809d083a17aa04ec0dd01120e4405d821309861304228842502f217b404e833f0bde1214050409d81ba166c1828195017e02ec044858705460514265809d06c202c410c8397043a0bf426d83e707aa15742e48417086212c42d18495039a07241ed87bf0bb105e610980bb0112166c10d80b90432087405e83e50406177403d80670d421a8c208869c814302ec2bd8219072e0cfc19d85ef0bce10dc258409d817e02ec06e80890b0e166c05c820503d6028404e81e70b8e177442083e50bd617b415182ec81bb03741ce821d0cd602f406e85a702f219bc1828195036602ec2f480bf0b2602e431680b1028a0a8c0e38095012d071e05e85a7017e164c05c862d014b028404e82ec812f02941518145012e136a052c145014906460a28195039e0644052c0a50146082c27580428323073c1a482a3028a0c140ca84db0716028426e804282f306cc06e80bd0b4e02ec05f8593017218b4019839b038e05e40c8818d031e193c331866110820f9433685c705460d943ff80bd0b4e02ec2f480b90c5a02c4218843f087a19a43f983450606207a0d9c0dd073a0874265866a82f303741b181c702f202f42d380bb0bd202e431680330736086c058851b0ace018433481b308f10d8e05c862d017607ac0f385c707ca198a0e3c0bb01ba17a405c862d04320e5c0e381cf0cc211bc3f942a180c219a20e1c4eb054106ce218843b0fe60d242504179817e164c0a288410cd9037601980bf017202c405d84bb02f2021c0e1858d01ba0df41c2838106060bfc182863f0c8a19240d982030b8e0d8c1f1813f028a12621f1c39b017206440c786090c3a10fc3ff43638736086c05c85770ada12d42288475086210ec21a42038722084c22e84c2836702e405d81df03ca))) (q (ReplayFast.packedGroup 6 0x13ac2a984d107a60b6c11485e0814f02fc05d80690086027c044858706f217ac1b080870b360c14264803307c202c41e681b2812f025c1c584dd0089029605f80bb0b0e0f840588383053e178c1fd83f7039a168c09f856d0945027e02180690b3600cc1cd80bf017202ec1cb858b0b66027c2e380a7014a0a7c15186250c5e0fdc1d3868b00c209ec16d8628813f02e404f8605017e162c04380330722084c05a829f0546189431784c309820fac1fb8106816b02e405f858b02860f841a4855501460de431740a387aa134204fc39d043a027c03480b9017616cc1a080bf0b16021c021859b032a132401983e10162028c2e380a5014e0a7c151829d0c4a18bc31383fb07ee05342d585a30c22072c25181e90fb9029e0218069017202ec2e380a506be16cc1a080870b360c14264803307c202c410c839707ce15ac13f85a301ba12b2052c219072e11ec256847c814701a405c80bb0b660d0404380430b360c1426480a3017202fc2c5839d043a029420d862e814b02c4023c2a3008d028e05c857f008601a40198391043608741098321063e0d741ad86270c56130c26081cf08c611941eb84950d82080c0758805003a036204fc41b0c71021e0348043010e022405c808b0c6202f42cf809f00c218a421f81e6813f010c0348087011602e404483f50c61021e03480430736086c043817908f1025617a823e810f02e405d85ed011a170a034c09500d2010c05d85e9017e16240a28379010d025e04d80a309d201fa034c0b9017602542df80bd0b3a02fc2c485e90afa010c019809700d200ac04d802d005e175c2fb801d016e081c0df85db014a0bfc182807f006602ec04a857d012e01a401580b90b7e02fc2c4802d0bae00bc2fb801d0bd202dc0df85db014a0bfc02181c10b9e0fe404385c7013e028c15081e307c213c427a8557080e029c05a83d506f902de05c80bb008600cc04a857d012e01a401585bf017e162401685d7005e17dc00e85c7098a027c051809b0bd2078c05e859d0736086c058818d05fe02dc10885710aae13cc25a807f08a20c0c23a843b0bf1063618281950a3900761c8839d043a084c260813b0532080c1eb801d04c9029e05d821d042612d422b80a6813f02ec04a80b90b7e010c04b85e903c602f42ce80b104320e5c04f4069812e02ec04a85e9008602e42df81e3017a16740588219072e01a404fc47b035a12b421880a10b8e13141c282ff060a06542b884d7013d03761eb842d092d027e0f883bb08e501a604b82a1017602542f480b90b7e078c05f858900660e6c10d80b1008a13ac04f806905fe11d405b8673094e176c33a81bf041501a605d80bf012a1624150804509d6025c2f480b90b7e078c05e859d00660e6c1c880b109920654176820b00ca019c03481c1037e177c2fd85cf0bb60be41f883ff02ba037204fc0bb017e02542c482a1008a138c2ab84eb0bd202e42df81e3017a16740218451031a0bfc176806700d2027c2ef85fb096a11942e3418d812e02ec04a85e9017216fc0f1857d006602c405b818d041607040df85cf0bb60fc41ff80a508b20ea20c6c0bb012a17a42be8043006602e426584c50cea021c2e383d709060fcc1d440b7817a02ec04a859d031a063c2ef85db07ca029204bc2a1017602542f48043017216fc0f180bf0b120bf41bd826d012e171c14d804509c602dc2ab87e8816f09b405d80950bd20d140e284c7017216fc0f180bd0b3a00cc1f0839b043602c427284eb0ace082c05b8195086211d417f429b812e0e9c05c80bb00860bf41368095068a0d0c2fc83470bea16fc05f858900660e6c1c8839d072e00ac04d802f0d4e17dc14d82990c0609cc16940a78ac6177a04bc0bb0172010c1a282fd068e17d404a857d0722084c04b85f70f82130421282d0812f02ec04a834505fa02e41bd85e9038a131c15085bf03c602f42ce80bf0b1202c401780a70bbe0f9417f8195012d0bf61a282fd04db11ec1c88213017202ec0218345012a09b42f442fd817602542f481c5098e0a8405c85bf03c602f42ce804300660f841cd821b0162128c2b2856b0ada155c09f818d032a063c2ef82ff0bb60f942e38365096a0f9c22883030a2611d2150c0bb012a17a405c85bf03c602f42ce80bf0b1215f4021803307c20e6c058838907060a7c15185f5010e0fec1f583f7068a073415084a30ada04fc0c681950bbe116c17f42a180860e4405c80bb042611ec136c47f0982171a04ac043012a017425d41c38982130c069860b026d041e2128494814b00cc1cd8219072e19cc21e84ed0959025e26684d90089025605e85a7020e0bfc18284c90386025405f8593017218b402180b106f219b40a282a3014a025a083c39b043611e402183630386041c04a80bf0b2602f42d380b90c5a00cc1f080b10176129c05085c7098a0de43368145012e04fc1c083030ada19a4252843b0ce1070e05e85a7032a063c17f8661038610fc15041c3817a169c0ca82ff031a0bf41cd8802820f00cc10c83970862041c33884ad07ae02f42d385830736018433482db05aa0eb40c8c42b0751041e20682ff086619a413680bf0b26064432881410862025401983e107360e5c16d8229020e19940e1850e881b10c41fac39b043611e2136c667017e164c14f81910ca205041364191886200cc20683450322) (q (ReplayFast.packedGroup 6 0xddc0fd409587b2064201dc7fd001200ec019407b87721cc2004c18905ea025406b800900f5024e1dd873880831d640528722806b14141f440278eba0ee43ad402584d2000401280270082024c01a8257011d09b6149828d073d070e19185390a5e0ae416e81c284d70ee43b240f981f2036212ec73d07721cea12dc3c5077e1e72127c443091d02961d080010149084610883b9077e1dda108c775078a1e72083c2090ee102960528106840f082c103875e84170ee41df874884130ee41df8772840f0f143a34141874200040a0420588d6080e0fc8374832b0b9c11f4141828220ea083c8270522041a054c2c5056d02861d183a1032a02a405084968403016c3c341ff8e420ed439241f18e960ed43bf41ef83de1d8207cc12501f1011e02383b50f2d07be1da878c8327060c3074133874204cc0c9861883d7035406c819901dd011e1e183bd0f15003e023800e83d30e341ca829483cf1e1c1dc878883cb052c10f41e3830611aa0f0c79703bf1d4c1dc875483a712ac3e940818102020c18b800e839f04ec06c41cd85e208fa010c0210c9a009a0e5c1a308f1072605d80bf0041071618382da8387156c12e41c1849600320dfc1ed035d06ce1d182e306720afa0d7c1ef01b106b61c6838f05b506961ca839905b506561b680aa831f066c041418d857e0b0c1a582da82f3074c014411d90561a5a08ac11d022a087a0a2c05b02890536191825a828b060c0b1414380b6058a0a0c34b06a6099209fc32304b904c61d28004825b0d2c1cf410f85b20e4c16b41079042099a034c3b300d101861d78060820b0ecc1b940fd848a206207bc0fd01b10116152804481d704b42c740dd87621f0a05bc42f0dd102d602c87f081630d9c15d40af80322052053c0570a7900be1d7802e814b006c41840a3875e1052050c1ff015d027e18a87fe812f08843da408d875a1fea045c05b1025002618b8008811310bc3d34087876a08ba03fc42f0f9901a62118171101206a407b4061821e033202fc0d701b2038406f8130808f06940414045872a0e64153822f045a0ec416a403383120362017c11b019100761c880b90176084c0198043008a171c00e84c109860f5c083401d817202ec02180450b8e01a400e808d011600cc023802f06420dfc1bd8087017a16640ca80bf0b0a15e426483e1016202841eb848304060ea42db83ff0b5600a4342826b07ba14cc34181af00bd011e23d80a0805f02e405d8043008a171c0438069003a022c05e808d0b320c1405f8585099200cc1f083910162084c023820100c200bc2e284a30ad60f9c14f82a3053a16dc2e085b907d60724260402f8066021c264804300d20074045808d017202f405d8599060a011c10080450b8e077c2d881e10b5a018403f8511035e081405f85850af20f841c880b1043a084c017853f080e04142d583f907fe170405181c30b51018605c80bb0af208641cb833f067a0cec2e285b70b760fbc10184370959011e05c80bb008601142e3808700d2007404580bd011a16641828579099200cc1c88213008e01842d581c100fe0cfc19e85c50b6e080c260407f8ada0f8405c80b101760e2c251802f0b89018605d80bf01721614058806107160a7c15185b707f61702030c0b901760182023c087008601a400e808b017202f405d808d0b32065405f8585099200cc058805f0b56011c030c33f067a171420085b6808f010c05d80b900d2007404680b1010e132404580bf0b0a02f42cc819500be16ac02285c70af200cc1c88213008e17141f883ff0c6a130202fc1c1028204fa023c087008601a400e808b017202f405d808d0b32065418280bf0b0a132401983e101620714251813f0ad605140a083e70b8216ac14f83fb0b6d0116043804300d2007404580b9017a02ec0468599032a0c1405f8585099200cc1f080b109020d7c0f280450b8a0cfc0e284a30ad615b41f3813f053e0a8c0a085b70b820fec2d54045803a0794034835f0902021c021808b017202f405d808d0b32065405f8585099200cc1f0839b01620e74022833d067616dc2dd83f7080217042d5814503820f8c09f83d30aee16d424f84b50452102c22a824f0b7208e42de40458066010c034801d0116023401781e506be120404380b9017a02ec2cc8305099202c428f8557060100be05d80bf0172161414f82a30b6e0fdc2e0401d80d202e405d804300660074253802f011202842e3835f017e162c1a08431010e166c18284c90162011c14f83e70aba0112023c069008600bc04480b9017600cc00e83ab094e15fc05085c706be0d04043859b060a1324312804707d6017c30d8061075210e43144047817202fc2c580b10c5e18e4023404588a607c2017c0b90176010c019801d094e02842e380690b660d8405f85870862021c2cd8195060a13241f080b1005e01142f5807f041205042e683fb07f2178c1fe85a280ff02ec058859b017e161c05c85b306c201142f581eb012e0a7c05283870bc501160a282a3012d00be05d8043006600742538069067a0c6c18e85e30dc609cc369401d8066010c03480a7067e168c04f808901760cf42f1833b0bce02fc2c383790bd60a8c0a2857b010e166c0ca830507c202e4022802b013600b4017807f0ba6179427a801d080e171c2048412808b02fc05d8587054605141cd8397008a) (ReplayFast.packedGroup 6 0x4e12481cc800701d40c28031003a000c00a81c901f603640c28003002a00c400e803f0442057a001c031003a06a403a8003030a00fc05d80bf04ea008c13d80a7006a0e6c1c880bd0fda0c1c00080130086060c01e868f0f72003417d8229057e018c01681510205010e0c28003007e02ec05f8275004609ec3f6800100260c1c01880a7006a0e6c1c8839d017a00f4021868f0f72003414b822905820bdc031806a806301d40c2803f017602fc13a8023044200d41cd8391072e087410980bd066a10bc02d803d0f721e940028015001a08a415f803105f500f633c8003830a00fc05d80bf04ea02f43d480030392004c04e86770f72205c01e409d830a00fc05d80bf04ea1ea400181c900260e441ce821d0426030404e8135053202e204ec185007e02ec05f82750f52000c0e48013018205dc01f80bf01761ea413a8391073a087410982990276027405cc0a7043602e410c821d04261adc35485090d7e0a1c04d81290c25030601f80c1030a02fc05d87a904ea000c0e48013076a03241c8839d043a084c05e80cf026a036c14c80d101da018c2d2805d0ba903b601f821b043a0bbc076823e8207061401f80bb017e09d400181c90026008c13486c50daa1b5c34981290a75030608e81cf102e00d41c8839b007e02ec05f818504ea1ea41da8003019207240098103072e0cd400e815902e20b542a281c705ee027c12181a9060e008c134846b10220964294852f0a4e135406086c50d26143435a40c1814e054406041cf807e02ec05f818504ea1ea400181c900260e441ce83b50192040c1cb8335003a05641cd817105aa15140e38250823b00fc05d80bf030a09d43d483b5000603240e4801302060e441cb8335003a05641cd817105aa15140e380630239071e01f821b043a084c0e780ec804702fc05d80290046005400141858d0e0ee4344412380b6089c0024121837a01fa081c0bb017e09d41da80cd0f52000a053c0350436086410e82130d460ee434e407580ea1afc1dc86ba80eb0efc1e286e6806b015c05c80bd00ea040c0538057006a1b0c1e086be81a3071c06841038792029c2d040db878a0f2437940c181b6018c11b403f8d9e0ee43684035817202f403a403182760272001c031030a048440b8103017e02ec10c821d042610a40c180d901ae049406180c102c605841868001000606a4091813b007e008c140826904fa1b1c36f86db0dba104401a427d8a1619ea0c2c031024205de40b83170cfd054616f82e10dc900b61c8839d052e02fc05c821d042604ec031863b0b2a00b432c40db877a1a5203ac18500e9034609386cc80c7018c36a82830dad018e14282890dbd00c6018882c807b20bc3494031817e02e410c821d042600f40918031002620ca018c219043a00f40918031017e02f4031827d0f7219f2031c30d085a00c409081030002018c06d80c102c61b3435f869702ea1ef409385070a020342031c031017e02f4005867c807b0484186822300c500c61118121072208641cb821d042600f401880130246054421786c107ae06f417c4151824200f4018821d04260864009812304460e441cb8335003a06f4031c42d00cd00c60188062807b00c410e8213026e02fc05c803d00c70f143484031843a084c09b8391073a00ac14c80630dd600c2033c3d70d81018e1c8839d00560a64111812100ce018c0a883ed02ee1b0217cc337003905de1cd8391085e0be4120406787220e740158299043a084c09b860300630c2c01883c50d6e1ae419186a880c7084c1c884c3038e0e740158299043a04dc09081030736086c05c80bd031605dc2d286130cbe1954033869b00c61a94134845709661a0432e86a706361f8423a41c78436086410e82130639048610c821d02421abc11083ad038d05de10d8213031602fc05c8287081e1b840bb8656863b04a4095850880d7026c05c806b0c410c6e05f80bb0002008a0e3c30d07ae0c1c1d44031817e02e401881c685070a0c1438692861b0e441cb833706190c5e1e0867c861b007410c82130379018e351869900c61a32185c391072e0cd2183c39104320e5c109842d085e0ccc0de801c839710a40b14097812e027c0e58824860b07cc0de430388461f5a180c2e701050bfe0c182f485fb11dc4008311057d0bd606b814901b104be072812f01a90bb6261836b06e202da0d0c1a102850b9e1868313057d0b4e214846905a60c2c0e541f7860e0d541cf4017802e0cda03cc1f700f202aa16cc1b5101507960fa81e485730ed40644105884605c408240f5859a0ae201ac03501e90b5e217805b05810b4e214818308d90b46044883d00fd050e2178142857710a421684bc820b04140b242b988420b0215bc54504660ab416042a38a8a08bc183881a812b089404a4209877a08220a2c42702890a8611187a4853f0ee43d0429d87720eec3be41338ef60f043bc40af815e0064099429b8faa1e6a14ac3c107721e6202ac15300a90a4e3b383b90ec509fe147824084e70f241df83c50f45095e38883c10e1d024e1dc80928123026c048414d86461eb40a64003800610942a6420589861232101c371098107ee10284668347205c40e87e701c61ecc06b80cb028e07d40cf821e8323067c2c8418988d6119c1018240807707cc2614033889a111c0d1880080130024019803b0ffa)))) (q (q (ReplayFast.packedGroup 6 0x5b40688080813f1bd428c816480470004011409d80020e8c0b2816705a2065c10681728073000409840118fce038c008800b0072052c2ac409b885a059c41483a6811f08340da82ed074d01d600082ef004501b60c0804080cb016c21782bf0286112c0ce846105f9017613b822c809305440b1404781ce0352021c18300830bd400083a301ee067c0b1402785b2201c0bd802c80130b2417282bc800300041da80270012015c3954009808e009c00083b507720eec105872d00121d9a013c001076a009c12e402b848e0b8c11f4027805600041da805b004d00ae00083b1076a00ac13581ee805700ac12a8047014a000415a804500ea0a3c05d806500da0eb402e83b1076a0b14020809b0c82010c3af83c10ec6062c2a3870080870f441e783cd0c0e18dc04f86428083011c02083b903fd00ae0238001076a00ac3ab854904921c02015c047008600ac00083b5077201042a482490e05010e0238001076a010c38f854904921bf2021c3b900020ec41da87590eca0c8c0238001076a02a429a853709de13e40218049011d011e00083b5008e077a047c2dd0f961bfa020c001076a0102036c80d01560ddc1204069826a07aa02ec80f055208f2024c3230a6a14dc27784f90a56010c2b0813e8087026c036805d011d00961dd87428003009402180010092017e1dc83bb0f2501262a083b30746060c0aa404380020ee43a74025800200941dc876c806f0f043944025877e0006023878300b61cfc3c380430e9a1c2438d83b30f1a0b140008725014a01243c282690299000602d87870e9a0ecc3c682c5021e00043bf871b008600dc39f81b10f22015c39980470f0600ac04d80a10c1a03cc012878500ea0a0403440258386053427084fd0049010e000877f006e1cfc0d8879103520e8c02f816101861dac359817b0e9a029c38d40018f16010c01b81a900020e8408080ff028e0e8c02f816103ea04f40bd809d0e99017e062874c808702bc1e2876a806f080402387830f1600dc3c280c30ed6010c39280af0efe1cfc0e183c109aa1e3c0c180f88087030c3b5878b006e1e1402f8733050e010c092873f064614b2061c3c50f15010e3c580d90782060c3c740378f16011c3c183a1000202943928037024a04ac094876b00861dfa01bc05f0e66011c3c180a50e7e01d4140878b056a00dc3a6405f808e1e0c3c583c507821dac004878e806f011c00087830f0e07fc04d803709c20f140e1876b07821e143c7806903e203ac06181a90a5a0c943c881b702de017a061c3a107ba027406187da80d30e8c078817901a6066403283b3008e016c08781e700d21e0c3c581ff03de01d404d82c5051e0f0405587090f1e18540c9813880d30ee4393809b006e137c1df83bb0a0e1db40348792833306641dc87348333015c399417982f21d3a0c3c3c10ea105e61dc874c80eb08f41d080010482099c03a826282bf0ca4018405388921134188805282a3056c0b340cb8f96092402280cb047901160228490810b0664042411b885e057a088c18305a500be1da802e821710ac0a840a383ae042a043c34d02f10156235837108d100be046827b023600bc05181110806021a003c2b3000e0152043c2b909a6021c2678111080905062168141040905f61de87a280770dc401d4145828a060c0df416f830e05f4016416b82d605bc016407d85de0a3c03e823e80f701ec39740fb80020ec407d410b8912042a0e4c26f0061071e0a181bf82b602220ddc28b0921056e0e881bf05ea056a0d7c2c30582065617482cb0061062e138826f051e018c0ca803082b7067c01640698a82060c034815581b200fc3f7414980b6000a09bc2250ba102160c580df005900fe01f81fd0576150404284c1040612f41c781e308f20ecc0b880cc810b02140fe8137007e122c243814905fe035c0aa80c681a71d041dc873e810b07f42a082bb007e02140b68171005a05240698167030612f40d780c881a7056c17a408582c20594069869e807f07f42a08147005a077404280a70a3200fc15d81610306034c1b584bd03b20e8424a4137836a06ec0168541026d06be1d083af03a5066e17781918586063615f8241106a0da41a583390061061621382ef031905e61b482a50061032e1b780c080d707b406680cb033201aa0bbc3b50345057e1808313031e06820aec71707761c620aac15902ba1f4a011c3a300460b0a0a8c3310581053e1d183a102b2093a0a0c1b9092e07e40b34135841a085c09d412d86d20a6208ac2cb04660b2c08a822d04720e841d182c1000209940f4411d87460b0208ac2bd074608ca089c25f074208ca001c003060504460aa82b0815b0db4056410983aa05e2082c1af00d5036e06a80d7104a0ae40fa80da80fb0c54153803080f301e4056401d80ee01f4189801c82070f6c26040e781ca039c01640fd86de08bc15280c081f7108416780ed81da0afa07bc16702c606fc0e8802c8007000c08240ed80060ada06dc0030321034600181e48183000c15140bf800607da05ec00304d902ee00181408173000c08a405f8006017a053c003022102760018108810b000c089407580060ab2035c003029d018e00180fc8087000c07b403f8006164201ec0030f9100d600183568063000c1cf402d8006087a011c00304820da441a82bf036604b200ec19b0109) (q (ReplayFast.packedGroup 6 0xca43fc82608023016c21780030446039c0e3812f000a05ec0bf8395019600b400880970656023a008c16b059a0192005c76d07721daa004c3c1053a1de2002c19105d20b8c00180f100c1000e001800b0012000c007805b000a0bbc0d5808b02920ca403e87e30309002e005805b026e00e2005c0050006016c09b8007001e1bea004c00300120254001800500020ebc052400980060f6429280048007002401a80030016004a004c00304b6002c001801104220014001800900250046001876900aa0514002805b0ca610ac111854101ce071c3588067005a20a404280d5028e03240638159008100361dd8256800b003400780110006003401a87a100060012009c29f0f3d0046006800b001f02a4044823f04820a3c031400d80b603dc061400b80060f041dd879c800b0ee43cf4003800a000c02d842f04aa002c1da806b02da00d401c804901b605fc036400b800a000c37c801300550016001800501f21bec01c80078022068a002c7150007002c00283b500d605b402d842f01da000c04c8007002a043407087a902a60082003c00504aa001c217800d0017039c02d82230f620ba41718255085e001406e8007006a00ec00186fd0016016c0918017035e091413b8491045e0aac04e81090142003a00bc2dd04ba016c21783190162005c13c809d0352003c0ba825700de024a007c163013e05cc10781bc80170954217800501ba001c0018123002a002c006c3b5005e015a005c42f00b601240bd817f00d205cc090400780b603dc002801d01ba016c217819105c60ba400381af018a09140194007816200f4122805c800b000c03a87088007016c00180130492001c24980eb0009001e12a802301be003411e400381fe000c02d80f704461ec4003800b00a6009401b87c50ede1e543c0832700a1002e02d842f01ce01242a080e30fce05fc03880a7018e002c0b680d0800f016c07b875100ee016c07b842f01ce012417182e902fe05ec0c780e5005a1f7c027842f00b6039c17482e300621fe4024817f0006088c3d88255027603543ec800705ae02fc07a84050159001e02d842f04aa04643fc8351022e00a4003823c8007016c07b82230f62003c03c801f0ca6000c09c802705ae02dc0e281a5035a032c0a0809b07420f5c0dc806b083205a401680a701d201340ab407980b603dc3a8807787921d12013c255004e0e6417180d3025a08ea013c08300ed003e02d80f7085e039c024800f0d620b8c0bd818f01ca009c01681db011e01de027803c80e71c1c1dc8704806709dc0468033045d00d621380348057092412a823f047a00ac006c2e901460032029c07900f501460938090803f01cc02d842b05e2007405a807701160cac02982e705b5001611182490be21ee400282af003e014202fc05f0171025e1db80f280eb0ee43854069842e01a201dc2f1011610bc05a87e5002602aa019c3a1007500261778835047e01d40d1809700660024129409785de20d411f86eb084e0bbc0c48299025a025c057408787721c4a02cc3b5010d007602c8013003903ee14e813281e70f7c1d4405380b6014a057c427015d02ae17880aa81970e340654011875e0042077c2c70329009e358802681d7016c08d40df800206ca05cc78f07821e2a01bc0370e4d011e02387f901961012023c7df0172047c0a3804681970d3c05f82d6815b0edc02b407f851a124203cc3bf00fd007621580b505e20cbc15f8079003a20e410780ac80ff0f2439b4041808201fa061c1870e9d03061df80c2815f0bac0d682bc814b042c376842b06620f640d582e900760d5424a80a5091900d6019802b05de1bac41a80eb022e00d2021c1450085015e1ef87ba80ab10ac02a400f80ae10b40c0800f0a85013e02781c081470aac14c4009884e0e4c1c783370011021e3e5824901fa08f2019c033010d0186079823e80ab0bc405a80590319010e0c184290442010c06b82ff0196152c0778215033e069c02a8160808b092411f804505e6030202ac055015d014e21783b302e20c0c03f805303da028c24484a900c206f206ec22701f6113a057c46903e6122c0818304810f037c06e802b010e0902019c2ef05d20b8c1d882cf006602bc01840f381e608f207fc05b085e0bc40c680b481f30bbc073406b828601ac03f40f7884e066a007c15b02c50036007800c81cb0134072800a81e70b8c05e407980f201da078c24b006103ae233880308d902860f681bc8113028404440e7885e016c0c840d3861e0c2404540ab80b200741bb856e81430b1c12380ab036608aa044c0e70376034c044828f0141039e05483a104660b1c165823f048a09fc01840e1876a1faa06fc2cf08420af203ec42700fa07ea054c0df05d20b8c054828b0472065411640df89220ba417180a9032a022408940d38376022412f404b849a012c006403387621084019835901b902ee12480bb092602ac116823107461fe2062c2cb023a0b2c13c40af848a02bc11540bb848a08b4057c2a5092100ee3e8803b0f8d02ae0008544815309c40e4409183621fd427d80908107063c0d08082814b0bbc01d40a1822a00c2012c0250e7d027e0b381d102c50226196815e81030efc3c7406d81be03840164041874210b4044814f0f9d00e60ae83c9078a1c72008c04102f601b400083a300721f9c0718011013e) (ReplayFast.packedGroup 3 0xf1c0be400984ae0eec04340078182002a002c5690525000e07f80f9000a016c2178007076a03b4001807f01de0642003c00500b6000c05986f900b6000c00280b3001e02ec12482cb058e03ac05e804b01de08ea002c003001a0024386800300b6088c00287a50012001c040876e800b002438680090f1e00141df876e800b001400840098012000c02d82230f4a1bea004c00300b6088c00487a5000e1f12006c01902450026004805b0006088c3db4009801a0f240018009000a016c1508038800b016c217800301ce071c09787d9000a0b8c174817b02fe0e5402340098012004602d842f00060044002801b0522))) (q (ReplayFast.packedGroup 2 0x17c000c00103060052009c0110025005e1e580128003150421481830396035c0b08001020a033200ac171022200fc06c401380261dcc1de8778802708241e187708023004406783cb00b2001a008c3bf078a1c3a007c27301f5000e0018044801b081c002c17903c2010c002400b80160a5414d400b8786) (q (ReplayFast.packedGroup 1 0x3c000c0090001001e00a8006800b0f2c0058005020d002e0058012802f08d40058016801305dc0024001800a0004004400b800a00040054015800a) (ReplayFast.packedGroup 0 0x1c000800d002200241da8017000a000c0394009800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13822 : (runProg 6 (evenMask 217) (s13822,get4 s13822 0) p13822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h77 h89 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s13822 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1627 32),Z2780,Z5185⟩,⟨(R Z612 u74 74),Z1977,Z3121,(R Z6038 u6 6)⟩,⟨(R Z1094 u81 81),(R u48 Z2254 48),Z3500,(R (R (R Z6800 u4 4) u18 18) u116 116)⟩,⟨(R u89 Z1400 89),(R u48 Z2461 48),Z4236,(R Z7650 u34 34)⟩⟩,⟨⟨(R Z294 u66 66),(R u113 (R u65 Z1695 65) 113),(R u113 Z2927 113),Z5250⟩,⟨Z738,(R u48 Z2048 48),Z3181,Z6274⟩,⟨Z1143,Z2310,Z3618,(R (R Z7089 u18 18) u116 116)⟩,⟨(R u96 Z1451 96),(R u113 Z2507 113),Z4929,(R Z7813 u119 119)⟩⟩,⟨⟨Z353,(R (R Z1817 u67 67) u115 115),Z2989,Z5294⟩,⟨Z920,Z2134,(R Z3261 u119 119),(R Z6436 u119 119)⟩,⟨(R u32 Z1215 32),(R u48 Z2352 48),Z3760,(R (R (R Z7449 u34 34) u77 77) u119 119)⟩,⟨(R u32 Z1521 32),(R u51 (R u49 Z2586 49) 51),Z5069,(R u32 Z1521 32)⟩⟩,⟨⟨(R u10 Z472 10),Z1919,Z3035,Z5603⟩,⟨Z1017,Z2209,Z3390,Z6622⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u48 Z2405 48),Z3866,(R (R Z7554 u18 18) u116 116)⟩,⟨(R u32 Z1574 32),Z2734,Z5138,(R u32 Z1574 32)⟩⟩⟩,⟨⟨⟨Z187,(R u32 Z1633 32),(R u51 Z2792 51),Z5203⟩,⟨Z622,Z1996,Z3141,(R (R Z6086 u6 6) u119 119)⟩,⟨Z1122,(R u112 Z2273 112),Z3522,(R (R (R Z6842 u4 4) u34 34) u116 116)⟩,⟨Z1406,(R u48 Z2468 48),Z4763,(R (R Z7750 u34 34) u119 119)⟩⟩,⟨⟨(R Z299 u66 66),Z1749,(R u113 (R u89 Z2934 89) 113),Z5261⟩,⟨(R Z771 u77 77),(R u112 Z2064 112),Z3202,(R Z6298 u77 77)⟩,⟨Z1164,Z2326,Z3663,(R Z7135 u34 34)⟩,⟨Z1466,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z5057,Z1466⟩⟩,⟨⟨Z380,Z1848,Z2994,Z5304⟩,⟨(R (R Z932 u66 66) u81 81),Z2165,(R u48 (R u32 Z3283 32) 48),(R Z6470 u116 116)⟩,⟨(R u96 Z1232 96),(R u48 Z2364 48),Z3764,(R (R Z7497 u18 18) u119 119)⟩,⟨(R u32 Z1532 32),(R u51 (R u49 Z2590 49) 51),Z5077,(R u32 Z1532 32)⟩⟩,⟨⟨Z519,Z1924,(R Z3047 u115 115),Z5733⟩,⟨Z1027,Z2226,Z3395,(R (R Z6660 u116 116) u119 119)⟩,⟨(R u89 Z1335 89),(R u112 Z2429 112),Z3875,(R Z7589 u34 34)⟩,⟨(R u32 Z1581 32),(R (R Z2757 u50 50) u53 53),Z5143,(R u32 Z1581 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u96 Z1645 96),Z2841,Z5224⟩,⟨(R (R Z644 u5 5) u9 9),Z2016,Z3154,Z6118⟩,⟨Z1133,(R u112 Z2280 112),Z3534,(R (R Z6872 u4 4) u116 116)⟩,⟨(R u32 Z1430 32),(R u112 Z2476 112),Z4822,(R (R Z7758 u34 34) u116 116)⟩⟩,⟨⟨Z310,(R Z1762 u66 66),Z2946,Z5265⟩,⟨Z777,(R u112 Z2073 112),Z3210,Z6402⟩,⟨Z1185,Z2338,Z3677,(R Z7328 u119 119)⟩,⟨Z1486,(R u113 Z2556 113),Z5061,Z1486⟩⟩,⟨⟨Z401,(R Z1869 u116 116),Z2999,Z5459⟩,⟨(R (R Z957 u3 3) u17 17),Z2183,(R u112 (R u96 Z3309 96) 112),(R (R Z6554 u34 34) u119 119)⟩,⟨(R u96 Z1242 96),(R u112 Z2378 112),Z3830,(R (R Z7529 u18 18) u34 34)⟩,⟨(R u96 Z1546 96),(R u51 Z2635 51),Z5100,(R u96 Z1546 96)⟩⟩,⟨⟨Z548,Z1955,Z3077,Z5745⟩,⟨Z1042,Z2230,Z3432,Z6686⟩,⟨(R u89 Z1342 89),(R u112 Z2433 112),Z3881,(R Z7599 u116 116)⟩,⟨(R u96 Z1601 96),Z2769,Z5147,(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u96 Z1650 96),(R (R Z2887 u116 116) u119 119),Z5231⟩,⟨(R (R Z720 u74 74) u77 77),(R Z2027 u119 119),Z3158,Z6246⟩,⟨Z1139,Z2295,Z3614,(R Z6969 u6 6)⟩,⟨(R u96 Z1444 96),(R u112 Z2481 112),Z4904,(R Z7785 u116 116)⟩⟩,⟨⟨Z329,Z1796,Z2982,Z5280⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3235,Z6422⟩,⟨(R Z1197 u119 119),(R Z2346 u77 77),Z3706,(R Z7393 u119 119)⟩,⟨(R u89 Z1505 89),(R u51 (R u49 Z2576 49) 51),Z5065,(R u89 Z1505 89)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3026,Z5560⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z2187 u74 74),Z3335,Z6602⟩,⟨(R u89 Z1281 89),(R u112 Z2388 112),Z3860,(R (R Z7542 u18 18) u119 119)⟩,⟨(R u96 Z1556 96),(R u113 Z2724 113),Z5116,(R u96 Z1556 96)⟩⟩,⟨⟨(R Z562 u67 67),Z1968,(R Z3104 u116 116),(R (R Z5974 u4 4) u18 18)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z2238,Z3445,(R (R (R Z6717 u4 4) u6 6) u18 18)⟩,⟨(R Z1383 u25 25),(R u112 Z2437 112),Z4124,(R (R Z7619 u116 116) u119 119)⟩,⟨(R u96 Z1605 96),Z2775,Z5173,(R u96 Z1605 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u32 Z1628 32),Z2783,Z5186⟩,⟨(R Z614 u74 74),Z1989,Z3132,(R Z6054 u6 6)⟩,⟨Z1095,(R u48 Z2255 48),Z3510,(R (R (R Z6802 u4 4) u18 18) u119 119)⟩,⟨(R u89 Z1401 89),(R u48 Z2462 48),Z4536,(R (R Z7735 u34 34) u116 116)⟩⟩,⟨⟨(R Z295 u66 66),(R u113 (R u65 Z1701 65) 113),(R u113 (R u89 Z2928 89) 113),Z5253⟩,⟨Z739,(R u48 Z2050 48),Z3182,(R Z6278 u119 119)⟩,⟨Z1145,Z2313,Z3619,(R (R Z7091 u18 18) u119 119)⟩,⟨(R u96 Z1452 96),(R u113 Z2508 113),Z4932,(R (R Z7838 u116 116) u119 119)⟩⟩,⟨⟨(R Z377 u6 6),Z1818,Z2990,Z5295⟩,⟨Z922,Z2135,(R Z3262 u119 119),Z6442⟩,⟨(R u32 Z1218 32),(R u48 Z2360 48),Z3761,(R (R Z7451 u34 34) u77 77)⟩,⟨(R u32 Z1522 32),(R u51 (R u49 Z2587 49) 51),Z5070,(R u32 Z1522 32)⟩⟩,⟨⟨(R u10 Z475 10),Z1920,Z3037,Z5658⟩,⟨Z1018,Z2217,Z3392,Z6626⟩,⟨(R u89 (R Z1304 u81 81) 89),(R u48 Z2407 48),Z3868,(R (R Z7555 u18 18) u116 116)⟩,⟨(R u32 Z1575 32),Z2748,Z5139,(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u32 Z1642 32),Z2795,Z5211⟩,⟨Z628,Z2004,Z3146,(R Z6098 u6 6)⟩,⟨Z1126,(R u112 Z2274 112),Z3524,(R (R (R Z6844 u4 4) u34 34) u119 119)⟩,⟨Z1411,(R u48 Z2471 48),Z4773,(R (R (R Z7755 u34 34) u116 116) u119 119)⟩⟩,⟨⟨Z300,Z1759,(R u113 Z2936 113),Z5262⟩,⟨(R Z772 u77 77),(R u112 Z2065 112),Z3206,(R (R Z6326 u77 77) u116 116)⟩,⟨Z1167,Z2327,Z3665,(R (R Z7314 u18 18) u116 116)⟩,⟨Z1474,(R u113 Z2553 113),Z5058,Z1474⟩⟩,⟨⟨Z386,Z1851,Z2995,Z5305⟩,⟨(R (R Z933 u66 66) u81 81),Z2167,(R u48 (R u32 Z3284 32) 48),Z6474⟩,⟨(R u96 Z1235 96),(R u112 Z2375 112),Z3810,(R (R Z7506 u18 18) u116 116)⟩,⟨(R u32 Z1533 32),(R u51 (R u49 Z2591 49) 51),Z5083,(R u32 Z1533 32)⟩⟩,⟨⟨Z522,(R Z1948 u6 6),(R Z3049 u115 115),Z5738⟩,⟨(R Z1037 u116 116),Z2227,Z3397,(R Z6666 u116 116)⟩,⟨(R u89 Z1337 89),(R u112 Z2430 112),Z3878,(R (R Z7591 u34 34) u116 116)⟩,⟨(R u32 Z1582 32),Z2763,Z5144,(R u32 Z1582 32)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u96 Z1646 96),Z2864,Z5227⟩,⟨Z671,Z2021,Z3155,Z6134⟩,⟨Z1134,(R u112 Z2281 112),Z3572,(R (R Z6879 u4 4) u119 119)⟩,⟨(R u32 Z1431 32),(R u112 Z2477 112),Z4854,(R (R Z7764 u34 34) u119 119)⟩⟩,⟨⟨Z320,(R Z1763 u66 66),Z2958,Z5266⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2074 112),Z3222,Z6404⟩,⟨Z1186,Z2342,Z3679,(R (R Z7356 u34 34) u116 116)⟩,⟨(R Z1488 u25 25),(R u113 Z2557 113),Z5062,(R Z1488 u25 25)⟩⟩,⟨⟨Z403,(R Z1870 u116 116),(R u51 Z3004 51),Z5501⟩,⟨Z967,(R Z2184 u74 74),(R u112 (R u96 Z3310 96) 112),(R Z6566 u34 34)⟩,⟨(R u96 Z1244 96),(R u112 Z2385 112),Z3831,(R (R Z7533 u18 18) u116 116)⟩,⟨(R u96 Z1547 96),Z2645,Z5104,(R u96 Z1547 96)⟩⟩,⟨⟨Z557,Z1956,Z3078,Z5746⟩,⟨Z1044,Z2232,Z3434,(R Z6694 u119 119)⟩,⟨(R Z1359 u74 74),(R u112 Z2434 112),Z3882,(R Z7601 u119 119)⟩,⟨(R u96 Z1602 96),Z2771,Z5152,(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u96 Z1653 96),(R (R Z2891 u116 116) u119 119),Z5236⟩,⟨Z735,(R Z2028 u119 119),Z3175,Z6262⟩,⟨Z1140,Z2304,Z3615,(R (R (R Z6995 u6 6) u34 34) u116 116)⟩,⟨(R u96 Z1445 96),(R u112 Z2483 112),Z4910,(R Z7792 u119 119)⟩⟩,⟨⟨Z346,(R Z1812 u115 115),Z2984,Z5286⟩,⟨(R u112 (R u96 Z819 96) 112),Z2110,Z3236,(R Z6426 u116 116)⟩,⟨(R Z1198 u119 119),(R u48 Z2349 48),Z3756,(R (R (R Z7405 u18 18) u77 77) u116 116)⟩,⟨(R u89 Z1510 89),(R u51 (R u49 Z2577 49) 51),Z5066,(R u89 Z1510 89)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3029,Z5561⟩,⟨Z989,(R Z2188 u74 74),Z3337,(R Z6606 u116 116)⟩,⟨(R u89 Z1283 89),(R u48 Z2402 48),Z3861,(R (R Z7546 u18 18) u116 116)⟩,⟨(R u96 Z1558 96),(R u113 Z2725 113),Z5122,(R u96 Z1558 96)⟩⟩,⟨⟨(R Z563 u67 67),Z1969,Z3105,(R Z5982 u4 4)⟩,⟨Z1070,Z2240,Z3446,(R (R (R Z6721 u4 4) u6 6) u34 34)⟩,⟨(R u89 Z1388 89),(R u48 Z2456 48),Z4148,(R Z7621 u116 116)⟩,⟨(R u96 Z1606 96),Z2776,Z5178,(R u96 Z1606 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R u32 Z1629 32),Z2784,Z5197⟩,⟨(R Z617 u74 74),Z1990,Z3133,(R Z6070 u6 6)⟩,⟨(R Z1119 u6 6),(R u48 Z2261 48),Z3517,(R (R Z6812 u4 4) u116 116)⟩,⟨(R u89 Z1402 89),(R u48 Z2466 48),Z4751,(R (R Z7742 u34 34) u116 116)⟩⟩,⟨⟨(R Z296 u66 66),(R u113 (R u65 Z1704 65) 113),(R u113 Z2930 113),Z5259⟩,⟨Z740,(R u112 Z2058 112),Z3184,Z6286⟩,⟨Z1148,Z2314,Z3620,(R (R Z7131 u34 34) u116 116)⟩,⟨(R u96 Z1456 96),(R u113 Z2509 113),Z4971,(R u96 Z1456 96)⟩⟩,⟨⟨(R Z378 u4 4),Z1845,Z2991,Z5298⟩,⟨Z927,(R u10 Z2146 10),(R u48 (R u32 Z3274 32) 48),Z6458⟩,⟨(R u32 Z1221 32),(R u48 Z2361 48),Z3762,(R (R Z7491 u18 18) u34 34)⟩,⟨(R u32 Z1523 32),(R u51 (R u49 Z2588 49) 51),Z5071,(R u32 Z1523 32)⟩⟩,⟨⟨Z512,Z1922,Z3044,Z5712⟩,⟨Z1021,Z2218,Z3393,Z6646⟩,⟨(R u89 (R Z1305 u81 81) 89),(R u48 Z2411 48),Z3873,(R (R Z7561 u18 18) u119 119)⟩,⟨(R u32 Z1576 32),Z2749,Z5140,(R u32 Z1576 32)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u96 Z1643 96),Z2796,Z5215⟩,⟨Z634,Z2010,Z3152,Z6106⟩,⟨Z1127,(R u112 Z2275 112),Z3525,(R (R Z6846 u4 4) u34 34)⟩,⟨(R u32 Z1419 32),(R u112 Z2472 112),Z4779,(R (R Z7756 u34 34) u116 116)⟩⟩,⟨⟨Z308,(R Z1760 u66 66),(R u113 (R u89 Z2937 89) 113),Z5263⟩,⟨(R Z774 u77 77),(R u112 Z2067 112),Z3207,(R (R Z6334 u77 77) u119 119)⟩,⟨Z1175,Z2332,Z3668,(R (R Z7316 u18 18) u119 119)⟩,⟨Z1476,(R u113 Z2554 113),Z5059,Z1476⟩⟩,⟨⟨Z391,Z1857,Z2997,Z5306⟩,⟨(R (R Z934 u66 66) u81 81),Z2168,(R u112 (R u96 Z3300 96) 112),(R Z6478 u119 119)⟩,⟨(R u96 Z1236 96),(R u112 Z2376 112),Z3823,(R (R (R Z7525 u18 18) u34 34) u116 116)⟩,⟨(R u32 Z1534 32),(R u51 Z2633 51),Z5091,(R u32 Z1534 32)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z1950 u6 6) u34 34),(R Z3051 u115 115),Z5743⟩,⟨(R Z1040 u116 116),Z2228,Z3399,(R Z6668 u116 116)⟩,⟨(R u89 Z1338 89),(R u112 Z2431 112),Z3879,(R (R Z7593 u34 34) u119 119)⟩,⟨(R u96 Z1599 96),Z2764,Z5145,(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u96 Z1648 96),Z2865,Z5228⟩,⟨(R u10 Z677 10),(R Z2024 u119 119),Z3156,(R Z6146 u116 116)⟩,⟨Z1137,(R u112 Z2285 112),Z3589,(R (R (R Z6949 u6 6) u18 18) u34 34)⟩,⟨(R u32 Z1432 32),(R u112 Z2478 112),Z4877,(R Z7768 u34 34)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z1765,Z2959,Z5267⟩,⟨(R u48 (R u32 Z796 32) 48),Z2083,Z3233,Z6414⟩,⟨Z1195,(R Z2343 u77 77),Z3699,(R (R Z7358 u34 34) u119 119)⟩,⟨(R u89 Z1499 89),(R u113 Z2558 113),Z5063,(R u89 Z1499 89)⟩⟩,⟨⟨Z404,Z1871,Z3005,Z5524⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z2185 u74 74),Z3328,Z6570⟩,⟨(R u96 Z1245 96),(R u112 Z2386 112),Z3832,(R (R Z7535 u18 18) u119 119)⟩,⟨(R u96 Z1548 96),Z2646,Z5107,(R u96 Z1548 96)⟩⟩,⟨⟨(R Z559 u67 67),Z1957,Z3101,Z5951⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z2235,Z3436,(R Z6696 u119 119)⟩,⟨Z1360,(R u112 Z2435 112),Z3885,(R Z7606 u116 116)⟩,⟨(R u96 Z1603 96),Z2773,Z5160,(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u96 Z1655 96),(R Z2892 u116 116),Z5242⟩,⟨Z736,(R u48 Z2039 48),Z3179,(R Z6270 u116 116)⟩,⟨Z1141,Z2305,Z3616,(R (R Z7032 u6 6) u119 119)⟩,⟨(R u96 Z1446 96),(R u112 Z2485 112),Z4916,(R (R Z7804 u116 116) u119 119)⟩⟩,⟨⟨(R Z347 u67 67),(R (R Z1814 u67 67) u115 115),Z2985,Z5287⟩,⟨(R u112 (R u96 Z822 96) 112),Z2130,(R Z3259 u119 119),(R Z6428 u116 116)⟩,⟨(R Z1199 u119 119),(R u48 Z2350 48),Z3758,(R (R (R Z7407 u18 18) u77 77) u119 119)⟩,⟨(R Z1516 u77 77),(R u51 (R u49 Z2578 49) 51),Z5067,(R Z1516 u77 77)⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3031,Z5563⟩,⟨(R (R Z1015 u4 4) u18 18),Z2189,Z3339,Z6610⟩,⟨(R u89 Z1284 89),(R u48 Z2403 48),Z3863,(R (R Z7548 u18 18) u119 119)⟩,⟨(R u96 Z1560 96),(R u113 Z2726 113),Z5127,(R u96 Z1560 96)⟩⟩,⟨⟨(R Z564 u67 67),Z1971,Z3108,(R (R Z6014 u4 4) u119 119)⟩,⟨(R Z1091 u81 81),(R u48 Z2243 48),Z3449,(R (R Z6734 u4 4) u18 18)⟩,⟨Z1395,(R u48 Z2457 48),Z4172,(R Z7628 u119 119)⟩,⟨(R u96 Z1607 96),Z2777,Z5183,(R u96 Z1607 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,(R u32 Z1632 32),Z2786,Z5201⟩,⟨Z621,Z1993,Z3135,(R (R Z6078 u6 6) u116 116)⟩,⟨(R (R Z1121 u6 6) u18 18),(R u112 Z2269 112),Z3519,(R (R Z6814 u4 4) u119 119)⟩,⟨Z1404,(R u48 Z2467 48),Z4757,(R (R Z7748 u34 34) u116 116)⟩⟩,⟨⟨(R Z298 u66 66),(R u113 (R u65 Z1705 65) 113),(R u113 Z2933 113),Z5260⟩,⟨Z749,(R u112 Z2061 112),Z3189,Z6290⟩,⟨Z1160,Z2315,Z3644,(R (R Z7133 u34 34) u119 119)⟩,⟨(R u96 Z1457 96),(R u113 Z2515 113),Z5007,(R u96 Z1457 96)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z1846,Z2993,Z5303⟩,⟨(R (R Z930 u66 66) u81 81),Z2164,(R u48 (R u32 Z3280 32) 48),Z6462⟩,⟨(R u96 Z1229 96),(R u48 Z2362 48),Z3763,(R (R Z7495 u18 18) u116 116)⟩,⟨(R u32 Z1531 32),(R u51 (R u49 Z2589 49) 51),Z5072,(R u32 Z1531 32)⟩⟩,⟨⟨Z518,Z1923,(R Z3046 u115 115),Z5720⟩,⟨Z1023,Z2223,Z3394,(R (R Z6658 u116 116) u119 119)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R u112 Z2428 112),Z3874,(R (R Z7562 u18 18) u119 119)⟩,⟨(R u32 Z1578 32),Z2754,Z5141,(R u32 Z1578 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1644 96),Z2807,Z5217⟩,⟨(R (R Z640 u5 5) u9 9),Z2014,Z3153,(R Z6114 u18 18)⟩,⟨Z1128,(R u112 Z2279 112),Z3533,(R (R (R Z6870 u4 4) u116 116) u119 119)⟩,⟨(R u32 Z1425 32),(R u112 Z2473 112),Z4821,(R (R Z7757 u34 34) u116 116)⟩⟩,⟨⟨Z309,(R Z1761 u66 66),(R u113 (R u89 Z2939 89) 113),Z5264⟩,⟨Z775,(R u112 Z2071 112),Z3208,(R (R Z6362 u18 18) u34 34)⟩,⟨Z1180,Z2333,Z3670,(R Z7326 u116 116)⟩,⟨Z1480,(R u113 Z2555 113),Z5060,Z1480⟩⟩,⟨⟨Z392,(R Z1865 u116 116),Z2998,Z5368⟩,⟨Z936,Z2170,(R u112 (R u96 Z3306 96) 112),(R (R Z6546 u34 34) u116 116)⟩,⟨(R u96 Z1238 96),(R u112 Z2377 112),Z3829,(R (R (R Z7527 u18 18) u34 34) u119 119)⟩,⟨(R u32 Z1535 32),(R u51 Z2634 51),Z5097,(R u32 Z1535 32)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z1951,Z3075,Z5744⟩,⟨(R Z1041 u116 116),Z2229,Z3424,(R Z6670 u116 116)⟩,⟨(R u89 Z1340 89),(R u112 Z2432 112),Z3880,(R Z7595 u34 34)⟩,⟨(R u96 Z1600 96),Z2768,Z5146,(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u96 Z1649 96),Z2866,Z5230⟩,⟨(R u10 Z678 10),Z2025,Z3157,(R Z6154 u119 119)⟩,⟨Z1138,(R u112 Z2286 112),Z3613,(R (R Z6965 u6 6) u116 116)⟩,⟨(R u96 Z1440 96),(R u112 Z2480 112),Z4878,(R (R Z7783 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z1787 u3 3) u33 33),Z2978,Z5270⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3234,Z6418⟩,⟨(R Z1196 u119 119),(R Z2345 u77 77),Z3701,(R Z7386 u116 116)⟩,⟨Z1501,(R Z2574 u116 116),Z5064,Z1501⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z1873,Z3006,Z5531⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z2186 u74 74),Z3333,(R Z6586 u119 119)⟩,⟨Z1250,(R u112 Z2387 112),Z3854,(R (R Z7540 u18 18) u116 116)⟩,⟨(R u96 Z1549 96),(R u113 Z2712 113),Z5110,(R u96 Z1549 96)⟩⟩,⟨⟨(R Z560 u67 67),Z1963,(R Z3103 u116 116),(R Z5958 u4 4)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z2237,Z3443,(R Z6698 u119 119)⟩,⟨Z1380,(R u112 Z2436 112),Z3886,(R Z7608 u119 119)⟩,⟨(R u96 Z1604 96),Z2774,Z5167,(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨Z277,(R u96 Z1658 96),(R u113 Z2924 113),Z5247⟩,⟨Z737,(R u48 Z2045 48),Z3180,(R Z6272 u116 116)⟩,⟨Z1142,Z2308,Z3617,(R Z7087 u18 18)⟩,⟨(R u96 Z1450 96),(R u112 Z2487 112),Z4926,(R Z7806 u116 116)⟩⟩,⟨⟨(R Z348 u67 67),(R (R Z1815 u67 67) u115 115),Z2988,Z5293⟩,⟨(R u112 (R u96 Z823 96) 112),Z2133,Z3260,(R Z6434 u119 119)⟩,⟨(R Z1200 u119 119),(R u48 Z2351 48),Z3759,(R (R (R Z7447 u34 34) u77 77) u116 116)⟩,⟨(R u32 Z1520 32),(R u51 (R u49 Z2579 49) 51),Z5068,(R u32 Z1520 32)⟩⟩,⟨⟨(R u10 Z471 10),Z1918,Z3032,Z5565⟩,⟨Z1016,Z2204,Z3384,(R Z6614 u119 119)⟩,⟨(R u89 Z1292 89),(R u48 Z2404 48),Z3864,(R (R (R Z7553 u18 18) u116 116) u119 119)⟩,⟨(R u32 Z1573 32),(R Z2731 u119 119),Z5133,(R u32 Z1573 32)⟩⟩,⟨⟨(R Z590 u4 4),Z1974,Z3109,(R Z6022 u4 4)⟩,⟨(R Z1093 u81 81),(R u48 Z2249 48),Z3465,(R (R Z6798 u4 4) u18 18)⟩,⟨(R u89 Z1397 89),(R u48 Z2458 48),Z4212,(R (R Z7646 u34 34) u116 116)⟩,⟨(R u96 Z1608 96),Z2778,Z5184,(R u96 Z1608 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13822 ok13822)
