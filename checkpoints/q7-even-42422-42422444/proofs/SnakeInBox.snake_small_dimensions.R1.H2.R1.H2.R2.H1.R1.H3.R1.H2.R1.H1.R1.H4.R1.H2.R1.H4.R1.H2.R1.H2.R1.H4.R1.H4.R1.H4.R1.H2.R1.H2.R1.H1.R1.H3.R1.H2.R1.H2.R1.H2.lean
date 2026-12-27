import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25658 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1144027565989544014) (lf 1138823) (lf 1138823)) (node (lf 942135) (lf 7305676343195658960910) (lf 942135) (lf 942135)) (node (lf 6241869853) (lf 1126010965705195594) (lf 6241869853) (lf 6241869853)) (lf 3326259)) (node (node (lf 6420178585566483398790) (lf 6124949611188743929864) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094124085) (lf 1126008768426885190) (lf 4094124085) (lf 4094124085)) (lf 7315742795) (lf 3457393)) (node (node (lf 270365) (lf 7231889363602151653384) (lf 270365) (lf 270365)) (node (lf 56630151028807) (lf 15570141288) (lf 56630151028807) (lf 56630151028807)) (lf 2023543) (lf 918823944382414872)) (node (node (lf 8633859947400709554314) (lf 7231871351402665394188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1504253957890457614) (lf 9224254832549881741348) (lf 1504253957890457614) (lf 1504253957890457614)) (lf 17114816759) (lf 1116987276527599660))) (node (node (node (lf 1188989885655154697) (lf 7527082313574408159256) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1098981675319459988) (lf 1125977980356362254) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 778329) (lf 3227975)) (node (node (lf 11879456905) (lf 639585921125171208) (lf 11879456905) (lf 11879456905)) (node (lf 12684992669) (lf 16375824500) (lf 12684992669) (lf 12684992669)) (lf 62129722466349) (lf 3473785)) (node (node (lf 1026915284316102818) (lf 9003056017858387312648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57730333745223) (lf 1098968479367594020) (lf 57730333745223) (lf 57730333745223)) (lf 139654621749430) (lf 918823944650850332)) (node (node (lf 97318390243469) (lf 7453376395475658784780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974477) (lf 7453250308979743342630) (lf 1974477) (lf 1974477)) (lf 3178761) (lf 927840490224205876))) (node (node (node (lf 13624254603) (lf 8855247897879028072492) (lf 13624254603) (lf 13624254603)) (node (lf 8120639543) (lf 90170289455140) (lf 8120639543) (lf 8120639543)) (lf 16443547813) (lf 3375445)) (node (node (lf 12349284488) (lf 91268592222216) (lf 12349284488) (lf 12349284488)) (node (lf 17114325179) (lf 111061815083046) (lf 17114325179) (lf 17114325179)) (lf 1974385) (lf 3441023)) (node (node (lf 26940786663461) (lf 747678911399510028) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044945627757707400) (lf 1044942876025094212) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2056315) (lf 927831144039825438)) (node (node (lf 12819226795) (lf 1125981280233537550) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262711230532) (lf 9076680883258471776298) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3522841) (lf 1116992774085738550))) (node (node (node (lf 774704907479523466) (lf 9396297740) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9150418326558640242840) (lf 882798995385647146) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 66527500509225) (lf 3195235)) (node (node (lf 10478164998020239958028) (lf 1125984578365767688) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 127556503011396) (lf 1515697) (lf 1515697)) (lf 68727329169461) (lf 954852740864573456)) (node (node (lf 128105521160357) (lf 738675010679635980) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 7305658340891777351716) (lf 42336231399437) (lf 42336231399437)) (lf 1144052309766652090) (lf 981877088682983464)) (node (node (lf 11879702701) (lf 891797398144729102) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 9224281871739832057924) (lf 5973385241) (lf 5973385241)) (lf 3309861) (lf 981894680869027912)))) (node (node (node (node (lf 9597689991) (lf 1080981569252753494) (lf 9597689991) (lf 9597689991)) (node (lf 3825639461) (lf 8560172033800502018062) (lf 3825639461) (lf 3825639461)) (node (lf 8389369933) (lf 9224480056511715786868) (lf 8389369933) (lf 8389369933)) (lf 3473729)) (node (node (lf 7600842271574581174406) (lf 630578721870413832) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094074909) (lf 1126027460124557416) (lf 4094074909) (lf 4094074909)) (lf 7181262891) (lf 3228021)) (node (node (lf 1368227) (lf 765686710691774472) (lf 1368227) (lf 1368227)) (node (lf 1468229559387750471) (lf 16375513196) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 66528440148023) (lf 981874339165716504)) (node (node (lf 26941055131685) (lf 9076545758776975998988) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197967) (lf 9224263839749136498724) (lf 13893197967) (lf 13893197967)) (lf 1056895) (lf 819750800632234030))) (node (node (node (lf 92918464454791) (lf 6641602578033813061672) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228309031) (lf 1261716) (lf 4228309031) (lf 4228309031)) (lf 876647) (lf 3424585)) (node (node (lf 117110136348821) (lf 738671711876317192) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341815) (lf 93469494558756) (lf 4228341815) (lf 4228341815)) (lf 13429734148749316948012) (lf 3219847)) (node (node (lf 30239724216359) (lf 78074720927756) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 891803996019802150) (lf 57729259970569) (lf 57729259970569)) (lf 66528440393833) (lf 1080953531236483100)) (node (node (lf 792728653582860428) (lf 909804097791148044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1974417) (lf 7305793449980110340134) (lf 1974417) (lf 1974417)) (lf 3178765) (lf 1080962877555081268))) (node (node (node (lf 11476885643) (lf 9298077843139431333934) (lf 11476885643) (lf 11476885643)) (node (lf 8120639529) (lf 111061010382922) (lf 8120639529) (lf 8120639529)) (lf 7047274567) (lf 3424599)) (node (node (lf 120407060603019) (lf 111059801817096) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819226783) (lf 135251071254566) (lf 12819226783) (lf 12819226783)) (lf 1974505) (lf 734170311808974864)) (node (node (lf 31338833174537) (lf 10335911948) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486246156383649867) (lf 1044943975536721990) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 69827243499579) (lf 1134996726899245086)) (node (node (lf 12819226767) (lf 93468018163726) (lf 12819226767) (lf 12819226767)) (node (lf 134154714382484) (lf 9224263843047671382058) (lf 134154714382484) (lf 134154714382484)) (lf 3473693) (lf 918836589504331834))) (node (node (node (lf 918828892453732493) (lf 15570108449) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8254873643) (lf 1125993375264096298) (lf 8254873643) (lf 8254873643)) (lf 13282196222757367775272) (lf 3342691)) (node (node (lf 86321998758028) (lf 7305649318299359805448) (lf 86321998758028) (lf 86321998758028)) (node (lf 1459212463857270853) (lf 137452107808836) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 13724936101522781667380) (lf 1116982327450206224)) (node (node (lf 8560118009301034123428) (lf 1098962980869931020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625468997) (lf 9076545771971115532324) (lf 59929625468997) (lf 59929625468997)) (lf 114852675792886373586534460) (lf 1144006675268616232)) (node (node (lf 11879686313) (lf 1125984578768420878) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1098986069003436100) (lf 1794139) (lf 1794139)) (lf 3309863) (lf 1144024267454660680)))) (node (node (node (node (lf 13355835527) (lf 1117024659922944112) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 7453376396575170412558) (lf 101716973625493) (lf 101716973625493)) (lf 8523604059) (lf 3178821)) (node (node (lf 10035244966473436872716) (lf 693632417067548680) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8389107741) (lf 11007115300) (lf 8389107741) (lf 8389107741)) (lf 16846250187) (lf 3211639)) (node (node (lf 160531650773029) (lf 8560172030501967134728) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393151111) (lf 137455329034356) (lf 118211393151111) (lf 118211393151111)) (lf 113039213253971786519461942) (lf 1144003925751349272)) (node (node (lf 59926672416805) (lf 765688909715030028) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 9224281854147646013476) (lf 13893198023) (lf 13893198023)) (lf 3252619) (lf 927837191689322542))) (node (node (node (lf 756688309946753158) (lf 6715425585324827770924) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1107989974287311014) (lf 13154549828) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1925349) (lf 3244363)) (node (node (lf 116560313417877) (lf 891794099207192584) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228309039) (lf 127554355527716) (lf 4228309039) (lf 4228309039)) (lf 16174932143) (lf 3391869)) (node (node (lf 1324114369164148775) (lf 6272532573176966791180) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 110514274869385) (lf 1107976778133979174) (lf 110514274869385) (lf 110514274869385)) (lf 136905775554793) (lf 756694358199435294)) (node (node (lf 26941189349415) (lf 1107962482066817036) (lf 26941189349415) (lf 26941189349415)) (node (lf 1753300) (lf 1044926380263669798) (lf 1753300) (lf 1753300)) (lf 3211535) (lf 837769597188259894))) (node (node (node (lf 24740957921293) (lf 9150503894947532996662) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 747687708029403172) (lf 12416639129) (lf 12416639129)) (lf 6912794663) (lf 3375457)) (node (node (lf 981871590655615114) (lf 135249057988616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 466993) (lf 111062083518506) (lf 466993) (lf 466993)) (lf 8255348851) (lf 774708755769425936)) (node (node (lf 101716168335525) (lf 107761535320076) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173398221003) (lf 127553684471912) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 140204713140443) (lf 810740302842593320)) (node (node (lf 3288719377) (lf 127552879132686) (lf 3288719377) (lf 3288719377)) (node (lf 16577650887) (lf 9224281857446180896810) (lf 16577650887) (lf 16577650887)) (lf 3408159) (lf 981886984287633466))) (node (node (node (lf 43433863553039) (lf 891806193365336106) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001528610971) (lf 1098986071150985284) (lf 138001528610971) (lf 138001528610971)) (lf 136904835670185) (lf 3342697)) (node (node (lf 1288081174635479071) (lf 9076536749378697986056) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 117111747322053) (lf 134153707094086) (lf 117111747322053) (lf 117111747322053)) (lf 136905641074869) (lf 734173610880778264)) (node (node (lf 1400875) (lf 7305649320498383061004) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 7453250307880231714852) (lf 13758980237) (lf 13758980237)) (lf 16980590780) (lf 837764099630121004)) (node (node (lf 16174686377) (lf 7305649321597894688782) (lf 16174686377) (lf 16174686377)) (node (lf 12765696389844770185290) (lf 909835983628353606) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3244331) (lf 981896879892283468)))) (node (node (node (node (lf 22541666230281) (lf 6641602564839673528336) (lf 22541666230281) (lf 22541666230281)) (node (lf 846777897163456660) (lf 9002920913168100835342) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376054815) (lf 3293509)) (node (node (lf 9731956877) (lf 7231763262812585050120) (lf 9731956877) (lf 9731956877)) (node (lf 16980091067) (lf 13288816710) (lf 16980091067) (lf 16980091067)) (lf 68726792478765) (lf 3375481)) (node (node (lf 125905692598437) (lf 8560199052099731406856) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570228358) (lf 882795697253416996) (lf 117661570228358) (lf 117661570228358)) (lf 140204444672183) (lf 810737553593761820)) (node (node (lf 97318390292621) (lf 882782500026875916) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695945) (lf 1125990074984267812) (lf 1695945) (lf 1695945)) (lf 3449251) (lf 819754099167117364))) (node (node (node (lf 900812294652559497) (lf 7600869300864496861228) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1515577) (lf 1212524) (lf 1515577) (lf 1515577)) (lf 16443580645) (lf 3457357)) (node (node (lf 10330573028833030774792) (lf 1107966881321369608) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 137449960325156) (lf 8523341855) (lf 8523341855)) (lf 139654084772014) (lf 3539325)) (node (node (lf 783718705347707014) (lf 8559928838321111941132) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 1044928582373933098) (lf 15638012101) (lf 15638012101)) (lf 136905708437736) (lf 819744752982736926)) (node (node (lf 11879702699) (lf 765693310043242510) (lf 11879702699) (lf 11879702699)) (node (lf 64327403610181) (lf 7453367404769078444074) (lf 64327403610181) (lf 64327403610181)) (lf 3490065) (lf 954863187500105782))) (node (node (node (lf 1207006483456327693) (lf 9298276018015710412876) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16711622837) (lf 1044925283436396580) (lf 16711622837) (lf 16711622837)) (lf 57731273269289) (lf 3490145)) (node (node (lf 1286173) (lf 882790198487318536) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 135251339690026) (lf 1564857) (lf 1564857)) (lf 1007731) (lf 837759150552727568)) (node (node (lf 128104447402121) (lf 9396125708) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398212746) (lf 137449289236588) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140204578660539) (lf 918826693899681832)) (node (node (lf 7583703085) (lf 137448483930126) (lf 7583703085) (lf 7583703085)) (node (lf 8120901719) (lf 1125993373519151146) (lf 8120901719) (lf 8120901719)) (lf 3178789) (lf 1144016570873266234))) (node (node (node (lf 96217938927759) (lf 5239505895649074839560) (lf 96217938927759) (lf 96217938927759)) (node (lf 1126004373065261210) (lf 1044943975134068806) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1117020815994978472) (lf 3342701)) (node (node (lf 12751986842) (lf 7453232278088559411208) (lf 12751986842) (lf 12751986842)) (node (lf 125358554284229) (lf 13556875338) (lf 125358554284229) (lf 125358554284229)) (lf 1135043461982748852) (lf 810737553325326360)) (node (node (lf 1342130966965370923) (lf 9002749775282748817420) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 9224137738959569895460) (lf 1695823) (lf 1695823)) (lf 14093889002893577470014) (lf 954857689941966892)) (node (node (lf 483381) (lf 7453232281387094294542) (lf 483381) (lf 483381)) (node (lf 137453651968154) (lf 1044946171472969802) (lf 137453651968154) (lf 137453651968154)) (lf 3162419) (lf 1144026466477916236))))) (node (node (node (node (node (lf 1335431) (lf 963886879429279828) (lf 1335431) (lf 1335431)) (node (lf 942139) (lf 7453250295785603809294) (lf 942139) (lf 942139)) (node (lf 6241820749) (lf 9224471026222716846154) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 7600770206283894702214) (lf 6272523563778688778248) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094124077) (lf 111060607402058) (lf 4094124077) (lf 4094124077)) (lf 7315742763) (lf 3482023)) (node (node (lf 270361) (lf 7305676339897124077576) (lf 270361) (lf 270361)) (node (lf 12027736550504854519879) (lf 134155988795496) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 69827109511271) (lf 927831143637172248)) (node (node (lf 8633913990596238000266) (lf 7305658327697637818380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1504253957890424846) (lf 8560181053094384680996) (lf 1504253957890424846) (lf 1504253957890424846)) (lf 17114816703) (lf 1135001675037114412))) (node (node (node (lf 1188989886728896521) (lf 6641602571436743295004) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1499191) (lf 9076897040647423164430) (lf 1499191) (lf 1499191)) (lf 1056863) (lf 3260743)) (node (node (lf 99516339658901) (lf 9224011622776840503304) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091053) (lf 16510042230) (lf 16980091053) (lf 16980091053)) (lf 68726792233005) (lf 3506553)) (node (node (lf 1026919682362613922) (lf 9076842994153359736840) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 48933166964745) (lf 1125990077131866148) (lf 48933166964745) (lf 48933166964745)) (lf 136356019486902) (lf 927831143905607708)) (node (node (lf 103915460010125) (lf 8560181039900245147660) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679505) (lf 8560054953404329705510) (lf 1679505) (lf 1679505)) (lf 3211529) (lf 954862087988478004))) (node (node (node (lf 10403045515) (lf 9150395803058917769260) (lf 10403045515) (lf 10403045515)) (node (lf 3825639449) (lf 91269801082918) (lf 3825639449) (lf 3825639449)) (lf 15369543845) (lf 3391829)) (node (node (lf 101165338624136) (lf 93467615510536) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819292335) (lf 127554489745446) (lf 12819292335) (lf 12819292335)) (lf 1657395039200706608) (lf 3473791)) (node (node (lf 31338833174565) (lf 765693309909024780) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 107762475171908) (lf 1663051) (lf 1663051)) (lf 69827377979483) (lf 954852741804097566)) (node (node (lf 11745452175) (lf 10335928334) (lf 11745452175) (lf 11745452175)) (node (lf 16443416773) (lf 9224254835848416624682) (lf 16443416773) (lf 16443416773)) (lf 3375389) (lf 1135007172595253302))) (node (node (node (lf 918820095555379338) (lf 882782501436162060) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1531963) (lf 891806194640404522) (lf 1531963) (lf 1531963)) (lf 13282196226605860044872) (lf 3228003)) (node (node (lf 86322065875085) (lf 6125057697579801018376) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222612656) (lf 13154222148) (lf 104466222612656) (lf 104466222612656)) (lf 13724936103172250681428) (lf 963859940119330832)) (node (node (lf 128104447385737) (lf 882790198755753996) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625469003) (lf 7453232293481722200100) (lf 59929625469003) (lf 59929625469003)) (lf 2072701) (lf 1080956280485314600)) (node (node (lf 11879702697) (lf 909811796654243854) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 1044942872938086468) (lf 8120901705) (lf 8120901705)) (lf 3326245) (lf 1080973872671359048)))) (node (node (node (node (lf 11208302727) (lf 1117010366271782998) (lf 11208302727) (lf 11208302727)) (node (lf 4094074917) (lf 882783599538503694) (lf 4094074917) (lf 4094074917)) (lf 6241755165) (lf 3506497)) (node (node (lf 7600842271574514024582) (lf 9076428662987640897544) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389107765) (lf 134150351650924) (lf 8389107765) (lf 8389107765)) (lf 2056427) (lf 3277173)) (node (node (lf 1400995) (lf 9076563770976462258184) (lf 1400995) (lf 1400995)) (node (lf 1468229559387799623) (lf 16509747308) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 69826975031351) (lf 1080953530968047640)) (node (node (lf 24741897609229) (lf 7231889365801174908940) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695943) (lf 8560199067492894195748) (lf 1695943) (lf 1695943)) (lf 1056893) (lf 837765199141748782))) (node (node (node (lf 110510650499207) (lf 9298077839840896450600) (lf 110510650499207) (lf 110510650499207)) (node (lf 7986405415) (lf 11007066148) (lf 7986405415) (lf 7986405415)) (lf 942183) (lf 3539273)) (node (node (lf 98966516727957) (lf 747678911131074568) (lf 98966516727957) (lf 98966516727957)) (node (lf 4228341807) (lf 107763145932836) (lf 4228341807) (lf 4228341807)) (lf 13429788191944845393964) (lf 3244411)) (node (node (lf 56628540153895) (lf 693632417335984140) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532535098123534344) (lf 1044926383350677542) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 113643749955258445950812216) (lf 1116982328255512604)) (node (node (lf 846773498580123788) (lf 1044912086612508684) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1080977173958426768) (lf 8560172046994641551398) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3244301) (lf 1116991674574110772))) (node (node (node (lf 13624369291) (lf 7527091336166825705524) (lf 13624369291) (lf 13624369291)) (node (lf 8120639513) (lf 10335977580) (lf 8120639513) (lf 8120639513)) (lf 7047274535) (lf 3359067)) (node (node (lf 120409073885339) (lf 127552476479496) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 137450094542886) (lf 17114325167) (lf 17114325167)) (lf 16175145137) (lf 734172510832263184)) (node (node (lf 57727112241161) (lf 90169349013516) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246157188956235) (lf 108861986799686) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 114248139091603013227069530) (lf 1144003926154002462)) (node (node (lf 7010555477762724118670) (lf 107761669537806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 8560199070791429079082) (lf 1761367) (lf 1761367)) (lf 3490077) (lf 927843788759089210))) (node (node (node (lf 1171471) (lf 15570313320) (lf 1171471) (lf 1171471)) (node (lf 103916399583387) (lf 891820488291565636) (lf 103916399583387) (lf 103916399583387)) (lf 132506789388457) (lf 3178857)) (node (node (lf 103364630364308) (lf 7453223270889304653832) (lf 103364630364308) (lf 103364630364308)) (node (lf 178125984563269) (lf 111063962566726) (lf 178125984563269) (lf 178125984563269)) (lf 139104933028053) (lf 1134996725959720976)) (node (node (lf 8560081976655523119240) (lf 1125984578634203148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 9224119724561060380708) (lf 59928551661581) (lf 59928551661581)) (lf 139105067245757) (lf 783720904101576748)) (node (node (lf 11879686289) (lf 6125057700878335901710) (lf 11879686289) (lf 11879686289)) (node (lf 67626206978123) (lf 1126007667170312260) (lf 67626206978123) (lf 67626206978123)) (lf 3326247) (lf 927853684363739212)))) (node (node (node (node (lf 13356032135) (lf 1135039058432458864) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 8560181040999756775438) (lf 134702591025317) (lf 134702591025317)) (lf 6376087583) (lf 3195205)) (node (node (lf 10035244966473436872712) (lf 6051171642093026263048) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12685107381) (lf 11141333030) (lf 12685107381) (lf 12685107381)) (lf 16846250155) (lf 3252619)) (node (node (lf 160532187643941) (lf 882780301003620360) (lf 160532187643941) (lf 160532187643941)) (node (lf 117661570236615) (lf 137455463252086) (lf 117661570236615) (lf 117661570236615)) (lf 113038991888536552793096246) (lf 734173611149213724)) (node (node (lf 59927477723173) (lf 9224137725765430362124) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197967) (lf 1044925280752042020) (lf 13893197967) (lf 13893197967)) (lf 3318163) (lf 954858789453594670))) (node (node (node (lf 900803498022609030) (lf 6862999537914772619308) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 135252682408119) (lf 13288767558) (lf 135252682408119) (lf 135252682408119)) (lf 1876131) (lf 3260747)) (node (node (lf 1253401) (lf 1044916486538067976) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 11006738468) (lf 4228309023) (lf 4228309023)) (lf 17114685647) (lf 3416479)) (node (node (lf 1324114369164197927) (lf 7231763265011608305676) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15638012103) (lf 1125991176643493926) (lf 15638012103) (lf 15638012103)) (lf 136905775554745) (lf 774708756708950046)) (node (node (lf 34637770743847) (lf 1125976880844734476) (lf 34637770743847) (lf 34637770743847)) (node (lf 1786068) (lf 9003056034351061729318) (lf 1786068) (lf 1786068)) (lf 3375377) (lf 900819991971561526))) (node (node (node (lf 42333143965709) (lf 9298077847537477845046) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 765702106538917924) (lf 16711622839) (lf 16711622839)) (lf 1908841) (lf 3408225)) (node (node (lf 981886983952629915) (lf 137448081276936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056817) (lf 127554758180906) (lf 1056817) (lf 1056817)) (lf 958579) (lf 783715955024183312)) (node (node (lf 92919941079177) (lf 108861046964236) (lf 92919941079177) (lf 92919941079177)) (node (lf 981897982156300426) (lf 1099005862762938472) (lf 981897982156300426) (lf 981897982156300426)) (lf 140204713140411) (lf 819747502097350696)) (node (node (lf 7583703087) (lf 9530343438) (lf 7583703087) (lf 7583703087)) (node (lf 16510542022) (lf 1044928579286925354) (lf 16510542022) (lf 16510542022)) (lf 3440927) (lf 1080966176089964602))) (node (node (node (lf 43433863667727) (lf 909820591874850858) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001260044443) (lf 1107993270405742660) (lf 138001260044443) (lf 138001260044443)) (lf 1117024664621449416) (lf 3178861)) (node (node (lf 10551960982613844549646) (lf 9224110701968642834440) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125908377215173) (lf 135253218738246) (lf 125908377215173) (lf 125908377215173)) (lf 139104664461525) (lf 756694357796782104)) (node (node (lf 32438747504683) (lf 7453223273088327909388) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 8560054952304818077732) (lf 112713566560397) (lf 112713566560397)) (lf 16980541628) (lf 900814494413422636)) (node (node (lf 16174686353) (lf 8560027918612425900046) (lf 16174686353) (lf 16174686353)) (node (lf 16846119115) (lf 9224281872839343685702) (lf 16846119115) (lf 16846119115)) (lf 3260715) (lf 1080976071694614604)))) (node (node (node (node (lf 40133852274697) (lf 7527046280379342618640) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925860) (lf 9224281842053018107918) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8523604047) (lf 3342661)) (node (node (lf 9731956873) (lf 7305550239107557474312) (lf 9731956873) (lf 9731956873)) (node (lf 12685058221) (lf 13557252170) (lf 12685058221) (lf 12685058221)) (lf 59930564993069) (lf 3408249)) (node (node (lf 125906229469349) (lf 909801898767892488) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 891802896508174372) (lf 1646665) (lf 1646665)) (lf 136905775308983) (lf 819744752848519196)) (node (node (lf 103915460059301) (lf 9002893890470824935436) (lf 103915460059301) (lf 103915460059301)) (node (lf 1974479) (lf 9224471005331995918372) (lf 1974479) (lf 1974479)) (lf 3482023) (lf 837768497676632116))) (node (node (node (lf 9597722763) (lf 7822230229749414133804) (lf 9597722763) (lf 9597722763)) (node (lf 3825655861) (lf 16375775348) (lf 3825655861) (lf 3825655861)) (lf 15638241477) (lf 3359055)) (node (node (lf 101715094446217) (lf 1125981279830884360) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 93469628776486) (lf 12819325111) (lf 12819325111)) (lf 131957100495022) (lf 3359103)) (node (node (lf 819747502366670982) (lf 639588120148426764) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490495625) (lf 93468824010794) (lf 13490495625) (lf 13490495625)) (lf 136905708437688) (lf 837759151492251678)) (node (node (lf 11879702671) (lf 882786900355088398) (lf 11879702671) (lf 11879702671)) (node (lf 64327672045637) (lf 8560172049193664806954) (lf 64327672045637) (lf 64327672045637)) (lf 3408153) (lf 963870386754863158))) (node (node (node (lf 1207006484530069517) (lf 630578723279699976) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416524441) (lf 90169886474276) (lf 12416524441) (lf 12416524441)) (lf 66528037642313) (lf 3514795)) (node (node (lf 1279055281669775372) (lf 891797397742075912) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1564849) (lf 137450362978346) (lf 1564849) (lf 1564849)) (lf 2007157) (lf 900809545336029200)) (node (node (lf 97318121808009) (lf 134149814779916) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 1126034057596977268) (lf 1679437) (lf 1679437)) (lf 1144052860663447770) (lf 927833893154439208)) (node (node (lf 3288670225) (lf 738675010813853710) (lf 3288670225) (lf 3288670225)) (node (lf 5973401625) (lf 9224471008630530801706) (lf 5973401625) (lf 5973401625)) (lf 3195173) (lf 918844286085726280))) (node (node (node (lf 96217938911367) (lf 666609719791681544) (lf 96217938911367) (lf 96217938911367)) (node (lf 1126003273486385306) (lf 108861584146502) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1117024664621220008) (lf 3285391)) (node (node (lf 104464276209806) (lf 8560036922513145774088) (lf 104464276209806) (lf 104464276209806)) (node (lf 125358554316997) (lf 134153975529546) (lf 125358554316997) (lf 125358554316997)) (lf 1135043461982617780) (lf 819744752580083736)) (node (node (lf 102816082665643) (lf 9076536751577721241612) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 7305793448880598712356) (lf 43435743043599) (lf 43435743043599)) (lf 115457138711704186634616894) (lf 963864889196724268)) (node (node (lf 7718002741) (lf 8560036925811680657422) (lf 7718002741) (lf 7718002741)) (node (lf 6241869909) (lf 9076843030437243453514) (lf 6241869909) (lf 6241869909)) (lf 3227955) (lf 981897979403911246))))) (node (node (node (node (node (lf 1335435) (lf 1144030864524427348) (lf 1335435) (lf 1335435)) (node (lf 1378164162030911540) (lf 765690009226657806) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 8389369941) (lf 1108013059601694824) (lf 8389369941) (lf 8389369941)) (lf 3375425)) (node (node (lf 7600842263877932630150) (lf 7453115184498247565320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094124061) (lf 1126010967450140746) (lf 4094124061) (lf 4094124061)) (lf 8255266891) (lf 3506545)) (node (node (lf 270353) (lf 7453250292487068925960) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 135255500439656) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69827109511255) (lf 954852741401444376)) (node (node (lf 8633913991695749628042) (lf 8560036924712169029644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 891802893421166628) (lf 13893198023) (lf 13893198023)) (lf 17114783935) (lf 1144008874291871788))) (node (node (node (lf 1188989886728962057) (lf 9297996768450533867548) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655847) (lf 9224470993237368012814) (lf 3825655847) (lf 3825655847)) (lf 1056857) (lf 3293511)) (node (node (lf 117108525703317) (lf 9933225992) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091037) (lf 16778477690) (lf 16980091037) (lf 16980091037)) (lf 13429788193594314408012) (lf 3162491)) (node (node (lf 1026919682631049378) (lf 9224416946743304585224) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 765703206453198886) (lf 57729259986953) (lf 57729259986953)) (lf 139654554370230) (lf 954852741669879836)) (node (node (lf 6936768500368374268044) (lf 891789699281633292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974473) (lf 765703203366191142) (lf 1974473) (lf 1974473)) (lf 3293449) (lf 963869287243235380))) (node (node (node (lf 11476787339) (lf 9371756731943835041836) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 107762475499588) (lf 8120639541) (lf 8120639541)) (lf 1099005867796758692) (lf 3424597)) (node (node (lf 102815008792731) (lf 107761266884616) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 11140956198) (lf 12819292319) (lf 12819292319)) (lf 1657395039200673840) (lf 3506559)) (node (node (lf 22542605918217) (lf 891794099475628044) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1098986071553638468) (lf 50033081294923) (lf 50033081294923)) (lf 69827377979451) (lf 963859941058854942)) (node (node (lf 12819226791) (lf 90169483231246) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 7453376411968333201450) (lf 14295802005) (lf 14295802005)) (lf 3391773) (lf 1144014371850010678))) (node (node (node (lf 918828891648401546) (lf 84671925854222) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4094124075) (lf 909820593149919274) (lf 4094124075) (lf 4094124075)) (lf 13282196226605860044840) (lf 3260771)) (node (node (lf 103914386186389) (lf 6272631650169745866760) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 134153572876356) (lf 1613893) (lf 1613893)) (lf 13724936103172250681396) (lf 981874338628845584)) (node (node (lf 128104984289417) (lf 1044919785341386764) (lf 128104984289417) (lf 128104984289417)) (node (lf 51132458688525) (lf 8560036937906308562980) (lf 51132458688525) (lf 51132458688525)) (lf 68727732084845) (lf 1116985077504344104)) (node (node (lf 11879702673) (lf 1044919785475604494) (lf 11879702673) (lf 11879702673)) (node (lf 5973286937) (lf 9076843027138708570180) (lf 5973286937) (lf 5973286937)) (lf 3162407) (lf 1117002669690388552)))) (node (node (node (node (lf 13355786375) (lf 1135024764781297750) (lf 13355786375) (lf 13355786375)) (node (lf 7852236853) (lf 9076680867865308987406) (lf 7852236853) (lf 7852236853)) (lf 8389369885) (lf 3522881)) (node (node (lf 1187857) (lf 666610819303325704) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 137448886583404) (lf 4094009373) (lf 4094009373)) (lf 1925323) (lf 3309941)) (node (node (lf 1351717) (lf 9224137723566407106568) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 16778215532) (lf 118211393167559) (lf 118211393167559)) (lf 113039213253971786519593046) (lf 1116982327987077144)) (node (node (lf 59926403964965) (lf 7305676342096147333132) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165199) (lf 909817291930681380) (lf 13893165199) (lf 13893165199)) (lf 1056889) (lf 900815593925050414))) (node (node (node (lf 110511187370119) (lf 9372062974519473537064) (lf 110511187370119) (lf 110511187370119)) (node (lf 65425170161703) (lf 11141283878) (lf 65425170161703) (lf 65425170161703)) (lf 942187) (lf 3162443)) (node (node (lf 116558702772373) (lf 765693309640589320) (lf 116558702772373) (lf 116558702772373)) (node (lf 4228341791) (lf 108862657576996) (lf 4228341791) (lf 4228341791)) (lf 17114734799) (lf 3277179)) (node (node (lf 56628540203047) (lf 6051171644292049518604) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 91269800755238) (lf 13490512069) (lf 13490512069)) (lf 113643749955258445145505848) (lf 1134996726765027356)) (node (node (lf 846771849111306380) (lf 9076842996352382992396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698602709) (lf 8560181054193896308774) (lf 14698602709) (lf 14698602709)) (lf 3293453) (lf 1135006073083625524))) (node (node (node (lf 13624500363) (lf 7527172400960118521908) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 134150754566260) (lf 12416639157) (lf 12416639157)) (lf 7986798663) (lf 3391835)) (node (node (lf 120409073901723) (lf 9127690248) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 107763548586026) (lf 17114325151) (lf 17114325151)) (lf 1974449) (lf 734173610343907344)) (node (node (lf 57727112224777) (lf 91268860657676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246157188972619) (lf 1098987171065266246) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 114248139091603013227069498) (lf 774711505823563816)) (node (node (lf 1450033) (lf 108861181181966) (lf 1450033) (lf 1450033)) (node (lf 12618104422856315822150) (lf 909820590465564714) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3522845) (lf 954865386523361338))) (node (node (node (lf 25840603766799) (lf 16509747233) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001394393243) (lf 1044942875622441028) (lf 138001394393243) (lf 138001394393243)) (lf 136904835899593) (lf 3211625)) (node (node (lf 103364630364300) (lf 8560027915313891016712) (lf 103364630364300) (lf 103364630364300)) (node (lf 178126521434181) (lf 127556637229126) (lf 178126521434181) (lf 178126521434181)) (lf 139104933028021) (lf 1144003925214478352)) (node (node (lf 8560118005452542083208) (lf 6272631652368769122316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601103884) (lf 7231889378995314442276) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16980590836) (lf 810742501865848876)) (node (node (lf 16174686381) (lf 6272631653468280750094) (lf 16174686381) (lf 16174686381)) (node (lf 67626341195851) (lf 9224471022924181962820) (lf 67626341195851) (lf 67626341195851)) (lf 3162411) (lf 954875282128011340)))) (node (node (node (node (lf 891803995215036551) (lf 1144050655733727352) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 103915996881045) (lf 8560199055398266290190) (lf 103915996881045) (lf 103915996881045)) (lf 6376054863) (lf 3227973)) (node (node (lf 10035244966473436856328) (lf 6124958618387998687240) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12685107373) (lf 11409768490) (lf 12685107373) (lf 12685107373)) (lf 15772246187) (lf 3277175)) (node (node (lf 160532187676709) (lf 7453376393276635529224) (lf 160532187676709) (lf 160532187676709)) (node (lf 113263121064070) (lf 747687708432056356) (lf 113263121064070) (lf 113263121064070)) (lf 113039213249465437307715638) (lf 756694358065217564)) (node (node (lf 59926403915789) (lf 7305793435686459179020) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 9076843009546522525732) (lf 13893165199) (lf 13893165199)) (lf 3350935) (lf 1080959579020197934))) (node (node (node (lf 900812294115631238) (lf 7379508371979579588652) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 135252279746726) (lf 13557203018) (lf 135252279746726) (lf 135252279746726)) (lf 1925283) (lf 3293515)) (node (node (lf 1261056277933719577) (lf 81372988145672) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341879) (lf 134151425392676) (lf 8523341879) (lf 8523341879)) (lf 17114456239) (lf 3473789)) (node (node (lf 100617059377319) (lf 7305550241306580729868) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 882798995788300330) (lf 13490512009) (lf 13490512009)) (lf 136905775456441) (lf 783715955963707422)) (node (node (lf 25841409253391) (lf 9933275150) (lf 25841409253391) (lf 25841409253391)) (node (lf 1786070) (lf 9224480013630762303526) (lf 1786070) (lf 1786070)) (lf 3440913) (lf 918834390481076278))) (node (node (node (lf 42334217707533) (lf 9298077849736501100602) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 882795696850763812) (lf 12416622761) (lf 12416622761)) (lf 62129454243913) (lf 3440993)) (node (node (lf 981886983818403978) (lf 738675010411200520) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 11409391658) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8255365235) (lf 810737552788455440)) (node (node (lf 128104447402149) (lf 111060070252556) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053955576194228362) (lf 1126027460527210600) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139105067163867) (lf 837761900606865448)) (node (node (lf 3288703017) (lf 134149948997646) (lf 3288703017) (lf 3288703017)) (node (lf 5973401685) (lf 9076843012845057409066) (lf 5973401685) (lf 5973401685)) (lf 3473695) (lf 1116994973108994106))) (node (node (node (lf 1216014783430656015) (lf 1044943972181000225) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 855787295844155546) (lf 1126007668915257412) (lf 855787295844155546) (lf 855787295844155546)) (lf 1117024664621449384) (lf 3244397)) (node (node (lf 105014032031887) (lf 7231871349203642138632) (lf 105014032031887) (lf 105014032031887)) (node (lf 116561924391109) (lf 137452242026566) (lf 116561924391109) (lf 116561924391109)) (lf 139104664330421) (lf 774708756306296856)) (node (node (lf 1342130966160048171) (lf 8560027917512914272268) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 13758931085) (lf 765702103854563364) (lf 13758931085) (lf 13758931085)) (lf 2089087) (lf 918828892922937388)) (node (node (lf 3959873589) (lf 738668411462385678) (lf 3959873589) (lf 3959873589)) (node (lf 14698504347) (lf 1126008766681940038) (lf 14698504347) (lf 14698504347)) (lf 3309867) (lf 1117004868713644108)))) (node (node (node (node (lf 40134926016521) (lf 7822176175558769311768) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675520925844) (lf 1044913186124136462) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6375989279) (lf 3162439)) (node (node (lf 11879456911) (lf 7453124191697502322696) (lf 11879456911) (lf 11879456911)) (node (lf 12685058205) (lf 15570518120) (lf 12685058205) (lf 12685058205)) (lf 68727060930637) (lf 3424633)) (node (node (lf 125906229502117) (lf 9224281838754483224584) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1044925283839049764) (lf 57729259987013) (lf 57729259987013)) (lf 140204310192311) (lf 837759151358033948)) (node (node (lf 95119232770189) (lf 9076680866765797359628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695889) (lf 9224480012531250675748) (lf 1695889) (lf 1695889)) (lf 3514795) (lf 900818892459933748))) (node (node (node (lf 10403029131) (lf 7896017206044386557996) (lf 10403029131) (lf 10403029131)) (node (lf 3825655849) (lf 16509993078) (lf 3825655849) (lf 3825655849)) (lf 15638241445) (lf 3440975)) (node (node (lf 10268868744) (lf 10335879176) (lf 10268868744) (lf 10268868744)) (node (lf 12819325103) (lf 107763280150566) (lf 12819325103) (lf 12819325103)) (lf 139654084542638) (lf 3383707)) (node (node (lf 819750800901554310) (lf 9933258764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 1125993375666749482) (lf 128106595131529) (lf 128106595131529)) (lf 136905708339384) (lf 900809546275553310)) (node (node (lf 96218744414351) (lf 891794099609845774) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531274456747122756) (lf 882798992701292586) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3424537) (lf 981884785264377910))) (node (node (node (lf 1207006484530167821) (lf 81372988317704) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622825) (lf 1044926382948024358) (lf 16711622825) (lf 16711622825)) (lf 66528037642281) (lf 3539297)) (node (node (lf 1279072873855819788) (lf 1044919785072951304) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1548473) (lf 108864805060676) (lf 1548473) (lf 1548473)) (lf 68727597867061) (lf 918823943845543952)) (node (node (lf 128104984289445) (lf 135249326424076) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 6272640672762163413028) (lf 51132458688581) (lf 51132458688581)) (lf 1144052860663447738) (lf 954855490918711336)) (node (node (lf 7583703081) (lf 765696608578125838) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 8560181070686570725444) (lf 5973385289) (lf 5973385289)) (lf 3227941) (lf 927851485340483656))) (node (node (node (lf 113810124955783) (lf 76974940848136) (lf 113810124955783) (lf 113810124955783)) (node (lf 1126004372998013082) (lf 1098987170662613062) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1925227) (lf 3375473)) (node (node (lf 12751986830) (lf 9002758780282980319240) (lf 12751986830) (lf 12751986830)) (node (lf 1630279) (lf 135253487173706) (lf 1630279) (lf 1630279)) (lf 1117027413064843444) (lf 837759151089598488)) (node (node (lf 6862972516324592599178) (lf 9224110704167666089996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232104534031) (lf 8560172045895129923620) (lf 52232104534031) (lf 52232104534031)) (lf 14093889002893577273406) (lf 981879287706239020)) (node (node (lf 942133) (lf 9076545759876487626766) (lf 942133) (lf 942133)) (node (lf 6241869901) (lf 9224416983027188301898) (lf 6241869901) (lf 6241869901)) (lf 3277107) (lf 1080977171206242382))))) (node (node (node (node (node (lf 10872766598) (lf 981902377450422358) (lf 10872766598) (lf 10872766598)) (node (lf 1482805) (lf 9224137726864941989902) (lf 1482805) (lf 1482805)) (node (lf 6241820701) (lf 1126035154961088620) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 7600842271574581174410) (lf 8559919828922833928200) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4094074925) (lf 1108013061615042664) (lf 4094074925) (lf 4094074925)) (lf 8255266859) (lf 3178869)) (node (node (lf 1351843) (lf 8560054936911655288840) (lf 1351843) (lf 1351843)) (node (lf 1468229558850879559) (lf 137454523727976) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 69827109511223) (lf 963859940656201752)) (node (node (lf 1417261) (lf 747674511205515276) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 9076689887159191650340) (lf 1695947) (lf 1695947)) (lf 140204511772862) (lf 810743601377476654))) (node (node (node (lf 84122371432583) (lf 6641602572536254922782) (lf 84122371432583) (lf 84122371432583)) (node (lf 65424767508519) (lf 9224480000436622770190) (lf 65424767508519) (lf 65424767508519)) (lf 12987084340327049003040) (lf 3342663)) (node (node (lf 117110136316053) (lf 84672328564744) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 91270471270436) (lf 1564735) (lf 1564735)) (lf 13429788193594314407980) (lf 3187075)) (node (node (lf 1368103) (lf 9224479997138087886856) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 882796796765044774) (lf 48933166948361) (lf 48933166948361)) (lf 2039929) (lf 963859940924637212)) (node (node (lf 846773498580123812) (lf 9002902897670079692812) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1646737) (lf 9076563787469136674854) (lf 1646737) (lf 1646737)) (lf 3326217) (lf 981883685752750132))) (node (node (node (lf 13624270987) (lf 7527172396562072010796) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 108861987127366) (lf 3825541145) (lf 3825541145)) (lf 7986815079) (lf 3490133)) (node (node (lf 120407194837147) (lf 108860778528776) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325175) (lf 134151559610406) (lf 17114325175) (lf 17114325175)) (lf 13577380161132188991536) (lf 3539327)) (node (node (lf 57727112241189) (lf 81373256581132) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 1126007669317910596) (lf 58829174317131) (lf 58829174317131)) (lf 68727731871803) (lf 1116982328389730334)) (node (node (lf 11745419407) (lf 91268994875406) (lf 11745419407) (lf 11745419407)) (node (lf 16443416725) (lf 891806191956049962) (lf 16443416725) (lf 16443416725)) (lf 3440925) (lf 900822190994817082))) (node (node (node (lf 918828892453707914) (lf 11408850977) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8254906427) (lf 93468421357610) (lf 8254906427) (lf 8254906427)) (lf 13282160193960348811304) (lf 3309923)) (node (node (lf 103914386137229) (lf 7231862342004387381256) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 135253084520516) (lf 46734412161093) (lf 46734412161093)) (lf 13724918087124272185396) (lf 1080953530431176720)) (node (node (lf 6789194545579406164104) (lf 84671791464460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 747687705345048612) (lf 59928551710733) (lf 59928551710733)) (lf 114852675792889672658288700) (lf 1134999476013858856)) (node (node (lf 16174686383) (lf 84671925682190) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 9224416979728653418564) (lf 8120901657) (lf 8120901657)) (lf 3211559) (lf 1135017068199903304)))) (node (node (node (node (lf 11208351879) (lf 1144031964036055126) (lf 11208351879) (lf 11208351879)) (node (lf 7852171301) (lf 9224254820455253835790) (lf 7852171301) (lf 7852171301)) (lf 6376087631) (lf 3547567)) (node (node (lf 9346855575561) (lf 78074452492296) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 1126034057194324084) (lf 8389107757) (lf 8389107757)) (lf 1925291) (lf 3342709)) (node (node (lf 29140078370853) (lf 7305793433487435923464) (lf 29140078370853) (lf 29140078370853)) (node (lf 118210990497927) (lf 135256305746036) (lf 118210990497927) (lf 118210990497927)) (lf 113039213253971786519593014) (lf 1134996726496591896)) (node (node (lf 59926403964941) (lf 7453250294686092181516) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695887) (lf 9076707901557701165092) (lf 1695887) (lf 1695887)) (lf 1056881) (lf 918829992434565166))) (node (node (node (lf 92919001391241) (lf 6641611587432091074604) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465954168998) (lf 11409719338) (lf 104465954168998) (lf 104465954168998)) (lf 194621209395302) (lf 3195211)) (node (node (lf 116560313385109) (lf 882786899952435208) (lf 116560313385109) (lf 116560313385109)) (node (lf 8523341883) (lf 111061680865316) (lf 8523341883) (lf 8523341883)) (lf 17114734767) (lf 3309947)) (node (node (lf 1324114368627277863) (lf 6124958620587021942796) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 128106595147973) (lf 1098969578879221798) (lf 128106595147973) (lf 128106595147973)) (lf 113643749955257345633878072) (lf 1144003926019784732)) (node (node (lf 1433647) (lf 1098955282677858316) (lf 1433647) (lf 1433647)) (node (lf 14631485652) (lf 9002902911963730853926) (lf 14631485652) (lf 14631485652)) (lf 3326221) (lf 1144013272338382900))) (node (node (node (lf 1155085) (lf 9298077846437966217268) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 137449289449594) (lf 12416639145) (lf 12416639145)) (lf 7986798631) (lf 3318163)) (node (node (lf 837756402579759242) (lf 134149546344456) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 108863060230186) (lf 516145) (lf 516145)) (lf 7986913395) (lf 756694357259911184)) (node (node (lf 57727649128457) (lf 93467883945996) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314784459) (lf 1126008768829538374) (lf 129207314784459) (lf 129207314784459)) (lf 114248065300118170422165562) (lf 783718705078321192)) (node (node (lf 3288719405) (lf 111060204470286) (lf 3288719405) (lf 3288719405)) (node (lf 1540282755513507910) (lf 9002920928561263624234) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3359007) (lf 963872585778118714))) (node (node (node (lf 43432789811215) (lf 882796790993436705) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015911211163) (lf 107762072518724) (lf 105015911211163) (lf 105015911211163)) (lf 136905372803241) (lf 3309929)) (node (node (lf 103364630315148) (lf 9002749773083725561864) (lf 103364630315148) (lf 103364630315148)) (node (lf 178126521466949) (lf 13288439878) (lf 178126521466949) (lf 178126521466949)) (lf 136905641205973) (lf 734172511369134104)) (node (node (lf 8560118009301034123400) (lf 7231862344203410636812) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758980293) (lf 7305676355290286866468) (lf 13758980293) (lf 13758980293)) (lf 139105000128700) (lf 819749701120606252)) (node (node (lf 11879653521) (lf 7231862345302922264590) (lf 11879653521) (lf 11879653521)) (node (lf 1558312547588472923) (lf 9224480030123436720196) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3195179) (lf 963882481382768716)))) (node (node (node (node (lf 1122313) (lf 7526983229984559317008) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 909805197302775822) (lf 134702322458773) (lf 134702322458773)) (lf 8523604055) (lf 3260741)) (node (node (lf 79724190736521) (lf 6272532570977943535624) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107357) (lf 13154598980) (lf 12685107357) (lf 12685107357)) (lf 68726792478797) (lf 3342711)) (node (node (lf 99517413531813) (lf 8560181037701221892104) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661167575174) (lf 765702106941571108) (lf 117661167575174) (lf 117661167575174)) (lf 140204444672215) (lf 774708756574732316)) (node (node (lf 97318390292645) (lf 8560172032700990390284) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695949) (lf 9224416962136467374116) (lf 1695949) (lf 1695949)) (lf 3416479) (lf 1135002774548742190))) (node (node (node (lf 900812294652502150) (lf 7527082324569524437036) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 135252682399910) (lf 15570468968) (lf 135252682399910) (lf 135252682399910)) (lf 15705342114) (lf 3342667)) (node (node (lf 10330573028833030774792) (lf 1098959682066612232) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 135250937036836) (lf 4228243487) (lf 4228243487)) (lf 139654084772046) (lf 3506557)) (node (node (lf 819750800968704162) (lf 7453124193896525578252) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128106595147913) (lf 891806195043057706) (lf 128106595147913) (lf 128106595147913)) (lf 136905641238713) (lf 810737553727979550)) (node (node (lf 34637770711055) (lf 738671712278970382) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 7305793452179133595690) (lf 1744981) (lf 1744981)) (lf 3457297) (lf 927841589735833654))) (node (node (node (lf 42334217805837) (lf 9298086866831360507980) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 891802896105521188) (lf 12416622745) (lf 12416622745)) (lf 66527500755017) (lf 3473761)) (node (node (lf 981886983952621706) (lf 765696608175472648) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 134151828045866) (lf 1564861) (lf 1564861)) (lf 974963) (lf 819744752043212816)) (node (node (lf 128105521160359) (lf 127552744914956) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053962173263995018) (lf 134150754304108) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 139105067032763) (lf 900812295390167080)) (node (node (lf 3288702993) (lf 135249460641806) (lf 3288702993) (lf 3288702993)) (node (lf 5973401673) (lf 9224416965435002257450) (lf 5973401673) (lf 5973401673)) (lf 3490079) (lf 1135009371618508858))) (node (node (node (lf 87420906365063) (lf 1044943973859000390) (lf 87420906365063) (lf 87420906365063)) (node (lf 1126004373065261226) (lf 909835986312708166) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1080992018976014504) (lf 3309933)) (node (node (lf 10671571086) (lf 7305658325498614562824) (lf 10671571086) (lf 10671571086)) (node (lf 125358017413317) (lf 127556905664586) (lf 125358017413317) (lf 125358017413317)) (lf 1135043461982748884) (lf 783715955561054232)) (node (node (lf 1342130966965354539) (lf 738667311950757900) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 112713499443340) (lf 9076563786369625047076) (lf 112713499443340) (lf 112713499443340)) (lf 69827243728991) (lf 927836092177694764)) (node (node (lf 450613) (lf 7231871352502177021966) (lf 450613) (lf 450613)) (node (lf 16846119067) (lf 9224471024023693590598) (lf 16846119067) (lf 16846119067)) (lf 3326251) (lf 1135019267223158860)))) (node (node (node (node (lf 40134926082057) (lf 6641602569237720039448) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098979476296204436) (lf 9076842997451894620174) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8523603999) (lf 3211591)) (node (node (lf 9731940489) (lf 8559928836122088685576) (lf 9731940489) (lf 9731940489)) (node (lf 16980091061) (lf 1261676) (lf 16980091061) (lf 16980091061)) (lf 68727060930605) (lf 3449251)) (node (node (lf 810742502202319010) (lf 1044909887589253128) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 40136939708425) (lf 90170289127460) (lf 40136939708425) (lf 40136939708425)) (lf 139654621749462) (lf 900809546141335580)) (node (node (lf 103915460059277) (lf 9224254819355742208012) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679561) (lf 7231889380094826070054) (lf 1679561) (lf 1679561)) (lf 3547567) (lf 918833290969448500))) (node (node (node (lf 11476770955) (lf 8043591158634331406380) (lf 11476770955) (lf 11476770955)) (node (lf 3825655833) (lf 16778428538) (lf 3825655833) (lf 3825655833)) (lf 16443547845) (lf 3457359)) (node (node (lf 12349284500) (lf 90169080578056) (lf 12349284500) (lf 12349284500)) (node (lf 12819325087) (lf 108862791794726) (lf 12819325087) (lf 12819325087)) (lf 139653681889454) (lf 3408255)) (node (node (lf 1384489) (lf 738671712144752652) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 891820488694218820) (lf 15638012041) (lf 15638012041)) (lf 136905574121656) (lf 918823944785068062)) (node (node (lf 11745452199) (lf 1107966881724022798) (lf 11745452199) (lf 11745452199)) (node (lf 1531287651155116117) (lf 9002893906963499352106) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3490073) (lf 1080963977066709046))) (node (node (node (lf 112711552966797) (lf 81373256753164) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622809) (lf 1098969578476568614) (lf 16711622809) (lf 16711622809)) (lf 62129453998121) (lf 3162467)) (node (node (lf 1279072875734892573) (lf 84671523029000) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1548465) (lf 111063828348996) (lf 1548465) (lf 1548465)) (lf 66528305913909) (lf 927831143100301328)) (node (node (lf 101716168319113) (lf 137448349712396) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 7231871364596804927524) (lf 59928551710789) (lf 59928551710789)) (lf 1135045110511911098) (lf 963862690173468712)) (node (node (lf 7583703057) (lf 882790198889971726) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 909834884116725828) (lf 8120901717) (lf 8120901717)) (lf 3260709) (lf 963880282359513160))) (node (node (node (lf 113811198828687) (lf 6051162634893771505672) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548349) (lf 1107994369917370438) (lf 1548349) (lf 1548349)) (lf 8255283307) (lf 3408241)) (node (node (lf 270367) (lf 9224119709167897591816) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 137452510462026) (lf 47834058006599) (lf 47834058006599)) (lf 1135041811574325428) (lf 900809545872900120)) (node (node (lf 8633913991695816810658) (lf 6272640659568023879692) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 52232104501263) (lf 882795694166409252) (lf 52232104501263) (lf 52232104501263)) (lf 14093889002893308837950) (lf 1080958479508570156)) (node (node (lf 483383) (lf 7231889366900686536718) (lf 483383) (lf 483383)) (node (lf 8389369947) (lf 1098989367538319434) (lf 8389369947) (lf 8389369947)) (lf 3309875) (lf 1135020366734786638))))))
set_option maxRecDepth 524288 in
private def p25658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173630785cc8baf196c2eb46018c0618022d7c6030b5d169e30185a68b5b193c2d645a58c9e169231fc6830c7d18e634186388c931a7c32446458d3e1912314c69f0c511936359864c8c971af4325466d8cf61a2a335c6930ce916ae34985aa8ccf1aa433645a38d52168a32ec6a70d0d195e353866a885f199c21744278cba109a329c657084d194632984268c17194421342d58c160b52304c60905a903c607f80f08127041404940f381fe03ca6a6c451026532ce0838cb29a13041468440df8802037a66ac58f19a9324e12a8c9282ff042c0bf417d821605f26a5c4890695302e2c78c0a8273042409c413b821204ea09ec109027904de08481368243041c0904123820e048a08fc107023d049608381248307042c0c14185821606120c0c10b0301017e150805e9a93158c2af4ca989820de425d460d85aa109c654860c9a8f04a408846058c0a0b526a2c2d50c1e18326a1c39500220c626a0c48b0ac134fe26084b89a7b051c0984d3b890a121c23f8bcc9a1f0d7c1754c2582163092640c4d71a5517662ec81108cbf197c2174c1f8216011468745938b260d341f48c1f076918d66408634983f0f2c60f4d39986a0d3266cccd9060d34de66b82ea9a6b14a42894d33829604c2698c3f506b11a5633d86948d5b19ec3564d2f801a001a60ccc1918cd34b60c681769a570d7c6254cc3822a17662178cc30bb134a660786129a4f184417746658cca10ba692cc510261348e1bc834c8cd319a421746618cc210ba642c35b189130762448c848c570c7417545c1885e307418340b981720cac31585c09a43006c0eb80510b31347e27984369a3b0a942b844c58b1e131268dc4f50add33ae21d8cea9a33094405f436d85ce0db206fc101050a037a68bc3db01693456082805308160382689c101051a01440704d11878e0eca2dbc24b07ce109c2db80b48bd711442f581309a1f06f40c245bf865e16fa670cce105d9343601f80068c57183c31545c5880e1712685c6850b73196c2dc4d0983be0242683c3f506ad33f621c84368c4b11043124c738206092c1f380b519fa14ba35bc6b70b97196c2e5424988ba0924263cc73098d341621f84369873010c61c4d03878a0bea680c10101bd1a8e02380068b8b040c2e245bd8d3e16f2303c60705a916fe21d84728b33040c2cc459d87ce040c351859d0b7e02d2323c59d0c8d33fe246835899fb1a8c67dc65b0b7d337e0238cde99f3041c003465585220382321c3cb076115a626e85688b2f165c32183be8b6f16f434f86548b37166c2db45cf8d7a173a016c02d018133de02680068b8b02e42e280e08d231aa43484cf584461452679c041000d331e66382ec99e3041c220812299df02a427b4ced99ce0baa675c33d05ed33a61778ce7998e044a612c04518493396005800699c730742174c15885e30541a44ce1998e04422e2c5c50d6616ea340c59b0d01337e007800699bb012c0034599812a16d42cc85bd016d336e1848cd985da335e616861c99ab077c2634569851615a2669c69b0d631acc3584cd1983205da667c2ef199b186c665c5e3022933262fb8130998f178430cc64f0c31167e2cf85c0998b0bac308c42f0c22330e353865e998301140034cbf8092001a62dc03d000d206e1b0818b011e206a2d0c6a70b4117ae2f58c5b061132f60218006997711bc29f4caf995a32ba65ccca501c132de01e8064996b109c2bf86bb0ca1329e1618ca6981b0b8416c8c0c996710f40914cb183c206aa657c13d02cd326e64d82d4995b041c0848166995700f40304ca98b3e1972653c135045d20b62c4858d10591a762cc869c994b109c2e286b30ca5328e64780da80bf017c0764ca1884e0ef43298c9f8d66190a32cc59d0cb2109a64ec2d50afe326e30286bb8d7a1aea64cc43b05f1325e0f4829b022e069264ac493086d324e08b8c918536086a647c5cb05aa16743054c8d820e08440a88122991703040554c8984b60302643c4890902299a642c349187f30fc0bb4c8389062e32640c64f0d5d179e21785e7025d31fe607862e98fb123c21b4c7b8b02149263cc48b086d15fe2c4857e98ef1acc2e24c758b1e1314639c2d50d021a0c3044c71878a0eca355c6930d5531be01f819d00c131b6220843698d719f431dc6bd0c7531a62f686738d4e19ca312c217024917c632786248b2316442f84c67836a05e22fbcc4f0bc916562ca85f698cb17dc17585950c35318e244834d187e05e2630cc35060d317e2ca85ea98bb17ac1858c5b8b2a189a2d8c6a90b6131661bd84811887310c21746318d2618c22f1c5950bc5315e0c68c55822a314e62785ec98a310bc2f3c5e70d521982627c6a70bb116a635385a8989b0f140584c4b890231262c9834a982b305431845fd8cf617f2623c0970012311601d80849887199c61e834c988330bc1754c3f8bea30f632786348b2718d421785930ccd30ee01d8c398022001a61bc30b186b187c3174c3386be30c61a582ef185f18b4616c6a70c2130ae01d8097010930a609f812e984f00ec612c009000d308e01d800698430d7c1774c1f885e0c2c60ec6610c3f1aa430f45f18be205da60bc42f182e05e260dc6930be1304e2288c128cc7198c2174c19885e305e2f88c158d26198a609c133182317bc607c6a90bcd3036084810b0395302e0ee845f0989) (q (ReplayFast.packedGroup 6 0x2ebe227818d0cbe313c6d88661181e232c33ac22b0ce92ca62538dd10cbe313c21785f11ba22ca40048abf13ee271a594c8c11ae22b0a4fbc37b18b20aac18544a780060634008800d094e27dc2278663183605d446c8dc293ef129c55e88d989163662253c18d094e113c331865f1836313c0ba8db10c8706d444744a7894e313c321865e894f23642538bab1ae223d246ccc1b0cc6190e2238ac2894f06340ba81af02ee098c2458d05094e111c6b886630cc223f431886910a521a9c4558575078a190c28644a79b362eca02ecdc913ee01742f085dd189e30f460d866b0cbe11342278d8d175101764fb84a7089e198c60d86310cd6363402e486f869a0aae1e58dbc80bb113c33185ab0c6219ac0c68c1b02ee05d415581b100ba06d40d782630cc21a446d88da907d20fdc1a6837918562362253cdc913ee0996229818d165221bc5d4848b089a198c3308c1b0cd61a440bb817504c60aac5d783b51a82157c1e585750ac6143428a84a70482074c1328c74975f0fdc5934b29887606342458437000a2ebc33c86730b2a197c0bb844d04c62ca41fb80d50766157c15283c30ae52ebe0c68d491b5a306c331844d1b8e0d6c1a583e9175e0eca6e3c43b05f62ebe1e18bae9b5b35246c6c43b091636b46c64d498876122c0c686370c621654331844d16520fdc6a48dad86b6329619c82f693ef32944fb405d831a0d9c02e8ca7022212a40808291028e050c63a4ca5831a113c3318c1b02ea06d40d7817704c6197c62786610d2219ac318848b1b1a363c1ad8ca51b5a0fa41fb834d06f2371c615c9df1856258a6e3c18d1b6223626d6c44f0cc6306c0c6817704c619843488da99a8215d41da844f0796373a652c48b035e36c465283e9069a0de425d83a505ea0f146d5888d10f6308c21982f6994b32946a04d47828e221a652c575089e0ed41e58d4693ef06346e48dd10cc6306c0ba81af02ee098c32f8c4f0cc21a4421785f10cd618c42458d8d1b1e32945d58ba9130235c447a89f707d20d146a0855f0aea158c25383b50796143422d830293ef198c318834d18b20de461589f6994b06346e8865f189e198c318848b183619ac6c78d8d06b605d40d7817704c619843488dc705ee10cc21f8da91a82157c1da85750ac615cc1e584a7054a0a8c28684c1022212ec1c7839d08ba01a46524da989160fa41a68379097636a46d5c3a9099a00d4019825b02d136a66d5837b1b52308c6d64dc7891637443318c1b031a05d40d783991b8d37462268447175937266e68dc898db10ec197831506f231b26e7c22b0a2937361998dcb87160c526e4c38b062a372460d8663065a37126e4c38b062a122c0c68175035e371e1d284ba9b8b113c2238baa9b87113c0da865f1132313c6d84dc187860ec26dfc34d1b7b0fa41da4ca5927206d44c2467f86320e6418b4327864e3292288c18d1aaa0d241bc8d5f044615042458d650bba044408a813f027206bc0ba85ed0ce612a425584c103ba0a2c28884c509ba19fa6b6c6631ada197a6ddc33d193136e6175805b0b5e186a6dbc59502e936d619882f89b670cb418a4db1828a04426d7c39705ed36b64c28d71110136ae5d68d7111ed36360c68d8c9b5327ec6b888949a7f187c3488d3f0615369e34e86c0845b06d40994227845a089c3064d479a8e14526d2cce306112ebe6cd8bae9b470d7c60a4da18c22343a6cfc47708e6367612e853a98db31b41a446b1981619fe2b386b10cfd366e10781149b3310ec21b4d9786be0bac6cacd650c2930be61783489b27004400689c5117e06d40a585e69b2300440068ab113a2232c0da81450bcd363e0c783671b1b35241f4834a9b170c941844d4982ee12ac1318d489b130c6c6874d878652236a6c2c52909cd328e2238ca2986f0dec61b83489b071a04262427184da09c20a8c21302a233c2138c27105c5360610a81249aff05441194d7d840e047a6bdc08f00b535c60c68d709af3276c34f8b1a9aef04f411185150aea35d625f8d73873612e269fc3790a2a15d425f4cf582ee05d413181af00261a9c09e857519e9143e28784650aea34fa6b8c14d022135be09f81109adb306c6278d509ad716b42fa4d69838e04e26b3c31506360baa6b2cc1b0c6219ac654c175069212a40d78ca89ac70a8c2b94d5f827a04ec0d7813f1abd358618d83790629357e0ba85f398a60442288c4bb096e06bc2ba81750a221a542f94d5d8bc217d46a84d5b86be356662083489aaf185433584aa9aab18b431b8c4f1aa716546a8c11102ea353e09f81af027134f62948d318cc21a442894d2389161af268bc56309821292231c50d08c615d426084b6994f063c1b384aa994714a4271849d08c531ce1a4831b18db0d6c17b46bd820e31b2359c03d01c60352354c36706911a9e2458d41097e0fa4691469f86f60c2a349c0e301611a2e26186878d02194a05cc3e5017109260ee82488d07040465c467b8202328a33ac44b1a7916de08185b68cb7093c65345c587c2171232ac04b1a61193e2c68c728c1f040c68b436d88060db22b4c58d0ad1180e08086548a5f1634297452d8b1a14b206dc10101b5037608080dc81c30404070457b8b1215ea2bec5890af915e62c485788a5716342954095820a0252048c105012102d608180b4816f040c05b45678b16159a261c58f0985) (ReplayFast.packedGroup 6 0x32602e8107091610dc2268da9035e1ac46e88bdd02720d7c08d8d650c2a0bbc1db8a790162001c1d980c916912d064cb8c5b16811ac60d786b109160e2c25f46b19b52017424585010b062ebc1b38d650c2a2ecc6e28b2b07ee1ac25d7c05d020e2ebc09c8b2b18b626125d7c58300ba14046db8baf165536de0838c5b175e26126d6c9fb197a2caa6d5c3f70ac136a602e81070916110c21b4d95853607841714d7d827e35f26c9c52909c930a633186611836303c0ba8187185204826c8c663085e18c42f882f09b1b277c18f88909aff0dec1a44d79863e23726b6c39b0629359e0aa81389937326c2be4bb382722ebe6bf813c96f70ca4687421382c2084c6784b3f8c5a30b46104b19830e048252bc18f00b526de21e8163066e11da33ac18f1af514466db86368a1f0d7c5d7405d8a2201742808675001e004c0058b3f085e17c430c89b7155a27dc4f7850f112526de21785f111de0f1452b89f7136d19d633a805d0a222c6459f8b7a88d711ac25d4b7b885e18645bd83b718422aaa5bdc48b0cc21a4421785f10cc618c41d983b107d20f2c1a58d7706be071c5bd89f713dd2cfe2268aac963319d402e8109091614446cc8b190cc610bc60d86310cd617c469f8b3f078a2eca639c52908c52ece52b893f13ee308c4db4b3f80ba042424585110cea366458c86610d2210bc1d983b107ee0f2c6bb81c70be235e258cc44d088e2e0a33acdcd00ba042424584370b22111433a86610d22198c3188c1b0a222c642798bb30abe0ed413183cb02f206bc6bb4b198cc618c41d983e907ee0d2c1af8b188ceb3734223805d0212122c21b85110b222df42228675078e296233ac35f07660fa41c5834b062a18b418d8c2d1a1d14460c6805d02121504280848b086e144421d8c73001e004c6b386750cc618c41e983b507d20fdc1a68b3f06f6277a6b3c48b0a02113447783b707a636341da83f7167d31ce02e8511031a31cc6b6850107a6359a6c7c5610ab60a642b94d679ace0ed26c6c18d06be36541774d67889a0634084848b086e10ec6aa83e907ee0d2c1af8b3e99eb17b46278d9a99470a7c2b94c739b9a14425d9c3e9075a0d341bc831892f3094c29d490f9b1a018a446cc0b069921be19983148a2301740c685410a0214440078013001621bc33a842f0cbe17c4627888d12f235c448789f7113125e650489f717b922362f888ef078a25e46b8888d13ee22c24bcc5f113a227dc576486f889a111c576451180ba06346b6886f00ba122c0c6844d088e25e45ee8d5506be35941a5861505de0edc1fd83b1079614424bcc447089a21bc02e818d1aaa25e45d982f506b60d2c605c3e907652ece1e28a7892f3122c08484370a020bcc477c3d3076121be02e818d10de198c3308c1b0c621a4467a83cb0632302c18b486f8916111c2c88dcb06362b840c68d968b230cb46e5450f863e343a178c37b05e1118e09c813d027e088c28743038b22177211bc35b05e908d611b82d904690bc6639830680bb2ecc22786630c6201741af834b07d2113c21786190d61017602e8aab1766118c02e82f10916000c22786610cce10bc2f88d051b322ab44fb89c500122ac455a88bf0a520c940a5846885e32ecc02e8d67089e198c60d86310cd634fc32f865d0cc2199c21785f113ee0bc4496830310de25d464c83c5127d21be1158c0f089e04c409f814b10fe026c01a4303889e0c6c18483cb07620ed41db83c307d225e46a58339194625d2178c22b0916113c21785f113ee05c4331863105e219846c783030cbe19743338c0f1a9a04c443781af02960f2c1d883b5076e0f0c1f48d4b069a0de417f84bb194636ac4774d8f891610ec17b835b06960fa41da83cb045621be607844f10de3532181c9f3184610cc17c83c514b10bc6245831b06060c241bc83cb07620bc41798437000a0e941d384bb00ca018c0f08d8d8542069a6b3c46300ba2ab269fc48b1b1d21be0d78d3e86070c6c437830288c72ecc22784631ac30d7c6a4c663085e18c46a0c61918db0d2c615c3e90d630ecc353c3b705dd118e02e8aab00ba118c5d944e187860be2231c4630d4e122c27046a7889e364a270c0031b32113c6c844639556113c331863108c60d241bc8db288c7372c22786630c62122c636835b09c21984348866706360cc460583190796118c29486a70942119c0a586b111dd1a9e245844f0cc21a4433386630c62306c0bb817504c606bc35385750976130428a812908cd302e1bc830d1b7d13862708a58976701745534baf9b4610bc1bc86191acd2ca61fb83b28d6310fc1e182fa89c30f1419682f480bb15040c6805d0cea111c2a0818d06be13842f085dd0c3230f460d866b05de0d241a581750952103c1fd81d3098a19f4323c64b07dd13860c6835f022a044435885f50bda186461e867305d60bbc1a584ab09520f741fd84e118160efc32386848d63063408a81f902ed19d61af8663085e197c318866b0c32313c1a584ab09520bac177811502220fec14584e10d61129e2fa82658c3230f41758d61069101760c6805d0cea09942278663183618c43358175036a363425380091395129e227865f189e36c4462426580ba19d4253800304ca313c32f844d11b22ea2132c05d0cea129c1324675965206342278663183605d40da8661181e2ebc004867513a1))) (q (ReplayFast.packedGroup 6 0x308c722c13b058609346ca4e438886048a65cc00b1972094409d4cb980620e9c65c4e29859a03ea6f2c19d0302060c6f28e289c8315642c342c7858e161a71fc36105d538c6128822e9c53067469a8e291c62049271ec049030538ee0d781809c6700040c181810242049471782931c6538c61498e309c73123c0c04e3786c230bc1774e35892a35940c08e33857a38c60f182e29c5f049412a81209c5b057c0914e2b86520baa714c19d1a6a09540924e2787a60ed2712c0130629388e04780229c43003c0e3813c9c3f039c0334e1d842a37b270dc1210536048a70cc1550241385e00983189c1b14fc2904c1f863e0baa0dec045037a003c2478e0d183d38561f983b49c2706fc0c04e11891e060a4cdc1591335383e24784be9c17004c09c8e0b0309383609c8e0b8302382615d824f1c05381e16280fc9c0b0afc07e4d65892a3592701c1e9052a0b8a700c15508f137fe22683089bfb160428f4dfb87e60d5a6fcc35f069137de15f80cd01f137d628d89789be7122c67e40dd80a603726f8c2c70a3a161a6f7c48302e919c60a584690ce204c26f6c0e7015537ae0c78a571ad605d26f4c43308e9379e1f983b29bcb00fc0c082bd0305378e16584b69bc302c413ec0ad04f7095c060422184f60b5c13e421f84420b7410f4ddf86b60de41aa4ddd98da1392181c3030229371e6e386789bb718643464dd989d2332c3474ce799ce0bb26ebc3f701a137560c78c1c9ba710d42ad80cd0ab937462498273030503860708d099a12373e2cd85c88d43092c1f3852d098a1a04350412f829604ba686c10b1a1937262628d0b0125371e2ca81769b8b11440974dc384d2305a6dfc4d5085d2cae2498b2a9b7b00fc0324db7869230f42f04dad86c230526d4c0130275365e01e80e300cd362622f81109afb112418345c1863a17026bbc04d03060d5c13183e90a9d17ae0a285ea9a0f012c6834d65809a060a6a0c01b0b31269e1bd89a69a7f0f141d84d3780260c5a69ac19d0241335615c857c9973002c0a98036992b042c64a4ca982020a3402b8cb898fb002465e4c73821631f2636c65d0cbd31861348178988b003401a4c29828e04ba611c1530241144624485108ce3317c33845118a220d22605c4470cc52f760848436976733341754baf899e34d22f9c5f302ed2ea666a8d0b1a112d1630882ec965701241398184964f332408849f78cc2199c23449df808603e24d3cc6106911b0e34086c29347054c4cdc00b027117660c585d8932f34dc18345c1889217024cac0e901da0a740574983852e03b24b2c2a10355258e009813c92670b2407d48778cd6198a43ac31b08ed205e12882308d0f0edc605450d836a30a2232c2bf04e90ba61e580d3876e0ec2064c05d020e122c064843d086d03260648da901a6017424584470cc618c433086670d22197c32e8c1b02ea05e413184650cd634fc2178619020e1af4174868688cb061c22385290a1a0fa46a584a1094611946be8d9285d30d7c1a583e90ac2157c2ba856305d21292286c4470a52205a174c447076a0ecc1e583b70a1a116c17448178ac2157c2ba85630a1a138c358c3cb075f0edc1d746879336316c5a244638796046e1fb83b481a7034c22780c90cc2303c227822b0265034e0648da900ba046c1af84630cc6368c60d86310cd605e41a58d3f07d20de4245835f04c6157c2b184a5098212ec08380d306f6265c6d681c713c9118e08d835f091603242268463031e05d46cb8d65094e17d42f6861510ea21dc2d68c3d0ce60bbc52b8349069612a41ee83fb03be103c34384c488c7046c1af805d1b5203244d184630bea30f46a040d386be122c131855f0ac6034c2554463889a05d40bc80d3830e098c24586bd08c626140e381c512ca0fdc2af83b301fa15cc1e480e501a5118e0838c5b16562d24131835f09161af4231862d06960fa42af83b30ae6328c1e482dd054a047c05581530181118e131835f091630b433984630aba158c25284c1071612da231c4b51b120c5208dcda915c10326064811b036a111c3318631085e18645a0805d020e36a422386630c62306c3358d3f102e277c6118962823701746d484471a46198c3188c1b0cd634fc33086910cce10bc30c81af0916041c0b886b10236118c1af8da316f632a41a58379030e0fa425f84bb0b06130425285630abe24cc13a8293052e047c1d083a9027e01a4233831d130524ce0838cbd18b62ea443c81530271118e22386610d22199c40b8463164e205e65e8c5b1265046e0d7805d1b52111c69186b10cc618c460d866b1a7e198434886670916041c035811b06be368c1bc837b00e601c425f84bb0b06260c62d80fb07420ea440b4983888e269c63989828237111c3318631183619ac69f86610d22199c21785f10916017408389950236118e23185291689265662d89f713292ea665e8c5b125d046e4fb8ba88193046c0644bad852609d208dcda9036a01742278663183618c43358d3f085e1864083811b16830d7c6364997997a316c49c411b932e308c50440c9819201742458da9035e046c3318c1b0c6219ac69f86610d22041c5d68d770796198c3188b4106be36f41a54bad97562eb44c28da306f60de44fd84bb07523112064c1af0192063c4d1c05d020e113435889a318b62d22358c48b02370e2c25d83a50629) (q (ReplayFast.packedGroup 6 0x121c2448c009ec70d840c58c3e9ec30d844ac4f5f89ae2b227aec20f1d593c8e1038f2291e709a44794d8183363602705c1bf091e382a7adc53109f93a4e1b584aa9c8b06740924e219d2613e26f2c26f02f9359e6b38155024639140904d95891e37920e3c395038e36547104f5984b214f27abc491086d3d562258abe9ea712046194d51890635427a8cb01087a2aca7a7cb0908822aca6c4c36b032a36227a6cac708722b0a7a3c4891e8e35727a5c18d02e92cfe59f8cba9e930d7c24082649e8f0d7c1324f4584ca17827a1c2db034d35460c68d5094cb12042418a649e830b0c0e54c8f991e345279fc5270aea147a69cc2530a7d1a7e1bd8d390d3d3cf60ac8cb89e773cec21e844116053cee558843915693ce6580843916113cde2248f249e6b063c0bb4f33831e3ca2798caa108722a72665c19519953cbe4a5844312a130a64ad843f12a117de0a385f718513c96792865e8d73167c35c4f2d86d618aa4bfcba5032a25fa795c565160d3ca624181769e4f05bc08f4f25985a18aa791c5631dd93c86241848717313c7e59e847f167535760c68d5c9c77051c21885e10bd2044471d8c289e3b2b9421d8b0282bf057c108811e9e37051c7384f19863a23b2235c431038e11ac65c4f1789ae13645ce4dd9829a376278ac31f060d362621786630cbe18643358c4f1b120baa6c5c4491b152d96228844916c93c4e05f80309b1336242544f1186360bd2787c2c901f13c360df813c99cf0edc6734f0b86360de47124f0986360f2c69b49fd93fa113c2258a1e93fb27ec22389fc9e0f3a3c2334f0581c602b2781c04106e20e141aa4f018902184277fc4331a5d3b96772821a83e707b40f980649dfb0a6c0d34efb84360a740564ef98c223a52503ca071436121c5014ecd863a3b32772c29d05363b9277bc29304353bd609f81129de70a6c1498d649d83086c12b80ac9d7f3afc2408ec09de315942a74eef890a3692776c115095619ac2ee41b983720b8a775c0e7033e0182774c33f00693b9e0658ede9dcb019c771c3a300c13b8615d82e29bff0c7c6ff4edf852e03aa6d0c481063e368276ec5810ab53b6e16484be9db3002c62d4ed780c60a840324ed5859203f2769c61b05dd3b4609f8223026d3b3e1ce84ba9d9b0c7c44f4ecb989e30b432e811305da11842734ec98b02148224cc49902293b1e0df81389d8b0c7c1764ec389120d32760c48914093afe50b84831405397e020838706e20d5271dc1871c7537ee1f98e5f1bf53af6242842e9d77003419b83169d730f441d84dd98226137c2344b418c3230f424dc481168112660c38d96892f3ae424b82ef0c36185c2f1866d0932045224bc49b092e376275cc6650cd2349c33685e309d2128c08a4eb78aca12aa75ac4811ac1281e2428489140d3ace240835f1a4d3ac6224831d16893abe757848508fe285a757ca1b09022882756c2691a593aae13481769a5b063462a8d2c9d530f2c1118ea78a4e148a752c5750a953a8e244850c9aef12546bb4d5588523552263c105098d1a2e082868a8c0f04143034da588923692713c0111c4d32a62058ca8819312040644da38902368a05cc103017109262c682488c130aa43044671889619c271ac04d1c69382e70589629b27133c6c94d85899e361202ec48100b9329e2408ca69a430f9469045b78b1a16da747c1df1d1d39760838e5c81bb102c06e4df98486183a65dc4811bf130a62258c28975f111c5d74c9f84ba32ea148c3e7193d05b6206829082d705b4170816a9ca7122c729452b87ce14aa0dec1bd1c4137ee2488dfa9c3310f470c4def831e37ba700c43d1c01383e0df8e0e9d4312241a44e9f88a20c22301c40d0c053a7616280f89d370b3407e4e9984be14fa6e8c0491ba13a5e12f80be9c830b047204625820e189274ac32905d93a4e15185709d230b6c170822e9d1f024468584c29d1b0f8c22d852c9d1707840e54e8983a61312304c28104761822743c2e105be086264fc24b0a5916ee64f85ba9d0b152474244c783be131a742c2af0af53a0e2c085609ccf01147334e8187a20ed273fc39319fd130e0ef84c28d17077c3454e7d87860eca605c4d71815373e6e7809487ff0ffc2a383f09cf7058c0904607848e181a73cc4390a6211ca73bc4390a6211d2726c47f1c99335620f8cd49be737cc29d4e758d023922249c4930abd181e00c81db0c0e02da739c59b0c1139c622881309b4b0c746d24e6f84ae029c0614e6d891e12ea6f9cdf30b0d39ae1eb8415084d39a612c84f10a7d34b62418d2c9ccf123c0e181849ccb0e7c18a4e63885a0c0a24cc49909d139861ab8e5f872e0d62681c4431a05397608581a90ee9396e21482eb068e0c1a72cc32f087611da72bc15508ed39560ca81109ca7160425b45f78bee0442728c53109f1393e00184369c9b1594268887790ee12aa61fcd4b091230fa303c5bd0c0d159e20f82b901e50a4614885668cdf14c423c4089865214a4176866f08d1021e0438001011106b619b800d062906a60d482df035936e61b08db89c9700dc1d380309c93077c262452b849614aa0d0c1a103460b8a68dc29f1a3519be30c866e9b2b0c6425d84bd091637c26b4c3a51ad932e60078d68984712341c9835493471684011415382a6308c4d18123038a32e46ca4e4782a6002c21e8d670246) (ReplayFast.packedGroup 6 0x14dc81683a700060c54299810b04ba096412982dd05b223cc47f827507a6046a47fc2d905ba094c12c825d0a6e14cc81683a711e610d482183f7165213ac2af48f3821609dc81f87990ea21e6c3ce801f11e623fc0a38ffa91ff0424085879704d223fa81fd03f0212041c82287710f621f1c087801f11e323c411588e2a08b41140fa9038a08b23cc08781f50edd23ce083810b11e62392821c537205a0e9c12e825904a6138452a90430ea21e7400f88a689c310cc2705043a07e043c820c76f03ea1dc281fc753207b07d43aa503b845628f281cc753003e1eca81bc77705fe1dea81ac773021e2952819cadd15da0ca44635031828a2292817c71f0e4e0bfc391502d8006097412f8e4aa0570e9c01b5029820e042c02781a501de1bd402b86eea04f07c4084810704b613240b450258832107c4075023886a12fa810c3611fc13dae59480f89b97078c0e54ce18006372a2c5c58b02122b240838ab706360e9c1cf83d307620edc80f8ce111a20cec19f8ae71ed62c12670c3a7073e407c1db81091592041c55b831b028a338457383c51479407e0858ad9020e2adc0028187031601944ae458b82162b640848ac9020e2adc0018005073236cc1d383a5073e0cd41998ae711a22c140b581450d9e1d8c3ac836106be257480e858b00c911c60848107002e006c00c879d0ea211c40b5501d836a3a3a663ccc70229406e219839f074211ca52ac109020e294452a88a914b20ca40a58756a0331d8c3b2845b0ead405e0f48caca02b000c01984330212041c0858efd034e02ac16e82a302ce1bac3f384f90f5a1d9c00e88b6a0270a6413b501194b6063c49f500f832a0d9c72e4cd3820e042c0f482950349019e12d800500ce018c0f4802f195915a6122856909ba334a806c2a3020e042c0f681a69517083c545500b800a041c08582952002018c0f581a6a01331dc68050078316261a4c5ccf502ed1ade35b816c92fb042c803496f820e042c4b7818d13160d7c4c7496f92de0d7c4b94545820e042c3e487f90a8a3ffc4be8195031e2de27ffc107021626447ff8b988b970b542e58d0092fb041c085897d031a264a803cbeb04d22ef24c8c10b136609a44c8500580a2014c3ba5003886a12ea800c107021606a21f8c40f07e12f36083810b16fe062c5e6836117792dfe5bf836117193ffe0c58bd89d0f041c7434bad857e2eb27fec8fb1ff708ac4914ff983be024a7fbc2df05c2087217dc3c505f53fd66f884be9fe70e646d74ff18316366a7f7c18b02293fb62248cda97ff2ffc1078b8c9fd734142b94fe9854a03aa45bc8a9041e22da490c921041e23b2741c48b1d053f9e1cb8ca49fcb0fe41da4c45866e31127b3cf651a7734ec7b3848117a131662248c5898bb114462e8dc49fc70e641d28e529fc31f6c21b4fdf829602227eec38b06253cfe23f856509a2199433686ad09c63cfc2a54fdb865a0dbc1aa8001062939fe0238e7e9fb3111c6934e37885a38da7ebc48118293f561e8811a9fa7134477841358862160476481350971385e1e88e169fa3324c01c4c23808e308a7e7c3611a953f361db8c309f9706fc71c4fc98c6e3a827e3c4810d5104c62278130982330446334e638316398a7e2c20704c6081269ec4471a793f0e2678c4a9f83004c67c4fbf82aa04da7dec48902e919c62948670982330441164f7b82ce11da2fbc1b50bed265e18f8451132d376e0098f7a9b0b376c6c24fbb84ba3ee60f4816e8d4700243514cdb863a336a7dbc3e91a213ed61e380b0822f045c08c84fe9cf710f473d4c9d883616240ef8c9c8a47148c2c34fb384ae028c05f4fb18aa6161a326c0a5017d0fc61a283fd0ca219341f8432b85fe0caa7d7c2ff0705131626286c38d8615f21f7c6bf0c9a0fba7d6c109045d3eae37e80069f5307a40d24fa78e76001a7d2c29704e9334e669852e9f470f1c057417d807e06740be415b832e056c090496583d225927d0c25101813e7e08981f702613b861268ee099e305546784f9d81da02aa7cdc43b067211da0e0c0a7017d06e60e081b8997f042c65f4f99887e0bea0f3c2c303ce0b8a7cbc15519653e561ce806298f737f463c8c7b04a610ec29f4edd89163b72666c2ef032a333217dc2fb05f13e4e3fb8e5d093e1fca7c8c36106953e3e23c847303e232b27c6c277057e03427c5c44906110bee1cf82fa9f1310cc12a825908f13c063ce87a105fe1e92687cf011a1d3e1e2198d9e9adb0ccc6b684728f2f042455d47958f2a1dac24f879699cb04246724f85842e33c2593c44b164d3ade1b58eb68bd70c7c2f54089888e0222345c58f0d15131e2c784c69bd7120c6f54f77889e3dda6fdc4911bf5394621c8e509a67112c6994f7188723dc27b2c4831ec9071e00781c69dd700fc7754ed982123b6272fc48d1cbd3e0e06080ae9deb3bd423c4f8181c6033a7bfc257043533de0858cf69efb0a5413a4f7b87220c52593c147164d0c661c883189ef3081c05980ae9acf10f46b34d95807e365266fc10919bd3dde115822c90eb114430f8c0f060e21d46e2458b830e17da2a6c5890b1615327bac48d086d3dce35685de9ee314c427b4ef188fe3bc27b7cf6f17e612245e44f6f890e12145e24f6d92a60c744ab4f6b828e3382337c13f0cdd3da6244848515b521d609f88749ecf3d9469d8bd89ecb)))) (q (q (ReplayFast.packedGroup 6 0x192432c83cd08160bfc41b839710711a6e804869a9ffb0abc20b85051969191e2a086469ceb173406f42338a0e08cc418459f8b3e02d2307c4891fb117462de860e81e30a8c14c829f10660ab4152882301e2102c41b839f07460e841cb88351032210441c845b00de03cc73a85d481e30a8c14c829f054a208c13f80f120121742078c833055a03c27d8d0090ca13ebe275853a9f33097c0604f0184be14ea6f9c50b0af52f1e20a8fae970b145c29d4b6f8a2e37ca4d2c2c11f6125c64b889a5178e06544c64971970a25c40c78b6e934b06340c589a49be737cc29e4dc985260af41714d9f8092382a478c0131b9923ae2188d9e912b063c653854702ed14de1e18f9884a714dc460403184a600c4219825d04be0e741cc839b1f4611dc3d3c8ff0f0f23cc47886c88a6f08ac468447183ba07543bf428b85020a2c3eb43458b9e03ca129c03104b2097c12988eb0df211c400f86d5074e1e72129c25f04ba3e8c01880030866001421a82590a6e1e8444a83150f3a094c1d483a30f5211dc1aa82f70f3e117c488891712320b9c78083450f460eb43d3425384be096412e8fa30a6e1be444a879d07ca094c3cc803104721b543c381db181a01ac04985b50b7a02da44ac25f04b209747d1853704a61e6401883a7074a1b543d481db0f0e372422988fe8f0f1b543d08003021200143c38085025201c444a4dc9981a01ac6e44fa38006392a475c03104ba094c12f81f711d53e1e21984c908ed23ae37d903900320e9c36b453791d600c447f85370006001416c853506ca132447e85871f0e30341d380831763046c07c48eb91d614dc00185170b7214e247ec435099212ea475c537020e00c400184330212001421a810b05ba0b841b2892111fa051c25b83a907420e946b481a706aa0bdc03288eb11d2239c810887e91fb23f410788e286cb10d426484b680630974001825f006240ac1b2467d95f6083c557436586ca096412e87510a6e19f2018c25d06ca09643a885370006097c018867c8d0b1b3c00180310eb60014398808300de223a33ec107117e083c467436584ba097c379810304b21d44129875305ba0b64720875b06ca19f41cf83a50eb21d8c2c786850a2e1d7c1ed903d021609dc2ac854107e21d82342c435096d19f63798e410eb6040c3a9810b0eae0f9400d86cf07520e8c3b187590b1e07d43aa827504ee15041f883f70ec10d9612e825f0de6390429b853906ca000c2dccdcd07a50d96229875b0de6040c21a875f082a0f6c26484bb0ec63e1c606858f074e0e7c03586cf0eb2077c724867d0d0a18ec2dc865907020d940484705956e083c587453784ba097c38285370de62ec4720c39d07322966367893f80361d5a3eec7590ec61b3c00280650e9a015425088888a6f1c1481685370fba0e741cc88f311ff042408388ff11951f8608481070fc23fec47fc8bf028e23023f0c109020e1f8455387fb829a2b0a3f0c14514b11f763828397073a097c49f87008e0b14cc219825d04b20b6438287dd0eb6106c20a840f0ed21d7c3f087608fbb1c14299843304b20b643ee87a10836105420787af0f4a1f843d347dd85b2097c129825904ba14cc816870511fe0b743ee87fb083639023fdc10b0f6e07d478c87cb015609d406580c50ff6104c3a04e418e0a103c20a825304ba14cc16c825f04b240b447f87dd1c823e8c78c4e4188661ef43e287bb0fc3161c2a883ad09fd1f7600f80190fba106c2078ffd074e40e43f487e103ea39043e34ffd8dae1bb437281f51c821b623eec7dd074e1b7a52cc14b04562e5247fc003000a1bec37c87030836103c38887091c8207d47d54705820e042c12f82dd05c223fc3828ffc91e3007437f470584be23fc38286c9127e1c0412e86f304b21be412986fb205a14cc0848107021e0e7c37f801d11e126c6528814b14b124fe12f825d0de6096437c8005020e0b74170835b136213ac0579029206a1bd4032810f127d40d6083810b034d26c6364810702160b74170870f13623ff60d386f493630d6c0028107030e043c02a84a300ca25da47fc7050a660424083810b04ba0964129825f05ba0b8447f8ffd0ea61d443679035034a1d34143839f0eb2015481f84eb0ece128c4c3822b136140fe057875d01de0f84201871510be1a0a81ac25d1ffa1c1447f9035073e1d6281ac005020e042c16e82e106b640d27fecbb111fe1c1429b8005020e042c12c82dd05c200647fe839f206b069c0324ffd8daa041c08581a50da2043c7fe839f0db93ff63688109020e0e9437384a11726052c5b34bb184b2097c7d18bb08a8b1dd42a287f687ff0d141ff4bb1a05a14cc29b825d04a62ec478c87529763041c5d888b3028e22a278ccffd1763042445548ff89c2000c18a8705205a14cc29b810904ba094c47f8bb11e321d4c367801b11563ff611588b89ff704247fe48f7828e23d418e88f69e33042408388f311d222cc602c147115523a64748f1911cd2ec612c879d04ba1d5c8168537020e042c16e82e1034e40d247fc25904be3e8a479c019003e1b6a382c25904be3e8c81685330a6e0974129825f074e138447986ff0df61bcc38284eb0e1e04241d483a30e161c0424e845f180a08ac5d84705874e1bfc08481070e0a0ea41d1870b0e02117c1738bab122205145be48f3820e042c16e82e1034e) (q (ReplayFast.packedGroup 6 0x15241f783cb06be116426c84d7098a1a0c1e88a330cb22bd2341cb130cb228f2262c31d098a18aa32cc3c71651116624083cb1b4a3ad4240835f0882111c225865907a22ab45198abf1a220fa41a5862d189e30b45bd82eb118e116476c8111032a254a32cc48106be2adc5798ac90026367c1328d5d15b1171e2a483ef0872110421f84db0b8e0f445708a371e622ac45828d110a5e135c1f48af706be1204695834b089e30f456180131aba19166cf8ad28b8f10e421f8ae10872171c54e45c9932a02b22e3c4390a5e2bdc21c85c7078e28da2e3c549087211041d98b2907d217242e38d2a8b93136458345c786be12041d983e9069618b46168c3d15da2ac460f845111962b0c672800b1aba0124569454989b63ce41f7843f086615241e88a39153e2b8c5858d11078e14bc594844709ae0fa457c8b0d090a31241b089590b8700f407186931a5e09f22a4c549153d15ee1348f628a9310fc571843f07de0f2c2a48aef165214bc57c83ef07962c3426c8eee8a930edc1e38a6f1fda29ea297c4310a5b0fd40258e6089e70c7479684c599ae3e2a212c449186d108e0718f94880f112c0a38b270222313c100865e87df10fc1da83b1011a0fa41db842307de101c5228a4f1c2a3d4c5244423811a28e41da808d087e11fc21183f5084a28c2259c09b010510961d883b7076a0fa40468c331469108e0468a28880f0fa408d83f514ea3d4c54243ef9496046c54643d986ce39321e6c2cd01f10f0620b8df2877b344c0288dce8707160424584b8869f3a24635838285a7104415a85070af6369c296427984f2088415e8180855f40ec51642a98596161a122c2db0b0d08ce2b281d18902063c1348dc7194d03c61f2801b04861662070ce491a163fe206fc42d085630da046c3c7076101a6122852e80a713ac29f402d85460a7c0298819074e20d4016883b074620dc17383a91082163c16b827f05ba0a6441982a51046037c203810119420a8c14f805310320e7441c83a7106a0ea442082a5104600b441d84070eda0b7413f82d7083610542078845107a20fc2a88b6f1be2161c42188310a02090434d8e8c80a700b414f82a30eda0a94411829910660b7413f82d700d2108c0468835073e0e641d2883710722104029841b082a103c0ef8845107a20fc2a88b6f1be2210c4188241055219ea046c2d704fe0b74152829f05460a64419802d00d2208c06f883b080e023468085c70d3a1914070884101e220e41cb883705ce0ef2078c29f05461db416e82d708361054207841d108a20f441f88270aa22dbc7038587108620c428082411d19038613f82a505460a7c411802d1076101c14c82d7106634042e3864505ba01a406f839b074220e441b841b081e0b9c422883f0782154426d856c811b0b5c13f82dd054a0a7c1518299106600b40348423104604043b6806b011a20e420d8415081e211441e883f0aa22dbc6f888431062090415480e110820e842578837105e014c0e8867a81c3077c22d8c74811b0e5c1cd88371082014c6848d1480d3208c06f883b080e040403488410b1e3ec2034c08d104620ec20383a5074220d441b806905ce014c34182f510c5037e41d876d08420f741ef83d5106a210c41e839f074e0e945b788371032210442282af1a2a170c2e486bb0d0215fc724850108a614f2016c2a505460a7c4118101053220cc13f802d10820e941d483a1106a206441b80df084a0f8c1eb8843107a13ac6fa8c9f106220a415481db047a323a06fc2a505460a7c411802d10820e8441b840b073620e41d48819074a20d4080827f1a2a17242e6859b01be0a94151829f104600b442083a1106e0ea440c8053074a20d42c682d3108602542758c9f003a20a206fc4271cd6103c41e83ad107d00b615282a3053e208c08082991066163c1a7883f080200b41cf8397106a20e406f883d1cea39aa06fc2a305320a7c41982a510460d3c41f80df05460a7c1a7883f005a0e5c41c840f073e20d415288230802163c080876d053220cc16e82d70b8631dc35d865107c6210c7d78b6f0a023a14422402d85460a7c1528823069e20fc200827f05ae20dc016840f082620e4413839d1032014c070806b01f900b6151829f053220cc1528823069e20fc2c782dd05ae08cc42180f1104e1004080876d01be31dc32883e307ce20d440f802d01fa277c003423385460a7c41b8233108a0d3c3b682dd05ae2dbc1da423385460a6414f8833054a208c1a7883f08020b741578549082208cc4218faf0a020fbc2bd423385460a6414f8833054a208c2c782dd04fe0b5c2088549055e12cc2bd850104650d3e15282a3053e208c14c8833079a210c1a785410aa2211415783d9106e102c7fe83ad107912ce20581010d7e1b1463b86591a2a0f8c40c83a710690f661d1839f072e206441a883903be116c20d84c4869f15b415183d907460a941a783f9078632ac1bb434f85460a7c1ec876d069e347a1ecc2a3053e0f341528823106e102c2b684f3075a0a8c14f88430b1e0a9441181010eda09fc41e83d91ffa211421b84b3107210547d84ffd87b2163c15282a3053e208c08082991ffa20ca236c0530d050f362c784eb0ada0b747d7850109d614fc15282a3053e208c080876d053220cc2a085510aaa10dc422846d055e20d41d6883d07ae105c2bd86c10d8a) (ReplayFast.packedGroup 6 0x83c2428841086225644a98eb506be2d042b28ead06021abc2a7894f030e098c71e484186c235241a5862d189e30b408a82eb032a062c5778ad508a20c7c0248ac519ca233213ec0e30d263b6413e481989760aa425b46878a5e08dc1f78a351476134c40c8a2b041e28e42978a35103228ac2188b410bc21a343578115030e06540c6893d145e00f46e88183147e098c2b28ef10d0e13a240cc43d147228dc75a85dd0896111c40c8a328a970c24217450383163aaa272c54b0a06139241fc4d909a6300a2c9c37b0b250d1e08d8b2907960edc1a384c4907b010c0248ebe868f0c746d2834719b120ee26c84d3181119c6115867090730ca40a68ce6861317c430c8309106f0f2c06982ec9067120c418c18f19a120be1d883e91f991a2e16f82e104350c065d98115060236da2eec48106be3cda2e1c35f134d1526194814d19d9124e2f88619060e377c17543df8bd217942f885a50c32195c1838f8b0046009417582ed08d2119c20a83e708061a2a11bc23707de14bc1ef85490b8611fc2ee847f14ca124c54245dd98e20fdc57f45498a5e08dc56f43df846e14bc1ef8adf08762bda1efc52f046e0fbc2ee8adf08862bec33e8af9146a152463883c507ee0ec457f83df0d3517762e1852f046e28d429782370bba31c456f45dd8a5e08dc2ee83b1078a2b7a2eec52f046e2b7c1e583f7089214bc11b83ef08862bec33e8aaf0a922bfc32f842f0aca313c32e85f109ca208c08945c38a5e08dc57c449387ee37441398d630925116626c84d317d90f7e2b28363888e31b46c9426788920dec7eb423787de10c411b8f1d08b210ec2218a3710d621a45588b01078a31c41078b2907d22c1c7568ad30092099c08a8187032a060c4ab826b01963b0434942678aca120426985e10bba177c6278c3d0d5619b432f834d06963bc42a584e909ca106c1b1826707be140c65a445987de08dc78e84d314622b8421e8ae315561204107845915ce170c08a8c4f0cbe11342278add11e22af22e1cae3030e06544a8846381c620ba22cc3ef046e3c742698a3115c22b8c21e8aab041e1164240843107a22b7423183b316520fa457485651d5a2b3402485c3022a061c0ca818312a2032c417cd97074632aa2e1c5e10bba313c61e86ab0cbe0d342a5845106f215d47078abc88c70fbc11b8f1d09a628c45708ae3087a2aac107845907a22b741db83ad08c62ba42e181150bbe19b427485631db9170e0c3818d1ba22b32231c3ef046e3c742698ae115c610f4555820f090210c42b28ead09d22b34347866d0092178c332811508a2061c7098abc88b3120408d83b507622ba41f483b70aca13a4346868f187a178c1a5811506b60d9c0c38d9712a108de1f784590b86152411b8ae315de0f1463883b116520fa41e88b0d16161214231423787de170c2a48459090208dc5728af1078a31c41d883e907a22c3c231c32d088e321417a423789020fbc2e1854908b208dc2218add08c6111c2258ae70b8e2af2231c65f0cc2198c32e86910d56118c57383d102360ed41d88ae907d20edc79f44638a5220bc1db84e709c607dc2b2851308c62ba2417c3b107662ca41e583e915d22ebc0ff8ef0846f114c1f78445105e2ab41e28c7107620fa41e88ab7088e3f0c1968236905f1204107882f0cbe330c6278195031a044c0a3814d106220cc0098835801a2302419c43318b6001c024894e90632afc4a98ed9118d20be1078431088e112c4178abf078a31c459483e915ea3ab45678049037e06040c2818704c604547b98ef0905f209c5648829878a3ae2413c0130b21170e22c83ef146228cc51d844309a628ac51c820f0902170c223844b103328f451685c787a2004c33f45c38cbe330c6278195022624f40a6803d1dfe229222cc3ef089211645188a3b0886134c5158a39041e120432f8cc3189e0654089893d028e053401e8a2d19ca229222cc3ef0a9211645718449078a31c41d88b2907d20f2c5868485085e31242f8835b1e223e2a2a4c4d909a62b9458883c5165111662408449086610bc2f88c3d08b2170c4a886a90a920dec1f489cb076a32f41e580091f160c9446245c38a920fa4638454988b21204224865f189e10cc62c8c4906ce30a47978929041e044c65e8147029a0024007888088b3112424086630d5610bc2f883ef0866038c22c8443078a31c434980ad07d2095c6248c9106b6365a22cc0e318b600f45728459076a034435983cb1f1620a47024459807a120422483e907ee31646248ae913960d6c778806304c601dc06743ef8866136c21f83ef079615242e384591032209c2408a311a220f1c1f483f715d213642e18add08921a7c2178c49139617c41b38f8b185220a61928c271189170e240843307a22b9c2238c4906ce170c6144827903214bc22c843f15bd208e2308f8a9033116421f8a9688b3171c2a483ef0796116440c835f090213145148a991a220f441f48aa3069618c4605481988b2171c2a483ef079611042188a2915362a4468883f3154a136423f881f15320f447818aa31292111c6c444598b8e15241f783cb0a5e116440c831d1f16187461682ed076e2ca457f881f89b211fc6d2481988b20fbc29785c70a921a6c22384d715d614bc2208433146a2abc68883c707ee2bfc23f8d890b86255234dcafd0d070f4457544598b8e))) (q (q (ReplayFast.packedGroup 6 0x14bc21e8af715f22bec180811b07622bfc1db856508fe13a4346866d0c321994176844b08920c6c5608d3715d50c06297843d15ee2be457d82e5079604741bb895506d613cc18086830d360edc29c8529165215b457f856510b10476297843d15ee10cc01e8c5b01c60c241d68693015a047413d802700c10c26071803d07961acc0688e0500ee108c0318aeb06b61312180c3cb06d613cc1778d850d35036629783ef01721a1c11b8aaf0cfa036418083b706120eb4272895506d63332184c0b90a5e0fbc57d84d3046e1a1c557867d01b20c041db849705ca11141848451158210a4218811b076a2bfc1f485651d5a13a456884c90d1206fc25c86ab1d490c2657583090d360c361998fdc8613113c4788ac0860319f45578afb1652210c57f89550aca11fc08cc36b032a3bb206cc52f15f102e611b80b901b23d447a784d302322bbc2248347063a2c341848ebc823302e406c8f51046e046458583d102360ec433f83b7002600345868ac5119a12142258ef8823302e406c8f51046e0fbc2238119156a0c34553830107960ec433f83b7001a3f7c45f430d8866004c62d894b06c235242448d9f15510c06223822b175e1a5c34a8c5f0cca04cc2448485035e2aa45958ab8823302e406c8f51088e08dc1f78b090232004c0068ac5119a04d61948670823310cc62d8cf9104201246a4848915a9036618080b9046e0b941f78433168211ac222867701b20f4409a8eb502323cec582844f1586004c6cf8c5b15a6255c65380c91e5504d626b84d3161d046623583d1168219dc2fa835f090214bc172843308623ad422584471592004c6cf8c5b15b20ddc4ae8d691bde063c0d784a9027212ec22a8119061a211a06cc23708d60f2c1af8481060202e41f7813509a63ad41a480d908f63cdc2238af288f72bb42268b0486930d24576845115850d2679b8f54826b3cec2628af081b308dc235868705ca0fbc1808445168217d4240843301b2316c67c8cbd009204d44ab86a915a62cfc0c78177076e09a45948b06826b1a1c11b82e507de0c04222846b01b233e4024843318b62d0433b85f506be120479b8953159e37bc0c78177035e12a41348139027a130457a8df5026903661e5835f09020004005800f08f6185c30a85ab0c620d2c1a483e9108203643548f3712a6231c4e6808f00b11aa6576837b13a1185e17282eb2066369460f88ca88f7003c00080e30c2d0c0605c8687046e0fbc2198453087a3cec7a884d31d6a2d042fa8301129600f462d80e308d611ec5568451154e003c30bc27d09cf0eb4420447b8026139a235c3b507620fa41db8f52860310f41808aad05ca14bc027837708a63d441af84811e7610f423583790c2e1854318834b07d20ed41e888f108f5185e1af8c2105d60edc18d83b11c4a139e1e8847b954e113c55b446b86be1204354862d185a30841db8b290ada2ae42b2838b10ad0c062298f5106be120421e8451154e0c04354862d185a307c45f8ce5133601240d78def15510c0621e837906f611ac4e240b98d0e08dc1f780b9085613640fe84d709a62c44587811b16520fdc1e583d1076e2bc4272895b1c6e336c1bc8b030992394a05cc687046e0fbc05c830108a63ce475a8b410bc217d423d895b032a045408881f9027e3ca456b804909ce2bc42288f4d197233944ea88cf011e0c7c6dc44e780923ce40ca84331a5e233c6d88d9f1e9911ee219803d18b6038c23d8af11dfe004c4678f4d1b62061c7718d9688f73ce41af848108a23d3476c800f119e275460f837b185d0c06086823705ca0fbc22240b98d0e08dc1f7820f06020ecc1da83b7079602e4272847b1096061c42286130c36185c30c8c2d0c3e178c336811309ce208c1b0818b109a2b3c57680491c76152455f8ce5118d213621884c515a601246e88181160e06fc2428ac308a2197a411c9571046254a422c84505d9212e08a8cc70bc21864422c2ef06c23db2272c03d01c61acc06882bf01fa02646558063030e0d6c667447b87de08dc343820f060202e41da83cb07660edc218882105de33a4309861b0c2e04fc30f85e30cda045427484e7030e149c2728845032a062c2648ad508f601240c0831b037e3a7c56248458ac6256475a8565089a257c76e895c89cb254c0ca8aee81730ecc1db83b50a5e0b9421982fd07a2108c272845306660ddc41082ef19d2185c09f866d09ce149c23d839b1c4a0c5411a80010022210405480a5017120861af8f60817333a4425884d104208f400f80b89083034470280d489cb04341728444884700f407186b3187638140684301841e0434343823707de0fa41fb84e51ea62c342428c3106b60d8418088410846255c765862d0cbe0d34225844706f2253470b895c884700f4071884300c6108c1d683a7062521064ac803d1086108c1d6833306250c0611b83e909ca1a1c10783f71ea62c342428c3106b60c04577803d01c6365c0318187198e027c18f88cc89cb0fdc1f4820f021a1a1c11b83ef076e210c272895f108a2c342408840908b0edc1d883d107ee0fa45868481108913961f78687021a0edc42183b107d2083c11b848506020f44422895912ba3ad45a085650d1a1abc272484586c235241a5862d189e04540ca818b16162b5422780491c162b12421c0e30d2602b413d80bb013e32446554301846e) (ReplayFast.packedGroup 6 0x10d4083855d04b2185c3e287d90cbb07d43d7461783122a2c08482350a0a0f6c21a81070aba096428587b103f21e62284c0310a75141628285090f890f6e40a850b0f810f061d484b683132a2c08d8aa282832a2c08485410e8a1d2c11a8739056a0f0436085bd02821bc41ed865c82832a2c3a580d30e862e0c3a28541021208d439c82b507821b1c285858903821cdc08482350e7208ec083810b10da2b2455b820b1a8a2b640d8818902821cd4399873104b6185a5c1c7450e962a2c08482350e72142c0698743086a157400280031f4e042411a8739020e07d439b8aa309ea087c05480ce9517147c018852515160b0c7d64b2b87aa2cac3ef4a8b95160e6c1c14a8b8a4a10d454582c3097d2a2e28f80311f5a149215dc2bb1f59204e08580cb1f49128e25084a31025296e0838a8b14b52df61ce8034964f13245934b6f8da601bc3c84b3f820e3bda595c3dd07ae200a593c10902160e0c729838f03951cb60858f7d0196402a204c40908161cb24cac433086a041c1b5896f132a0074368462b8fee1dd43158720957f163c2c6881093ef041c08489a913ee05340a28baa93ef042408388e9122123de16582bd0ab923a647b88e8936328b48188a2a934f269c4fb89b08ca304141eb86508a93234455b8b050a922b9a2cec59d05212a167b88d171cf129be1e8831293eb0c7c74f43f389220fcc1a8492d925a063c4fa41c184ae070252bc217016116a67e38367011e18b42d48a5694bb004418a4a5981c632aa098c22b026129260418f0f010909ce085804904e62cac00380d700f63b52522c18d1f7927de0a2814d14b916ee12183bf0b7602d212cc29f04b11a16084810711e6269a059c0b314b21a124efc1f102d126a64d488e906520c7c5c149a991ce2df40a58b5e934f22cc60288a8932b21fc443814717ba220240ec5891935194e1ee83e5103918e6275853884bf097c29e436d88060f74329863906d9218e0a28147120d2166269820f1bb9215e4c789a9031a25ca35bc01f016d13b62c484170a1632d212cc25909da086a301c6b70c0521462288797086d0d0648182e511ca1e5c084890702d60d040a3884d863a1d5a425c44b028e08da423c52f05f521162268dbe870b0e147ed4843842e18947c28fbb09f9208e21d82fa903f038c05543bd83ae0ef2357c48d06320004189839f06a91aae21884fc8d530b6416e82768d4b0e641d38082875f0c7c72d8305069a0f2c1f483af05d91a5e1fa8e608cdf10e4337468f89ae222a09bcc93026d1a3615d82c5019d1a266e482c9019d170e24085c28d0f0d9c61b45b782b216da341c1e1034d19b61e8867e8cbb08fc05a462b83ae10341de4617857a380a2ffc2931dc106b621d8fe7035917a6197843b07a23fcc18945e5887a041c21b45b780160cf467583a3006916ae16b82df039513ce1b5818f095513a61bd830689cb035c068829701dd138e1b58c1e898b078c0b382d9039512a622384cf0a5227da24bc18b1f7911ee126823105ae086a235c22b1a65115e1d08e5288ab38bc0dc8e38880f136423f836887df051c1b483df840207f411b4369828e0d8e330865f181e313c7cf4349811e0d9c6f5434788920c742f485e50be2169430c86571afa3e2c012862b08d210541ef83690b6d0c2626c8dc2823b047418e8d78823b361c5a440d99bfe335c60f40b9809a37ea016cefb015d00ae05c83ef14522a84269802d1536036454b843b088631c41e28a9d15222a7c1f483b1041e00ac2238449023900ae2408c4b0cbe330c1ad8367189e061c0c682f51292044c54a8d0d029a36f401588bc81b302e406c8a9e8603051c11582379992044a06cc0b9005a2a6c1f78aa109a610c45a0846b1d6a17842ff80d9153a10f4548820f022a044c0c38195031a252454a803f0302060c1318205025606fc54940d98bba111c08e402d87de02e455084d301b22a5c01683b5076238541f483b7154a08dc548843d153e2a742b2847f060213a427181f90a52153c55186af1e7e186422b82ec86031a3433686190cca0bb4225844906362a4c6ed8a98846f02e454f83ef01722a8410780d9152e00b470a8aa507620edc26985651d5a11fc2748a9502321a2434789490d56178c1b88115030e35da06cc3ef01722a842698a29086210ec2218c71153a2a4454f83f3041e2a94756847f152a33dc06c840719862a4c2248013153103660268187032a35944a4827906e6387a016c3ef01722a842698a290862036454e8a9f087a2a44107802d152a01346fd8aa50aca11fc08c89491a1a08dc0c38d6504f20b747798ded1dd6009c06042378796045477685db0bbe0d6c30f866d06aa13a41bc831105ce0c1454c402d87de02e45508a9d087a2a441078a9f086206347568d2d154a098c1f9855f005a15ca06cc0b9153e0f2c1f780b91542134c11b8aa50aca11fc40f80d9153207dc1e88363154508de1e58dfb1bce010402683b712922a541b584f309063f6408eca9907a22a8a06cc3cb07de02e455084d308fe207c54c83d11a7a2a8a05cc3ef046e0b94297868701722bec26980d9087a2be457b830103f207dc18483cb023a0ddc4aa836b09e62bac341869b0a72111c2948851106608d46cf8ad0861314bc08d83b507622bfc1f483b70aca11fc77886af0d4a1aac30c865d0cc60bb422b84e28603)) (q (ReplayFast.packedGroup 6 0x11e4320875b105a0fc2408c005074601841bb438d80060e3418a47ad8ae6157213ac10b04ea0a5c14980aa8e5b10cc0848107195a05ac0f8847283df005c00f801b0ea21b540f78cac8e071bbc37a80510d911b4e08281030d911b36152868083d7000c00281eb03c20212230c4610b8b1e1c367893f0de511862198479020e22dc3d587510f3a118446e456b886611e40018037020e1bcc3a8875720321b3c00d89208a0b042408389a689431c2c37a849f0e1d0bfe250875882370014030876d0e321d443d487ad0daa014424f87448187046c06182d91761091e00180330cfe042408385970d9a1e1c0a0c8811a8e21fa061c703099a10d41cd81410236030c123856b102d091e06184db0e06000c1d483a5074210d4002839b028219fc08d85410aba156c15f88130e5a018c02b87350c061b4a061c703099a000c1d483a5018600cc65683a108660bdc21a81410236091c2ae855b057e2cfc40983b101560f22123c00307520e9401983a108660bdc1cd867f000a041c80685731946019413f82a505fe1b3405580570e6a091c47985c5079222dc3d140c38e060e841d48141023620440618875201a15cc152805709920e8400283a900ca0e941cd80030cfe042408389df1d320794366851f0a0a0f6c4d6888b029a25ea43ac141023621b621a855d1bee156a061c8110e060e6c0a08109020e0d944ef808d03ca030a40bcedb05c5204638183a507520e841cd8141000619fc08d8109000a041c08582e105ba00c4128825b034e147c1ed859700ca1b343fd85731016015c4bd8989028e26b23fdc2dd05b210d4085855d0ab6033413a470382821fec08d42ff85fe1c0a2edc10702160b5c7a140578bb6015c3ba480d820e042c3d7894288cb042c232480b886a1ffc076856b052e15723ffc435018e03142b047fb886a12e425b838f1da91d860018399073a00d43b086f28fcf0014032810702162f545ca8923135a2fec50f881b17c9141608482c5102d0f6e28283db10151416282880f0a0e1eea3e1c7c31022117c3f247c388ba11843f1459d849616723b0c3971c821f72383c45d0d410bfe083810b0e0e1bfc17f86f487e31d9436786f30eb21d841f383f08aa300142a847c1a06e1dca2a8c5510aa60352250c76309421d3202bc5db00ae1c5a3deca1714160d8449d47b789ba180a2edc7b700a2176a3dbc6cb00aa1c823d7d011031606344a347898dae07d436c43f1820a0fc2340c435018e1a022edc0570db9128e25185da8e8b0424083898712ee05144444057a00a015c36846d38216041c0d486d30ffd18ae31586dc8e871b4400d86f4805f042408381ef005e059a195c3d706551cd6083810b0e2e40bc4b846d3820e042c406878305fe1f9a366c10702161d7c3a6875b05fe1d5a363c05509423a3a324c0030212041c32446b58eb62f1c3ab4681818a157a324c25b006605aa2edc77f093a1e0a2acc3a90ab1162e083810b0dc61b4436f86db05ff0bfc4b8456983c612ea0b6c60302da401435a8d830dcd156621a839d07aa01e425d43d5821210d4085839d0d7212ea1c0c59b0c7e1a04048838106ce130a1e7c2291ce506ee1c78003000a10d404283a9097506261c7809d8006001404e414182360b345d8409d83760274042411b8006050433f811b031200c41ea853d15e6156404089d7079e1cd42b4839b07522dba2b4c1091592041c55b843320060de41cb8399073a21d480f84770bb635ba2acc005086a0b2c25a84b31f0e0e7c1aa858a8967000c0848005020e042c0f181670966072a237c46f0e6a01c4366446f80e601bc369445b80620424083846f13bd079600183a9074a00d20c4c11b0282000c2198109000a041c0c486a5010237f41c784af010611cc04d8b050c8205ac80c41898236050408481070216062416581cb1bfa12d40f181e5156e2b244eb8597160a051c398875b00de1b3a0c4c189023604241ea8235079e1e240ff878a87ab16040a043cf8212042c56c8ac9036a275a040c003000a02041ce808a855b116c2b4411b87aa050408d83b50ab2140408482ad04562a4a156c109046a000c00287390f620ab43db84b5073a1e2436b808100da270a156c739055a042408583cf138601cc36343cf8e721064001800500d61a9407987b30ba60f5c17f8649079d1b1e03787890dae0b2c35cc1e50395191e1158b0e8b17162c57e4641821223fc32081450ff51906084810711fe2a9c0a58ab08c2f218c472814b16e5165e2198479074a37a2284c109020e14240a5814d13d51426084810713e605144fd43d5828216040c487cf021208d40ff87ba877f10cc083829d043233bc10d42af952608ac5514189828215641da4141821210d40838a8b0312050440782350f76141c4058031055e1e9412c86c70ab90abe084823503ee1eea0a0c189028240945458109046a14141ed8617055e142c28484db0b2e155c27587bd0f720f541fd86470c820efa2cbc109046a14141ed82af0a16165c28484db006210d42a0855b0f86023405f8ee70df61c6c0b686b91bf1165e28582b90a0a0f6c0189025020e15043cc8b3f04b213c426d87c30f72165c35f857c8b2f0f542028596855f042411a850507b600c43e2822b055e1ebc363cb3f09e20ec2157c10702122a9c10782af011a2b1a30bc1891516042411a850507b6) (ReplayFast.packedGroup 6 0x11cc324401f8036007c15285730036024400f80c5054a03543fd84eb01d2196407740e9854a000c0198109000a041c07180f100ca406c0b580e881e3000c01984330212041c085900d034e11cc0f480e9934e02b63a9903d0ea1024600d801f018610d47f480ad015e03e416683ad0ac1007e00d800301aa00cc0618433021210d40838681003e024427c8031015a15747148517031214f40b38f86815b0afc13a8ede8123030c340843501220eb42ad855f059a09d2048c43301d20f241ba82f6803f000c01980c30866042421a8107015e13fc0758edf05be0b742ae8167170a118200dc00301aa00cc3fd8433000a006c027806300c2007c05580f102da13fc1d080ab012207340f480ac82db030c219843506ea0e841e484f9075a00c42ad90170a2e11dc29e40f1800a006c0308063086a041c085900d0546069c0f08397097502b621984770156000c0198109020e269c37987530eae1b3c329823f1a81007e002801b00c2018c06a8107003e158c12c90151ac61284743401f815a374c00f8e9a815b10d40ed855d1c52007e083810b072e07ac77e401b818610d4083801b02da076c00f821f0b9202b41d6855e815b05b4651801f82da035400f81870ff6041c078825909ea11c405683a100ae2032078c0c3003605b40ed80d5000600cc07887fb086a157471481f1095e06ea0f8c43308ee11c428b8f5883b7042c5d6416d803e041c08580ab101a1ebc533819514a50246001803308660424083816d08e602440b5826082db10cc084810701f700c47bd853e8123000c01984330212041c3968479134e15aa00fd001003e006c00180d500661fec219876f0ee61b443a1823f07ca0244078874d03b6229c2e4859900ae0e8423884771cd1024638b8109020e042c055876d116a22ac45488ad10ba0a24241822903ea181c2f9401f803603543fd810702161bec0b686c90dde000c01986d300a2024407886f30f0e08f400f40f18212041c12a872d02ce1a2c74384f10b91024636486ef00a2075c00180330da602ac37c887b0f0e1bcc0788cad05b20b7401880fb08ca1c3403586fd0b1a02442cd860881e30b7c23281f50df9006e00180d500661fec084810701e200c40f780ab00361bec36486ef0df208ec14481f103ae014443d87870de6116c0b381e30e161bdc2c782b10cf507c600d8107021605b60d486f48037035407881ef0156030c00180330ff6006c0b68dd303e2090c0188003006610cc29f824b201a405c23b424b800600cc08387730eda1d0c45b42438212041c0858531035205ac342874c83e300c47d78b2882db030c01880d50866042400281070a82145c5c285510a7a136c27f84531f0e132480b81671bf60f0c38b8783039a0ddc0b641ef820e0fc410f84f11651006e018800300661b4c00d879d0f321c6436a81ef047e014400fc85b079d006e01880030066007c00d871f00a21b6a00dc18700ae0e5c1d08287048602ac369871507ca07c400d80510d9a3c643918729045208ac28b8c9d0e5d07c614386cb0dce1b7c2c78789019a1b94200840f1f61007e14382430156000c0198109020e092c38a887b003e006c36786cb02ce07340f8424b850e090c08487b30e3e1b6c0eb81f190be2504114867a81e3000c06a80330ff60424083810b0c5618e4125872d02d607c416e825508a606ac055864f01e21f9437f87b30e3e1b6c028859d128103c63fd80d50c5618e4125800300661cb412a8109020e05ac229810b03e20b740d5864f05a61c34374868f0f56075c07842d38ff6000c06a80330a8218ac31c824b0e5a08e412a8109020e05ac229810b03e20b740d5864f0e2a02ac1f187210e061be40fa86fd019a1c2416987110aa2180c26e870e8e430424083810b0b3a1e5c4a0818b14a11676115859c8e2b1bec36b8d210e351b36084810702161e5c471818b1101193e05580030066041c3c087730eda1bd43a188a9041e193a125c00300661b4c083810b0eca1d4c3ab86f30d9e1c542c6824b00360f3c0d4874c879f042414681d700a202541e788808d1f041c08586e90e5601440d487808c73000c06a8033086604fc23c87a68c5703543fd84718212000c0198107086611cc0b5810b035211c43ab86f30e9a1b3c80c87150036014444344718216041c0d4843308e6000c01981090f0e11c40a087030f8623ec483891f031e1e043bf876f04561a820a0c109020e0502064c0030216220c34788891116032444243f1820e096401880c31ba60fc45c244a189ea02b206ac39901aa0b6c04e80fc87e3041c27882590d0202b2136c0570c7218aa08dc05512de1d1206ac0c3073e0e941cc80030212001421a8107021615047f183d3066a0ccc0b58811010a292416483f7096e03544d2826d018a09c40318031034e015c1f8811b094218e6251895889431fd439087b70fed0fc602b8031157e00140318109020e05ac12b83f10e8a1284251862b00321b721f8c3f10eb5180e38786030ddd035659483f70212041c0b587fb000a10d42af80d50c721b34171881304c202a427a821e9027029405e4811886a03dc74d8e051b551fee08482351fc6030c74e8109046a14743ff82c5045e0944001824f1c961fec16e851b1d2210cc00281070216150423c8dfb07ee2ca42b983c3034e2044409839b0c821d82409c5590866))))) (q (q (q (ReplayFast.packedGroup 6 0x27dc4d4831f063a062c44340d9816a07bc0018433000a041c06c8399073a0e6c1cb8065006a11dc17b838b070e0e3c06a81730431036607683a101da0d6c05a80ab0036030c1e580030866001421a8e53096e160c1cf83a3062a092c23b81f304621384114889f1426287c06c8a0881db006c0618003000a07340f981f11ca60e9c0764231806214f20f8c0050036000c0e683a903e5073605a81ef086a00141aa801b0212041c08581f11ca612dc25d8583181a03c40e5823100ca073410c81730e661ddc368877f0eea1dbc20e8381056617540794173925a062c0b941f1886a00141aa80030866042c0f283a50752132418a82f700ca086411f80d503b205ce0c6893a81ab0424083874d0ee6035428488e8819302d40f7801b000610cc0028435035e05cc0f8808b097e12ec2c081e5074a0ea41d084c9062a0bdc0328355019107c60b981af016a0e64219839705ee0e6c23b8003073a00d40f7800500ca006c040843507160e1c1c180c9843208fc06487bd03e23f82064c21903de04240c680c90e9a22740a289f8847f041c4f7892d13e2224c18f8772819308640f78109031a403c3a6892f028a032210cc107021627b45018a05201e24c20b9c1af016a07bc00d80c30796000c2198005086a041c085806b03d60de41cc838b073a0e6c1cb8387006a3e1c032806d09720e0c17b89710aea05cc3cb88510616188c34a8219043f0d04480421988660bdc00180350b8a097c11487e70456135c28a4173803607bc0368003006a06bc0558433036a05cc366816d0b8a154c12f84f71cde13e20f5c43509760ea40ed41d983160654502410389ae017205ac01b000604240028435020e02d408181d5073612e40f18c0d02d20e6405580c319c239e41e94103816a006c21a84b7097e000c0848005020e07541b28c0d13bd03b61c683d2815f03bc32c80ec8157040c00d80ab015e073e0018005086a07546ba81090216073a0eac38f078207ca0e7c2bd1b9502d600d80b4815f040c055801b01860424083823f05ae0b7c16e80af164e05a2081c01b015602d606185830b0210d405784cd03c607ac25d40af8006042400284350216087c67083d28157041c001801b0156086405a843504360b5c3458109000a042c10f80ae816b02ac08382190d16006c0018109000a10d408582d9047200c412b8e4b0206087c7c481d5016a19043a940b581fe07bc15986410eae1d343b286f307c6163405a8cfb039e0b5414782830ece154c3aa41cf83b2073c3b184af0e9d07560ea8730843f0e641d38083074a072c25d41d59f121902081c0030156095c725801b043200c476482390a82040c21081d50e621d1c3a587390de2141c20d82b50af21d0436083990b7a1adc39e41d5883a107c40087690f8a0e647c487e0820702ac16c81070d16042421a810b020601ac0e58d74820715040558219047200c412b82490156095c00d82190472041c10f81ef0a821ccc398874b0e721bc40ea82b5020620741478283051a1d2439d87130aae02a41d94249849203cc2b382b30f8909262e985d70b7a1b1466a88150e220f9c05a40ab81560e640f7801b00060424002843502160e9c1cf86a5074a3f8c1aa8065096e12ec2c185ab181a15cc118853b04e209d439f87750f6a1fd43f987f70eb203fc1598287093e092213ac433020e128c52d82fb01222dfc5ff820f06c22fa2048c107012109c639b876d0daa1ea43d0879f00de1b1a130c36b1bd5092e001803503ca03ae04d83d4815702ac075423f886a1eb2075c0c319c202bc01880ea815f030c67083d31f0e160470640ab886a02ac2c182c31ae902ae11f824b1f4202ac057424b8006042471880368157030c11f81091f4202ac1d682351dba090e1528572847f10cc084823f07920bdc1cb8457046908fe00180c31a3200dc67084331bea11e411183cb0212041c17c85050ea21d943ae88b709be295452f8a7d0bd629c210cc0c3021210d4083868b049a11ec2ff821b0a3a0a7c2ae406d8e6601b436841efa00207bc11f839d0132086211fc1ef086a0ea4767423d88660424083816b202e00c423942298f86406210cc109086a042c74588f70b06403425b41f3871e020a0f8c8a1143a0ca450541efa0020014083810b03de0e840f9890e83df006c0018109000a10d408585db03de0e5c0418e8b097507be00281072002042c03182a1034e0784061843509760e0c0f5c38b07a5076e23787410dbe01b43c8416d8e761b64036878a81ab142444f401b81aa0fdc00d80f681ab006c74d80d481e3042408586b881ab006c21a8e050ac1006e00d80790375006e3fd80c301aa006c408838d01d73b241e9409192ee083c4d7401b8006001400d80f7071e2922029c6d517521ea200dc1070186006c06a809110da09640018f99006a3a5c01884350ffe02c4029816504e236aa048c2cd02da007e28b83d2803710d4083801b003e0a740758091006207bc12c81db0aba0b34714818905c503ae14e8107015203ac10f84f50d01024606a8109000600cc083801f01e205ac2e2801b053a081c3fd8433000a0be47b582d9059a086c10c83bf0a42202c2b185db00ca0e84048875320323fea048c7c3012105b61c680fc81e310cc7c48f8e8123041c085890711da244448f84830232221c07188dc803f024400f8b2881d3) (q (ReplayFast.packedGroup 6 0xd647d387d10f1603fc20982b700e2278c4f480f310ca0fac2e7838b073227841ce839b0f8e182c36c87d306460c84070407180de006c085822106b201441ce816c80df0d64085810900a212c400d84b50b5614741108003000a3e9c3e887d90fa6104c15c807300e20e7436c83810a8601ba039c01b0216088402883970f9101c600d849d00df15c43eb405186b2006c0858221000a10d43e5805106aa01bc3c5810702160dc41d181a90db21dc4038817280df10d4002805106aa006c08582210f96042408385ab0d061dc403783a1096d01be002801b0216088400189331f4e041c16580f10db20dc4037817280a3006c1fc80050036042c110800301ee3e9c3e58051076a03ec0f3878b00e6000c2198109086a041c25d902711fa0e841d2875503ca142417b83150f8e23a444f41e7800a000c7d387cb0036303425782a905961f4c28b80f109661f542cb81e70db103ee028801b021608843e887cb000a000c07b8fa7083a04243ec9023057216ac60680fb0f620dbc35f8c77017e0ecc68880a7014a15bc3cd871d051608fa1b7c01b021608843e8857d0afe150c28085070fae1f547d783b283cf1d54037850908ba038207dc109086a042c2d58c0d03ce12da028c0510036042c110835901f60fe43e842af93922b3c1bd8ad081f7006c08582210f9603ec1f482af00360ed421a8ff481f70fa400d810b044203ec157c7b102122a6c15789c306f63a0454c40fb8212042c07d43598036042c54a824784d22a9207dce911e81014621a800506aa000c219836f073e0e841d183150066014407d84770b8a042408389a7116622c442688ae81f7000c0198109020e042c26f84c511f901460018435000a0d641aa839f074600cc0858371020e04242e483ad078e03dc0288f9d05be0b742d5816703b61714447405180060e8c019810b020e06a418a83a108660424054868b0e6a03ec085810703520e8c00183150b1600cc1d08109203605ac12385c5045201443e08916815710cc05545218f1e1e4c173878c8a3b006c1fc4515967609a45ac45058a3e34e429244f9834e3b5c0d444f5913a23e40da890489e718a431e44ed94f62a042b28a7c89cb2cdc1348b4e83570a6c0d5437386e6012c42384e489c32bec57c856515fd103e1e2840e89bf041c084816a85f30cb417c44a9865a003417a83971b65106e31b841a87e70f444178e8087230dac2544351887a365218ccd291c550ac61a883910632000467f83ad05610d461f98391091a0d4418a8a6f0002137c1aa435187e60e4424683a5097612dc1d883d105510c661c8848d062a0c641d6839f06a1137e1d08818895331946f7446797762f043388bbe83b3052c225846682e705cc49881d913d90fce1f980011bf50fce1c88e6507e50e162468384892f06d405743e78316178c6a9405b83160d8402d8496852312a478482d283d707ac7918f70829f0d7c255405b8bea17b42d68619189e016c175801d022102de1f3869d0b7a0a440a780b689bb051c69244cb890606342f940898cae313c2238329029a376404444c389aa121433444a1890e12144c7449f890230841af8d5688f7123432a4471890e3062237c487045609a46084465809637ea230cdc11cfa10961e583e90d3d108600d8c788837186c24d440f86ea0bd2203c3d709d9100612a8dc8833f067c01f8e1087ff09a450243f194422fd41bd8c008727055c218853508ea0e9470041c39cfe308c1c98e67038637dc1d1808687c700fc0ce8fca845b113c628822c87c300f47c043cf8652388a1e4c4311b1d0f0600983bf9b5e0c5213cc48709122f820c1c27903050e361af8c2105d60edc18d8a848707132c23a43818d86130a1b4c531087239dc1b2c3a508f10d061e28c98861305340894301889e0c0217fc2db0d110b562188fea85a7133c69e42bf87361d82139c3f704e50ac61c886ae854b0f842dd42a3881e0ffa147c48706110a26225840684e3112c1b4425f80223302124c4831e9508fe2008d008463120c2794219876e2caa0f9c04b107907c626b883a83df10ec7f341eb88723d6a0e6c39514b904be2418d5c81db14c421c84f7053e3d6a06cc1a903d2243a064c1b506f6371463f8ea0818706342f08d9a816b112433240af889604ba055c4b108e5006e0f7801b01860f2c0018433000a10d4083810b016a036406480ab015e0d541d481e5074a019418a82f70992046c4b880ed032a2f3442b874506f61d6a0cac7eb0e7e01bc36e40ed820e042c4b88435000a0d540768195031e2dc45b9848106ce109208dc7330eee01bc36840ed886a00141aa8107021625c44b7885706f61faa057c3a1015703240618e5301da02ac19a83d28157032472980c3000616e406480ed073e07bc00280d900d610d425b858307aa0194084801b03d6042c2d580b50156015c6eb89670c820bfa055c0af015503b60648e530186000c18a83d28193036406480b503de030c1e5839908660e5c17b839b08ee000c1ce8035000a01941bc838b070e03b43a687730da21dfc3ba89f7003a117c4ca891e81db10cc23b8003006a00140328435020e042c4b8811b01da1e5c428886316ea2dc44b684810d0d046e2198477000600d4002806502121d5c36787dd18ba023c192898481db041c085897108660bdc07687db02361b6a076c109020e) (ReplayFast.packedGroup 6 0x96c05f81f501ae028c05287a281af096c06080170216035c0e08c970ef20ef439240d7882e16243ce871907ae0a1423640b780f200b40558525006e020412d802f0dc61eec40787ef0f9e04142c482b5016e200c0e080bf0f4a02941cd823b05021c9c404840b03be172a05bc6e30fbe1fbc21982f7000a041c085821908060b9c05b80d90ef502de2c481050036042402a81d7050626744c0899f0aee089a055c08100f200b40848435046a196c28f845b0971020601b8003010209440554081810200dc0018b7d1f31020603c802d0a4a10cc23c83db073608a45824079805a00dc03c808105b2000c055cb7d0181020600d80810a4609447d6408184963e6203cc079006e096c0168051000a02fc04082cd019e02941d8408188660e5c17b803704b602fc03c801b096a00b40288109000a08bc29181bb070e03f407d80a5019d01e601b825b005e006c0168051021602ac1608e030a4612b413b8e97052e0a6452c839700ae03fc4ac4037806e10cc040807907360e740744079810200dc00180790e59020604080370006006c002803108b60e5c1ce8033195a405c16f8065012b15c4045c0ff1199020601683b500a20fd401b813f00060c5c00d8109000a041c085801709be022c040803108b632b480b8397073a07bc16d82df00ca15c407f80950a62086c0dd895902da274c57c8aef158a032456a4095803610d42c384b8810300dc00b84df086603da01bc037012a02dc07980311f5a0b0c04040b7806e042404a805101ea08bc01880f2806f0e742198037073611da01bc5c5012a06ec0018037005a12d42588525016e03c44654095800600dc1ce85c5005a0c5c00d81090216231c46188d31182223c037c45100db09a403740698c862302016c02d071e10cc6d78003000a041c085839b072e0e740e48477006a01b42e2806900c603e2034c02d073a10cc6d7838f07360e5c0e4806d0b8a000c01a847700a2006c0848005020e042c0e9804f01c63b5c65b8187012a01a42ed81a701fa3a2c13b82e11d0e035c1d684ff0a4214fc45b84f504521e7c1af891e80d3006c034856e812b0424083810b1132244447a89010bee239a034c5c5000600d4219847711fe136c2e2801b0eae1bcc3b187590d9e0f940ef82e7012a1d742da8d1b09d61a743a8822900d21d920e9c02d073a10cc6d7838f07360e5c0e4806d0b8a000c01a8477020e042c07cc1a911fe0afa036c003006a10cc23b805100360014083810b01823e6413d80bd05b20b8416e807f045203f406783e11026069427e856f01fe256448f8a1d17f22f4c5c9881b17c500b61c784331b5e014400d8109000a10d4083810b01f200b412d802f07360e5c03681c901f611cc0b482db05be07a407e827700ca033c68e8fb309f603fc4ac816d1fc21e7c3f687f70fea1fcc1ee8405055905b65e682750ed903ee12d80c1002e0e5c1cd80bf00a2041c08580fb1f6603940718fa904b600bc00d8433020e347427f8e9908a6059417182a701fe25640b68bcd16fe1dfc3b686d10416082426341c980a2001421a869682db1ed43cf8e5d0fe61b7411d8287098d03fe2518f9281f70e5c1cd825b005e041c08580670162096464b826c80db0144002864d09cd00b607c838f086636bc028801b00060424002810702160e6c1cb839d0066131426f823d08e601940188caf05b60b7c07e82770ae2035c06780ef075a014407e800501ae10cc239803100ca006c083802d0a62161c1fa854509461ef40b6899112fa2f34036852081f310cc0848107046a3a4428d824f02d203de1cd847281e710cc23c8003006e0e6c1ce82290b8a232a078c7b30ea6117c3df40b78212094a055c07f0575022e084810709be078c055803102cd01fe00d810b0d5101e61ce803280e709a457a4071874e3e1a028c35900a206ec03f801b0216088403984b50f9601e43e7841500e21ec4028806b000600147d382b301e6175431f8bc70d4a1f1a03cc01b0216088403984b50f9612bc3e9807900e21ec4280805100d6000c00285170faa090403f8fa70106107415983a70f8e3a341a2869880ff0f34039c01b02160884028807f0f16072407c805100060014078407180f21404028801b021608840018109000a03dc16782d100e61f540388df11d3a1f647d3807f083e1e2c2bf81c90d8208bc32d82510eaa02dc7d5407181ee01e400d810b0442149c28f8071096a12b43c581d30fa501c603c85270a3e161407b80510036042c110800302120014038822f0116093c257875503ba1f4a07bc01b0216088407b87d9079a006c085822100f203dc3ec85851f5a001400d810b0442000c7d3807901ee1f6428c87d51be21f3c280805100d608e4128824f1f561d5407d82b70f1612bc38387d281f7106407985d10ba503de03c850100a2006c085822100060424002858900fe1e2c0e480730faa3a747d380ff083e0ae42bf86c10d761a74117823904a209343028fab0f360834295407380a2006c085822100fe1e2c0e4807280ff01440d781ba80f301e40dd805080f303dc028807f00f2000c0028a4881ef006c085822101ee1f64154808100a103de00280030aea0144078c43503a901ce0188fac80e3042411a83cd058a147c018822e80df1364238405181ee01bc1c3805080df014400d810b0442000c002851d00de))) (q (ReplayFast.packedGroup 6 0x103408080db0b9a39aa017c019005a006c0848005020e00bc02983ab00620cfc02b809d017a019407f8571053e34742b682dd02d23e8c7da80be80af014c018802d005e10d425d84b70596006c0848005021616ac745857100ca03fa029c02d005e10d425d84b7059603ac00c4031805a00bc21a84bb0062078405e4031800a00740328958805f00642648078803b00c401784c9003900be00c8031067e02ac2298017005a10d41d083a3203600bc03584b7003e015407086db0dbe014c371405580320cfc2298017005a1f8c3fe880900a72f1c279832a805f0e8400c8031014600b40848435021600bc01bc02d0742400a018c019005a000c0848435020e01e400e839f074600cc01a825b0ad205a200ec031003201a40168109086a042c00e878f006e028404d802e806f013c72e810b020e06a401680510036000c00280571a3a1fdc01b8083018a031c3e487f10a8e3ffa01bce5d00d21e3c016810702163b540ca81728063013c083810b03520d6c00e8005005a10d41aa804f0032005c028801b000600c41d58057067634745e687830eee1b443bf803700d6020c7fc80c5018e16cc3b8877d0c960a8a01bc0690ed60014016843506b60d543de8ed5023500c621a843306b60074002802d06aa0064034810902160e9c050809b05ee2f343b5802f9bc6072a00ec04f0032014400d8005020e042c0d480ff0ae2347414c82d700ae033c04d80fc803300b42198005086a00641d283a106aa0bdc018801d005e0d9c1b58ade805f0074018801907520e8426680bd020e0424264816b0eb21dd40c7802e803b00641d480050742133405e8065020e0424264816b074a10cc21a80370dba1d647f0801d028100de0188019075200141d084cd017a01940838109099205ac1d2843305ee00b421a835500060c544b787730e9a26544fb403180320ea400283a1099a02f4032810b005a10d41aa8107021213240b583a508660bdc001831500a900660168051003610cc0848005086a041c08584bb096e0aa400c84df098a196c0f1808100d632b416e803100fe095480d8473074e00dc06c8cb6806f10cc2398339074e0014016843520360d5422985010036041c08581a50ae203fc7288053006e05b482087010fe61b743fa81d70d41014e0488052803300b421a84b709760b2c0018433000a041c08580190ab20e9c1d183d500e20c541aa82f70132400403380ff00ab19043ab87590e9a01545e68971063e266200cc0190102030403f825704a219040564019805a10d425b84bb05960424085808b1daa3a2c00c80930de602cc1cf87dc80330144016843509763b54002810b096e0b2c00d81090b563a2c21981070b8a00641cf8355016e32dc0b9857105f6065407f8bcd12b1024e084802d086a12dc25d82cb0216022c74585ab00a2006c065839f196e0252045c02d000a10d4049808b06aa0e7c2e280ca8117024c01680050312006c21a84bb096e0aa416580510866041c085808b0b8a0e7c3208e7708ea3e6c01882e31dae06a42b6801901fe1d1402b8bcd01ca0a7452d879e8117024c065839f11fe062400d802d086a12ec25b82a9059610cc0028107021639dc23a803105c63b5c0d4856d0115032e219847711fd024e0c4806b005a10d425b80030ec61b3c0ef80cb01c2024c2d9863b019a0e7c18a82290d6a007c3af40cd817a1f72065c6cf0ec617141cf87590d8e006405ec005020e042c27c4069835e06ec0d7802d11fa01a2055c02d000621ba040c0c11f32096c2cb4069835e00b421a8069097601e60018109020e0e941d481e50066096c4ef4069835e01a4083810902d600b42198435021612ec26684bf074a0ea41d08e9b0b8a0bdc0ed80c1010202ac16e81a480d306bc016843509760e941d08003005a0c54084843305ee01a403c40198dea1b4400c874c816f00b4028801b0212001421a810b096e12ec2d582cb04ee3a2c0678cb701dd02ae001802d062a041c085817301a902961bd8c628147028400181651dd1020602880c1017a01fc1f04079820e042c10f40678036001402880671a3a033a033c01b0216404a02ac88912260d8448d40378daa1db402a879e805f041c08586170f2d00b61cc8051086600b401b8079010202ac051806719a60e5c17b80b70fbe203c3bd802f019a073a017c25b005e1b8c3f780550b120414002843506ae201c4b7841107fa0db44018c89017e029400b83bd0e4d02de669825b005e02dc3fc87e90dda1e141eb8055076a014406680cb0e961cbc20c8861195102de669852504b600bc02880b70a160ed4065805712b902de20b858908660bdc0288005086a1ecc36b87b50ede0f5c082805519521c6c06e80cb06da0d5c4b74067872e00dc040825b00ce0142051c0370102096c02883970146019e03380e3017d028e01680d3015600dc05187b50f921fb40e081f50f3d028e05b80370102096c017807901461b6c37686d90dc20f5c2c48417038202fc05286d50d960a04080840b1f61028e055803700f2028c3e288050fb2070432e40a3815600dc040825b0036035c20580dd017e028c38e84090e4a346c0fa87188147028c05287cd03ea1e8a06ec7b90c9a1c6a06bc0b7082e162405580370102096c06b87b30f72194405f80a518ee037438d40d7816e041401b8081056a035c20387c681af) (q (ReplayFast.packedGroup 6 0x186461e809506be0bac6bf81bf037a266c6c64095889a06fc0de899b13ce038446f40259536025408284d5020e04242268845098617c42f185950c020094005800f01f1009630c85a5012a354428a8c61035e266c09e813911be088c09f831f1d8a081417580250806083c15241099696291c2728f5d06be06345a68fb7187d041e59b8b3b108a0d7c30c8c3d183e35fc46b8f3d13b9041659e8b59169e135c03f844d1a562d6c1f48d11149d03e645e89c301c30dec78a40cb80263d1a063c485002609a40638223040a17e42fd8c4f1836044c6a78c60818f1214009813b12c604fc0d7811318a63182000ca970122004c01b8a91153602fc06380cb01c20d7c07c82c71c1606fc763848f007e000425c813f0bc219dc2608e55094a25ac2b2896881f3004c78640e180262d5c1078e0b1d8e00fc09f896702260d847a240c7953602ae0098a951e8e2a7a038c4d700e1024600c8a92807302441d8401b8c420edc318888c803302ac00c80390036040401980c68037006400d80e11451006e01c8019003628a41e2833b05ea0e5c22b401b803200e4083810501562a6c54e8a990036001c1d68e831dba108414c80f880370ec41e585811fc6043c00d8a4b09020422087c2fb1bc210c4121855d081e260a084c6610c3e362c45e41078a6e0062082c039020a006401c80ab00660f4400340c787a23a0400383f88167165479440ab803210ec040c2fb1451006e2698a4c80332a5c00c8a9b006e02fc01c8a91153e041402981011ac2041c084841a803300dc01c80190036032c085401b820a2a6c05f8a9f1532114406340199536006c00c80ab020e02cc0c68081021713642698b5a821306342f18595022a07ec79440b389b22d62055c0b308a202fc6b080bf0cc6306c32f8c4f0cca17f43308c0f16b22cec0558c6103ee04a408940b3969e2d2c59b818d1eba02045a64019953602fc00c8a9e80372a6c05f8b23162e2c7c00d8b1b08a2136458d8b1f1b4634ac32f866306f630b43398c1b016622544b0410789b22cf2082c3d11fc90406228844b1691000e0018c3881ff000c63e40fb8006108a07cc00305a903de0018f7481e7000c63d40f18006097a075c0030d4503a60018cdc81cb000c7ab40d98006309a06bc0031979030e0018d04816f000c62d40ad800610da051c18d010102462778dfc81030d7c24081eb076e127c6678563040e394202ec003087210dc1e38d110aaa3dc201cc03901462a6c02e80e1148501765988b2d01022cbc267805d00f22c92040cb2d087e325404840399546035c04080a30072036454d80e5017e03a4056844f0cc2303c11580c3016e13742178c3d0cd21804330861f16922d4c015820f05e208144f28269184a2ce2074c22b01d1039654d80eb01ca00ac06a40eb953608ac07488bd078a12a2074c0ad089e03ac242806881c30fe463840d9810203640514039953603a40708a9b01e200e419e88bc807303c4079844f0986317c21d834101ca33ac11580f7027e11e478083a3007103de7388a4681e7238419e8341149d03c62278017028a03941a083c5063603ac26185a70bc600947bc811281d705142278b5b0456083c11b40e1800610ec1e182fb1b3236ec23e88a709ae0382074c1ad065e0d04072c4d7149e229c24280e1889e08ac03440dd8296349206dce591b3a16fa06bc08116462a6c24280a301ae2c7411580d916420b4c1e58d3f148103661fc8e7c81af028c21d82fb148102060408aa281ab003419883be810303540408a9081ab028c069c00311b1028e0518a96819b0d8413240a381462a8a065c48f00ad028e05180538006123c02940c78cbe10bc6168c3d09362a6a062c3611afd030610780c08187237478d88da8183081408a8263030e05fa05fc48509022d6205ec2a5004902de5a78f1b16a9028e01b8a9b01462c545998b25165a0d7c0c682691eba30fc5978fb7148502ce0018b1b163e276c1af8c27183e2352056c4cf09aa2d6a055c51501562d2a04dc35f031a34ac04d887681570814738810f02ed028e54d8095089e028626b842f187a197c616809d89362a7a04dc54719a1025624284891679024e1b08d488123040c592400180023d22045c48109122cea041cb3b16722cdc26b85dc81032a6c03c808109ae122402e827116a102062278b3b167208ac26b848109b901fe5a080c280f300ac64a40719686017459a4069828a3492033c163136e0ea4622406585ba322a02bc00319f901560018443086e0bec0aa83931c86386c29b821c80a700ac21b405182aa0da201bc02b084100ce21f83c305f100c61088e2c805f000c697402d801a0e2c19a8314803f112418e85c2803b000c679401b890200661af83f2800f16042824005800e000e002801f0036000c00c802f073e0e8c019803504b602fc00e8051020e042c4ac8a5903d2069a00dc003003200bc1cf83a3006a0e84034801b000a007c2b8802d03c607a43ca402d8036001400f857100060064017839f074600cc01a825b074201a40168435020e042c17181a71bc61e5200fc02f0212042c2d58036800b000c00c802f073e0e8c019803504b602fc01683150742007400b8051003604240028435020e01ac042808303c60b240b482e3096e114c80d827f01ca0aa400f853100aa15b42c780e10db61b7c37586cb0dc6) (ReplayFast.packedGroup 6 0x2c140a2822b045a232c0dd8ad2818303040178143029a31cc0a789d513a627144ec8f5d1391053e0eb8151029e112c1388ab900da2aa20a7cb0716022c0c5588f5d15a5050e060802f024e0d0c0a189fd1d5e27444eb89d513a627144ec85290aca21620a1c0c1005e07c40eb8191024e198c330866b181e00ac0a781310286035410489a6829f2c1455b8b0b05122c4a0a1c22b026204cc0db814315622acc5558d3302ca003445f414384e2050c5838b0116062b84434886b0aca053a0c8c44f08962c120a8c4d909a62c420a7ceb3029e368c69583fb0772064c0c8837d0c190306082802f018208ac55b802f018208ac3238b1316163d740a840c183e203041a18eaf138a00bc4eb844f0cbe01a462781fb079634c44ea888f0a4e083c01583371de907ee75d888e818303040ebc481090a2c32060c02f01822adc0c4c08102cf00ac6398aa8818300bc0f881270686059c2278081005619846928069181e1a4409f8019026606bc06083cb0a26149c23c8337061e32fc46140c18cca17f432f8c4f1d76230c24788cf0182230a0b3cb130e0a2c2c756815180a62b620a6c44507a20ec4179817e827b13642698a24820b0e2c0c440db8992036a066c39f072e0c4a017c037005d019e35e83c702a2085c29e86aa805f00ac0eb85c700ce022408280cd005d041601581d702ce033619683c08113135c26c8b12805f171c009802f15462a5c2238165153d00be0158013005e02dc0448ae912a23f040248acd04d2171c5738447018f20cc571408982a602242e380131f8202dc02480c713ae2c4c4ae8ad911a20d8413484a71c5605dc30981870b46048409f83ce818f111c410865f185a305478582ea805f02242e38013005e2b9c5748aab088e02dc4a880bd1b3e2b3205ec26903163342044c489090a367c56d402f8b8e004c0178a3d1456111c32f842f0b42313c616826506ba0d8449e8ed9114a02240a68329061202f474a402f802602dc2e3802f1a220fa40638447156e25746cf810515b1031e4108c48805f004c05b85c7019a2c4c382895d018e0d84024802f0a910336223842f0cd2367c6058c1b088e004c0fd80cd027206bc14781751572062c4af4139802604f409c8223027e0a42066c0cd129d07ee55a8ad707ce256a0b3c1d70026019c0b38b07153a2b8467c8485016e01244ab8ad306c2129c1348957090a05dc0c78b0083af075c0fd8fd5152507ee0eb8067005628b45648ac315263d7c17d81ad165209cc55e894d076e2aec1b0860e83af07ec1e88e8107620fa451683b71052075a105c00d0cfd07ee0fd802b145a08261e282f883f707ec0ab8ac9157a2b2c22384850cbe30b4562816516f620d20fdc067158507be26b84d31445074e244890c818f2adc56c8705018d032e242856506ce1292033c0cb03b607bc03383d11d020ec41f483b703a5019e06581db00ce10f451681f5015a0ccc26488ea83eb085c10983c71f0507be5168abd065e0d020edc0131acd055e26b84d91769032e22981db03de171c1a180d3005632540008157145e28ac51880cb1471055e009865902ae35b2088c18d0bc217d40888d4f148907be22981db01a600ac5168abd158a2a9c64a8a930cb22aec03f8ac68157112405541eb85b20bfa0abc1570a7107a61fa837283cf113c23741e5890e3182050c43f0141078e21e8e5683c3078c20041df890a22520eec4411085059e0ed816706862b0c322800083b7059c47881d980a62aea0ebcabd03a73d4c5624167868600040b38aa711e22ac20b3c1d302cd055e29d897902ae36a20e9c013091223c40e980b700662c1c4ab8b0303ab09a40c5898a83a72b840658b0082cf2b0c6e6830d001a05c418783d10622074c21c84c908e611dc12e84c502ce091425e41d3899223ac40c409b8912026a082c18b1aaa3f3a057c14b06522dec057810503b1073e6208ea0839700ac17d41c987be0d8a03bc3e100ee29620e3c4510cc2305c60781ff026507060d78c16837b0bec51a41bb809200ba0d6c0e3007a0fdc6eb8e050d6506a65fc8bcb18ae03e20d2c9cb13ae32044e94195841e27520c4c33314dd05fe1c58a6e820f041c566416d890228e20b5c3cb0c5a0ec461686a682d30d8476940f38916030c07941658902143a0a0cae3020e165409dc4830cd104a64d1861c82370c940ec410f82960f3a084c31f0925041e57180f91395041680e802281f306d412440e189b22d1a05fc0bf03fa080442540bf891209c2055c489085e17c432f8657189e16840a683251ae2008c2ec84e91e0d02861e18db48103135c115822c80370c7c00d400181020002048ce8f00450206015808081072a8c54e82d3154101c60098d69038d00060008a968037336400d83068003014c01b800101222a6c5488071152a2a94134808313860dec54f835f031a3072041ccb9153e04fc26540718b8e2a62012c595083500065518a9700e200040418025153602fc47783b7153a2a9426a8eb31d622d2a041ca9b012201c4041808b8026123c78681bf1ad20b1c25c408381562a42038c071154501e601580ac80e301e4000809115360384038808b0106040c54f4095968204ba045c08b012a111c05040e1962e040c58f40959672032c5a84025889a111c5a44001952e000401b8a9101222a8c54d8025017e2a9454c88450be2)))) (q (q (ReplayFast.packedGroup 6 0x338c78a40d7801e035a07ccb9103ce2e3a078cf0504ae3b9205ec43f05f502761fa8e7c810b0c740428da48137124c217408585d22d12008c0110221020e1018201182101c60c58176802330f47e3400786860002001c007002219b400140678942264a019c3191a65000e00380f10005004e19483611989000e001800700223732001c0670066004c0388003000d01c60038d4307960ac45518a9b045612240414013806e00cc0f880070562004c0088ac915862b042238591158a059455e4033806e019c00382b1039a0e5400980111ece01c40198043074e02140d78089032219a462f8595026608ac0f28b128067004c01b82b11ece01c40198089032210bc30c8c3d1536027454b40718066001c0ab82b100222af45648ac315822b14223816480cf001c6a183cb0562004c01b8067000e073418d82b1006601c45688089159a06446878ad480e32e840ab8ba3174e2e7c5d284471a1d019e55d8ad115ae2b645698f6904560b4a02bc09b179500b60348b7080330fa47c8401380e2001e15880570026001c22180190379001e0038013087a31cc003802d0032041457e402d80ce00b400c80bc80cf004c00381db00322b02016c013000e003621e8420800f006417e8067005a001c34d80f901b62b7c57b8aff0cda0ec4225800d076e232474a861901f503e601680f8800f00b40098019000e2bf2045ca65150500b6016808b0032036e57f847f15f1022e26b80db00ce08ac2278d250032004c24786bd04562bdc57d814b05a6022c46440db8032019c01680bd95fe079c568408b8796082a016c06700260064691811915f62bdc09a802c80cf006456085c700322bf400c80371582140403381f10a02022c00c8aff15ee2bec5688269090e02f2033c501002600640338a3480af00644e7401380260e1400c8aaf00260e1400980db00ae03e600c8afc81b7004c02b80f90066036a07cc0f9002600640198af70cfa0c0207cc2b100322b044138012817b111c0e081388027006415889cf056200645578019002600dc09682b105fa2b7c560802b146a02f434d8afd0416023463988c90cfa0ec40828839035102f615881e718e62b42009c0f9026213642e38d9f002600641588ad115fa121c05b8955017a111c4788af682630ac400c802b08422bfa096c2b115fd00b6158802d119104661588ade81f30ac400040d5841e159408c40cb890e02f2058cb8f16c602045b84057865a05fa017c3c703b9006602b8019005e001c06580b11395032e02b801908860bec4da402f80ae0064017812701961084691843d0886272c4e989fd03de106c62f812c8197015c06580331396274c04480f91a560fa468889b48197015c1a18eaf003200bc0f880d5019604c422781f106863abc3348c5f05fa04b422983431d5e07c4331866b1396274c4ec89d5034a27241af8da30aca0fb41348c17069e1292098c05713ad035622180db01aa049c4fe89d713a2223c095c22b01b9032e0f8805706863abc017812b0cd2317c065812d93ae2744096846b001a223a065c0570256006401782fd08a60d441a18eaf03e2198c335866918be275c4e589d313b227540d289290456368c1f680cb069e04ca096c9cb02ca274a095c05701f1041e22182fa800f122c2f28006819b048c7dc812480af00dc02b83d1019a00cc0468a310163075c1c58a6f063602c41e883b1076e075c1f982ed06be186458680fb89b210ba058c02f089602c2066c01900ae00bc0a880cd01f6112c083844305f631cc7518a2e820f05440158c731d462b3207dc01901f6110c17d85e9146d03ee0828ae0819b05440eb83d1005e19b41f983b1016200341af83b708963be446640b187e604141af8b0080af00bc00c8343019a110463981071a220fe4220808d042e0f1c02b80c1016103360f880cd01f5041e5178a3f03ce28f207dc019005e03ec015810715ce082451e410783ae00ac115812b020e08ac330822d181e2b3406a80db118611ac569412b954a2a5c26180d501b6317c45e846b1539041e015848f009219843328d25181e17f409f8133035e041a07dc0fb005d033601780cd005607c40eb865f0cc619843328c2d0c62303c2fe812b09362c2a095c02f003208ac0988f77026604fc0d7849b153e2b542478049020f048c7e28184819b113c1728127068608d45858aa3147a2c4c587835f0aca15b4083837700ae0332083c85303ee07fc096812b109e215442481e1105503ee227819101b62b9a060c12312ca049201cc2111965001e21083d10072001a00cc0370031028624484851785026e2428bd680d312242428b7880af02dc07d80e3001a0eb46f04019803203041e8808d005e04145158057085a10ac1f78a3680af28dc0b68270803300644e280c1003203e41a18eaf00d200bc02b81470cc2303c09889d680af015c034c4d709b2289a02bc0f9005e0d0c75789d913a2275c4e980570456123c03489c9111e026c050814081f300bc22789d6803300bc00c80f9156e075c0c440f98112075c13840198182022400c8ab1005e01e402b848f156e02045544019803201e623e8078803300bc093834301f2050c00c40f9818200bc02b848f01f2113c1158081085e198c0348619187a306c4618ad50936028408340f988722c2c56c8a3d01f20bec2ca841b15cd050e0c882710392) (q (ReplayFast.packedGroup 6 0x365c4a54019800e0064555407f800e00dc0298069017a000455c8aa904d201fc76c8aaf06f62abc4a580b3156501fe05b809c80d312342968068809716041e4401d8c36189c09c4019803216dc0254019803a00dc05e800700fe00b404a804b000e00dc00e807f005a02f400c80a308922e2c5c98b7306f609a405989751db20002059c3671ba9028e2c98b8d16e209a441880011db225ca00ccb9700322e4204ac42b026a1184099407f803a02cc025401d806e02f400381ef026a012c00581d501d200742db804d162e2c742248b1f164625841348830806b051c01a8b708097001c03f804b000203c4515407f80fe012c05e8007012a027655788bf12962aa4559837b0b510256247809d0056393a03fc0010097397c034848d00960fd44238d0703d2210407e82d701dd01a60038a90809b3c845bc847f16e900d60a3848116e900b6034802d090e2e4200cc4490b250046008848709062faa008cbbd08fe2f0a003c011000e01fc0c880a31396000476c800b1392273c04a80191275004603f801109b200d402680b9005607f410180011db2108407040b9806a004426c81571619013601a801109b201fc026802b03fa080c00e80b901c32f6473189b2806b00d400884d900fe0384059802b03fa080c0008d2d1db210845e881891325038600884d9009a00ac0fe82031a5a2b6c05cc49117b900d60038ae300221364269800700fe00d40fe8203000234b40968bc303ee2efa01ac01109b2001c0fe82031a5a00d45e18465166900d605c819301c1004605e800700fe002c0c880b3002200d401580011db210847b38af906f62b540b28958806b02cc008800b005600042108f6702220dec1af8da3029e3564089831b02b211dc1d48034822310847b38ed915a22554005812f0c320dac1f38f2d05de19e409d83b7046211340fd84e080232b8c059800b00023b6456f837b12a20044566404d809a01fa051c0a300fd01360268ce48167002c04e8000800f001c059853709a62752059c07f0b6e001c059800b013a045476c8343017a3afc088844913a10456003807f0b6e002c05e85370166027476c80e919ca24dc50a8a1914061124107818b03e6330a088c53702e6197c6278195022902ce4e1800780fe02f405980070a6e00ac2108150800f0d0c2db800b000e027476c802b08423d9c6c884490226069c61e8d55022205320d3c37b069a0fa46388a368227112456940b380fe02f40c880011db214dc05984d315f502ce00585b7014600ac2108f6715a22bec10780b3022a357c2ef8c4f044617f432f8205089209a45fe40b38316215a055cf1f0906121c5ac40a38016027467b8000813b01240d3407f813a044c03f81db017a06f401b81bf03e2223c05580b3089a11244eb89d10146274a059c10509b22762055ca0f09b209a40558a09087226ec50583c7016603b42268a0c837b14dc03f411380fe076c05e809d037a14dc244837b005607fc215844d0892082c32c808d1a220f1c1e583e91d8618bc31686330c6e187c62785fd0d5a16541828113039a03b4603892703c22fba089c48904d207942a781af0ac613fc10382051da2044a105ca31114a078451c41ff891207fc24485930056082621084d9147d07fe04684251a2107de139865914c106f629b837b005602b423e848f037a023468883cb07d21a7c1a6844d089218bc316861f185a19cc1828acd063e241c485838d121106f653088ad03c2299a04ec07f03b602f4105809d03ee00ac21081bd089a112451a83c703f72bf40768af6837b2bfc26c848704d202cc48d810517bd027604e843f037903b629884f701da15c203fc07f03b627540f8802b084227647ae89d283e300ac10c89c8837f12144ec407f817a08241bd81db043608340158421043e07c403f8ae3041e07fc586831f023206fc0e785e312b20d6c24c407f80fe07ea10fc02b05f607c6015842103e228e210dc0bd041200ac210805311863da451782fb159a078456a42198092123c72781a6841b02f4104802b084228ec17d8ae5119e2c4424281e116110826104802b15f6082c2108aff1eba2be2105c20900a62b42104c1f703b507fe4698f5d119907ee5748f5d15c507de025848d0d2d06fe24381be83e33d7451f41ef887e03da0f0c37b063e356a0eec47d0209076e0c8800083ab01340d341cd924a0c7c5f341c19e6a35ac33a40bd800602f455641a99e0a3dfc34940bd8006064401b8053000228cc5758af5159e06a41e3827d1a220fa405e826915ba3d8c4a941a9806e000c02981911ede00045198af5159e09a457881a9041e254c2318187060506fe281818b18a903c601e80f083770f1c6f040f181c614dc07841a7891e06fc7638f0d1f9638240c24065834e3bf403241b785c21a2c64541a9959e0696578848703a9064e02684950d2d064601580f68313332c20d415784e602e400040198912055c1f383b70c6e00641d9417f851e28fa0b6ccdf01ae00020b4c6111c5505961f383611f91055e1f38168829f32ec61e812e829b062c4d541478912320a059c18d016604ea0a1c2770526019204bc0971e25050618e831f12310076005801c82730c7441b8f8a81e30f140788c4c826b134c26c8b9a826713645c8413186ea329204dc31f013504b60248ce48233189c31b861b075d041618f854a81f7) (ReplayFast.packedGroup 6 0x49c017803702a2025c0364067824e00e40178003006e034c4a7842f0c322b4c56788c3065202c404d8e3f15a100e60e58067006e07d422c803900262b345748269152e02ac0e580c712a1019e0fa80670bca043c01b810b017b077445e40b1806e034c0ee88c280cf07d40098067007202ae0718c8b01c6010c04c8a5900c6324c1cf83a108ed019e03385e480db10bc61e8619020a01b204bc3f51cfd019e00981f5006e019c0a88003085e186461e806d03ba040c567811512a501b6464887d022a230a033c04300720fd41d9838906a60e841cf847702ba03a410a80a905c603d4068405782ae025a009c02b002501061d084bc802731cc00181cb002601042288adc8083004c01b81cb0022004c02c81cb006e004c0208127005e019c22c800313fe2eec5db8901064a119c0568011091a164c0584041802600dc0e581270082015c13c848701c22d1a033c4590a19015e009805700b3072c4e540578396004c01b81f508b21434020c0130043072c566401d878e18947c28119022e0a842b840138026000c01b801d08a2139408084510852008400189e10bca319c2468b4b0b2a106c54d402188a2044200ec013000600dc0938021005e0072010c1f50026000c01b801d80420074244810b01b63a8c4488da113cd00860098003006e007408580210082121c5a740418006036a010c03701560084217850d15362244020802383ba0422010c42f0a1a1864495889109c6279a00ec03701a6004c0018b37003a00dc055401d820a235a00dc00300d9006626984d917ed005601b813307d234ac244803702660fd41f480030a1a04e43348c43030e16541f883ff02ed004e00980b7024e000c00a4013824e006c01780130006030a009c127006e038400d80030396007400c8489004203ec09e8a131136004c49a4021891200dc07d813d0cd2198421785a718be199c30c8ecd1c7e24e405788788033000c0108f6f140e00640a68067017a015a010c0d30006016401180f0803b000c01b883f004200740798a070032121c0898bfc81e705042a5401d931e03cc5e585a70039006e0018127003601b600a80b6803707d409380e10006006c228806d025a27340018953118e06d41a4815b80062bba096c45100d101b60018451178a245450889a1036a023c1308bf08037000c01b801b1ede008402c80fb1399016643380d3140226344388bc912060d840478c490cd210bc1f583ed0b5e18646bd80591c7e0a341938d0080432f145f9806d1421006e01080370036281c00c848906f6019c1b08996803700dc00d80f1006e03ec09e8879114619a413485951e66228207dc0830a1903c60698897025a220a00dc31f00360dec09e842f0c3238fc0784023863e006c217837b0c3238fc4984021806e3d9c01b883f004200dc334850d0b2a24dc50d80b9142d00864338bcf140621cc482898f063e023c33480fb168a169c1bf83bb0772008c01084270292167a060c21701820462070c00301c1056670e80271dd5025e024809682af01240cd826b1c21053e137804901c607ac0be40978372061404b8180829b050418e84850399037624781b90b0a35cc06e414785be0b7410a81a31e4d04ee1af8fd30c6a352a09cc1331b2e0fa4642413587d204ce071803d1f1a1aca097c21503460492096c37b1b5904a630c8c3d022900ce1008032817b052c05e4119878e295a08ac36118563f3a089c14b068e125a088c003166d043e0018a988207000c57540f986be3c92079cbcb120a043c50140f19a1e24ea077cd8102b600c417140e982c600e421e8c891916207c06040e1802a03a206ec1b9097d036e28689e081a713642698bda8187112c2288aec817709bc40f80bb05c502f6047812909d102e61348f32816709a441940a38446052c1928d8b014611a2058c6610cce187c5e58bc5120a052c06e83251b163aa423440a387963a9a04ec1b9091e012422a8185012f065c13782e28117120c0e040098012025a040cc87011501be0b680068073058401c400b80162712026c26b033d002e04a8191001500d619286708017014c0268007010200d400580f301a6122c21080c307962d9402583e90d3e2aba005c03500162d8c5b8806f1721002e04e8451001502765b584d90b262d944118a50810300d405880b3006a027405c808101462dda05ccb5d16d2040c5b340b3806a027405e80b3017102f678b8035013a164c5b140b981f22dc2026c095006e0132051c4d70b25013602680a300a62db2051c191009a001c0298b5d16f22dc422884d9014502ce78b859281470dec6d18b74809b000c5568037009902060418592809b01342288007154d0136003804d010206d41478b91091a02b42978b22810301340c88b62809b01341bd8081036a02cc1478b811732170c1af80a31b4502ce1478b811732007c5cb40a3826a0c6c33780c881032dac5af8b6709b2368a026c003009a2e1c04080371711020600181e716c1013601b809d154e05c402681b501020a3c5ce409d88a211345b4409580062ab203fc1d701b501a60018ace805b00b42438483161900b656d847f15a9006600c848503a5006648e84871209002e23081350b25001e00389c5000e00dc0298069005a02f403f800b0032000455c8aa904d22abc1bd8a2b117e0c7c08c859502ee061c0e7835b06c2))) (q (q (ReplayFast.packedGroup 6 0xd603c8104806703f4067403180f23312017c0790cc100b622480790109009612b825b0245008e51f81cb15d1007e2108441009500661e3843900ba03b200ac129085d004607180ff037500364ac8c471199002600a802f0072019c001801900d600d4004802300d6114475a802c8013005403f80111466136400a82130882004400f800d02c60024012835f00da10844e040258882016200fc015088200442108a68801b136400a84410022003421084d9090200ec45d400d88a600440068a748033000c0088a39006a00542208d95002201ac024803501060064530802514c50066008806b009200d400a84411d46007c06c80191379007e008806b006a22940198481002201243308c0f0062007c6d0846b14d9006600a848108823a8c00c4033802a11042108481002201240358035024e01cc10380330022012404b809104d2020204bc48114da00ec45940918902004405a842f0cc217f42f88667114a028c102408389b20202019c8b114d629e41af8032803f1204008804914e629fc543835f003e00cc4df80d9117102062408015088200442108a7515022a2401d801f117603644e04035800600d40114033806605a201ac01508821144639803480ff11046ca40738882049403980cc803300644e5406d836a0dec00a844100da0322039c5331c4101b609f8b190a2101ae29b801480cf004451c40158056005202cc42114e9005663980148063012453b88b114f229fc240812a802b064400a402580220204533866306be368431888ad1afe03644dc4015804a0052006c00d14d9009601280390056016401880111d4626d202cc42100cd00c602c80d90061019e0088066806300ac210800300b20044033806b114a00c45468a811b4229d2018c4890022019c3348c5f0006199435688a5009e09a41478cd10a9a06c40d98187146604947178031043a09fc14e8293053e19ec4128a391b421594538406b8022019c2448127147e09a46688187024a04847178ff7026205ba033c4d309b22a3a02cc03500b2000c008800d0091016601a812d000611440088a77128a13b454081d114f50096228802480af10f40ae853b07050126225845114f1011e317861f13e901161b3865f0cc631243398c1b03bd00fe1b28474806b00ac01a84d90022108451f4039802228d201ac02b084200445178011147e24f40598a38806308940a48e70805f123435e402d802228c2012c003004700445194015802228ba009c023085d004601580110026000c061816309920cfc23b4011806e00740e5801508b200ac00980150022360401881cb004900460e580150022004c016805901fe2a5a016c1cb006e00e42868acc8023004c0188015039600446c08025813a2a5a008c015004a072c01b8010804b004c07580150396009428689ca804b008400ac013006e0054012819d007e34340af802d0862015c0ac8182805b06740af8d0d01de360469a8e451c6a00a40a78c6f01520fe41d940258056000c01280151b02004c018809d153100960158013002a00dc0168151004a11f40564025806e0094016cd8100cd0096331866b085e30f430c802501de309401b802d030e048473d813f0bce06bc0178a9f12923cb454e402f80923792016c02d104235fc49489d513b20f644e9402d92aa2be42708e92804b360467b8031013a12547198187006e15c401786630cd600dc5528a9f12923adc55040158056005200cc9d101f2274a00ac037005a00dc012806b002603640228019004a04bc00980d9008a064401a850d002a273a012c045032200dc7b280370182054400980450322009407f842f153604a44a44025804a0116034802b008a064401b806b1ece011a035c12f00cf15c40174047806e034c009804501b20644568859313910116034802b0026011407f8a94808b00dc06081911a76064401b80d3085e2b4461e89c9018a253a01ac50d138500be1e3821709fd00662168018804b00dc334850d0b2a274c49480b913b10066041813c8027000c0e5801908a22b74009802500560114002848f1c9d00960158037003200d4012812f024e00bc228800300d2011c577845100062bd4228826915e22a6409a813a808f1144575402588a2000c0968aeb15de1144001807308a2000c4a980251e6500d60098047006a001201dc35f183e184c30a861f0c6227d4155834a806b12347274019802600dc00c8035038601fa01cc0a104f22ee201ac019006e00b200cc02b003100be0fa802e803331cc01581cb024e00e401780370032116400186690cc2317c30f866715c22b744628ae5006a34cc0518ae68033049c01c802f002600dc00c804f007605443348661085e01ac2d38c5f0cce18640878067017a2a7445e8109015e2a6a033c127007200bc01b815100d6043c2178013003200ec03388c301620422035c037024e00e400c814702660fd4033804f000619a4330842f0b4e317c333861900d62bac57680af118d01ae2178c3d006e049c01c8019028e04cc1fa83e9020a23241a5835f1199019e0098019009e049c01c802f00d6000c01b80d315a219a4330842f0b4e199c30c8ad3159e230c08d832902962dec0484019824e00e401780370032043c0858003023a152a00cc127007200bc0098003006e010c033806d00322bd433482690b2a254c799815a80db) (ReplayFast.packedGroup 6 0x5544528cb9013626d2006c659003900260008009145a00ac00682fb157900360008009145a01840038041009e014c55d8191004e00ac1b084210021002e042806b0bba0dec3de400783222a6c514810f000200245498007153a38646b38e47001e22f44e1800b152e026c54f400b9a060f1402f8de0800f00ac00382fb152d001e000800709a601845504007805a043a000c1db000600045198001012a00ac17d800b00020014015800312a62b7400386370c36045457583f501ca34440d28af4801700040298068800300040b3800100a6002c0108a2e8017002c2288091028a000402980370006230c5178adb01fe001426c894f001a0abc03f8ad0801b1234017400b800201bc0ec4001805601bc0008aa7145a010400386370c360bec006811501ee2b02003c5e30b2a3fbc0fc80708003001c0da84510002002c01b89b513b20014012892880030004228806f0006010c07f8017000a072c00a8ab5117e252c55584d3063e004c018836100c9005601b8091028a233c469802910f9000622880150032000406c8a2b006e24f40128a3e803311440378001002f28ac4d88090802b001c0da80011369001e003801b002a005c02988c2802b001c2288053002a006200dc09704060804609803a803328bc01b817e802b001c01b80150002054404b40019a220fd4000401581fe001c2288053002a344404683e907ea0f2c4e4806d15a1005607f80370016072c002805315b62b344a78ad701422b52003c01700de014c00c8abb003600cc45580070bda313c7f88ac70a6e344432c88f507d20fd400a8f631581006e5168053000a006c2328659158200e45638cf51f79006e0028acb04d200ec2f68c4f00362b041fa894d1a22007a00dcacb04d200ec2f68c4f01fe271c05283e91a222b1c7f880408033002c07f88e2802f006403780531576006400b802b0842006a00cc451009a014c554803708a2005c1478018803701bc553806f002a00ec2f68c4f145a01bc0208ff1158e14dc688800d07ea016c560401980062bd400c8015007617bc607806f15963534228820100e500660018af5002a2a9401d85ef0b6200245658a3f11a6001406b895f13b2023c03a837906f611ec57f4015848e09a40158a3f000a005417d8ae8802b257c469800315ea0c7c1c88b0c800f062c02440018002017402885370006001c00a808d1a22018400283cb07d2002c55680ff0036252c45f8aab008e020200ac007145600242208a2d084228fc01f85371462000c51984d9005a28da003c537000604340038a3300de28b401b8451147e28c426c8eb51471001e32c80051a220fa40868537000e0034037894d0af62b2a006c06f1579001e68883e9011a0f2c29b8003017e00540038add15c6008c4a884510089001e001800712a615ec57a400788a2001c04e803506f2003200ac08909b20064583400d88a2005404b8eb5125206bc006405180ba000429b8053000601445178659000a01645678abb15b6253c22884d901250146037805300c228ba01fc00300a223bc0aa8441007e13c4678405d80a62b44000800300ba018c032cac1155e00dc5758a3515fe1144002802512a9018e037805d80c228d2000c05d000101862208421003901762208421003a28a202cc053159900be017861f0caa341c1fa837906b60c2c3588066809b0514048403380662202020ca2d000a2532003c007061500f6041816b01bd00ce00288aa80531344065402780122b02012c4d90195007e7f88ac6803701bc553401195962b1c562894d0aca063c05c8c6900b1001e61a805c800b02dc0718005078e001c07f8099195600943598295002204cc00d801f1c4d004601e80e3016e001c04c806300220e8403d807d1cd9009601e80e3016e0014003809900c600441d080f500f632ac00780ff078e0fdc1d68df71cce01e4071801b0342084440f80251f3210c429184b8803706dc0324011807a038c003809900c632ac07f83e11bae0e5c043817b057a050a003c0e3007a001c008809f00c50046002800708c6006c0d683a300223a6c0138397008100461e383e1052a0e7c00881990176029c7e840279daa0f8414a82bd02f609da00dc463007a001c01481ad01c60674019809f00c60e5c1d0801b07c23b54030401b85820af425e4007800e006a008c2951e8609da003c03d19ca06b400283c708c6001c1f180e3007a068c01982d90d1a071409b8c8a800b01dc00880a301c63c1404681bb0d26095c00183d3004e00140cc804d01ba0b8a03bc02701c6067403b8c6e804f009c23140778746365a013c02701c63782013cb290d260a6c78280b701c600f406c802700c60e5c1d0803303d601841f082c1097900ce13b803280c33a6c25e40118d263c1412b80b7002206a4648829300ed001601e8a59004e0012014c0e705ba0b5c0d08215023e01840148004814700f40d480e30d260b5c149803280f3038c01e868d045e0944126881e802b01e400a40a180f20352009c0790025011603c8044813b01e42c9409b80f20782038c07900e1025e03c81c6812701e4049409180f20722042c0790b81020e03c8d7e810301e47c8407f80f236b2039c079182d01b603c869e80d701e479b406780f2349a02ec0790699016603c84aa809701e40bb404980f205d201dc07902f100e64bf818d200d)) (q (ReplayFast.packedGroup 3 0x9a40a988c9001a041c56f400d80a62b4457c836b0115002e00480070002003c002800d01ae041c009800b09a62b94410803c8017001c0c88009001e001400080d70056041c008800b03220024003800f000a000406b802b020e00340098011002e014c210801480172b8c0058b00802f25440058956802b0d9c1338ad3160e08cc581401380a627244ea80371252274c11989d880233e5c10a8e19001a3234002815500a600440d58cb103da3efc0f184750a320e6425e401180a6015c0d5400f8012001c000800f146214dc06b8a3b136a134c04e8449089a28dc02a8a3c801f0024000802b147208242ee8a371c8e) (ReplayFast.packedGroup 2 0xa6000c003800914662b3c00289530002063c0ad4001800600240038a33000a254c0008add00a62b3c0c88aeb005604a42fa804b04d2108457a4001800200240018107146500260c8800b0002001c51a800901ae273c00289550056014c568842115fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25658 : (runProg 6 (evenMask 217) (s25658,get4 s25658 0) p25658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h104 h105 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s25658 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4646,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u25 (R u9 Z1270 9) 25),Z7109,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u48 Z2352 48),(R Z7811 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3561⟩,⟨⟨Z347,Z6718,Z347,Z347⟩,⟨(R u32 Z1520 32),(R Z7264 u10 10),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 Z2687 49),Z3829⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6819,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1771,(R (R (R Z7383 u11 11) u75 75) u118 118),Z1771,Z1771⟩,Z2999,Z4086⟩,⟨⟨Z1091,Z6961,Z1091,Z1091⟩,⟨(R (R Z2001 u40 40) u55 55),Z7530,(R (R Z2001 u40 40) u55 55),(R (R Z2001 u40 40) u55 55)⟩,(R u119 Z3248 119),Z4358⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4982,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1358 u89 89),(R Z7166 u118 118),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u48 Z2457 48),Z3645⟩,⟨⟨(R u104 Z398 104),(R Z6743 u118 118),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u96 Z1559 96),(R (R (R Z7304 u11 11) u13 13) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2750,Z3862⟩,⟨⟨(R Z932 u66 66),Z6871,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1826,(R Z7408 u13 13),Z1826,Z1826⟩,(R (R Z3047 u115 115) u121 121),Z4154⟩,⟨⟨Z1133,Z7001,Z1133,Z1133⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7570,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3351,Z4438⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5439,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1420 32),(R (R Z7188 u10 10) u13 13),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2557 113),Z3707⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R Z6766 u11 11) u75 75),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1602 96),(R (R Z7324 u11 11) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2840,Z3883⟩,⟨⟨Z990,(R Z6904 u10 10),Z990,Z990⟩,⟨(R Z1868 u108 108),(R Z7447 u13 13),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3105,Z4222⟩,⟨⟨(R u119 Z1189 119),(R Z7052 u10 10),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z2162 u10 10),Z7650,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3439,Z4502⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z6039 u11 11) u75 75),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1463,(R Z7228 u10 10),Z1463,Z1463⟩,Z2648,Z3767⟩,⟨⟨(R Z697 u10 10),(R Z6792 u13 13),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),(R (R Z7356 u11 11) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2965,Z4022⟩,⟨⟨Z1030,(R Z6932 u13 13),Z1030,Z1030⟩,⟨Z1931,Z7492,Z1931,Z1931⟩,(R Z3157 u121 121),Z4294⟩,⟨⟨(R u96 Z1229 96),(R Z7073 u13 13),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),Z7747,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3495,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4678,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u25 Z1309 25),Z7131,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u48 Z2362 48),Z7852,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3617⟩,⟨⟨Z351,(R Z6726 u118 118),Z351,Z351⟩,⟨(R u32 Z1531 32),(R Z7282 u10 10),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u49 Z2700 49),Z3845⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6824 u118 118),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R (R Z7389 u11 11) u75 75) u118 118),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,Z3009,Z4102⟩,⟨⟨Z1096,Z6969,Z1096,Z1096⟩,⟨(R u104 Z2007 104),Z7538,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u48 (R u32 Z3274 32) 48),Z4374⟩⟩,⟨⟨⟨Z173,Z5314,Z173,Z173⟩,⟨(R u25 Z1371 25),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u49 Z2495 49),Z3654⟩,⟨⟨Z504,(R Z6750 u10 10),Z504,Z504⟩,⟨(R u32 Z1573 32),(R (R Z7308 u11 11) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2757 u50 50),Z3868⟩,⟨⟨Z941,(R (R Z6885 u11 11) u75 75),Z941,Z941⟩,⟨Z1834,(R Z7414 u13 13),Z1834,Z1834⟩,Z3054,Z4174⟩,⟨⟨(R Z1144 u118 118),(R Z7011 u118 118),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7588,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3372,Z4454⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5557,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1431 32),(R (R Z7194 u10 10) u13 13),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u49 Z2578 49),Z3719⟩,⟨⟨Z653,(R (R Z6771 u11 11) u75 75),Z653,Z653⟩,⟨(R u96 Z1606 96),(R (R Z7330 u11 11) u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u119 (R u104 Z2872 104) 119),Z3974⟩,⟨⟨Z997,(R (R (R Z6917 u11 11) u13 13) u75 75),Z997,Z997⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7455 u13 13),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3121,Z4246⟩,⟨⟨(R u119 Z1194 119),(R (R Z7056 u11 11) u75 75),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7659,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3455,Z4518⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6269 u11 11) u75 75),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u25 Z1484 25),(R Z7237 u10 10),(R u25 Z1484 25),(R u25 Z1484 25)⟩,(R Z2652 u50 50),Z3774⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6797,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7361 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R Z2971 u50 50),Z4038⟩,⟨⟨Z1037,(R Z6943 u13 13),Z1037,Z1037⟩,⟨Z1941,Z7499,Z1941,Z1941⟩,Z3184,Z4310⟩,⟨⟨(R u96 Z1238 96),(R Z7081 u13 13),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2295,(R Z7760 u118 118),Z2295,Z2295⟩,Z3505,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z7137,Z1347,Z1347⟩,(R u48 Z2404 48),Z3632⟩,⟨⟨(R Z377 u40 40),(R Z6733 u13 13),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1535 32),(R (R (R Z7293 u11 11) u13 13) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2724 113),Z3852⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6842,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1809,(R (R Z7396 u11 11) u75 75),Z1809,Z1809⟩,Z3022,Z4118⟩,⟨⟨Z1108,(R Z6977 u118 118),Z1108,Z1108⟩,⟨(R u119 Z2015 119),Z7545,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3322,Z4390⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5431,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1408 u89 89),(R (R (R Z7178 u10 10) u11 11) u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u113 Z2507 113),Z3665⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z6755 u10 10),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1577 32),(R (R Z7314 u11 11) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u119 Z2823 119),Z3874⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z6889,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1848,(R Z7421 u13 13),Z1848,Z1848⟩,Z3080,Z4190⟩,⟨⟨Z1149,(R Z7029 u118 118),Z1149,Z1149⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z7618 u118 118),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3384,Z4470⟩⟩,⟨⟨⟨Z261,Z5677,Z261,Z261⟩,⟨(R u96 Z1445 96),(R Z7202 u10 10),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u49 Z2591 49),Z3758⟩,⟨⟨(R Z666 u73 73),(R (R Z6777 u11 11) u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1636 32),(R (R Z7335 u11 11) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u49 Z2898 49),Z3990⟩,⟨⟨Z1017,(R (R Z6922 u11 11) u75 75),Z1017,Z1017⟩,⟨(R Z1918 u97 97),(R (R Z7474 u13 13) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3134,Z4262⟩,⟨⟨(R u32 Z1209 32),(R (R Z7062 u11 11) u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 Z2229 105),Z7666,(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3462,Z4534⟩⟩,⟨⟨⟨Z310,Z6459,Z310,Z310⟩,⟨Z1508,(R Z7254 u10 10),Z1508,Z1508⟩,Z2674,Z3800⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z6804,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1749,(R (R Z7367 u11 11) u75 75),Z1749,Z1749⟩,Z2988,Z4054⟩,⟨⟨Z1042,Z6950,Z1042,Z1042⟩,⟨(R u104 Z1954 104),Z7504,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4326⟩,⟨⟨(R u96 Z1245 96),Z7086,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2319 u13 13),(R Z7771 u118 118),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3521,Z4602⟩⟩⟩,⟨⟨⟨⟨Z158,Z4800,Z158,Z158⟩,⟨(R Z1354 u89 89),Z7149,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2408 48),Z3639⟩,⟨⟨(R u104 Z383 104),Z6738,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 Z1549 96),(R (R (R Z7298 u11 11) u13 13) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2743,Z3858⟩,⟨⟨Z922,Z6857,Z922,Z922⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7401 u13 13),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3032,Z4138⟩,⟨⟨Z1124,(R Z6996 u118 118),Z1124,Z1124⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z7560 u118 118),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3333,Z4422⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5435,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1413,(R (R (R (R Z7183 u10 10) u11 11) u75 75) u118 118),Z1413,Z1413⟩,(R u113 Z2550 113),Z3675⟩,⟨⟨(R Z591 u10 10),(R Z6762 u10 10),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1582 32),(R (R Z7319 u11 11) u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u119 (R Z2835 u115 115) 119),Z3879⟩,⟨⟨(R Z985 u115 115),Z6895,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u104 Z1856 104),(R Z7428 u13 13),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R (R Z3099 u108 108) u128 128),Z4206⟩,⟨⟨(R u119 Z1178 119),(R Z7041 u10 10),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2150,Z7644,Z2150,Z2150⟩,Z3397,Z4486⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5814,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z7209 u10 10),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2638,Z3762⟩,⟨⟨Z671,(R Z6783 u13 13),Z671,Z671⟩,⟨(R u96 Z1644 96),(R (R Z7341 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 (R u25 Z2911 25) 49),Z4006⟩,⟨⟨Z1025,(R (R (R Z6927 u11 11) u75 75) u118 118),Z1025,Z1025⟩,⟨(R Z1923 u97 97),(R (R Z7482 u13 13) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3147,Z4278⟩,⟨⟨(R u32 Z1216 32),(R (R Z7067 u11 11) u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2248 48),(R Z7681 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3488,Z4550⟩⟩,⟨⟨⟨Z334,Z6713,Z334,Z334⟩,⟨(R Z1515 u89 89),(R Z7259 u10 10),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R Z2678 u115 115),Z3817⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z6810,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z7372 u11 11) u75 75) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R Z2994 u121 121),Z4070⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6956,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,Z7511,Z1977,Z1977⟩,(R Z3233 u55 55),Z4342⟩,⟨⟨(R u25 (R u9 Z1260 9) 25),Z7099,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7803 u118 118),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3553,Z4618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z7110,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u48 Z2359 48),Z7816,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3613⟩,⟨⟨Z348,Z6719,Z348,Z348⟩,⟨(R u32 Z1521 32),(R (R Z7267 u10 10) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u49 Z2688 49),Z3830⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6820,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1786 u33 33),(R (R Z7385 u11 11) u75 75),(R Z1786 u33 33),(R Z1786 u33 33)⟩,Z3004,Z4090⟩,⟨⟨Z1093,Z6962,Z1093,Z1093⟩,⟨(R (R Z2002 u40 40) u55 55),Z7533,(R (R Z2002 u40 40) u55 55),(R (R Z2002 u40 40) u55 55)⟩,(R u119 Z3252 119),Z4362⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5089,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1360,Z7170,Z1360,Z1360⟩,(R u48 Z2459 48),Z3647⟩,⟨⟨Z497,Z6747,Z497,Z497⟩,⟨(R u96 Z1560 96),(R (R (R Z7305 u11 11) u13 13) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2754,Z3863⟩,⟨⟨(R Z933 u66 66),Z6872,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1827,(R Z7410 u13 13),Z1827,Z1827⟩,(R (R Z3049 u115 115) u121 121),Z4158⟩,⟨⟨Z1138,Z7003,Z1138,Z1138⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7572,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3352,Z4442⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5440,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1425 32),(R (R Z7189 u10 10) u13 13),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2558 113),Z3708⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z6767 u11 11) u75 75),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1603 96),(R (R Z7326 u11 11) u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2864 u40 40) u55 55),Z3884⟩,⟨⟨Z991,(R Z6905 u10 10),Z991,Z991⟩,⟨Z1871,(R (R Z7448 u13 13) u118 118),Z1871,Z1871⟩,Z3108,Z4226⟩,⟨⟨(R u119 Z1190 119),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u105 Z2170 105),Z7651,(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3451,Z4506⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6063,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1466,(R Z7229 u10 10),Z1466,Z1466⟩,(R Z2649 u50 50),Z3769⟩,⟨⟨Z702,Z6793,Z702,Z702⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7357 u11 11) u75 75) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z2967 u50 50),Z4026⟩,⟨⟨Z1031,(R Z6936 u13 13),Z1031,Z1031⟩,⟨Z1932,Z7493,Z1932,Z1932⟩,Z3158,Z4298⟩,⟨⟨(R u96 Z1232 96),(R Z7074 u13 13),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2259 48),(R Z7754 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3496,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u25 Z1312 25),(R Z7132 u118 118),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R u48 Z2363 48),Z3618⟩,⟨⟨Z352,Z6729,Z352,Z352⟩,⟨(R u32 Z1532 32),(R (R Z7284 u10 10) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u119 (R u113 Z2718 113) 119),Z3847⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6827,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R (R Z7390 u11 11) u75 75) u118 118),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,Z3018,Z4106⟩,⟨⟨Z1101,Z6972,Z1101,Z1101⟩,⟨(R u119 (R u104 Z2009 104) 119),Z7540,(R u119 (R u104 Z2009 104) 119),(R u119 (R u104 Z2009 104) 119)⟩,(R u48 (R u32 Z3280 32) 48),Z4378⟩⟩,⟨⟨⟨Z174,Z5388,Z174,Z174⟩,⟨(R u25 Z1375 25),(R (R (R Z7174 u10 10) u11 11) u75 75),(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R u49 Z2496 49),Z3660⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6751 u10 10),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1574 32),(R (R Z7310 u11 11) u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2759 u50 50),Z3869⟩,⟨⟨Z945,(R Z6886 u13 13),Z945,Z945⟩,⟨(R Z1843 u40 40),(R Z7417 u13 13),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3075,Z4178⟩,⟨⟨(R Z1145 u118 118),(R Z7022 u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u104 Z2079 104),Z7591,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3375,Z4458⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5589,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1432 32),(R (R (R Z7197 u10 10) u13 13) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u49 Z2579 49),Z3733⟩,⟨⟨Z654,(R (R Z6773 u11 11) u75 75),Z654,Z654⟩,⟨(R u96 Z1607 96),(R (R Z7331 u11 11) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u119 Z2873 119),Z3978⟩,⟨⟨Z999,(R (R Z6918 u11 11) u75 75),Z999,Z999⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7456 u13 13) u118 118),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3126,Z4250⟩,⟨⟨Z1195,(R (R Z7058 u11 11) u75 75),Z1195,Z1195⟩,⟨Z2189,Z7661,Z2189,Z2189⟩,Z3456,Z4522⟩⟩,⟨⟨⟨Z300,(R (R Z6271 u11 11) u75 75),Z300,Z300⟩,⟨Z1500,(R Z7248 u10 10),Z1500,Z1500⟩,Z2667,Z3793⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6798,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7362 u11 11) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2984,Z4042⟩,⟨⟨Z1038,(R Z6945 u13 13),Z1038,Z1038⟩,⟨Z1943,Z7500,Z1943,Z1943⟩,Z3191,Z4314⟩,⟨⟨(R u96 Z1241 96),Z7082,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2303,(R Z7762 u118 118),Z2303,Z2303⟩,Z3506,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4714,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,Z7139,Z1348,Z1348⟩,(R u48 Z2405 48),Z3633⟩,⟨⟨(R Z378 u40 40),Z6734,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u96 Z1546 96),(R (R (R Z7294 u11 11) u13 13) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2725 113),Z3854⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6843 u118 118),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7397 u11 11) u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3023,Z4122⟩,⟨⟨Z1113,Z6981,Z1113,Z1113⟩,⟨(R u119 Z2019 119),(R Z7552 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3326,Z4394⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5432,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R (R Z7179 u10 10) u11 11) u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u113 Z2510 113),Z3666⟩,⟨⟨Z565,(R Z6758 u10 10),Z565,Z565⟩,⟨(R u32 Z1578 32),(R (R (R Z7315 u11 11) u75 75) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u119 Z2827 119),Z3875⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z6891,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨(R u104 Z1850 104),(R Z7422 u13 13),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3082,Z4194⟩,⟨⟨Z1159,(R Z7030 u118 118),Z1159,Z1159⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z7620,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z3392,Z4474⟩⟩,⟨⟨⟨Z262,Z5678,Z262,Z262⟩,⟨(R u96 Z1446 96),(R Z7203 u10 10),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2628,Z3759⟩,⟨⟨(R Z667 u73 73),(R (R Z6778 u11 11) u75 75),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z7337 u11 11) u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u49 (R u25 Z2902 25) 49),Z3994⟩,⟨⟨Z1018,(R (R Z6923 u11 11) u75 75),Z1018,Z1018⟩,⟨(R Z1919 u97 97),(R Z7476 u13 13),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3135,Z4266⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7063 u11 11) u75 75) u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2240 u75 75) u108 108) u111 111),(R Z7673 u118 118),(R (R (R Z2240 u75 75) u108 108) u111 111),(R (R (R Z2240 u75 75) u108 108) u111 111)⟩,Z3463,Z4538⟩⟩,⟨⟨⟨Z320,Z6463,Z320,Z320⟩,⟨Z1512,(R Z7255 u10 10),Z1512,Z1512⟩,(R Z2675 u115 115),Z3810⟩,⟨⟨(R Z749 u11 11),Z6805,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1752,(R (R Z7368 u11 11) u75 75),Z1752,Z1752⟩,Z2989,Z4058⟩,⟨⟨Z1044,Z6951,Z1044,Z1044⟩,⟨Z1957,Z7506,Z1957,Z1957⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4330⟩,⟨⟨(R u96 Z1247 96),Z7089,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2338 105),Z7775,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3522,Z4606⟩⟩⟩,⟨⟨⟨⟨Z159,Z4804,Z159,Z159⟩,⟨(R Z1355 u89 89),Z7151,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2409 48),Z3641⟩,⟨⟨(R u104 Z386 104),Z6739,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u96 Z1556 96),(R (R (R Z7299 u11 11) u13 13) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2744,Z3859⟩,⟨⟨Z924,(R Z6858 u118 118),Z924,Z924⟩,⟨Z1818,(R Z7402 u13 13),Z1818,Z1818⟩,Z3035,Z4142⟩,⟨⟨Z1126,Z6998,Z1126,Z1126⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7565,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3335,Z4426⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5436,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1414 32),(R (R (R Z7185 u10 10) u11 11) u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2551 113),Z3680⟩,⟨⟨Z605,(R Z6763 u10 10),Z605,Z605⟩,⟨(R u96 Z1599 96),(R (R Z7320 u11 11) u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u119 (R Z2836 u115 115) 119),Z3880⟩,⟨⟨(R Z986 u115 115),(R Z6896 u118 118),(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u104 Z1857 104),(R (R Z7429 u13 13) u118 118),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z3101 u108 108) u128 128),Z4210⟩,⟨⟨(R u119 Z1184 119),(R Z7043 u10 10),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2153,Z7646,Z2153,Z2153⟩,Z3433,Z4490⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5955,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R (R Z7210 u10 10) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2645,Z3763⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R Z6784 u13 13),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1645 96),(R (R Z7342 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2946,Z4010⟩,⟨⟨Z1027,(R (R Z6929 u11 11) u75 75),Z1027,Z1027⟩,⟨Z1924,(R Z7487 u13 13),Z1924,Z1924⟩,(R Z3152 u121 121),Z4282⟩,⟨⟨(R u32 Z1218 32),(R Z7068 u13 13),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2249 48),Z7686,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3489,Z4554⟩⟩,⟨⟨⟨Z343,(R Z6714 u10 10),Z343,Z343⟩,⟨(R Z1517 u89 89),(R (R Z7260 u10 10) u118 118),(R Z1517 u89 89),(R Z1517 u89 89)⟩,(R Z2679 u115 115),Z3823⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6812,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7374 u11 11) u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R Z2995 u121 121),Z4074⟩,⟨⟨Z1070,Z6957,Z1070,Z1070⟩,⟨Z1990,Z7522,Z1990,Z1990⟩,Z3234,Z4346⟩,⟨⟨(R u25 Z1261 25),Z7101,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R u48 Z2349 48),Z7806,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3557,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u25 (R Z1276 u17 17) 25),(R Z7113 u118 118),(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u48 Z2360 48),(R Z7835 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3614⟩,⟨⟨Z349,Z6723,Z349,Z349⟩,⟨(R u32 Z1522 32),(R Z7271 u10 10),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 Z2698 49),Z3831⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6821,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7386 u11 11) u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3005,Z4094⟩,⟨⟨Z1094,Z6965,Z1094,Z1094⟩,⟨(R u104 Z2004 104),(R Z7534 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u119 Z3255 119),Z4366⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5146,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 Z1362 25),Z7171,(R u25 Z1362 25),(R u25 Z1362 25)⟩,(R u48 Z2466 48),Z3649⟩,⟨⟨Z498,(R (R (R Z6748 u10 10) u11 11) u75 75),Z498,Z498⟩,⟨(R u96 Z1561 96),(R (R (R Z7306 u11 11) u13 13) u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2755 u50 50),Z3865⟩,⟨⟨(R Z934 u66 66),Z6873,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1828,(R Z7411 u13 13),Z1828,Z1828⟩,(R (R Z3051 u115 115) u121 121),Z4162⟩,⟨⟨Z1142,(R Z7004 u118 118),Z1142,Z1142⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z7573 u118 118),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3357,Z4446⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5442,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1426 32),(R (R Z7192 u10 10) u13 13),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2574 u118 118),Z3710⟩,⟨⟨Z647,(R (R Z6769 u11 11) u75 75),Z647,Z647⟩,⟨(R u96 Z1604 96),(R (R (R Z7327 u11 11) u75 75) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2865 u40 40) u55 55),Z3885⟩,⟨⟨Z992,(R Z6908 u10 10),Z992,Z992⟩,⟨Z1873,(R Z7450 u13 13),Z1873,Z1873⟩,Z3109,Z4230⟩,⟨⟨(R u119 Z1192 119),(R (R Z7054 u11 11) u75 75),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u105 Z2171 105),Z7652,(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3452,Z4510⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6111 u13 13),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u25 Z1471 25),(R Z7230 u10 10),(R u25 Z1471 25),(R u25 Z1471 25)⟩,(R Z2650 u50 50),Z3771⟩,⟨⟨Z703,Z6794,Z703,Z703⟩,⟨Z1712,(R (R Z7359 u11 11) u75 75),Z1712,Z1712⟩,(R Z2968 u50 50),Z4030⟩,⟨⟨Z1034,(R Z6940 u13 13),Z1034,Z1034⟩,⟨Z1933,Z7495,Z1933,Z1933⟩,Z3163,Z4302⟩,⟨⟨(R u96 Z1235 96),(R Z7076 u13 13),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2260 48),Z7757,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3498,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4686,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u25 Z1314 25),Z7135,(R u25 Z1314 25),(R u25 Z1314 25)⟩,(R u48 Z2364 48),Z3619⟩,⟨⟨Z353,(R Z6731 u10 10),Z353,Z353⟩,⟨(R u32 Z1533 32),(R (R Z7286 u10 10) u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u119 (R u113 Z2719 113) 119),Z3848⟩,⟨⟨Z883,Z6828,Z883,Z883⟩,⟨Z1796,(R (R (R Z7391 u11 11) u75 75) u118 118),Z1796,Z1796⟩,Z3020,Z4110⟩,⟨⟨Z1102,Z6973,Z1102,Z1102⟩,⟨(R u104 Z2010 104),(R Z7541 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u48 (R u32 Z3283 32) 48),Z4382⟩⟩,⟨⟨⟨Z176,Z5416,Z176,Z176⟩,⟨Z1378,(R (R (R Z7175 u10 10) u11 11) u75 75),Z1378,Z1378⟩,(R u49 Z2499 49),Z3661⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6752 u10 10),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1575 32),(R (R Z7311 u11 11) u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u119 Z2821 119),Z3870⟩,⟨⟨Z954,Z6887,Z954,Z954⟩,⟨(R u104 Z1845 104),(R (R Z7418 u13 13) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3077,Z4182⟩,⟨⟨(R Z1146 u118 118),Z7025,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u105 Z2110 105),Z7599,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3378,Z4462⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5608,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1440 96),(R (R Z7199 u10 10) u13 13),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u49 Z2589 49),Z3735⟩,⟨⟨Z660,(R (R (R Z6774 u11 11) u75 75) u118 118),Z660,Z660⟩,⟨(R u96 Z1608 96),(R (R Z7333 u11 11) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u119 (R u104 Z2876 104) 119),Z3982⟩,⟨⟨Z1005,(R (R Z6919 u11 11) u75 75),Z1005,Z1005⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7458 u13 13),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3127,Z4254⟩,⟨⟨Z1201,(R (R Z7059 u11 11) u75 75),Z1201,Z1201⟩,⟨(R Z2210 u41 41),(R Z7662 u118 118),(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3458,Z4526⟩⟩,⟨⟨⟨Z308,(R (R Z6285 u11 11) u75 75),Z308,Z308⟩,⟨Z1502,(R Z7251 u10 10),Z1502,Z1502⟩,Z2668,Z3794⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6800,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7364 u11 11) u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2985,Z4046⟩,⟨⟨Z1039,Z6947,Z1039,Z1039⟩,⟨(R Z1950 u40 40),Z7502,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4318⟩,⟨⟨(R u96 Z1242 96),Z7083,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2309,Z7767,Z2309,Z2309⟩,Z3517,Z4594⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4726,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1350,Z7146,Z1350,Z1350⟩,(R u48 Z2406 48),Z3635⟩,⟨⟨(R Z379 u40 40),Z6735,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u96 Z1547 96),(R (R (R Z7295 u11 11) u13 13) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2726 113),Z3855⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6848,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7398 u13 13),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3025,Z4126⟩,⟨⟨Z1114,Z6992,Z1114,Z1114⟩,⟨(R u119 Z2022 119),Z7555,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3328,Z4406⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5433,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R (R Z7180 u10 10) u11 11) u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u113 Z2517 113),Z3668⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z6759 u10 10) u118 118),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1579 32),(R (R Z7317 u11 11) u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u119 Z2833 119),Z3877⟩,⟨⟨Z967,Z6892,Z967,Z967⟩,⟨(R u104 Z1851 104),(R Z7424 u13 13),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3087,Z4198⟩,⟨⟨Z1160,(R (R (R Z7037 u10 10) u11 11) u75 75),Z1160,Z1160⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z7632,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3394,Z4478⟩⟩,⟨⟨⟨Z263,Z5723,Z263,Z263⟩,⟨(R u96 Z1450 96),(R Z7205 u10 10),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2634,Z3760⟩,⟨⟨(R Z669 u73 73),(R Z6779 u13 13),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),(R (R (R Z7338 u11 11) u75 75) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2904 49),Z3998⟩,⟨⟨Z1019,(R (R Z6924 u11 11) u75 75),Z1019,Z1019⟩,⟨(R Z1920 u97 97),(R Z7478 u13 13),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z3139,Z4270⟩,⟨⟨(R u32 Z1212 32),(R (R Z7065 u11 11) u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2243 48),Z7676,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3464,Z4542⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6577,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1513 u89 89),(R Z7256 u10 10),(R Z1513 u89 89),(R Z1513 u89 89)⟩,(R Z2676 u115 115),Z3813⟩,⟨⟨Z764,Z6808,Z764,Z764⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7369 u11 11) u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2991,Z4062⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6953,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u104 Z1963 104),(R Z7507 u118 118),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3211,Z4334⟩,⟨⟨(R u25 Z1255 25),(R Z7090 u118 118),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u105 Z2339 105),(R Z7790 u118 118),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3524,Z4610⟩⟩⟩,⟨⟨⟨⟨Z160,Z4945,Z160,Z160⟩,⟨(R Z1356 u89 89),(R Z7158 u118 118),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u48 Z2410 48),Z3642⟩,⟨⟨(R u104 Z389 104),Z6740,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u96 Z1557 96),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2748,Z3860⟩,⟨⟨Z927,Z6862,Z927,Z927⟩,⟨Z1821,(R Z7405 u13 13),Z1821,Z1821⟩,Z3044,Z4146⟩,⟨⟨Z1127,Z6999,Z1127,Z1127⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7566,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3337,Z4430⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5437,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1418 32),(R (R (R Z7186 u10 10) u11 11) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2552 113),Z3683⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z6764 u11 11) u13 13) u75 75),(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1600 96),(R (R Z7322 u11 11) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u119 (R Z2838 u115 115) 119),Z3881⟩,⟨⟨(R Z988 u115 115),(R (R (R Z6901 u10 10) u11 11) u75 75),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1860,(R Z7433 u13 13),Z1860,Z1860⟩,(R (R Z3103 u108 108) u128 128),Z4214⟩,⟨⟨Z1186,(R Z7044 u10 10),Z1186,Z1186⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z7647 u118 118),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3434,Z4494⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z5963 u10 10),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),(R Z7221 u10 10),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2646,Z3764⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R Z6787 u13 13),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1648 96),(R (R Z7353 u11 11) u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2959,Z4014⟩,⟨⟨Z1028,(R (R Z6930 u11 11) u75 75),Z1028,Z1028⟩,⟨Z1929,Z7489,Z1929,Z1929⟩,(R Z3153 u121 121),Z4286⟩,⟨⟨(R u32 Z1219 32),(R Z7070 u13 13),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2253 48),Z7735,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3491,Z4558⟩⟩,⟨⟨⟨Z344,(R (R Z6715 u11 11) u75 75),Z344,Z344⟩,⟨(R Z1518 u89 89),(R Z7262 u10 10),(R Z1518 u89 89),(R Z1518 u89 89)⟩,Z2681,Z3826⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z6815,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,⟨Z1765,(R (R Z7375 u11 11) u75 75),Z1765,Z1765⟩,(R Z2996 u121 121),Z4078⟩,⟨⟨Z1089,Z6958,Z1089,Z1089⟩,⟨Z1992,Z7525,Z1992,Z1992⟩,(R Z3235 u55 55),Z4350⟩,⟨⟨(R u25 (R u9 Z1264 9) 25),Z7105,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u48 Z2350 48),Z7807,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3559,Z4634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z4674,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1307,Z7117,Z1307,Z1307⟩,⟨(R u48 Z2361 48),(R Z7848 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3616⟩,⟨⟨Z350,Z6725,Z350,Z350⟩,⟨(R u32 Z1530 32),(R Z7281 u10 10),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u49 Z2699 49),Z3842⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6823,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z7387 u11 11) u75 75),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,Z3006,Z4098⟩,⟨⟨Z1095,(R Z6966 u118 118),Z1095,Z1095⟩,⟨(R u119 (R u104 Z2006 104) 119),Z7537,(R u119 (R u104 Z2006 104) 119),(R u119 (R u104 Z2006 104) 119)⟩,(R (R Z3260 u111 111) u128 128),Z4370⟩⟩,⟨⟨⟨Z172,Z5209,Z172,Z172⟩,⟨Z1369,Z7172,Z1369,Z1369⟩,(R u48 (R Z2471 u40 40) 48),Z3651⟩,⟨⟨Z501,(R (R Z6749 u10 10) u13 13),Z501,Z501⟩,⟨Z1572,(R (R Z7307 u11 11) u75 75),Z1572,Z1572⟩,(R Z2756 u50 50),Z3866⟩,⟨⟨Z936,Z6883,Z936,Z936⟩,⟨Z1833,(R Z7413 u13 13),Z1833,Z1833⟩,Z3052,Z4166⟩,⟨⟨(R Z1143 u118 118),Z7006,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7576,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3359,Z4450⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5464,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1430 32),(R (R Z7193 u10 10) u13 13),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u49 Z2577 49),Z3713⟩,⟨⟨Z648,(R (R Z6770 u11 11) u75 75),Z648,Z648⟩,⟨(R u96 Z1605 96),(R (R Z7329 u11 11) u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2866 u40 40),Z3886⟩,⟨⟨Z993,(R (R Z6912 u10 10) u118 118),Z993,Z993⟩,⟨Z1874,(R Z7452 u13 13),Z1874,Z1874⟩,Z3115,Z4242⟩,⟨⟨(R u119 Z1193 119),(R (R Z7055 u11 11) u75 75),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u105 Z2172 105),(R Z7655 u118 118),(R u105 Z2172 105),(R u105 Z2172 105)⟩,Z3454,Z4514⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6245 u11 11) u75 75),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u25 Z1479 25),(R (R Z7233 u10 10) u118 118),(R u25 Z1479 25),(R u25 Z1479 25)⟩,(R Z2651 u50 50),Z3773⟩,⟨⟨Z714,Z6796,Z714,Z714⟩,⟨Z1723,(R (R Z7360 u11 11) u75 75),Z1723,Z1723⟩,(R Z2970 u50 50),Z4034⟩,⟨⟨Z1036,(R (R Z6941 u13 13) u118 118),Z1036,Z1036⟩,⟨Z1934,(R Z7496 u118 118),Z1934,Z1934⟩,Z3181,Z4306⟩,⟨⟨(R u96 Z1236 96),(R (R Z7077 u13 13) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2261 48),Z7758,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3500,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u25 Z1316 25),Z7136,(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R u48 Z2403 48),Z3620⟩,⟨⟨Z354,(R (R Z6732 u11 11) u75 75),Z354,Z354⟩,⟨(R u32 Z1534 32),(R Z7291 u10 10),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u113 Z2720 113) 119),Z3849⟩,⟨⟨Z894,Z6839,Z894,Z894⟩,⟨Z1800,(R (R Z7395 u11 11) u75 75),Z1800,Z1800⟩,Z3021,Z4114⟩,⟨⟨Z1105,Z6974,Z1105,Z1105⟩,⟨(R u119 (R u104 Z2013 104) 119),Z7544,(R u119 (R u104 Z2013 104) 119),(R u119 (R u104 Z2013 104) 119)⟩,(R u48 (R u32 Z3284 32) 48),Z4386⟩⟩,⟨⟨⟨Z184,Z5418,Z184,Z184⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R (R Z7176 u10 10) u11 11) u75 75),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z3663⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6754 u10 10),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z7312 u11 11) u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u119 Z2822 119),Z3871⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z6888,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1847,(R Z7420 u13 13),Z1847,Z1847⟩,Z3078,Z4186⟩,⟨⟨Z1148,(R Z7028 u118 118),Z1148,Z1148⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z7602,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3380,Z4466⟩⟩,⟨⟨⟨Z247,Z5623,Z247,Z247⟩,⟨(R u96 Z1444 96),(R (R Z7201 u10 10) u13 13),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 Z2590 49),Z3756⟩,⟨⟨(R Z665 u73 73),(R (R Z6776 u11 11) u75 75),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1629 32),(R (R Z7334 u11 11) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u49 Z2895 49),Z3986⟩,⟨⟨Z1008,(R (R Z6920 u11 11) u75 75),Z1008,Z1008⟩,⟨Z1905,(R Z7460 u13 13),Z1905,Z1905⟩,Z3130,Z4258⟩,⟨⟨(R u32 Z1203 32),(R (R Z7060 u11 11) u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2211 u11 11) u41 41),Z7664,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,Z3460,Z4530⟩⟩,⟨⟨⟨Z309,Z6409,Z309,Z309⟩,⟨Z1506,(R (R Z7252 u10 10) u118 118),Z1506,Z1506⟩,Z2672,Z3799⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z6803,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7365 u11 11) u75 75) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2986,Z4050⟩,⟨⟨Z1040,Z6949,Z1040,Z1040⟩,⟨(R u104 Z1951 104),Z7503,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R Z3207 u110 110) u128 128),Z4322⟩,⟨⟨(R u96 Z1244 96),Z7085,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2318 u13 13) u41 41),Z7768,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,Z3519,Z4598⟩⟩⟩,⟨⟨⟨⟨Z141,Z4775,Z141,Z141⟩,⟨Z1353,(R Z7147 u118 118),Z1353,Z1353⟩,(R u48 Z2407 48),Z3637⟩,⟨⟨Z380,Z6736,Z380,Z380⟩,⟨(R u96 Z1548 96),(R (R (R Z7297 u11 11) u13 13) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2742,Z3857⟩,⟨⟨Z920,Z6850,Z920,Z920⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7399 u13 13),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3031,Z4130⟩,⟨⟨Z1122,Z6995,Z1122,Z1122⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7556,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3331,Z4414⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5434,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R (R Z7182 u10 10) u11 11) u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),Z3670⟩,⟨⟨(R Z590 u11 11),(R Z6761 u10 10),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1580 32),(R (R Z7318 u11 11) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u119 (R Z2834 u115 115) 119),Z3878⟩,⟨⟨(R Z984 u115 115),Z6893,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1854,(R Z7425 u13 13),Z1854,Z1854⟩,Z3093,Z4202⟩,⟨⟨Z1165,(R Z7039 u10 10),Z1165,Z1165⟩,⟨Z2136,Z7643,Z2136,Z2136⟩,Z3395,Z4482⟩⟩,⟨⟨⟨Z267,Z5794,Z267,Z267⟩,⟨(R u96 Z1451 96),(R Z7206 u10 10),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2636,Z3761⟩,⟨⟨(R Z670 u73 73),(R Z6781 u13 13),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z7340 u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 (R u25 Z2908 25) 49),Z4002⟩,⟨⟨Z1024,(R (R Z6926 u11 11) u75 75),Z1024,Z1024⟩,⟨(R Z1922 u97 97),(R (R Z7480 u13 13) u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3141,Z4274⟩,⟨⟨(R u32 Z1215 32),(R (R Z7066 u11 11) u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2247 48),Z7677,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3465,Z4546⟩⟩,⟨⟨⟨Z331,Z6579,Z331,Z331⟩,⟨(R Z1514 u89 89),(R Z7257 u10 10),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R Z2677 u115 115),Z3816⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),Z6809,(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7371 u11 11) u75 75),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R Z2993 u121 121),Z4066⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6954 u118 118),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7510,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3223,Z4338⟩,⟨⟨(R u25 (R u9 Z1257 9) 25),Z7097,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u105 Z2340 105),Z7795,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3525,Z4614⟩⟩⟩,⟨⟨⟨⟨Z161,Z4953,Z161,Z161⟩,⟨(R Z1357 u89 89),Z7161,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u48 Z2411 48),Z3644⟩,⟨⟨(R u104 Z392 104),Z6742,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1558 96),(R (R (R (R Z7302 u11 11) u13 13) u75 75) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2749,Z3861⟩,⟨⟨(R Z930 u66 66),(R Z6869 u118 118),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1822,(R (R Z7406 u13 13) u118 118),Z1822,Z1822⟩,(R (R Z3046 u115 115) u121 121),Z4150⟩,⟨⟨Z1129,Z7000,Z1129,Z1129⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7568,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3339,Z4434⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5438,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1419 32),(R (R (R Z7187 u10 10) u11 11) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R (R Z6765 u11 11) u75 75),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R u96 Z1601 96),(R (R Z7323 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u119 (R Z2839 u115 115) 119),Z3882⟩,⟨⟨Z989,(R Z6903 u10 10),Z989,Z989⟩,⟨(R u104 Z1863 104),(R Z7444 u13 13),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z3104 u108 108) u128 128),Z4218⟩,⟨⟨(R u119 Z1187 119),(R Z7051 u10 10),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7649,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3437,Z4498⟩⟩,⟨⟨⟨Z293,(R Z6035 u10 10),Z293,Z293⟩,⟨(R u96 Z1458 96),(R Z7224 u10 10),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2647,Z3765⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z6788 u13 13) u118 118),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1649 96),(R (R Z7354 u11 11) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2962,Z4018⟩,⟨⟨Z1029,(R (R Z6931 u11 11) u75 75),Z1029,Z1029⟩,⟨Z1930,Z7491,Z1930,Z1930⟩,(R Z3156 u121 121),Z4290⟩,⟨⟨(R u32 Z1221 32),(R Z7072 u13 13),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),(R Z7743 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3493,Z4566⟩⟩,⟨⟨⟨Z346,Z6717,Z346,Z346⟩,⟨Z1519,(R Z7263 u10 10),Z1519,Z1519⟩,(R u49 Z2686 49),Z3827⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6817,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R (R Z7376 u11 11) u75 75),Z1770,Z1770⟩,(R Z2997 u121 121),Z4082⟩,⟨⟨Z1090,Z6959,Z1090,Z1090⟩,⟨Z1995,(R Z7526 u118 118),Z1995,Z1995⟩,(R Z3236 u55 55),Z4354⟩,⟨⟨(R u25 (R u9 Z1266 9) 25),Z7108,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u48 Z2351 48),(R Z7809 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3560,Z4642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25658 ok25658)
