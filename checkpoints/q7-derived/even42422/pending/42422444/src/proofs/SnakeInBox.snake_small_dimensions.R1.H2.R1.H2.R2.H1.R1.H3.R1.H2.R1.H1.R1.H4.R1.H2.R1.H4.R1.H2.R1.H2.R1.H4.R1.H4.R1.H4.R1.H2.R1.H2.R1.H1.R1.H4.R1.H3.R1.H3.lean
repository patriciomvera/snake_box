import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s16614 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9224480012531250675748) (lf 1122313) (lf 1122313)) (lf 16711622825) (lf 67627683373115) (lf 1107960283043348488)) (node (node (lf 3691192343) (lf 1108019656671526994) (lf 3691192343) (lf 3691192343)) (lf 1468229559387799623) (lf 3506485) (lf 738668409717555214)) (node (lf 1324114368627277863) (lf 65426781003847) (lf 116557896908816) (lf 81369363988500)) (node (lf 11879702699) (lf 2105561) (lf 88521021407258) (lf 738675006250450970))) (node (node (node (lf 112711552966797) (lf 1107976775717765158) (lf 112711552966797) (lf 112711552966797)) (lf 138001260044443) (lf 17114816735) (lf 76970780180492)) (node (lf 6107144219) (lf 42336231399437) (lf 3342663) (lf 9224470993237368012814)) (node (lf 11342766245) (lf 14564368537) (lf 7526983229984559317008) (lf 1125984577425457174)) (node (lf 11879702701) (lf 16644636840) (lf 91268122820646) (lf 9076563780872066908186))) (node (node (node (lf 1187857) (lf 1107978974741020714) (lf 1187857) (lf 1187857)) (lf 4228341807) (lf 3547567) (lf 9224119711366920847372)) (node (lf 103914386137229) (lf 5436448785) (lf 3490135) (lf 693635711173345300)) (node (lf 1342130966160048171) (lf 137453719216282) (lf 88519813398536) (lf 1125991174495322134)) (node (lf 16443187381) (lf 8255365235) (lf 630578720125583368) (lf 9076897047244492931098))) (node (node (node (lf 1220629) (lf 1126035154961088580) (lf 1220629) (lf 1220629)) (lf 1548473) (lf 3227941) (lf 9224038647673139658766)) (node (lf 1319057) (lf 64327135158341) (lf 3178869) (lf 747678907507195924)) (node (lf 12684992683) (lf 6376054863) (lf 91268122460182) (lf 134148203790358)) (node (lf 12819292327) (lf 113038991888536552793096246) (lf 693629114103578632) (lf 9224137738959569895460)))) (node (node (node (node (lf 110512261243017) (lf 9076563787469136674854) (lf 110512261243017) (lf 110512261243017)) (lf 12685107371) (lf 139654890217658) (lf 666609712141336588)) (node (lf 5838725143) (lf 14027399305) (lf 3506497) (lf 765690006676520974)) (node (lf 100067236446375) (lf 103367511432038939215151126) (lf 119858042454056) (lf 1125981278891032596)) (node (lf 96218744414351) (lf 9445732885817342951584) (lf 1107970179386490906) (lf 9224110711864247484442))) (node (node (node (lf 112161730035853) (lf 93463991844906) (lf 112161730035853) (lf 112161730035853)) (lf 4094074925) (lf 17114783935) (lf 693631313932140556)) (node (lf 6107389979) (lf 120960239378572) (lf 3195211) (lf 765693303332192276)) (node (lf 12416524455) (lf 1794139) (lf 7527091320773662916632) (lf 90164651393046)) (node (lf 11879686289) (lf 2064588) (lf 93469293461546) (lf 1098962979258925082))) (node (node (node (lf 97316511015053) (lf 9224480015829785559082) (lf 97316511015053) (lf 97316511015053)) (lf 12819325087) (lf 3178765) (lf 76971317428236)) (node (lf 8117414157133615890572) (lf 14027448465) (lf 3440993) (lf 9224065672569438814228)) (node (lf 102266259734699) (lf 6241820749) (lf 765700456734605324) (lf 93463991631894)) (node (lf 12148056213) (lf 64329148440629) (lf 666607517144612872) (lf 747687702660694052))) (node (node (node (lf 5704687637) (lf 137447141359686) (lf 5704687637) (lf 5704687637)) (lf 1515681) (lf 3162407) (lf 765690004797308942)) (node (lf 160531650773029) (lf 102762974726248130400632852) (lf 3211639) (lf 765693305479839764)) (node (lf 11879686285) (lf 14967070879) (lf 10805100566) (lf 134148203823126)) (node (lf 3825655861) (lf 139654621749430) (lf 738665110645800968) (lf 90164920107044)))) (node (node (node (node (lf 109962438312073) (lf 1107976775717650470) (lf 109962438312073) (lf 109962438312073)) (lf 12819325099) (lf 16980599029) (lf 666609716167868428)) (node (lf 101715094446217) (lf 58829174317131) (lf 3260741) (lf 78070292185102)) (node (lf 12215238823) (lf 5973401685) (lf 119860592590926) (lf 747682203089190934)) (node (lf 11745452175) (lf 194621209395302) (lf 90170758578212) (lf 747682206042079258))) (node (node (node (lf 43433863553039) (lf 93463991861290) (lf 43433863553039) (lf 43433863553039)) (lf 12685107357) (lf 2105597) (lf 738667310205927436)) (node (lf 981886983952629915) (lf 43435743043599) (lf 3342667) (lf 81369363562516)) (node (lf 12416524453) (lf 50033349713947) (lf 8043492070646436053020) (lf 1125990074983677974)) (node (lf 1491124) (lf 2080974) (lf 1125993376136511530) (lf 84667898839066))) (node (node (node (lf 114908697043081) (lf 5503533124) (lf 114908697043081) (lf 114908697043081)) (lf 17114325175) (lf 3457297) (lf 1098955282677645324)) (node (lf 999903581619609754) (lf 6107603027) (lf 3195235) (lf 738671708252438548)) (node (lf 12483674283) (lf 14832804045) (lf 88520216051726) (lf 4698177558)) (node (lf 103915996881045) (lf 138555110105300) (lf 74771354271752) (lf 9076545771971115532324))) (node (node (node (lf 99516339658901) (lf 1108019656671526982) (lf 99516339658901) (lf 99516339658901)) (lf 178125984563269) (lf 3326247) (lf 78070828679182)) (node (lf 98967590600869) (lf 134155184308437) (lf 3162491) (lf 9224137730163476873236)) (node (lf 12684992653) (lf 106390194915959185433296928) (lf 8657715222) (lf 135247849734166)) (node (lf 12416639157) (lf 16712130777) (lf 765686708141637640) (lf 1098968476817113124)))) (node (node (node (node (lf 42334217805837) (lf 1107976775717666854) (lf 42334217805837) (lf 42334217805837)) (lf 138001528610971) (lf 16980549853) (lf 747674506507763724)) (node (lf 972878685320454292) (lf 1486246157188972619) (lf 3211591) (lf 78070829105166)) (node (lf 10920724719606218145800) (lf 5973385241) (lf 119861129461846) (lf 84667361607702)) (node (lf 1450033) (lf 2031816) (lf 1157518573862993958) (lf 765696603612069914))) (node (node (node (lf 95668115996815) (lf 1098971775351996458) (lf 95668115996815) (lf 95668115996815)) (lf 16980091061) (lf 3318163) (lf 747674508521160716)) (node (lf 85837127663781805736280084) (lf 5436465229) (lf 3342675) (lf 6051225691885624573972)) (node (lf 6789194545579406164104) (lf 138003676356763) (lf 8043618172535514284062) (lf 91264431472662)) (node (lf 64324987297813) (lf 1657395039200477232) (lf 10805198916) (lf 84667898871834))) (node (node (node (lf 679957) (lf 134148203888708) (lf 679957) (lf 679957)) (lf 96718788214909369626001440) (lf 3391773) (lf 9224479999337111142412)) (node (lf 270353) (lf 7718232147) (lf 3342691) (lf 6272640663966070390804)) (node (lf 97318390292621) (lf 14832738461) (lf 88520618819604) (lf 135247849619478)) (node (lf 65424633159703) (lf 2023543) (lf 1098953083653898248) (lf 765702101572861988))) (node (node (node (lf 954862087519273109) (lf 135247849734218) (lf 954862087519273109) (lf 954862087519273109)) (lf 56630151028807) (lf 3244331) (lf 6125012664882062114830)) (node (lf 12081004709) (lf 1098999269854716052) (lf 3244411) (lf 81369363955732)) (node (lf 25841409253391) (lf 1826977) (lf 738678859909857306) (lf 6125057707475405668378)) (node (lf 12416622761) (lf 16712114361) (lf 74771757318152) (lf 1107975676206137380))))) (node (node (node (node (node (lf 1188989886728896521) (lf 765703200681836582) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 16711622809) (lf 114248065300118170422165562) (lf 1125974681821265928)) (node (node (lf 5838675991) (lf 1126034055449444434) (lf 5838675991) (lf 5838675991)) (lf 1646665) (lf 3522871) (lf 747675608435441678)) (node (lf 1324114369164148775) (lf 47834326425623) (lf 117657408552976) (lf 1125981278890967060)) (node (lf 97318524477583) (lf 1777825) (lf 88521021472794) (lf 738675006787321882))) (node (node (node (lf 94568470151309) (lf 1125991174495682598) (lf 94568470151309) (lf 94568470151309)) (lf 9224227824150619963546) (lf 17114816703) (lf 76971317051404)) (node (lf 50031738724379) (lf 12249052440094493409292) (lf 3424585) (lf 693635708220522516)) (node (lf 97318121824393) (lf 16711885001) (lf 7526974227183351070744) (lf 747687700647411734)) (node (lf 11879702697) (lf 8255266891) (lf 1107976775717404705) (lf 9224137733462011756570))) (node (node (node (lf 82209907429036952849072140) (lf 1125993373518938154) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228309039) (lf 3178761) (lf 765688907164893196)) (node (lf 121506572181645) (lf 7583965201) (lf 3539287) (lf 693635711978651668)) (node (lf 1342130966965354539) (lf 137453853434010) (lf 88519813447688) (lf 93463052107798)) (node (lf 12685058213) (lf 7986896979) (lf 639585919380340744) (lf 9224470999834437779482))) (node (node (node (lf 5704458261) (lf 5503533126) (lf 5704458261) (lf 5704458261)) (lf 1548465) (lf 3260709) (lf 693632409685639182)) (node (lf 1351717) (lf 46734814781461) (lf 3277173) (lf 9002758786880050085908)) (node (lf 11611234445) (lf 14967070935) (lf 93461307203606) (lf 135247849635862)) (node (lf 16577454263) (lf 113039213249465437307715638) (lf 693629114908885000) (lf 90164920090660)))) (node (node (node (node (lf 92369178460297) (lf 91264163282982) (lf 92369178460297) (lf 92369178460297)) (lf 12685107355) (lf 138555311210682) (lf 5682263784414951669772)) (node (lf 5838921751) (lf 14564270217) (lf 3178821) (lf 765690006944956430)) (node (lf 100067236446375) (lf 14899937495) (lf 119858310889516) (lf 9224470996535902896148)) (node (lf 11745452199) (lf 876647) (lf 1157516374705487908) (lf 6272640667264605274138))) (node (node (node (lf 918828892453732493) (lf 1107978974740906026) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094074909) (lf 9445881521099733975230) (lf 9076491715581447454732)) (node (lf 102815008792731) (lf 1695823) (lf 3244363) (lf 81368424038420)) (node (lf 11342766217) (lf 67626206978123) (lf 7822338305145354944536) (lf 90164919828502)) (node (lf 11879653521) (lf 2064556) (lf 93469293494314) (lf 1107970178647883802))) (node (node (node (lf 97316511015049) (lf 4966629444) (lf 97316511015049) (lf 97316511015049)) (lf 17114325179) (lf 3244301) (lf 76971317444620)) (node (lf 105014032031887) (lf 14027432137) (lf 3473761) (lf 6272631656766815633428)) (node (lf 102266259734699) (lf 14832853205) (lf 88520081948684) (lf 1098971775351734294)) (node (lf 16443154597) (lf 13724918087124272185396) (lf 693629111150755848) (lf 747687702794911780))) (node (node (node (lf 29139004497941) (lf 134148203888710) (lf 29139004497941) (lf 29139004497941)) (lf 1450145) (lf 3211559) (lf 78069889155086)) (node (lf 160532187643941) (lf 102762974726248130400518164) (lf 3252619) (lf 765693306016710676)) (node (lf 103915460010125) (lf 17114587343) (lf 10805133334) (lf 135247849668630)) (node (lf 3825655833) (lf 136356019486902) (lf 738665111182671880) (lf 90165456977956)))) (node (node (node (node (lf 1155085) (lf 91264431734822) (lf 1155085) (lf 1155085)) (lf 12819325083) (lf 139105067245789) (lf 9002677717688710758412)) (node (lf 119307280490633) (lf 58829979623499) (lf 3293509) (lf 78070829056014)) (node (lf 1384489) (lf 5973401673) (lf 117661971955796) (lf 765696601867108374)) (node (lf 11745419407) (lf 7986798663) (lf 141298250596388) (lf 9002758790178584969242))) (node (node (node (lf 1216014783430770703) (lf 1107978974740922410) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16980091067) (lf 2105593) (lf 9002749775282748817420)) (node (lf 119859250954395) (lf 14027448463) (lf 3457357) (lf 1098959680723664916)) (node (lf 11342749833) (lf 67626072694811) (lf 8043618171436002656284) (lf 765703198936973334)) (node (lf 1523892) (lf 2080942) (lf 10805100612) (lf 1098962979258941466))) (node (node (node (lf 7674638256168252850312) (lf 134148203823172) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226783) (lf 3490065) (lf 1107962482066604044)) (node (lf 999903581619609742) (lf 7718215763) (lf 3228003) (lf 9002749779680795328532)) (node (lf 1417261) (lf 16980353237) (lf 88520618328084) (lf 4966613014)) (node (lf 134702322458773) (lf 138555110105268) (lf 74771488489480) (lf 9224119724561060380708))) (node (node (node (lf 117110136316053) (lf 1126034055449444422) (lf 117110136316053) (lf 117110136316053)) (lf 178126521434181) (lf 3424553) (lf 1098956382188781582)) (node (lf 98967590600869) (lf 120960776315028) (lf 3187075) (lf 81368827068436)) (node (lf 6936768500368374268044) (lf 1827037) (lf 134151224066070) (lf 137447141425174)) (node (lf 12416639145) (lf 16712130745) (lf 765686708410073096) (lf 1107975676206071844)))) (node (node (node (node (lf 1206988891270283277) (lf 1125991174495584294) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 12550758555) (lf 9445872513900345000124) (lf 765688905285681164)) (node (lf 972878685320454280) (lf 1679437) (lf 3227975) (lf 1098956382189273102)) (node (lf 97318121824421) (lf 14564384969) (lf 14362214486) (lf 84667898478614)) (node (lf 3288719401) (lf 2031784) (lf 91270270189606) (lf 765696603746287642))) (node (node (node (lf 113260302041231) (lf 1107978974740955178) (lf 113260302041231) (lf 113260302041231)) (lf 12684992669) (lf 3350935) (lf 747674508655378444)) (node (lf 86322065875085) (lf 5436465225) (lf 3391829) (lf 6125012668180596998164)) (node (lf 1400875) (lf 137453853442267) (lf 7896044228741662457902) (lf 91264968343574)) (node (lf 11363716799950966136852) (lf 7986913395) (lf 10805133382) (lf 1098962979259039770))) (node (node (node (lf 221207) (lf 135247849734212) (lf 221207) (lf 221207)) (lf 1564857) (lf 3490077) (lf 666610811652964366)) (node (lf 1319071) (lf 7718264915) (lf 3285391) (lf 747678906567671828)) (node (lf 11879686315) (lf 16980353181) (lf 88521021014038) (lf 137447141310486)) (node (lf 11437512784544570728470) (lf 65428660084791) (lf 1107960283042856968) (lf 765702102109732900))) (node (node (node (lf 116560313385109) (lf 137447141425226) (lf 116560313385109) (lf 116560313385109)) (lf 56630687899719) (lf 3309867) (lf 693632412638461966)) (node (lf 1368103) (lf 1761367) (lf 3277179) (lf 1098959680724058132)) (node (lf 11142112670088899641358) (lf 1810649) (lf 88521021358106) (lf 6272631660065350516762)) (node (lf 12416622745) (lf 9445854497302812229816) (lf 74772294189064) (lf 1125990074984054820))))) (node (node (node (node (node (lf 1188989886728962057) (lf 765703200816054310) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1531963) (lf 114248139087094465260372026) (lf 9224470989938833129480)) (node (node (lf 47832447000599) (lf 1126035154961088594) (lf 47832447000599) (lf 47832447000599)) (lf 40136939708425) (lf 3375425) (lf 747675608972312590)) (node (lf 1324114369164197927) (lf 65426781003799) (lf 119856431841296) (lf 1098959680724156436)) (node (lf 11879702695) (lf 2105553) (lf 141297579606042) (lf 9002749782979330211866))) (node (node (node (lf 112160656195725) (lf 93463186538538) (lf 112160656195725) (lf 112160656195725)) (lf 4094124085) (lf 140204578693311) (lf 6125012663782550487052)) (node (lf 3959676955) (lf 14027432077) (lf 3457353) (lf 738671705165316116)) (node (lf 11879653543) (lf 14564270233) (lf 7526983234382605828120) (lf 765702099425329174)) (node (lf 11879702673) (lf 8255266859) (lf 1107976776456257574) (lf 84667093516314))) (node (node (node (lf 82209907429036952849072136) (lf 9076897056040585953322) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819325111) (lf 3211529) (lf 765688907970199564)) (node (lf 8117414157133615939732) (lf 14027448525) (lf 3318163) (lf 9002704743684521541652)) (node (lf 1342130966965370923) (lf 6241869909) (lf 88520081457164) (lf 93463186325526)) (node (lf 12685058197) (lf 8255332435) (lf 666607513118081032) (lf 9224480007033692536858))) (node (node (node (lf 3557007381) (lf 134148203823174) (lf 3557007381) (lf 3557007381)) (lf 1548449) (lf 3309861) (lf 738668406630432782)) (node (lf 29140078370853) (lf 64327135158293) (lf 3309941) (lf 765693305077186580)) (node (lf 97318390243469) (lf 14967070927) (lf 93469293232150) (lf 137447141326870)) (node (lf 16577388711) (lf 140204444672183) (lf 9224065665972369047560) (lf 90165456961572)))) (node (node (node (node (lf 109961364504713) (lf 91264968589350) (lf 109961364504713) (lf 109961364504713)) (lf 16845873339) (lf 139654822838458) (lf 6272559594774731063308)) (node (lf 1253401) (lf 118761216090248) (lf 3195205) (lf 765690007481827342)) (node (lf 11678318759) (lf 16510550231) (lf 119858847760436) (lf 9224480003735157653524)) (node (lf 105015105904783) (lf 942183) (lf 765702107411333156) (lf 747682205102555162))) (node (node (node (lf 1171471) (lf 1125993373518823466) (lf 1171471) (lf 1171471)) (lf 12685107381) (lf 1056881) (lf 6125057699778824273932)) (node (lf 102265185861787) (lf 44535523139655) (lf 3260747) (lf 81368558256148)) (node (lf 97318121808009) (lf 67626341195851) (lf 6862900449926877265948) (lf 90165456699414)) (node (lf 12550856885) (lf 1671340) (lf 93463991631905) (lf 1125984577425801242))) (node (node (node (lf 114908697059465) (lf 5503500356) (lf 114908697059465) (lf 114908697059465)) (lf 12819292335) (lf 3293453) (lf 1107962482066505740)) (node (lf 122606218076303) (lf 14027432081) (lf 3514795) (lf 738671707312914452)) (node (lf 11678351531) (lf 14832853197) (lf 88520215674894) (lf 1107978974740693014)) (node (lf 16443154581) (lf 13724936101522781667380) (lf 747672307484508168) (lf 747687703063347236))) (node (node (node (lf 46732801155093) (lf 135247849734214) (lf 46732801155093) (lf 46732801155093)) (lf 9445588753034933305504) (lf 3260711) (lf 78070023372814)) (node (lf 160532187676709) (lf 134704738771093) (lf 3277175) (lf 9002776801278559600660)) (node (lf 12684992677) (lf 14966972575) (lf 8657649686) (lf 137447141359638)) (node (lf 3825639465) (lf 2039929) (lf 747672310437429256) (lf 1107975676206039076)))) (node (node (node (node (lf 24740957921293) (lf 91264968605734) (lf 24740957921293) (lf 24740957921293)) (lf 16845889723) (lf 16980599005) (lf 9224038646573628030988)) (node (lf 119309428007049) (lf 1486246156383649867) (lf 3342661) (lf 78070292201486)) (node (lf 31338833174565) (lf 5973401625) (lf 119860995244116) (lf 84666958954518)) (node (lf 12819226767) (lf 7986798631) (lf 90170758610980) (lf 9076545766473557393434))) (node (node (node (lf 113810124972175) (lf 1125993373518839850) (lf 113810124972175) (lf 113810124972175)) (lf 12685058221) (lf 3187075) (lf 9076536751577721241612)) (node (lf 119859250970779) (lf 14966972559) (lf 3277139) (lf 1107966880112623636)) (node (lf 11879653513) (lf 67626072629275) (lf 7822338307344378200092) (lf 91264028819478)) (node (lf 1523894) (lf 1687726) (lf 17247551556) (lf 1107970178647900186))) (node (node (node (lf 188437) (lf 135247849668676) (lf 188437) (lf 188437)) (lf 17114325167) (lf 3408153) (lf 1125976880844521484)) (node (lf 270365) (lf 63228026216531) (lf 3260771) (lf 9076536755975767752724)) (node (lf 24741897609229) (lf 14832803997) (lf 725164212334313492) (lf 5503483926)) (node (lf 9002857885867424645268) (lf 136355885252788) (lf 74771756924936) (lf 765702101170208804))) (node (node (node (lf 98966516727957) (lf 1126035154961088582) (lf 98966516727957) (lf 98966516727957)) (lf 178126521466949) (lf 3162411) (lf 1107963581577740302)) (node (lf 11544101029) (lf 134154915848340) (lf 3195259) (lf 81369363939348)) (node (lf 1433647) (lf 1827033) (lf 135250735710230) (lf 1108019656671526934)) (node (lf 12416639129) (lf 136905775325369) (lf 765686708946944008) (lf 1125990074983989284)))) (node (node (node (node (lf 1207006484530069517) (lf 91264968638502) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16845856939) (lf 2089087) (lf 76970377527308)) (node (lf 2080612379) (lf 44535388921925) (lf 3260743) (lf 1107963581578231822)) (node (lf 101716168335525) (lf 14564368585) (lf 7526956208386795044880) (lf 1098962979258581014)) (node (lf 3288719377) (lf 1638568) (lf 141298384797734) (lf 765696604551594010))) (node (node (node (lf 113261375783055) (lf 1125993373518872618) (lf 113261375783055) (lf 113261375783055)) (lf 16980091053) (lf 3482023) (lf 747674509460684812)) (node (lf 103914386186381) (lf 5436465169) (lf 3490133) (lf 6272586620770541846548)) (node (lf 58827026571307) (lf 122060556427418) (lf 7822338320538517733428) (lf 1098969576328445974)) (node (lf 12416622757) (lf 8255348851) (lf 8657715270) (lf 1107970178647998490))) (node (node (node (lf 679959) (lf 137447141425220) (lf 679959) (lf 679959)) (lf 1564849) (lf 3178789) (lf 666610815679496206)) (node (lf 1319069) (lf 12470512453668972429395) (lf 3482023) (lf 747678906701889556)) (node (lf 95119232770189) (lf 6376087639) (lf 90170758299670) (lf 4966629398)) (node (lf 12416639143) (lf 113039213253971786519593046) (lf 6125012661583527231496) (lf 9002776810074652622884))) (node (node (node (lf 116560313417877) (lf 1126034055449444426) (lf 116560313417877) (lf 116560313417877)) (lf 1468229558850879559) (lf 3326251) (lf 693632413443768334)) (node (lf 30239724216359) (lf 65426915254355) (lf 3416479) (lf 1107966880113016852)) (node (lf 97318524510375) (lf 1810593) (lf 84667093229594) (lf 738675005847797786)) (node (lf 16711622837) (lf 2056315) (lf 74772294221832) (lf 9076897052742051069988))))) (node (node (node (node (node (lf 110512261177481) (lf 765703201621360678) (lf 110512261177481) (lf 110512261177481)) (lf 67623924883483) (lf 139654890217690) (lf 639588118403596300)) (node (node (lf 3691241495) (lf 9224480056511715786868) (lf 3691241495) (lf 3691241495)) (lf 12101460473106039095304) (lf 3440961) (lf 9224119712466432475150)) (node (lf 100617059377319) (lf 65426780905495) (lf 119857371365406) (lf 1107966880113115156)) (node (lf 11879702671) (lf 1712289) (lf 1107970178647597082) (lf 9076536759274302636058))) (node (node (node (lf 112161729937549) (lf 93463454973994) (lf 112161729937549) (lf 112161729937549)) (lf 4094124061) (lf 17114783967) (lf 693631313126834188)) (node (lf 6107160603) (lf 14832738445) (lf 3162443) (lf 747678904554274836)) (node (lf 101716168335497) (lf 16711884953) (lf 7527046284777389129752) (lf 90164517175318)) (node (lf 11879686313) (lf 7181262891) (lf 93469293445162) (lf 84667898822682))) (node (node (node (lf 79724190736521) (lf 9224471008630530801706) (lf 79724190736521) (lf 79724190736521)) (lf 12819325103) (lf 3293449) (lf 9224137725765430362124)) (node (lf 8117414157133615939724) (lf 14027448521) (lf 3408225) (lf 9076491719979493965844)) (node (lf 102816082665643) (lf 6241869853) (lf 725164211797442572) (lf 93463454760982)) (node (lf 16443220149) (lf 2007157) (lf 6272559592575707807752) (lf 6272640672762163413028))) (node (node (node (lf 5704491029) (lf 135247849668678) (lf 5704491029) (lf 5704491029)) (lf 1515697) (lf 3326245) (lf 747675606019391502)) (node (lf 1315079681447624741) (lf 64327135043605) (lf 3342709) (lf 765693305211404308)) (node (lf 11879686309) (lf 17114587355) (lf 10805084182) (lf 5503533078)) (node (lf 1107989974287311014) (lf 139654621749462) (lf 6272631650169745866760) (lf 1098968476817063972)))) (node (node (node (node (lf 109962438246537) (lf 1098969576328691750) (lf 109962438246537) (lf 109962438246537)) (lf 138001394393243) (lf 2072701) (lf 666609715362562060)) (node (lf 84628054252200188107210772) (lf 50033081294923) (lf 3227973) (lf 9224137726864941989902)) (node (lf 12215189671) (lf 16510599383) (lf 117659958689846) (lf 738675003700232214)) (node (lf 12819226795) (lf 942187) (lf 90170758561828) (lf 747682205236772890))) (node (node (node (lf 43432789811215) (lf 93463454990378) (lf 43432789811215) (lf 43432789811215)) (lf 12685107373) (lf 2105599) (lf 6272631652368769122316)) (node (lf 119857371906203) (lf 52232104534087) (lf 3293515) (lf 81368826691604)) (node (lf 11879653541) (lf 67626072694859) (lf 7526983236581629083676) (lf 1107975676205760534)) (node (lf 12483739828) (lf 16913105068) (lf 93467146076202) (lf 84667361968154))) (node (node (node (lf 97316510998665) (lf 135247849635908) (lf 97316510998665) (lf 97316510998665)) (lf 12819292319) (lf 3293455) (lf 76971317477388)) (node (lf 122608365592719) (lf 5839167571) (lf 3162467) (lf 738671707715567636)) (node (lf 12483657899) (lf 14832853149) (lf 738678859104550926) (lf 1125993373518610454)) (node (lf 101716973625493) (lf 136905641074869) (lf 765686706262425608) (lf 747687703600218148))) (node (node (node (lf 46732801187861) (lf 137447141425222) (lf 46732801187861) (lf 46732801187861)) (lf 46734412161093) (lf 3309863) (lf 78070291808270)) (node (lf 99517413531813) (lf 134705007206549) (lf 3449251) (lf 9076563777573532024852)) (node (lf 11611185293) (lf 17114587295) (lf 10805198870) (lf 134148203888662)) (node (lf 3825639449) (lf 16712130805) (lf 9076545756577952743432) (lf 90165457010724)))) (node (node (node (node (lf 42334217707533) (lf 1098969576328708134) (lf 42334217707533) (lf 42334217707533)) (lf 138001528610987) (lf 16980598973) (lf 738667307118805004)) (node (lf 828750302635262088) (lf 1486246157188956235) (lf 3162439) (lf 78070829072398)) (node (lf 22542605918217) (lf 5973385289) (lf 14227996756) (lf 84667093172246)) (node (lf 7010555477762724118670) (lf 6912794663) (lf 765703206922960934) (lf 9224119719063502241818))) (node (node (node (lf 113811198828687) (lf 93463991894058) (lf 113811198828687) (lf 113811198828687)) (lf 12685058205) (lf 3252619) (lf 9224110704167666089996)) (node (lf 1286173) (lf 122059751022734) (lf 3293523) (lf 1125981278890541076)) (node (lf 12416524425) (lf 138003542139035) (lf 7527091324072197799966) (lf 91264163037206)) (node (lf 1482805) (lf 17047339182) (lf 10805133380) (lf 1125984577425817626))) (node (node (node (lf 221205) (lf 137447141359684) (lf 221205) (lf 221205)) (lf 17114325151) (lf 3424537) (lf 9224470992137856385036)) (node (lf 270361) (lf 6107619411) (lf 3309923) (lf 9224110708565712601108)) (node (lf 97318390292645) (lf 16980353229) (lf 765700457271476244) (lf 134148203773974)) (node (lf 1499191) (lf 138554908508340) (lf 74772293795848) (lf 765702101304426532))) (node (node (node (lf 116558702772373) (lf 134148203888714) (lf 116558702772373) (lf 116558702772373)) (lf 47834058006599) (lf 3195179) (lf 1125977980355657742)) (node (lf 12080971941) (lf 134155184283796) (lf 3219847) (lf 81368827084820)) (node (lf 34637770743847) (lf 2105567) (lf 137449758998550) (lf 1126035154961088534)) (node (lf 16711622839) (lf 16712114393) (lf 74772294172680) (lf 1098968476817178660)))) (node (node (node (node (lf 1207006484530167821) (lf 1098969576328806438) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 16845856923) (lf 17114816759) (lf 76970511745036)) (node (lf 32437673631771) (lf 51132458688581) (lf 3293511) (lf 1125977980356149262)) (node (lf 92919941079177) (lf 16711885013) (lf 5829873768000938803216) (lf 1107970178647539734)) (node (lf 7583703057) (lf 16644636840) (lf 91264968343585) (lf 9002776804577094483994))) (node (node (node (lf 113261375897743) (lf 1098971775352061994) (lf 113261375897743) (lf 113261375897743)) (lf 16980091037) (lf 3514795) (lf 9076545758776975998988)) (node (lf 121506572230797) (lf 5436448841) (lf 3424599) (lf 693635711039127572)) (node (lf 58827831877675) (lf 1126021967399051418) (lf 765700456466169864) (lf 1107976775717404694)) (node (lf 12416622741) (lf 7852679251) (lf 630578719320277000) (lf 1125984577425915930))) (node (node (node (lf 679963) (lf 1126034055449444420) (lf 679963) (lf 679963)) (lf 1564833) (lf 3195173) (lf 9002677718788222386190)) (node (lf 1319065) (lf 1744981) (lf 3506545) (lf 747678906970325012)) (node (lf 11611234469) (lf 6376087631) (lf 91262015512598) (lf 5503500310)) (node (lf 16577405111) (lf 113039213253971786519593014) (lf 6272586614173472079880) (lf 9076563786369625047076))) (node (node (node (lf 2080579607) (lf 1126035154961088586) (lf 2080579607) (lf 2080579607)) (lf 1468229559387750471) (lf 3359023) (lf 9224065669270903930894)) (node (lf 1324087980348211239) (lf 65427317907539) (lf 3383707) (lf 1125981278890934292)) (node (lf 97318524510351) (lf 1777873) (lf 84671052955674) (lf 738675005982015514)) (node (lf 12416524441) (lf 68727731871803) (lf 1098953083654389768) (lf 9224471005331995918372))))))
set_option maxRecDepth 524288 in
private def p16614 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeac155829b02a6167447c858b116a164a2cec4ff0b6a22d42ce4947874e251a4cbc1d7036e06c24a3c947052923ae4758270932b044c0a980e893270a6c1384991877e0b8416e498f82c60532482c90502852636471827287c70f8c27684d4931708840a84989843605424c3c3a7111d261647480e89307222408148bd917a0a524c0c11f021924760aa891c92ff23bc13e4919923209f24bec28307390f861f683e091870814461497b86020a024bcc1c9036524e626984d1112a05144448205127125de15582808b0b08d40d0826c8b0716142c1826c92eb0b841e646e385c21b8a4b9c1c3126525c639a82e10e7925be158829492db0c0413f496b82420432496c153125925a60e581b08dbb016436e4967816e007a4a3c9470961250e0ec894292cb075c0d8496383ee0fea4b0c78300b61cb24afc283022623e221bc43708c125760ec872c876f05d41db44a5894a0dc24adc393072a20524acc8ad128924de26983910956124c49b495785a209d2024c04900451c3e02e870e92ab0e44158890892a7113400f4951843e13824a7c05d0cc91ca602e8728929b10741f1475180ba1d424a5c185129304940864947887605024a2c11701d11c9e02e872692870e540824939927204124a0c179020924fe02e8722925f24bc0d9493d89a605e444a81409277081449cc1d7036924de13a82d1052d24d60bc814091470ac44518294926708340d94931864e01ea0e8c1d101f124be21d892d840a050a495c18502360432494c24f01a5249e0e684e2876f10741db492583260432491c28304e12486088810f02ea044c0a08905916203a2209c4130815227644e82949207129c25888ad11b310ec0748141022605d4086459989a213a41f044f780be13ce02e871089df017439e44eb8396138a003c0070049138e10f81b289c302ec05943dd883a0f7226bc143040a135a26ec3b70652241226dc205036e06ca26bc1b3036e03b2266c2b10501131605d807c854708d415142278692089a06bc1f90b3102e606a80b8811f035c04744c1899a1302226c4c50899111e26284468967137425944bf89de12fa251c4ef0945132e26d84e2889713ac225444589ee1112264c4f309c10e4626b839086e3132c1b844c789920dc2244c4c706e109662448258808b036402248d786ca240a216c3970209028e1a380a2877310b41dc48d1863a235a243c1f911b111ce16588d080a7038402940c581ba0312063c0dd018d034e06d80d281a3036c068442f874e0a5a04cc0df01310fee21983fa885710bc215441b8862106a08cc11904b2121c27784729203103c2054485890a096247dc047004d22961d1839306020cbc45244ff91f6240223fc4ff08fd247e24c845e923b117407444cf899e0e4248dc163029d22864508298890713cc24148f191e209f248cc8ef04e1245e1708272889f13142274915860e0a02276c4db09d913ee26d84fa9227086c0da48e181da11761c888e108b924464718274921f0e8c486c3351151242e1d183350531242623c828089ab13541c84907915e040a482c2ab0531136626c839089a313441c848c3874e230a481c2c5056d137e165834d0711032606e80c8854709b40de8172844f09bc15f82a28147035411380a3017112f61cb84710205122e0c4815088a7137c266845288b7133422d4483891609d222bc4ef08ad110621783b0887f10fc25e443d8882120a021c371008610f4265445185be01da21ec43d08a113a627b84e891cf239c139490188660e141c0828d073123fe13a88fd91ce03aa47dc43302560e6a44bc8970721223e1c8888f052923e613888e701d1129626e84a491ef04cc07a48f5872e23ce13f88f184e623be44d84968773067c16183b89127224c0a148ed91d609d221ac43508ba03b2475c49508ce03b2474c47d0205239e2328493898a124a472c27111c70e4424588e189e6133a0a3c147035d237e10f81b4916f087c056444389e6110a238c471116e09fa0dcc1b901d9237621883a891b710bc1b5838891b3069c077813891af0b2c14644fd885e0eca175c37109fa0baa469c0dd069e234a46ac0dd0462091413648d386ca0e221bbc37706f209b2468c351055113f626384bb89fa12ea467c375056d23363fd83310fe9232e10a81e1036923260d3823501de05ca2ccc235034e09b204bc0df012d165e2cb859904d9073e0e7811d01ed231e190809a918b072403a48c3852a229e45381428137037c04d446b872211ac08048c1843a054222cc4fd08b113e627584f8893f05740114479898a127a21bc43708f122fe0bc814488fb22b4234443b887611f245ec8a104f922ee21d8470917311c414088b78876128245ac39708660e641cd8283022609f4080849f098a11ba454c8a9072112ae27584aa88cf10ec23348b381da22c64568474896f131425b44b589b612d2457c39108d711ac27b84d0915b13cc22e444989e6112221cc439052d223e44784aa9157011c01e48a989ae12bc14c489d913a09c2453c47b095f13142574439895e0e4421c84d6914b0a64451c28111431264254489f852e09d444ec4a7113713cc245489983b2040a44bc4d1093313dc24c447988f2050a448c3911122051244ac4eb08f122361cb888c89a7134c1c848938722224623c888f89d6134a446c105111711dc444c4f708d5) (ReplayFast.packedGroup 6 0x222413e8a81133506264da81890916286c0a68217025226f2548c3ed073d2a3e1f783d090d32a3c43483a710692a3e1d283a3105d2a36199833110d12a2e1998868951310441d44a8782a62482542c29b075d2a0e1d383a30e9d2a06089897c94ff0e9c40e4a7d88220f5a53dc8890226040a53cc12101e927160af89c494ef1fbc1d187fa94eb29cc41b83a3108529ce1d283a710f529c61508155114d29be1d2876c94cf299c1e283c3109127363e283c314d526de53683c30eed26ae2078402823f26dc08f498187de0f5207cc15d01f11306260848087cf0fbc1f3438590f60f0443c411f939a260408f8385021e03dc0d0824d13d609b24b5c96b024203dc4d580f493270a0c4c94a6d8ee20f043b94a6b8f7a0f043df4a698ff20f043fd4a6790820f0442142a7854a0a9a532c0470049228615888a1099911fe095892482f711fc0bd4a63934222aa068c36d01a104660cd81188ddb0b8c3764a5994b20072376c2e10dd9298612683b292ff0a144bf4a598082003a480c2ab14b10f3648083cc938f011c011497f92fe271a52fc28504f92976006895f001526ee14289ba812f025c0054a5b850a23c252cc17511551bee1818280864b0b8417186fa8133062c0884097812e0264192800e94af008c013835901890a9e153838894ab02ec03b4a53842206d4126815094a3082411a814e949f03740708022949b08740a74181830209b247fc29b11fd292e126838081870a9c061802884f309e414a4a29850a26ca513ca271451292619a8438948f091c0884a45883e101a129c25301a5290e06f80dd00e9014e0d28052948305c40b4826c8cdf19bc1d38668947f0cc414b4a3d83ca06c2512c28504e51a16512868494770e9c14c4a3980b619f251bc27311de25b251ac28511e928ce10e81b293ab054c4ea466380be017433142f7843606ca17ac2f706f60bd2518c07d036206cc0ef88d4925f24bc26c4a2f80ba19ba516c21d123523f6142811711f90ffe1ff83cc9457016c3384a298cba0b9c34d48c780ea231c03e4a2785c20b8c32f4a2580ba199a511c1df0361282602e867693cb05640c0814c92070e2c48149df848a2792160c0d9058125d61df897488ab0e4c22a49c183e6277a4b6c39312d9160e4e089ca8a73086c05a4533874e0a52296c39704fd0dbe12b836e82d7095c0b54343841228221a0c34306e60d0222ac30704fd02c60d08196815305bc07a409f834609340838196813b02c404e80a9013a02c4050809e814b12ec22a409f8162027406d80dd014e14b204ec0dd013a14cc05880db0149027606d80b1013a027c283409d8162036c04e85388297057c0a540b184d2036c06e80b104ca09ac12f858300ba156a4f7c41f08191f9e1f783988a630fbc1cd44bf865e10e2052c0a50a610fa626384bf06110dde0f281b103ca107c1f481fd021e079420f89ef042a1f9c4e58125076209b41bb8387056d27be0f281b48fcf08344f78239035d01be03782748da70e5c0814413869a104a366c6cd0da60b8c3f346cd85c20b943664a21841606ca50fc209036528760aa80e88037035406c801a943706240864a198322054250bc38f1345285611e8a13834205ca508c4110815283e0e181b2941b086c4bc4a0b85be01f21b7c36f085528260c6817f04d9281e0d981f1036926fe12280f9137e03da502c38b04e20a4413e4a03842a078c0da4a01883e0ec22bac301060615d24ffc28302260e7a4fec0e101b600ea4fdc28513f3045c47c49f787de0f4a2d4c5a9050a14fa453c42f074e229a4fac3ef073d27ce0a980ec93e3226c456827300da03aa4f7c20d081127b60fa810e93d707e40f8810e93d305bc07c49e7839203da4f2c20b04d9278e056834f019127860d8822d0369277e0f880f693bb06ac0d1803c861f068c1cd430d861e0dd418649db858e0ada160c2c10692131a0b5c36f01a5059e0b6816704d905960b2816b04d926ae087824d03e20e02219c15d029a053c4d5843293b304c41f983a093af0dac26fc25108550d8e1b184de93a70a8413849cf82be0eba219c15d0866273c4e980f893ab05d40a649d3845a068c13649d186b203224e7c15d086607e407c49cd823e27224e5c1930221272607a823501ed271e1428270938306244e0848a938b062c0a649c38256043226fc31b09bd2706086814d048a26fe0f989bc8493092406949bd834e08bc13649bb85ce09ca4dbc0e101be26da4dcc0db01ba086c05649b7823e002a4dac0e101b626d2462c0dd01be23124dac1890071256614d827488d3256423449b3872609fa4d8c3ab075a08e44d7c357083526b6060807493570534123814e93530ed412a83b0934f00a401281a900a5161603e807703f6026a1c0c3810b09137e1c084de85470e0415148d38702234a06bc38101ad23561c088d487130e041c4426d870209b24d2c15b0299268e21b80ec89cb09d424984e491fb23f413949a1855609f24cfc04700192676110814e897b0c1c0ec84bc93370e5c0804915872624524ccc3c10721237610f8408916b086c0a745b5895e11922cec2a1111d164e05d80288b1709bc16e44ff822e12f227ec2b11179110615588bc8867057407a44318992133a1c2c11f01e90e061c0828308660e621c0c4fd02ea10cc218838507020e6c1cc811309fe0a34099844111ba)) (q (ReplayFast.packedGroup 6 0x26f206ec0150701036e00a82a281af005446d409d802a035a040c015071101fe00a826c80f30b8444f407780ba1f6a017c8df043e075c4a6840c8057225c37d4017865e0a5a00ac38706fa00541548107002d005600a8017886a00ba00ac081002a097c00a89b90ab2038406e802b0a9600ba00ac077137209a4040802f0b020a84462855502a6005c03f801480ef1564134807914360e0c06e837d01be0bc403b401581ba037c29180e101be149c00a851c8033054c50d401781c2036c06e80170a5e0054290401781c2036c06e8019002e147a03cc08100f210dc073809d1372097e0838546813b038406e85970a9101e612f8437005e01e4150857880f30de41be833f013a004c13280df0a7e01e40d680c684bf164419480e71372004c12f443781ce169c4dc84fc886b01742dc433d82aa10dc50e40e78276039a17cc435094d0a36150842e84bf037406f85a70b6215242d583a305420a5c253889b08a20a32043c8b31269020602d802e80f300bc06d80df00f214dc03f852880f300bc06d80df010e0204292402f8ad600bc14d80e101ba159c1508545005605bc03c406b83220532017c56b005e1564527825f005e15640358573070e0df420882a9075d097e01780e78b1a097a017c02f11861532017c0e70aee0be41bc80e101b60e1c1be802d13720cfc2838505056e00bc28842f986520cd42c8855a81cf039c10e854d05f20a54158856885f30be42ae856700d615cc20884a7115a226c13a82df07ae06dc076815314990be6035857308220be2073c3a30aee01ac2b984110ade159c07382df05c60f5c0e6855285f3038406e838706fa127c15489ce81cf159c2b783a70aca0e8c2bb821d0a9a01ac2b98411071609d42468499067a15a45228575099901ae48c806b0aae1572035c06b036e039c2ad805f0add039e06d80dd137202b445b8565040a15dc0aa83a5134501e60b180e680d701e41e38383070e0df448c80131486154c17c893b0552037406f853d0a6a01ac295493b8ace2464150856a80f3159c06e80df05be0b9c03c8552923315140838566843b087450c48f9843a06d219ec9b90679230e07080db032200e219ec37906fa0cf2453c11701d516ee14189a088e310b41cb84708b6f11bc36945418a8222fa2d9c155142d16a621d859b928224ec45f410781c2037452781070049165e2ac802a8b2b0e9c450459181b60374057458f822e04022c6c37901b603741be857b867602ba2bcc05b0b0115660738557918a09a22a8c3a70281150e14d88a6851b0a342b2454191162502135c477111203fa12fc37904ca0df412f826a851b01542ab426b84460cfc04e40e781ce09ac132828d02e513f62bd805b0acd0a3607080dd0049039e0a9829b0a86163c27e8541051a166c08b85a70b6e1544102809d03660ca40db842f0b6a039a2a8c5510af616dc55d83310b71154606d80dd015e02b4194820515750a362a181530536169c2db80db01ba159c14685b300b615442bd82b1118602b227ec0e101be13f4095800a89fb16dc2d383a70b36038406f800d050616cc1cb84fd117a154415589fc8aab14fc2aa85590af1155606e80df148601dc0db82df11d914fe29f855300b61552228c45104e9156602d855c88bb0f1422e454f850a0e5c48c454b80ba152a2a1c38706fa0aa4083c16f020d14fe02a80570ab509a629f82690aa514fe13480590add09a602e80550ab1041e083829b0a85041e0a9829b06f20e1c1be82a902de058c13481070b1a1644146854f056e0ac44a3817507690a3607080db0519041e07080db0b76041c146c1930071041e1c38383051a0de415b83b5073a044c08388f90b520e9c490426986fa0e1c154816306f2097c13480b1056e0ed2134c0e101b600ec14d838706fa0aa40b7816302a60aac29f8175128e16342ca82688a7f038406d803884d309a4132826b04be14fc2cb85a913f116560a985ba8a87054c2ca85430b77038406f8a5c8a8716542a18383070e0a342dd828511f2044c1ce4abb8b4e229c2db4ab9837a06c255bc2a1113d2ad61918962956708cc1114ab183f606c2557c12101ed2ab607783d6954f091c0da4a8b8472106a528c2c506af0aa41ab83aa8f5f29443d78a8b10c52946528886f066a1ec2528c331065e1eda525c277050d23360d1800a835306a40b9423783962a9a064c237019123060f88a4d14962302407c411142210241b3834b06791e265288a1e86ab077c0df81b0811b06c40d981f311a901ee2238493000a09cc04682df00f5031e03a807b06aa031a23ec11701d611f44cd410b830a04940854181831e06023c0c80f0f121e0c1978780901f233419a83330fdd04260f0810881e7072c07946e38dc6203440782e50db51b8e55686e30dc12ab617382e3103d2aae056824f0369034601c80d10079121611281ed0909052610d81489553084410e842a82fb055c0be814c954f26fc0d949f18886045c4f88004847b0eb41d4823d06a6106a552c8c9073924c649883d495470a8414b4aa183e207dc1e949d5822e25144ea8100953f04cc4f349b583a603da27fc28509fd160e4da8582953b011c0074a9b817602b24cac99511f5101e2088406953304ac0874a9782ea2a5615583b48fe31fc41d387dc9527026c1bd80c6950304cc07b4a1b88220eba245c3970932) (ReplayFast.packedGroup 6 0xafa123c247064d0c6e0fc822c86170c6c18545a787ae0ebc16f89588a230ed41d682ab0a21048e091810c8aeb07d45584543804600940a985428a8f08441aa807e8a4f016c3c14521926606c40ee807e8a230a6c29941ff83fe27b2212c3a5074e215a209c205065227ba202c3bd0a210fde02a86ea87a3016c3ce4381822e13f21a1c60702aa1a0219fc1a1034a295a13cc38b04f10c16170834285db203c05442a985da24c2052c31901490a961d1840484ab084c555403586da00d210cc3150a41074e1df854681c3074c07042178412283a06fc1f301bd04a609483f9073503be01d82b501dd05ce1898a4a82b70e040ad8819060620820adc305060e2052077c2b3010102b61bd837f055102a62088a7d07a207f422480ef075202b4556810701520e7416582a9069a104c125840681df08d40ad807f042e102412a8150815b10441e883f7015a112453e81fd08220ea411a8173035203ba0b9c26502d209b44d48365067d03be11a8173119209740d0839d07660ed421080d113b502b653e844908220f440fe83a9054a086412a898b015a008611a809d01de008212ac25501b902b620883d114fa07f4224823507520a9410c80ad1316008413282a9043e104a056c9b5020e02a44e8824b04ae02b2010c25d0496095c0b98021015908662088409080e08641a6826505510a9620883d114fa112446e83a905960a9416281fd084a03741da442584aa262c552433f880e2844212833e89e31ac402b871a821728f40f2810a89bf23e4153c2a714650afe10d898908b6053a13dc2850a59071e0e081c700fd05961f284de825b05bc47b40f180fe059409680f0835b1cec27881ad039a165a0d6c4f1036e1cec0d68741078a1ce419783a30e6a1cdc39e8575057e26c40a9827b0e4605bc30c837d854201e213dc37d01da09ec23284b7132113c639d81ad0e820f1439c832f07461cd439b81b3040a0afc1c9873f081a1cf403c805f05361c4429382f70e6510364c089f70fce0b7c2078283080609cc44d84f0835b06b427185a70e2106b639d8737035a1cf41df82bf0726169c39f8711083e0ec410f88df07661034503840903c6116c11c807f075a061c46b41ad882207340e086a70b6206b42d5840904a2079a2d8c8df0b5b015c38845ab8e761cd40e686a705c6071c0e08739054e06b40f18733142201fc1d38329113e0a6c1508a1b02d218621adc1c114450afe39d87350e6e1ce42af856100b2017c353871106b61ccc1d3839108f2124c2d582d105c20b3c454843904fe0abc15f45ab86b61ccc39a873904ea0a6c15085270c32281c05d8593155609922d3c05f0e75149e102873b043e084c3a083c50a4e165e02c86a68a4f1cd439c82a10c320e9c39b859302a609940a18355112a149c39f4591872a22622c6c04701a1160624a8467091a22242bcc6d3132e03aa2bbc0bb0045112620883aa85cb112444d801f04ea02dc505420f841e1acc3ab82e30edd083e10786b105ce1d52107c2e505c21aaa052c06d03de0ba4052808e819f083c2044035806a0ada01fc2b5019e065401f44b3848a291a161c45508f215a215fc2bf06920b0a1b8c24f00fd089e1a4831706e212cc113457592e21cea2b9c7db0fba0b843ea456f878a133a2b5c1b10217042c0da4569872626622b3c2e111e9042e085811113d608b22b2c1c51265158e05d80748abb09cc47789b28ab70e3447943cd83ca237a129c4e3043e06dc1e6403786da00dc12945558aaa16b21dbc3a3076d15661d182b1076d155e0e681b08aab01742b1426b82f209ac45f4541839a06cc0d8820503ae15022a9c1c90a9b06cc07081b08a9704bc07a45498a8e220c1e088808a8f0f141e188868a8b151442f83c510b115161de83bf10b914fe414853d80ba1d0a29bc05b0e9114d602e80590d4514be02d805f0ebd14ae02e87128a53017c02b805b0d61149e1c984d28a4b077455c452386fe233a290c1eb010a023a191c32307f50d4e1f7898106a60f4a25fc3bb097d147e158827c846302d4057823113a114760aa85508a230e8c524449f893e0402283c2a11139141608984fd91d203aa124c0af049202ca13cc493095e09e4138422184422862218c431079512fe1c98390893f00c4001445b8366281c06e445391be0a9c17b4451883e0eca21bc1ff027110d610a840d04a206d2219c255085510661d48a1507590ee620c83a881bf091406f4327846601fa022c3b908a6011200ac01512d10bae1ce839903460806100807e85870c5c13782ea847723ec11d802484070c9c10183fa808b0b0c022422d845a091c03f4405878a12fa1dbc3c5065e22a21c4c3930786225c4b64105820a222c2a84387880a0edc0a2438386460b1c04043818e6e1cfc180873a86fb239c07643798d4a017436842598d9a1f943fb82e70da1067e02f86bc8173096422d80b8808b067c022435b92260bdc10d8989037e053c12680dc847f0cbc538412782aa03b2091c123024e01fa062c35b047e03121b1c9cd078a29aa1a1c3bf099a125c24e8499113612d426882750526264219fc22d00fd08de02e8724802b005411b4181802a0602153c01511810a8e00a896a84db00541534269802a10ca132c0151481097e00a834282cb00540b24167802a277a083c01502cd039e00a836281c300544df40df802a))) (q (q (ReplayFast.packedGroup 6 0xb7616e83970bb90b7626f871905ba0bf61d3852a85bb1c6416e852b05fa0efc15687b285fb26cc26984d1112a22242cd82ad09b2119c1c884930f66178433d82e1122e2444141829b0542189c4ca8a9c85bb0fbc20882ed07a608540e042af81861c643d882ad09be1e72156c3a7083e0ec41d982ab02ea122c23b84a9028a104c14c422789e61e4206fc1131521030e38c80df01861e343bc87ad0f560e541e083a309a213a417e87a48187037c38c877901861ed41b187950f8a0e8c1cb856f11360cbc1c884af154618ac26a84b509a2222402c86c7044e263c0b18175133609be089877a844f1f141d1832f154616242c383630f42162c51d842f0f820abc1568227122d030e3bc80c309e505ce1d18393060215a425b826e81871df406f87790e320c9c1978363072a0e8c26a805905ba0e442578aa309f615bc44d81730c4e1b0419783a305fe058c48d87b30186082403c841b15090b761ca83a309aa12d4197830104df0e2416e826f05490bfe3608627118a07340b182051356169a0b9c363072a0e8c1c884af09aa12d426884e90ade226c19785670bbe05cc17ec8a506020b1c1c441738afe15f43cd87b3085e28ec4c88917053a0a7c17f82fd094a05ca2efc3950efd159e1b1858b065e0e541d184d5096a01641c884af0d7a159c360458b8aae2314122822304c2079a2b3c3010712162c21743278e321edc1b1839500b21b242ef829306020c9c2f287850f86159c18282830cfe0e7450c81370e251e162ab88c503ae091410487850f0f0ed44eb83b28f0b05d4175828308e10c9e18083268bbf0c041ca84d1071212642ef477f874615bc4568997139d1df638787798f7a1de43c8477b873a264c1d64779872a037c38c83630f7e0e8c44088bb0f620e5426884e90e3607641ef471f872212bc33e82b112de167414d87178c521ae60b183ac8cf30a844884625814a00121f6c1b700f50f7e1ca842d0da60a9e0ba811307660e6c20e83ed07bd0a4e1d183a70f45037e14980df054e0f8602e871e854f1c6415384f30786075c1ca852b074e134427483e10bbb017438b43e186020f844d142c7850625c206fc7bd0f220a4c38c80df058e0a9c3ce42c78f760eec1ca81d7074e241c08989b881bf02a420882ed048a2a8422483a901be0994239839c85271c6414987b50f2a1eac1cb87bd11f206c40da87a1042a0e9c0db81c10f820efc16342938e320a4c3c6878f0f220f0c1c9877911f206c40da878b036e08541d384d109b2126423389bb118203ac07681c10bba19e408981550f2618944ef885e852723f435c871905261e9418083c3072a23e40d881b50f3208541d381c10f5212fc1c484d108f2177e14184e912ee0f7200cc91111260a6c00c429387860e5438c88f9036206d40db8205042a07043bd830113420a4c1d389d107210a4e180879f0bbe217c149828308ce03ac089839f040600423bdc79b0f660e9c163c2e1058e26341e7c3ed05060e620e0c0a903820f3c224839b04ca232235cc77d0efe1c6418083c3072a23e43bd83a70d721e142b382830f0d1ae62ab86b891fb1e9c38c88fd0f05277e1418a9c93ab0a6c4de48fd872a1ec447c81b1036a1e741028215074e23f43dd83bb097e274644884af112605d40a9851091fb06dc05481c705be0f3c47e839b026a178a4e7c117120d27360db8380937f149408380f28d47232c35149bd82a60eb24ddc301145126e61ce8ab5073526de0e381b28f7305fc0a8471384be084438947198f72017438c49b5850a217a4d9c11709a2133c44488ad0206265e4cb88a691c7238c4dd49a3872e1264444852d13fe040a4d0c27b123f247c453455d850a15724ccc2890101262e4b9807e8f0f135426884ed09320a04155897114021e1a4b8c2ab07bb0e641d883ed07b91ae602c86b892d70b7c054400d86420c74006412580fe04940f343f187e20a2c1cc46fd872e1bf201dc0cd007522e61cb88b90da52566334874505621d1a113c277044e0b72166c05f0ee50b1e170843081af0b1c06b4053859a014a4a6c86f040e1ec22d4c8bb0b51173e02e85ce8e1b0f143864947878a26da4a0c0590d6924ee1e2805d0eb51c5602e87148d57017402c86aa926b0174390493180b61e4248cc0550de923ee37a80570f4d23d629486c291e70f0c1dd8704833f067c37546bf80be016435f46e59052016437248ef80be1c52474c75500b61e9a473c05b0ee10f461e8874891bb01743a5454b8a9601fa1f9c05b0f7d04761f981370735046e08d811d00fd23660aa846711b1236e02a87728477011c11d48cf8ec20b843af48c5839a06ca100c1a70401230e108807e91830c04266422d87760f0c42c418d877615220bfc17f031a0374116814e8a6b017c29a464d8c9a18fc1c9863a8c9b0e5c1ca864c915f22bc21648bf840a2412459c20900fd185e318805d0c2d226602e80590c11222e117807e910f133c26c88ad117603ac4cb810291030f041d184d890bf0b8451b480f8106001239fc64b0e7b017430f471384121bee4d2807e864f09ec08b832709411b361de83a5099d1a8e0e3852083cb086c50c409983ca0262303c1c5144112e615888a48527125425c8991077e255c14984d88b730a1448b45b1874e135e0aa84d68b57119423789d48af30e5c52f43279176119c2bc42bf94a6) (ReplayFast.packedGroup 6 0x26e22f0c64507bf017430d428b804a138c0e6839711be075c0db821f0bc205541d3810502ea1894258828b01da12bc45684dd07be133a258c155043e0a842584625874e138c0e68397036e18940aa80ed00ba22b43ab83bf099d18960aa82a10c5517861cb81d70c4a20a415084fd0226178407688eb08ca0a0c2268a588c4b14f41cb81d7054213f4089805d0e960b8447685e182a626e41d68a5114010ce604983970796083419c85e1014e083446f81d709c606dc27e81130c4a1c5430845e1841a0f2c0498339014e08341cb88df03ae138c0db84fd0226189444c43398d521c3c10f82a10dce0cde36086ea859701642f0409387960834053871d0cf61cfc012c4e312a202ec0498047066e0ce412a8023004a020404e82ca8cf7087c33d884d10620a84373467b89c606dc3a882a10cf6159a38ec7130e371be438bc0550ebd1c5602a86228e27016402e86ac8e1f1bd4377c0550ea91b9e0aa84b189620a2c363c329089a259c05946c180aa1d22354c6ab09c606dc02c82a10bc219ee0aa862b89620b4447645e180ba1aa21e5c20d11be075c27181b7014e11f41cb85e1079618ac32789510176024c02384fd066e0ce4012811301020b2e1658a9c8c57138c1cb88df03ae06dc27e81130c5625440498a9d066e0ce44cc43cb841a178427181cd08fa0e5c46f81d7036e0f2c41b815501da13f422f8113111210b40ba86c687970f2c231c05d0ea50f2e1cb84fd0226198c0aa80ed00ba119423187690926132c1df83ca8cc701743a34625808e237c27181f1012d178629b85b18ece0154380453780b213a602e86ae88fb218c176c05d0eb90a2e23d84650b610836053821d05161b0433482ed105221441d385f7072e26cc156820d07bf08b442d42ed8cd204a42c48537074e0e5c02d8057055a08341768117050a26cc1ef847d02ea0ed415585790cc6153c4788497053e0f24221862487bf23cc38342ed872e17fc30083bb09b2134423388bb09d20f7c07ec1d7036a06c410281b701fa2242106c2ed015210442248215041a0ea4468820088fb0a1408b839708fa04040db807b08dd0a2e09480a70cd21b042c4805b0e920e9c1cb82ad05161dbc3b883bb09b2134423388bb087613a41ef84d703ae188c0da8047040a0854068817511210a2e17680a90822112410a820d075208041a8828b0bc219ec17946c788a226e2360c6690d7b0d8c094467f830e0342181c30106061d6233dc557118a104422482451542099216ec29b076a0b741d644b1874e2a8c25384b1115a10ec26b466980be04a2331c91f0af118ae02e86208c4f09540f344dd883e13744f7448b872e02c2203c2b102f20e9c2458477095205044ea853281cf10441f384070fce039c1d445e18152104423983a88bbf11e425f45cb805619a2058c8c10786225a053c0a70252237c271821f08a602c22d3c0590dcd09be02c86ee816303ec2d3826f03c627bc50084510162235c1d6426f813e09ba2d3c1c108220944204409f813e26e22c5c28305d505161d381448843016c3ae40a780be28ac297805f0b12137c1cb82b10a6e05e41d380a684df0ecc1da84210a46276c1378398814f12dc22784af0066029c14c458980b61d9a2c3c1d7036e13f22bfcaa103cd08061ce8201073115f602f80570df115ce27683dc8adf16a426c42af89c60abc46f456780ba1d12295c4530e8913ce16f80a90ae50f2e170891707960a0c54844b788de11ec2cd40938516024c4cf44b583b20c1c45c449f800a111422f88a6890b0e5c08b8a5f050a127a22ac3bf10890fee20881d487c3016c2eb436380b61d7a0bdc17b09090c3e38987b903650bf6142857913e2125a137c3fb12c607f40d8412984de04a41878715000e1c6417e836307c2017422a83a30e410bf617e80068967060c4a442fd8e320f8426f82fd078611561c9839108f223044dd805d0cc611fc2e5430f8bba04a200cc2ed040a006216ec15302ea1542094c12904df042c00341298e3204a43de83630f7e0e8c3d8839309a213a424c83930e360c1c48a82c708a9062614282c282531e0c09487bd0f4e1ec41c987bb000e1c64137879d031219f415882dd0316270c4bf85e284df0e4c1dd83a7097e13642498467074e232c46c8629129614840db89eb01d609941374129800e0bb4259894b0252222c22442ff861e2692003c00709e6001c3c842af83ae2732061c3c5077e1f0a003c0070e2a001c15782ff01850e7e197848685ff1c3c38c839f126a0e8c19783c50bba0e5c24382fe873f1c641f7893507460f142ee83970722221c23c8113073e0a0c4c682cf04fd12961c882d7051e2422243c391092612dc48b88a904ee2642003c0070f4d104e4f2878914a601fa07ec0fd01d50a4e14289f0800f0abc0618719000e1e0c3d882dd0f7e0e8c14983270fce14c414181130b0209c216ec29b05421c5a149c39713661c7c2f18a19023a1c4a003c0c3055e1e0c38c8293000e0c9c3d88397099e22b444d80c5036206cc0eb81e3120e088c089822f0ef503160db89f31361001e06182af0f061c641f782dd07320e6c3d8828302261604139827105be0a6c1508a8f13020eb431480c5000e121a193c7bf077a1eea16ec8c5039a155c4fb81e315650abe15782dd0e29006605482df00310b7606182af05ba1c3a17fc05d0e39)) (q (ReplayFast.packedGroup 6 0x2c41014171821602c402e8762816300bc2e8817107260c040ff8305016201741d3805f0252166410f82cb118a1d2a0ffc171078619ac0ff805d0eda0e9416341ff82e20f64017805d03fe1da44da80590baa1ef435741ff91961a8c131826702460b8c462821f0cd105c62e8802f0be2017434988690eba19a43b2832f054a187c42380790536016435684b90b2607fc05d816902e227ac12a807e908f1d84416c56b03c207744a587148f731cbc3acca8707591a4e2e885668cd7174433145f187b2232c02e866911be087c02c86ad0aca2314092c1251371174602f87f50251127609d872e86070ddc26f8840845b0ef43b7402f8c360c0c349810b0eaa216c1c9885105620c1c48a80550936127423c86f500b612ac27681290fea20a41d38a3b065200bc2b4885c805f087c01788c504590c0e335810b060512e605d856b0c0e09543dc43038c360c0c33487f500ba12e41c987588973174425c88550be21f0225cc75b09721d4a3fac18b13110c0e26f830300ba1d4c3ac874307260f0c1d389548ba30f142e8470f90f20eec43b45ff8c060ef42ff45f18e1e17c2163c39307220b1c26a47c580ba16622f8c5f110751f0e1e283bf108d1f0615882808f7b232c2b2856b0f73077409147518d2619ae02e866a8e5f027c3c3414982ea054c0a446e78ace20c230dc7511099177602f884c8aa3017c2ee43fb8e5602c439743e58c361b9c1d287f486cb2a64095839b03ee0e744a589c309660f941d8803713b60d941fd452182562a644e1839d07361dec0fb8175049a0a0c0a9826513a6154432242c788f213b41808521058e25b22efc3930bbd1ed62ff828510b11ece158890a8f530ca412445e385060802152c32f051a055415089030549107620e83b0896704ac4dc8a9887c30f842f142e585420b9206ac33501a911561e18454870f1ea449289cb0216232c2598125070e105c11a83aa88a30f0c2284487854209e2147c393097e121c2498281051e255a067c417019d07fe05d856303fe231a3b5c0570f7517461e1886081ab174406a420380ba1daa0d3c3a50405059e46281670aad060e05d82550ad6181c0ee807f0306069c02447ab80ba1d923d4c10b0f51062643d85fd10a2062443c47a99396064c3c346b780aa1d9a2aec05900ba1ada171c76b0d5e17543a9830105c615723d2c047012d1e8e02e876c8f43011c005479f80ba25022bec57d0f61059e0ee81668f3b180c1e086008f3701543834549831a15241de88848e1b0f0c386432386460e723ccc653078219523cbc10707590fee05a88d5015d08e611c83fa8f2b1f9c18583e685b70b6416d88a08bbf177c52f4173865e05ca368c3c507862002270c63100aa1b442c9892d09c11e4e44b8a5e8d4b0164352478d877e0f143ff41af842606ba1bcc78d06f11a9602e86a48f1b01643be46fb83021bea3c4c7290fd51e163f7805d0e551e0e15f81288eff0164367477d80aa1cb23bcc98f0c610d5e1ab83ac8eaf0a8449b474580ba1ce2398c155028508ee136823a869f0d341a78a648e3f016c39d40df8506037a38dc2e7156d106e2a9841a8e2b059c4db459995061d1a06fc39509b222ec0ec859101be1662219c3b508660ec2387c3a7074a21fa373c61b0fb1106620c89af07551b0602b87188d770afc35445d98a4a1762354c05b0e3119ee02a86de86470c8c1cd462b8e56009439c4625874e0e8c416461b874e0e8c3f045f187462122153c1d912860a9c2c841a7834e043229cc21b141a14e410b89e28bb324ac4c5412380fe0614091452b8a561e5a2d6c2ab01a9106e20d85ad0d4d106e02a805b0d7505b61d683a902da106a2e8c2ab121505ce1e181728b7f0e5c47840b1872602c2092c1f30249151e1048546867f098c19f432781860c9a290c39312f50e1e46585208637251c536418d87b20632164c1a3063500d61648034804b038c01240d5874a0e1a05cc0d5017114ae02d87408963016c39844a588a619a2228c3bf0ff90ce61dd87f6855f280c145c07f030e1142110c05b025108762bb8096841b0874053420389a6133c44a88ad09ad03fe101839a804b08340128221014d0096012820d051603fc2fb82af072e213207fc20d05e6129419c8825074e237c0eb84e3036e087c08b82af01d6117c2328889095e03fc0ba839509ba213a252c2af072e212a179c05d0ba10a2e1798025041a029c14584a5072e0abc2fa85fd09c612c42b281bf0c361702252c5fb10c620c41d3811709c6237c10f82af036e075c1ca88a708be119444484af01fe05d426e886c8517083414584a50672083429583a7022e138c46f82af036e075c1ca88a708be119402e8889095e03fc0ba821f09ba1d8a295c05d0a551296145820d06720a2c106811709c6237c15781b703ae0e54453845f111203fc0ba845110cd0a2e10684fd0b7e173c1d3839709c6073402e828b0bb20efc25284868b7f083405385f10962138c0df85650b7e186e05d85e184aa1716132804900fd13f602e85d485e70bcc012820d0e360e5c15783cb8b9201542eb4339872e0aba179c025041a1c4c1cb82af00b201742e242d781762992140c4d11152126416b8280855b0d44179428b926e024e16982db113d0096053820d09c60f2c0498339039a009414585e1072e083446f81d709c606dc27e8113055a) (q (ReplayFast.packedGroup 6 0x126c37783bd08d6238c25c40f7837a04c407b44b98542192a24dc5f709361702259c5530e2512963cd8770846308c41b3c709077a1c1219bc553059508c602a822c840f154c19b40d5840e225425584f901a905b602e86b2819b10cc1d88373019a0d9c118816c893b0efc1e2865689370a84235448b85420e8c235448382ae04bc079446b85ce0ef44884469837a01fa0e1c1c30a9910be0f182ac884b215c1de8852855b084c0da40ad815a0ab220ec3a5074e1c0a20cc6cd05ce120a209c6f107461ba21fdc76507461d721f2c625084a209a1f1ca6f0e8d0ede38c83a30bc90dde10888b2818f072407c8a0d036606c410480c703ea0ddc06340f1839206c40d982450176181c2b1857501e2231a0e0c4af03810e7e0b789b113d10e1e1978ab686ef2a4c463413382660c8a0cac39702ea06540c3846b00fe044c4e4436b820e152a1b2c395072e219a198c05b04590c1643783bd10d50c0e44b852c84070c0c101422d845a1dca181c3c5077e21f2080c989043605d40a7810102a611a2171c3b506d60eca163ca1308310b0e1e283bf10e50a963e18843077a20fa110c651077a1952101c87b077a21da061c05f018507fe34d83bd0d3d07761d28a75074e1e8a0e0c32f085d05ae1ca816a831b03ec1ca802f0fd906261de83c50fed05c61ca8397106505ae1cb8874824b0e8c092416783a6152206cc7cf01630e1c00c404381b2010a003c00701621a0209fc3670a3104ae19783a5078a136426a83b7087613ec2d64125878a0e7a058c94f000f001c05887ea81bf095413240b18e52001e00c80070f9e1fbc4b082bf0161001e00c893f01be0e5c00381250256129402f8059025204fc24583a7124e1b2a09fc7df0daa0e9c2a0412b81be001c092813f02ce017409583a70e49059e194833113de087c094413f81be001c25281248257107c1cb88a105f60f9a092c39701d60f9402c81250fc2150436b40eb80be1e0a003c0df000e017c02c8129124e1b3a003c39701be03ac00c800681d70f943ec85410efd037e00c80df01d61f3c3f7840709be1f6a075c019127e04ac0758407046d04ae06f801900ba18aa075c4a501bf006407580df027e0f94095413f872e24fa095c78d09b222ec21d812b0f9a166c3ec412b89b210ec45d82b1076e1f4c2cd87e081bf1f3c3fb87fb0fb60e5c1de83a501bd03ae00c80eb000f0afc02f8006824b0e5c2ac40eb8f9e1fdc3fd8397077a03aa091c2b1115103ae3f78a77056222a415f878081bf15bc3ed40b1880e1f6a04cc3550825014e18380df058500be1cb83930fa1006600c8053005e1a02029c02f00321fac01780190fca0064017872d003200bc02987db0fea149a029c019005e149c00c810b005e1fe418383930fde0e9c26685951146126c194829b05422254270402f8216017400c8665003200bc334805d0fea1cac39283a707f500be39480198162006433880b100321a6401780990d3e014c075810b0d3903ae1d182c305060a142e1812b0739026605880190d321a5c1bb84df0d3a1a3418383a700b619f427188df03ae02641558125077604fc34d4099922a015423c865d097e073434d40198162006404c810b0ee1026608580b1003203ac017805302460264158805b02521fd4420816715321804142889d05361d620b3c7f503c207743c3872f030a1c5204cca75074602644424123821621e2075c01900a602c40178377060621e41d388cb0562016c09488df043e077402a87070aca01fc09181850c020ecc142816b0a0e2a6c329409f809e15da00cc053016200bc1ec8393013e00643b382b101d629d41c983d90ee60c6c44085690f2610ec24985210bad04f63b9831b121903ae3fa87730636243c0944019813e014c1c983d9016200bc26f87490ece0e9c15880eb0ede0eec2ef801906ca175a075c2b111961a8c13182670246175c142896b11e100663b384df0e920e9c3c980190966175a04fc053072602c40178307013e03ac266805508f2016c09487f514ea25544518569031a0a6c150870902ce1954088c1690b2503ae04f805307b202c443d81ff14ea0624161812b12f9027e0298307072600bc04f84cd092e016c456889b0252138c0db80eb01da044c0a9877a813f02c402983d9013e088446f821f03ae0444155813d0e1e04fe4a586a2827b0c1c092c393083a0f8a088c39307b2245402a84990e020444268409f919602c426f805307b2088427188df043e06dc0ee812505560ed40e0809e824b137c41b88cb07b20c34183891500aa125c38088ad0aca03b403f813d027e061429d4111918a1c3a029c0b100a6042c436405381621d7c058812502e207fc02d87b1105a20c443783a307b2080c325872f15321ee4490811100a6054c02a85770df1080e41883d902aa1cbc49041ff8fea08820b8c0b110c50496058875f016215ac0ee88cb00aa1be42b2894b00fd02c6085812503fe02c402e802f02e219d40b9867683ff01740b88125016200bc0ff83770ce907fe1e184df0cde017c1478059025219cc493865a82e302c451741258162017433640b1821605c40ff802f0406017c09480b100ba016415881250d6a1ddc1978a3b094e226c152855715321dd42dc85da854b12740b381850f0d049646588df09c61ad42b281cd0249080e085805d016217443a641ff8216) (ReplayFast.packedGroup 6 0x941cb80ef02e6061c0dc87c10cc2049432f41b9880e19720c3c059072e133c45684d90b52289c34d891113aa06e20b9c39701de134c44a8173030e167454b851c830f0e5c0128187038601742ae81250d65070e1cb84cf115a00944d985c90272075c06281b0830f184c30881250c2905ce1cb80ef099e22b41c8844d00b2061c0b9806582aa0a8400f806501d9061e1cb80ef099e0a4c02a8059099e22b4107876f079624440dc80470536054c0134173804a0e5c32886550372275420c40ef804a03ba095c5ff078a0efc30240ef83860094118400b80120324003800b01de04ac3678557039a2314154824502da05cc05484110aca11245448aa104ca11cc100417381921fbc3f9830103ae1e1c02f8175025211c4303858a82db23140e6835513ee035c0c382468257032402c87ee81df072c2ab81cd118a075c1028245026205d407780a90822159417783d307560ed41718383040103be0e588c50aae03241cb81d7040a04c40ba8787027603bc2ab88c5048a08140e68007055203540fc8637025618c2077c1cd02da0aa406bc3b507660d4c06b87e681ab0d540fd858d0446026c4d6400b81921e1400480ef00160354064800702e60e5c07d81e300be1d5c09481d909c6237c05d81bf0c4d078e1cb84d11112135427680c9000e05cc3fc82a70e5905ce2b28355055d03560778397019203540fc81e3042a05cc3fe8125100105ce14781730ffd085606487f9042a0e5c26988950722124c06485eb050a1e4c13882ab05b90856064800712ba04e206ac4d3000e07e40f181fb0252017c06a87fa83f702ec12a815683f30e4425784930542274c146898705061e04155860713520bac1da41e38c6618c4092863680170024077800a83b318cc31a828f0c61002e0648259072e002c33c86168017032412c81d9000e04e402381d7036227840ea81fb03f2002a0ecc397019226343528285079503be064800701de076450181cb0aca0d5414541d988a20ce43fc41cb81920de20b6c6d114d104c6446814480130024098884b0d220e5c0648007004a1d4c02a86f30a8210942b741318ea2101c30d4087836e26c40a98086813f181c05d825500fe099404f400982da002430d409d86820d3c01d833a80eb061c1da40098012118c004809d0262072c0da81d7027201d20e5c075072e081401281cb02561d6a0e5c205072e2244480802a8263009449d409d804a24ec1cb805d0c3a069c3ad4075872e26cc179400990a202740048075004a217442d83c10eaa076409c4075804a217442d83c10bee045c3aa8397060e164425e84b508da0a0c1558572801300240d981b5036e07c40eb8075026204e61cb84d1120e12644448113085a2a740ba828314c504c62fb8117039501d61cb80250a8a0e0446285f70a0a1e92004c755004a21741cb82050262011c00484d31126015406a81530dea15dc3d340098eaa00942a285310fce04d40048919039a023403a4131840a0e5c2fb89b3072e17dc08b8025019203ec2a2890506b6054c1d685310fce0a6c09c813113b90276428809d0c92009442d8155072e0c343aa81d9060e04140ba87870a1d02763aa864902aa009402d87a710a20e5c10a8217036606d40eb81e3020a05d41d982e3076a0594159839b013a0d5a10bc397040a084c105873100aa11dc37a849906aa01fc0258187026a00f42dd839c842b19240aa85f7022e22fc0e5c3970366161c0da416d819205b43f24189924e159403f804b0cfd05b6064872682bb0cbc0b640cd8a6a0332077c1890f1a1fea040c081009a03ba0abc3550c0e02ec2e240178746005a098c283088100ee02382b5007504be15082b112fd03de32282a1106d0326064897301f203dc1b540f9842a108c53081b481e704bc19140cd91ea015427840c98192072c066848302be03cc50f81b30262230a064c15d072e0e2c066855301f2055c0648217067e0bd41a087af064a145219fc7af0c9621ac431871b0df1085e2a980cd02ba0e5c0ab80c90d7e2132064c55301f203220abc0cd042e064450c814d0422055c07b807e82bb03340af88b504d2154c0ae833f00be1c6402c86c90d8a182c1d1832f06f90cfe19f87190c521b0c3df848b0f7505761b380cd02be22d40ae4367819a057c45a855311f50cfe02b87010e0a184438482a10809070e02c81c2819314e417b891312520dcc1b480c9064d05762a9853481f3057410b82bf14a6053407c833f08d10cce10d8913140e0dc2193c21b01650b9e0f981b083870efc1e2870a837b0e541cb884e832b0e5437e413386620c9a066c0cd0aa60b2c10380cd802a0e7c0668553026606520b6c3330e3104ce0668553074e04cc02c816d05c201743048ab7065e1572099c133019906562748059019904ce2a986aa819b0e7c2a985b10aa629cc066870910de21744418655072e0b9c1508055045a2442066c55314e604cc37c86110dea1c141b3839705420e4420289871222124c36182ab0562289c13880cd076a0a0c4ec8194826706f447b80f703861dac083842f0265070e47b8153150206dc53983bd03860e5c426864b05ce0a8455b8275091e124444a84cb07fe050a0e1c3bd150206dc53986ef05ce26341e78430837b29cc07b81bd10b221ac32883970f6a0a8445e82ab1352070c1b541bd837a0e5c38b41bd94e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0168045074e179c3ed80f90faa012c02c800d0d961fc42ab841115420622022c14f019205dc0128007005a1f642f480c30fc61fbc07c804b001a1fc407387f306020492006c3c705c2011400682f106a204aa022c517008a1402025c04d0096011c1ab81a901b624ca0bbca7503ba1f120b9c17300ba0fca0b9c2cd0e4104260f08aa7021105b6058816b9196176208dc11b020e074208fc11f0161053e0a78167854602c20a7c14f074e0592073c41f01cd05963a2881c82af01743a0414f81be201a09dc78b0273017c40341338b060062098c0b10f8d04ae20a83a8824b0c3428d80450a0504561d589af07590416171842b076503fe53a80091085005e00b896f106103f602e85cc81df01742cb40df80ba1cca06ec0930dc101ee02e807a81ab0f04473400b871e002c53340c381920e9c3f440c190d200943f440b981921f5c0128834813f1c7c3c8409380aa1cea044c73b057e24c2043c05d0e6901ee15f88ee80d30e8c1c34063902e02a440d403f829e05440d9818f01b9006e2a388c48013002c23e8009001601a40318087004a032400d808900f6017c094871d0aae073446280bb0c0e09142b1820503ea01fc01f816b065e150c0d2878680f7022404380250276032402f871d0aae07344628245040a01ec44982df02a6244414d8593025101ee262807b00f90226043802500ba016404488c5040a187c11f87648113183c37f80330542070200dc009001601a40318087004a006c044839510de21b401f857d0f5e25340e6840c807f0d6c38e80bb039a00fa044c087004a0e4425789b30ade17ec34b8047127205d401c8511076605a41b78257038e0fc406b401b8012002c031864b0066113424984af0035021e23e809301120324043805d00be04a405c809f0ec102e60128764813f016402e8025019203ec19780790536027c00080b9032a164c11e816914aa10dc07f40b98e3a0d5405d80a381be164a04fc09f0ba5021e1ca886d010e17ec1b187b1013f024438e4087822e0d8c3d8809f0d2e021c0d981b1040a075c1354087804a021a04fc1fb0e39024e04484d908ce024c432886300be016417087190dee244405d829b0052054c49e89450d2a0b5c2fc4093804a13642338391095e24e40ba8511018a054c49740898e7e00cc2268493095e11f400dc1550036274c14682a104ea14cc00f8957062e0d1415d835f00ce16f424484c708b2128c0518287022e2412031c00b00c501ee060822280d3002c0048063004a01a43d5886e80d30094032871d118a08142ab824503ae0e342a0806107820f14436869710c616f43af835b00b61ec4303807f033201a40ab864a80d30e340aa8033054216cc538833d020a113400f832b022a05dc044406585860c12031c0c90f1100fe04888c6806711ec23284d6801700240058033007e01a4031805f00ba1c641cb8065099e22b41c8809f01221752031c39700ca133c456839100d2027c1cb806280d301a402e839700ca009431081a70ed901a61cb806509a6225403488c5040a1cc43274065804a01941e287a280cb01ec012839700ca15041c286990ece016c0fd871880f700940328557039a23140eb82050c9e1cc423b8889055210b40ba80d7070901960128202807f00cc29b803e80c717f42b7869900c604e201fc5b100670024005803f072e00cc462820500ca224c0a9855703ae0e5c48381130722124c3bd40658066155c0eb88c5040a04c40ba83970a82009409d807b078a0f0c03287871412030c0e68659055205b203dc0330aae075c0e683970a8202e4049807b0b8619c40488a38812700cc05c855703ae2314102813102ea07341cb854101920d0c03d89850226024a05cc55703ae2314102813102ea09140e68025027602e403d82a901861e7402388ab012200e4111836d0475030e0e682a9118a155c12280d48173231410281cd004a0aa405c816d0f3102e60aa873105ca11d203dc117050a01ec2db409f822e0a141f688a68127170c1ce83b505c60a2415b4091813e06fc0488562806700cc034c39709a2222401280630da610b40898175099e22b40344089845602e2034c39b05c60ecc0628165036100ce012839700660f141df8065093a01a416d86a080d300940e981fb018501961508092806700941cb806503fe05e415885a9096e128422784cd006602241164065804a059c03281fb026501960128167072e04ec064822102aa0a844fd812b07e2019413181c514620bc41a8823c80cb0b1c1da83b305560acc21488bd0bc60d5a01fc00900160e5c01f84d11112018c216817500ca01a454a828080d30e5c4d980250e1206e42e481a702721842032c39709a22224031842d02ea1b4c08984cf115a0e44226805900aa019403483b505c6276c1ce40698c460e5c03189b302720f2a031c397099e22b407e403f8012002c077802500c600fc38683ef05a60b641cc82830ab500fe012870907821c1c1f7840707360e641ad865d02260a0c2c0827113a60a6c30883ad04ca10a401f879480c70024005805900c60154203867080c7016407780c9024a015402b812900c60f2c012831b007601a414d83ef07720e641f8899880d30d6c3d2811307de1604491839880c7045c142858104e6018c034849e824b03bc02a80250c460a8418d815507de0e644af853081df) (ReplayFast.packedGroup 6 0x16c0008397001a017c3388767056204f404c8528804f016c0008009004d008e0008011004200240078129004600a602d802780be1d22011c1b513c206c4108807f009e056452b8023029a01c44664011801e00440df80cc80230984133825b0042003c09481b10366075c0ef81f503e6009c0088007001a0a0c1a0822302c605340ba8029005a2a3423882d5005500b6286850901ca142a015c001072e22ba014c001001a016c0b9867106361d7c3b38335072e048a013c02703ea07cc3d04027848a235403f822f138d00860078129023e00b200bc24d049e00e2007c11f001e005c0d6811f00aa02443704017823e0202007c001006e008415f800d0012005c00786890d1a1a3c54a8397078a172a007c00100120afc29f8001057e00240078831000200242b3400f857e009c15881b303620914510810503be01fc0278135001e025c14184c505be16fa013c0010012198c41b401780422a5400082bf001200dc00680170d161a24346868f072e0f141404017800200dc15f8009001a005c41b882f107a0e5c1e2802b0e8d005e0008009057e1b9c01083b5000200dc15f8009072e003400b829b058a228c44782b705f60a94533842707cd005e01b8523002e0034013802900a2013c01a80bf11a602d410981c715160eba00bc001036e0afc0048555006e00340038153013a025400b809100760e5c3728001056203b414e829f08be11944568499095e133c266827d0532299c18982d906ba0f6437585af00aa0fa201dc5a71061005e000800d0012054c04e809500760ac441a80ed0b6a005a01dc0010012054c006803b01390256000800d0d121a3404a868e813b000441b882f107a0256076839708b900ee000815305f20a5201bc03704ce00840238039019600ec05d8135012d020602e81ac8077099c1328048806f00840238039019600dc0d98a0700fe02f411a89c6806f00840238039019622ac1b6821f041602ac03f8a6504da0ecc04a836f133e077c1fa830b07d5008615f811f01f204241338a07032e087c01d809d021a020453280af04da00dc04a83b10f420084173408181f2047c15f8267032e00ec50380bf0101043607c811f057e099c0cb803b008e281c013802306b202060558081012a1e84164808c821303e415f811f0212065c03f820b017a116c4e341098346013c0d0821c81f3093415640f580020e42073c0190242043c00c8109021a06144e489c100fd031e0e78107023603d2061c00111c9029e00084d0810725a40f08121137d003606480a68003003406d8000809b1cdc02e881480030004006804d0106017402f84530e21020e000800d009a114c04f400180020e8c026808302ae0452043c73700b61e3a041c0db001b020c006800107460e9c0b688428107003400083a7066e02c2006c00d009a0472006c001074e013406180e700ba201c0068087050a0004063829104e21234222838b093209fc0738083000a044c02e82b101860e9c492868c81cf000406382ab01860e9c026873312b2064c1da40c7818600340438001074e0e2c52d82df018e2a0c054874b05c21d22063c00101860e8c1d3805d108605b400083a7009a201a061c0c701ce030c099800d010e0004026838b0c320a844bf82ab0562199c0c883b4818f031c061805b08a604a2073ca2d018f00041d1804d018604cc15f852a8187030c0af8269010e00041d1804d001a0e2c06d806b0c8204bc07340c382be01344ce80db0835021e04380b1010e05ac04380db07c9021e061804d010d030e026880c818307840d740018186000406380010182057c45a86c0800303040618001009a1b7c20e8525082604940be8376818f01541f140c38186030605880c0818705ac060c04d0e7219ec000c04d018200042a980b101f10006026800102661aec39c40c18182000402681330e8900060068001018d0306026805d0e7205b41f1408f810e203203bc0c90251013603b8025011e01341d18147029d01360478077009a00940a5404d8182023c03b8025001a0e2c06185ab08f2124c02d8151009a1eb20a8c00d050a2812061c08f00ee00940a740c1811e01dc01280c110d201dc012804d0185052e02e887a8183032407d83a3029603020a7c05d14e9052e1d1808f028f01dc02686a8811f01dc012814b07f601dc012808f0eda2a0c0268172811f00341428077022e051c1c583a3074a1d1c2b685ab08f2111c2498a5f04f6000c0028a2504e20d8418c82c108ae023c10c81ef0701052e03b80250ea60e8c3ad407780ee012c0a780c90746001c0c88989096204a203bc14f074e032403b814a829f03243c2414b81921c941d3872a828f051c03080c90d4a1df20a3c059028e0e8c01288da828f016435b413785be02a4371412b819219a2060c0c1023904960c5814a823b204c1d38804822b208c1d1881c8203016436d40f994fe201a073c68307461a1a026c00d022e0e2c080404b8192083201fc15710450036073804b001a03e401f804d02c208cc1d5404d8302013207cc0e7009600341308137009a0e6c1fc81fd03ee051c08a404d809a0542073c0e7074617f407383a309f9039e025800d057e0edc02f860281b7271409940c380b61eda026c3b304961bec08e81048097137c006404585ea0c34371815b0a2500b602d81ac801b053c0648177004a)) (q (ReplayFast.packedGroup 6 0x232034c553025101060b2880b102a018c020402f80c20e341cb800100d200bc03c804b072e0e34030800100d2032415f812908421ebc2ee839701f2016c4674079871a01841cb800100d200b400d83ef05fd00be1c68061072e0004034802f005901a64128029105d00be1cb80c901320afc334864a805b02cc0168397072a000404b836510da05c40128875065e00bc326806910e201e414d86b880d327942ab88c5048a082403f83f903e60e6a017c86d065e0e340878069017a21c416f84ad039a231415f83d709f6081420780a8805b01340168553005d00b605980e3005a059404e805f0252003432682a1017709e401940b3837a033a046c0610106026c04f408380ba02b427b4041808218ea016c089017500a6046807d019201c401486cb004a032c378803b0b8e0cbc25580bd001e1832014c08300e200a40068927005a0414323402d80fa03ec014807101060cbc06288c50426155c10280b3005a103c2bf40c5918a08142ab81d7039a27dc207802d0a6229ec27a408d810601f40388029072e0b2c0068927039a190c41a817113020b7c034408380e200a4165800d0a7a23741ef82e10542043c034827506521244265805d04a61d3a03ec0710a7a01c4014807d0db202c404186ed011a1bc4034860d02de29e2046c0830162149446583cd12e603cc03f4083810602c203ec07d0162037a03ec1c9155e037a038c6eb00e2201c03ac0db016101c64148837005203243ed802501fe01c41cb883080e31bac06487db004a003432282a10b5e155402880b500e20204061846705560d7c19582df05060aec18b848909760ba41e3883105621a34062839d00ea023403e4029805204ec01480d30262067c06dc1c9155d034e07180b1027204a2014c0c9005204a2067c8110726202a05dc8090726201205cc1bb05d210fc24040a3814617ba05bc3bd034d02ce27c803a80470554011402b85ee244c0db81d701da052401540a982ba00b2044c0db01520222056c6a7001a1862054c05f057e089a031c2e100c5028e007863e813b256c410409b8c7a0034370409781920632029c3c100a502461ca82a6810f0efc086407381621c8a031c069008b0a8440d8045094e226c13a82df00c60b8440a4045806a1e3c04b88148083017c3c7800d0db900f6006808680630aac00e8023008200c40ba803d0d0900d6229821f008a00344bc8927006a0004012862f0fb21f54150809c806b011410f89790162249c00684e3036e114c0b28021006a1f2440688030c720efc093846508c222b42578895008e14740ba880b072603944084035806a011410f89790162249c010816500e6003427181b7054218f41d4840f12ea011410f8979016200340b28035054218b403984e3036e139c23389bd01d900d6022821f12f202c400689270042114c0b284e3036e024405887c9100618e40938155006a1b1c2324073808a087c4bc80b1124e003427181b708a60a6c04e8165004202443e488030c72049c0aa803508ca0ca4226801f016e01ca048c0b108a6059427181b7043e00d4194840b00e6103c05b809101b2026c31e409d87fa000401284f30fb602e43ee87d5077e0e5c040409b8122201c0aa89530065024617084e512e900d60588035094e22b4048809b024e18f403c8638813702c406c80790f91024640380791005011627188df03e2011411c8091075608d40ea8a89015a02a2048c8df043e138c0f880450472102412880b103ce138c46f81f104ca011420f8449019e0752022c4eb0192138c46f81f1036e011421783cd02ca024401081370652041c064879707560a6c2078035013a026c406404582d613ac06480448137129c264805912ea1b6a048c4e311be07c410f8a11081610d420b836b03a901ce10f80b280931b8402e86a680330594000882e801b046c006801901e202ec04d81b7037e07140e681650002095404887d9104e20dc41c807f0be60b84088811711fd003604d80bb037e071412a807f04ba02ec006837500e6034c0b4804880e70dd41bd88b70af500360068073017602442c2400d94aa028c048800c814706fc05d8351014500360e281bf0176178452a81cd05e2006400680bb06fe269c14d808f14aa0dd416f80bb0f520272006c0bb0c0e095404d81bf039a01fc088800d14aa0d44178831f063a09942bb81ab0741003630380bb04aa026c0df807f00e60474024800f001a16141bd83750676092208ec607017609540df816900fd026e0d8856303ea131419080910135046e05d845304360c9c54d836906760d2c1a684c50b2607140ac8332803303c40c18018822b0b841df8080821f0b8407c400991620422000c001001100ce000803280a70004029410d80020a3a084c0010e610416000875681f3000455b40e580021372068c0011319032e00089b2817f000448e40bd80022a8a05ac0010b3902be0008892815700041c44079800201e204ec001113d025e0008a3e812b000445e408180022442038c0010871014600084d8809f000426a40478002133a01dc00109a500e600088e0806f000414a403580020a5a016c0010805009e0008142804700040a0402189de207a00bc0010f25003e096800e802300041cb8302801f00040078129004200240088023004e011c00b80d1005205fc12f81b2804f04a42978129004e) (ReplayFast.packedGroup 5 0x22402f805d00b2089c01a803f078a1564028843b0e661584056855f0a3a055402380af017e22b4120819b02f6049a004c165101a027c0448807003200fc0048093013500262cf85a102aa0a84019844d092612bc00f801d04ea274c05e8037068e0af418b832d091212ec004801300ce1b82004c3470066124c05b81a705d2100403780088033006401a809e803300d427b400f8032003c058804c803312cc38b852f09661ec406488150df2031c0e480c0801f003c00086e6801f003c00c80890192017c094800d0e39006630d800f0e7a0064009871c8033154404480c90032079400340198aa2006408282ec8033022401283c500ca0bdc0e6855c801f022406482bf0d79002e01d847f00160594011803b001e00640138039014620441508015022a008201cc0150042021c54f8100804f18ec405801500c60082011c03b001e006400580890162008c40c88050c761f2c1e181550071008e00580b102ca022400c804110121f442d285a301462044150802700450106058800b0032017c11380b10032002c0b28301006a00fc19788a5055610cc186813f076100ee00c800b007602c407e403b8032002c07e80318242249200cc00b003217b4058812113ce0f2a00cc00f011211fc4108165100e18f440682a1003203640aa803107760f040198021007e113424984af003e09d405e806701421b84493879080630364044880702aa0594150803b016a112c44a80308033203400a80210776020454f86e280170324000800b0082210441885f50fb6003c0128a671052191441b80f7016a013c06182ab09da0062020ca1903220ed41d982b5155100be0f2812880330a0c13b83dc8017002c00c81e50255006600080c901f600bc02080190fb2009441e80530e8d010600083c300b200a2017c0010a79002e005803d000209ba005c001019203ec030803d105600bc3ef883b00520094005403d819203aa01cc03909b602ba017c819000220ca016c02d072e004c024802d072e015402c873a805b042c1c98013094a0e4c009879e80130024093402388f6119450e81270212008c0f6822504820462009c0750025009e24984af04ea0b4405e401380c20e34017808902ca01f40208557118a03841028013101620543e5803d0c7608fc022401380822314102802d039a00bc0b28089071a018403e8013004e020c31e4027805e0034034805f013d004e0b28013011e121c23d8027028a054c0ba80d706fe0d5a020c02f011e154c03c802f00420104044838d00c2059403e82a100fe02ec06c407f80f200bc0b282a10aa600840208089071a018403e805d04f200cc3914079805e))) (q (q (ReplayFast.packedGroup 4 0x7a41ed831106c20052001c28501120044009801904e20d2415c8117005a126422288890a5a121400280030b1e1b4c1888361010a06742b8804305820a8422b86b70431006608b8285005a123424a849309321114444846701ea14b400286d3114e03a41e4831106c201b404281eb07b608a418484c10375004e0088285005a02240098a35022e034451285bf091a0d842228889000a163c3698315010a07ac12183db002b0c240ed843d0985004e00880890192001c0c8877901120324003819100221fbc142802d05422a5404a4011850a00b400880d100220a1416c855a80230b4c0448285059e0042006c019002a00640648013001a0efc00e8020801b003400780130a7e007c14285ce803f0064064800f005a004c29f801f0042042c0558844803f0b84068400d8026003411b80c90026047c06f401d8026042c00a84548033003411b8013801a081c3ed400d802600741c68019003e038c006882901ee02c4004874907de015437581cd0aae0f540eb82df0a6209d408989830919006607180b100121d2401282a50031007e07180b100120094533874910820e54028804f117613b4048401d8e92006602a8070801b004c1e88749001a0fda009c0e301620024012805d00b2004c3a180290e8d004e1e2874e80130594007802d0012) (ReplayFast.packedGroup 3 0x126428f82830d6227d409a801a802300b404480c9002219a401680f5095e0044044804b019204a402d81730ce21ecc3b34013800a0afc1f04011808e22b40158088800b00f40444003801a003c04480c90006001c0c88a9501120324001800700d600443f78285005a058c31882a10129000e0098011050a00b4044811700060bf42bc80170a9e125c2508349088622b445d8005114e03a4369831903d60f2411480b88007022400980110006117c45381b7002a259427f4015850a00641388349005a029c22f88a7002a045c045810308de111c40740158792045c01680a5000a111c221846f092e163c369852d0486)) (q (ReplayFast.packedGroup 2 0xe0068003000a022406482bf00ee001c02f80110e5900160078013000a00b400582bf019a0d5418740118112032402d802e800b022402582bf02e60044002808901920afc09480d50022001404480c9057e04a40258331000a022406482bf02521624002808901920afc0948a2b005a1ecc254805b00ae) (q (ReplayFast.packedGroup 1 0x140188002800b000c00280c90aa60372002c0050aa6000a002c003019203ba001c00101b20174039400180020014006800300f5001600682bf11d2) (ReplayFast.packedGroup 0 0x2059c004800501ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16614 : (runProg 6 (evenMask 217) (s16614,get4 s16614 0) p16614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s16614 := ⟨⟨⟨⟨⟨⟨Z141,Z7566,Z141,Z141⟩,(R u96 Z1457 96),Z3124,(R Z6867 u105 105)⟩,⟨⟨(R u9 Z515 9),(R Z7830 u105 105),(R u9 Z515 9),(R u9 Z515 9)⟩,(R (R Z1791 u3 3) u33 33),Z3569,(R Z7088 u105 105)⟩,⟨(R (R Z959 u3 3) u17 17),Z2203,(R u97 Z4024 97),(R (R Z7265 u101 101) u105 105)⟩,⟨(R u119 Z1178 119),(R u112 Z2482 112),(R Z6318 u101 101),(R Z7403 u101 101)⟩⟩,⟨⟨⟨Z293,(R Z7616 u105 105),Z293,Z293⟩,Z1512,(R u119 Z3251 119),(R (R Z6924 u75 75) u101 101)⟩,⟨(R u9 Z625 9),Z1931,Z3651,Z7171⟩,⟨(R u116 Z1019 116),(R u112 Z2281 112),Z4775,(R Z7306 u75 75)⟩,⟨(R u96 Z1229 96),(R (R u116 (R Z2680 u114 114) 116) u120 120),(R Z6423 u105 105),Z7432⟩⟩,⟨⟨⟨Z353,(R Z7671 u105 105),Z353,Z353⟩,(R u32 Z1574 32),Z3339,Z6970⟩,⟨Z714,(R u48 Z2045 48),Z3722,(R Z7193 u99 99)⟩,⟨(R (R Z1065 u5 5) u17 17),(R (R Z2346 u101 101) u105 105),(R Z5990 u98 98),(R Z7331 u75 75)⟩,⟨(R u89 Z1337 89),(R u49 Z2904 49),(R Z6724 u105 105),Z7486⟩⟩,⟨⟨⟨Z459,(R Z7768 u98 98),Z459,Z459⟩,(R u96 Z1648 96),Z3491,Z7052⟩,⟨(R u112 (R u96 Z823 96) 112),Z2144,Z3842,(R Z7220 u105 105)⟩,⟨(R u118 Z1130 118),(R u48 Z2406 48),(R Z6243 u75 75),(R (R Z7367 u75 75) u99 99)⟩,⟨(R u89 Z1397 89),Z3023,(R Z6784 u99 99),Z7511⟩⟩⟩,⟨⟨⟨⟨Z187,Z7576,Z187,Z187⟩,(R u89 Z1497 89),(R (R Z3153 u117 117) u121 121),(R Z6901 u75 75)⟩,⟨(R u9 Z525 9),(R u116 Z1863 116),Z3618,(R Z7109 u99 99)⟩,⟨(R (R Z983 u67 67) u81 81),Z2212,(R u97 Z4296 97),(R Z7277 u105 105)⟩,⟨Z1186,(R u112 Z2487 112),Z6343,Z7410⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7645 u98 98) u105 105),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1530 32),(R u119 Z3255 119),(R Z6939 u105 105)⟩,⟨(R u9 Z637 9),(R (R Z1972 u98 98) u101 101),Z3663,(R Z7176 u75 75)⟩,⟨(R u116 Z1024 116),Z2295,Z4993,(R (R Z7311 u75 75) u99 99)⟩,⟨(R u96 Z1241 96),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),(R Z6458 u99 99),(R Z7450 u98 98)⟩⟩,⟨⟨⟨Z382,Z7687,Z382,Z382⟩,(R u96 Z1601 96),Z3372,(R (R Z6994 u98 98) u105 105)⟩,⟨Z723,(R u112 Z2065 112),Z3760,Z7201⟩,⟨(R (R Z1089 u69 69) u81 81),(R u48 Z2359 48),Z6054,(R (R Z7336 u75 75) u105 105)⟩,⟨(R u89 Z1341 89),Z2956,(R Z6757 u105 105),(R Z7491 u98 98)⟩⟩,⟨⟨⟨(R u9 Z469 9),(R (R Z7775 u99 99) u101 101),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u96 Z1653 96),Z3498,(R Z7056 u75 75)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2159,Z3852,(R Z7230 u101 101)⟩,⟨(R u118 Z1137 118),(R u112 Z2431 112),(R (R Z6258 u75 75) u99 99),(R (R Z7374 u75 75) u101 101)⟩,⟨(R u32 Z1414 32),(R (R Z3047 u115 115) u121 121),(R Z6798 u101 101),(R (R Z7531 u99 99) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7595 u98 98),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u89 Z1503 89),(R u118 Z3189 118),(R Z6910 u105 105)⟩,⟨Z605,Z1874,Z3637,(R (R Z7129 u98 98) u101 101)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2243 48),(R u97 Z4632 97),(R Z7294 u75 75)⟩,⟨(R u119 Z1190 119),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z6366 u99 99),(R Z7416 u105 105)⟩⟩,⟨⟨⟨Z310,(R (R Z7653 u99 99) u105 105),Z310,Z310⟩,(R u96 Z1548 96),(R u112 (R u96 Z3306 96) 112),(R Z6952 u105 105)⟩,⟨(R Z667 u73 73),Z1990,Z3670,(R (R Z7181 u75 75) u105 105)⟩,⟨(R u116 Z1030 116),Z2313,Z5068,(R Z7319 u75 75)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z6490,(R (R Z7454 u99 99) u105 105)⟩⟩,⟨⟨⟨Z392,(R (R (R Z7741 u98 98) u101 101) u105 105),Z392,Z392⟩,(R u96 Z1605 96),Z3395,(R Z7019 u105 105)⟩,⟨(R Z773 u75 75),(R u9 Z2090 9),Z3767,(R Z7208 u105 105)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u112 Z2385 112),(R Z6130 u98 98),(R (R (R Z7353 u75 75) u98 98) u99 99)⟩,⟨Z1350,(R (R Z2993 u114 114) u121 121),(R (R Z6769 u75 75) u98 98),Z7499⟩⟩,⟨⟨⟨Z497,(R Z7794 u99 99),Z497,Z497⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3506,(R (R Z7061 u75 75) u105 105)⟩,⟨(R (R Z930 u66 66) u81 81),(R (R Z2183 u98 98) u105 105),Z3865,Z7237⟩,⟨(R u118 Z1141 118),(R u48 Z2471 48),(R (R Z6267 u75 75) u105 105),(R (R Z7381 u75 75) u105 105)⟩,⟨(R u96 Z1440 96),(R u116 Z3086 116),(R Z6820 u99 99),(R Z7543 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z7603 u99 99),Z267,Z267⟩,Z1508,(R u118 Z3201 118),(R Z6919 u75 75)⟩,⟨(R Z614 u75 75),(R (R Z1897 u5 5) u33 33),Z3644,(R (R Z7145 u101 101) u105 105)⟩,⟨(R Z1014 u52 52),(R u48 Z2255 48),(R u97 Z4676 97),(R (R Z7299 u75 75) u101 101)⟩,⟨Z1201,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z6404,(R Z7424 u98 98)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7664 u101 101),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1558 96),Z3326,(R Z6961 u98 98)⟩,⟨Z694,(R u48 Z2032 48),Z3706,Z7188⟩,⟨Z1036,Z2337,Z5263,(R (R Z7324 u75 75) u101 101)⟩,⟨Z1327,(R (R Z2866 u52 52) u54 54),(R (R Z6542 u98 98) u105 105),(R (R Z7461 u101 101) u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z7751 u98 98) u105 105),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R u32 Z1642 32),Z3452,Z7036⟩,⟨(R u48 (R u32 Z797 32) 48),(R u9 Z2099 9),Z3774,Z7215⟩,⟨Z1124,(R u112 Z2389 112),(R Z6206 u105 105),(R (R Z7360 u75 75) u98 98)⟩,⟨Z1380,Z2999,(R Z6776 u75 75),(R Z7504 u101 101)⟩⟩,⟨⟨⟨(R Z508 u73 73),(R (R Z7801 u101 101) u105 105),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1771,Z3521,Z7069⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z2188 u98 98),Z3869,(R (R Z7258 u99 99) u105 105)⟩,⟨Z1160,(R u112 Z2476 112),Z6294,Z7398⟩,⟨(R u96 Z1450 96),(R u116 Z3093 116),(R (R Z6848 u99 99) u101 101),(R Z7550 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7568 u98 98),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1458 96),Z3130,(R Z6868 u105 105)⟩,⟨⟨(R u9 Z516 9),(R Z7831 u105 105),(R u9 Z516 9),(R u9 Z516 9)⟩,Z1818,Z3579,(R Z7099 u101 101)⟩,⟨(R (R Z960 u3 3) u17 17),Z2204,(R u97 Z4028 97),(R Z7271 u101 101)⟩,⟨Z1180,(R u112 Z2483 112),(R Z6322 u105 105),(R Z7404 u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7617 u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1516,(R u119 Z3252 119),(R (R Z6925 u75 75) u105 105)⟩,⟨Z628,(R Z1950 u54 54),Z3654,(R Z7173 u75 75)⟩,⟨Z1021,(R u112 Z2285 112),Z4912,(R Z7307 u75 75)⟩,⟨(R u96 Z1232 96),(R u49 Z2698 49),Z6441,Z7433⟩⟩,⟨⟨⟨Z377,(R Z7672 u105 105),Z377,Z377⟩,(R u32 Z1577 32),Z3351,(R Z6973 u99 99)⟩,⟨Z715,(R u48 Z2050 48),Z3724,(R Z7195 u105 105)⟩,⟨(R (R Z1067 u5 5) u17 17),(R (R Z2347 u101 101) u105 105),(R Z5998 u101 101),(R (R Z7333 u75 75) u98 98)⟩,⟨(R u89 Z1338 89),(R u49 Z2907 49),(R Z6741 u105 105),Z7487⟩⟩,⟨⟨⟨(R u9 Z463 9),(R (R (R Z7769 u99 99) u101 101) u105 105),(R u9 Z463 9),(R u9 Z463 9)⟩,(R u96 Z1649 96),Z3493,(R Z7053 u75 75)⟩,⟨Z883,Z2145,Z3847,Z7224⟩,⟨(R u118 Z1131 118),(R u112 Z2428 112),(R Z6245 u75 75),(R (R Z7368 u75 75) u99 99)⟩,⟨(R u89 Z1399 89),Z3025,(R Z6786 u105 105),(R (R Z7523 u98 98) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z7588 u98 98) u99 99),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u89 Z1498 89),(R (R Z3156 u117 117) u121 121),Z6902⟩,⟨(R u9 Z528 9),(R u116 Z1864 116),Z3632,(R Z7110 u101 101)⟩,⟨(R (R Z984 u81 81) u115 115),(R (R (R Z2237 u75 75) u99 99) u105 105),(R u97 Z4352 97),Z7291⟩,⟨(R u119 Z1187 119),(R u49 Z2495 49),Z6352,Z7411⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7650 u98 98),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1531 32),Z3260,Z6944⟩,⟨Z647,Z1977,Z3665,(R (R Z7178 u75 75) u98 98)⟩,⟨(R u116 Z1025 116),Z2303,Z5022,(R (R Z7312 u75 75) u101 101)⟩,⟨(R u96 Z1244 96),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),(R Z6462 u101 101),(R Z7451 u98 98)⟩⟩,⟨⟨⟨Z385,(R (R (R Z7733 u98 98) u99 99) u101 101),Z385,Z385⟩,(R u96 Z1602 96),Z3375,(R (R Z7002 u99 99) u105 105)⟩,⟨Z764,(R u112 Z2067 112),Z3761,Z7203⟩,⟨(R (R Z1090 u81 81) u117 117),(R u112 Z2375 112),(R Z6074 u105 105),(R Z7340 u75 75)⟩,⟨(R u89 Z1342 89),(R Z2970 u50 50),(R Z6764 u75 75),(R Z7492 u99 99)⟩⟩,⟨⟨⟨Z471,(R (R Z7779 u99 99) u105 105),Z471,Z471⟩,(R u96 Z1655 96),Z3500,(R (R Z7058 u75 75) u98 98)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2162,Z3854,(R Z7231 u105 105)⟩,⟨Z1138,(R u112 Z2435 112),(R (R Z6262 u75 75) u101 101),(R (R Z7375 u75 75) u101 101)⟩,⟨(R u32 Z1419 32),(R (R Z3049 u115 115) u121 121),(R Z6799 u105 105),(R (R Z7532 u99 99) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z7597 u99 99) u101 101),Z247,Z247⟩,(R u89 Z1504 89),Z3190,Z6914⟩,⟨Z606,Z1879,Z3639,(R (R Z7130 u98 98) u105 105)⟩,⟨Z989,(R u48 Z2247 48),(R u97 Z4652 97),(R Z7295 u75 75)⟩,⟨(R u119 Z1193 119),(R u49 Z2589 49),(R Z6368 u99 99),Z7420⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7658 u99 99),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1549 96),(R u112 (R u96 Z3309 96) 112),Z6956⟩,⟨(R (R Z669 u69 69) u73 73),(R u119 Z2013 119),Z3675,(R Z7185 u75 75)⟩,⟨(R u116 Z1031 116),Z2314,Z5143,(R Z7320 u75 75)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),(R (R Z6534 u98 98) u99 99),(R Z7458 u99 99)⟩⟩,⟨⟨⟨Z404,(R (R Z7745 u98 98) u101 101),Z404,Z404⟩,(R u96 Z1606 96),Z3397,(R Z7020 u105 105)⟩,⟨(R Z775 u75 75),(R u9 Z2093 9),Z3769,Z7212⟩,⟨Z1095,(R u112 Z2386 112),(R Z6170 u75 75),(R (R (R Z7354 u75 75) u98 98) u101 101)⟩,⟨Z1353,(R (R Z2994 u114 114) u121 121),(R (R Z6770 u75 75) u99 99),Z7500⟩⟩,⟨⟨⟨Z501,(R Z7795 u99 99),Z501,Z501⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3510,(R Z7065 u75 75)⟩,⟨(R (R Z931 u81 81) u114 114),(R (R Z2184 u98 98) u105 105),Z3866,(R (R Z7249 u98 98) u101 101)⟩,⟨Z1142,(R u112 Z2472 112),(R Z6282 u75 75),(R (R Z7382 u75 75) u105 105)⟩,⟨(R u96 Z1444 96),(R u116 Z3087 116),(R Z6821 u101 101),(R Z7544 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z7604 u99 99),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u89 Z1509 89),Z3207,(R Z6920 u75 75)⟩,⟨(R Z616 u75 75),Z1924,Z3645,(R Z7155 u105 105)⟩,⟨Z1016,(R u112 Z2273 112),(R (R u97 Z4680 97) u120 120),(R (R Z7300 u75 75) u105 105)⟩,⟨(R u32 Z1206 32),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),(R Z6410 u98 98),(R Z7425 u99 99)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7665 u101 101),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1559 96),Z3328,(R Z6962 u99 99)⟩,⟨Z702,(R u48 Z2035 48),Z3708,Z7189⟩,⟨Z1042,(R (R Z2342 u101 101) u105 105),Z5536,(R (R Z7325 u75 75) u105 105)⟩,⟨(R Z1330 u25 25),(R u49 Z2895 49),(R (R Z6570 u99 99) u101 101),(R Z7471 u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),(R (R Z7752 u98 98) u105 105),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R u96 Z1644 96),Z3456,(R Z7037 u75 75)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u9 Z2102 9),Z3823,(R Z7217 u98 98)⟩,⟨(R u118 Z1125 118),(R u112 Z2390 112),(R Z6234 u75 75),(R (R Z7361 u75 75) u98 98)⟩,⟨(R Z1383 u25 25),Z3015,(R Z6777 u75 75),(R Z7505 u105 105)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z7802 u101 101) u105 105),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1773,Z3524,(R Z7073 u99 99)⟩,⟨Z936,Z2189,Z3870,(R Z7262 u99 99)⟩,⟨(R Z1173 u55 55),(R u112 Z2477 112),(R Z6310 u98 98),Z7399⟩,⟨(R u96 Z1451 96),Z3101,(R (R Z6849 u99 99) u105 105),(R Z7551 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7569 u99 99),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1466,Z3131,Z6882⟩,⟨⟨Z522,(R Z7832 u105 105),Z522,Z522⟩,Z1822,Z3614,(R Z7100 u105 105)⟩,⟨(R (R Z962 u3 3) u17 17),Z2205,(R u97 Z4032 97),(R Z7275 u105 105)⟩,⟨(R u119 Z1181 119),(R u112 Z2484 112),(R Z6324 u105 105),Z7408⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7643 u98 98) u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1520 32),Z3253,Z6933⟩,⟨(R u9 Z630 9),(R u118 Z1966 118),Z3656,(R Z7174 u75 75)⟩,⟨(R u116 Z1022 116),(R u112 Z2286 112),Z4928,(R Z7308 u75 75)⟩,⟨(R u96 Z1235 96),(R u49 Z2699 49),Z6443,(R (R Z7444 u98 98) u99 99)⟩⟩,⟨⟨⟨Z378,Z7685,Z378,Z378⟩,(R u96 Z1599 96),Z3352,(R Z6975 u105 105)⟩,⟨Z720,(R u112 Z2058 112),Z3756,Z7199⟩,⟨(R (R Z1068 u5 5) u17 17),(R u48 Z2349 48),(R Z6038 u75 75),(R (R Z7334 u75 75) u99 99)⟩,⟨(R u89 Z1339 89),(R u49 Z2910 49),(R Z6748 u75 75),Z7488⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R Z7773 u99 99) u101 101),(R u9 Z465 9),(R u9 Z465 9)⟩,(R u96 Z1650 96),Z3495,(R Z7054 u75 75)⟩,⟨Z894,Z2146,Z3848,(R Z7228 u98 98)⟩,⟨Z1133,(R u112 Z2429 112),(R Z6246 u75 75),(R (R Z7369 u75 75) u99 99)⟩,⟨(R u89 Z1401 89),Z3032,Z6792,(R (R Z7524 u98 98) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7590 u98 98) u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u89 Z1499 89),(R (R Z3157 u117 117) u121 121),Z6905⟩,⟨Z565,(R (R Z1866 u98 98) u99 99),Z3633,(R Z7111 u105 105)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z2239 u75 75) u99 99) u105 105),(R u97 Z4452 97),Z7292⟩,⟨Z1188,(R u49 Z2496 49),Z6354,(R Z7413 u98 98)⟩⟩,⟨⟨⟨Z300,(R Z7651 u98 98),Z300,Z300⟩,(R u96 Z1546 96),(R u48 (R u32 Z3284 32) 48),Z6946⟩,⟨(R (R Z665 u69 69) u73 73),Z1978,Z3666,(R (R Z7179 u75 75) u99 99)⟩,⟨Z1027,Z2309,Z5062,(R (R Z7313 u75 75) u105 105)⟩,⟨(R u89 Z1281 89),(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),(R Z6465 u105 105),(R Z7452 u98 98)⟩⟩,⟨⟨⟨Z386,(R (R (R Z7734 u98 98) u99 99) u105 105),Z386,Z386⟩,(R u96 Z1603 96),Z3378,(R Z7007 u99 99)⟩,⟨Z765,(R u112 Z2071 112),Z3763,(R Z7205 u98 98)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u112 Z2376 112),(R Z6106 u75 75),(R Z7341 u75 75)⟩,⟨(R u89 Z1343 89),(R Z2971 u50 50),(R Z6766 u75 75),(R Z7493 u101 101)⟩⟩,⟨⟨⟨Z475,(R (R Z7780 u99 99) u105 105),Z475,Z475⟩,(R u96 Z1658 96),Z3503,(R (R Z7059 u75 75) u99 99)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2178,Z3855,Z7235⟩,⟨(R u118 Z1139 118),(R u112 Z2436 112),(R (R Z6263 u75 75) u101 101),(R (R Z7376 u75 75) u101 101)⟩,⟨(R u32 Z1424 32),Z3052,(R Z6811 u105 105),(R Z7537 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R Z7598 u99 99) u105 105),Z261,Z261⟩,(R u89 Z1505 89),(R u118 Z3192 118),Z6916⟩,⟨Z611,(R (R Z1894 u5 5) u33 33),Z3641,(R (R Z7137 u99 99) u101 101)⟩,⟨Z991,(R u48 Z2249 48),(R u97 Z4656 97),(R (R Z7297 u75 75) u98 98)⟩,⟨(R u119 Z1194 119),(R u49 Z2590 49),(R Z6370 u101 101),Z7421⟩⟩,⟨⟨⟨Z335,(R Z7659 u99 99),Z335,Z335⟩,(R u96 Z1556 96),Z3318,Z6957⟩,⟨(R (R Z670 u69 69) u73 73),(R u119 Z2023 119),Z3703,(R Z7186 u75 75)⟩,⟨(R u116 Z1034 116),Z2315,Z5158,(R (R Z7322 u75 75) u98 98)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),(R (R Z6536 u98 98) u99 99),(R Z7459 u99 99)⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z7746 u98 98) u101 101),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R u96 Z1607 96),Z3433,(R Z7021 u105 105)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2095,Z3771,Z7213⟩,⟨Z1101,(R u112 Z2387 112),Z6174,(R (R (R Z7355 u75 75) u98 98) u105 105)⟩,⟨Z1359,(R (R Z2996 u114 114) u121 121),(R (R Z6771 u75 75) u101 101),(R Z7502 u98 98)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),(R Z7796 u99 99),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3517,(R Z7066 u75 75)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z2186 u98 98) u105 105),Z3867,(R (R Z7250 u98 98) u105 105)⟩,⟨Z1148,(R u112 Z2473 112),(R Z6286 u75 75),(R Z7395 u75 75)⟩,⟨(R u96 Z1445 96),Z3088,(R Z6822 u105 105),(R Z7545 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7605 u101 101) u105 105),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u89 Z1510 89),Z3211,(R (R Z6922 u75 75) u98 98)⟩,⟨(R u9 Z619 9),Z1925,Z3647,(R Z7156 u105 105)⟩,⟨Z1017,(R u112 Z2279 112),Z4742,(R Z7304 u75 75)⟩,⟨(R u32 Z1209 32),(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),(R Z6412 u98 98),(R Z7427 u105 105)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7666 u101 101),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1560 96),Z3335,(R Z6964 u105 105)⟩,⟨Z705,(R u48 Z2039 48),Z3713,Z7190⟩,⟨Z1046,(R (R Z2343 u101 101) u105 105),Z5618,(R Z7329 u75 75)⟩,⟨(R u89 Z1335 89),(R u49 Z2898 49),(R (R Z6575 u99 99) u105 105),(R Z7472 u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z7753 u98 98) u105 105),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,(R u96 Z1645 96),Z3488,(R Z7046 u105 105)⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z2104 u33 33),Z3830,(R Z7218 u99 99)⟩,⟨Z1127,(R u48 Z2402 48),(R Z6238 u75 75),(R (R (R Z7362 u75 75) u99 99) u101 101)⟩,⟨(R u89 Z1388 89),Z3020,Z6780,Z7509⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R Z7816 u101 101),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1788 u3 3) u33 33),Z3525,(R Z7075 u105 105)⟩,⟨Z941,Z2192,Z3875,(R Z7263 u99 99)⟩,⟨Z1175,(R u112 Z2480 112),(R Z6313 u99 99),(R Z7401 u98 98)⟩,⟨(R u96 Z1452 96),Z3105,(R (R Z6856 u101 101) u105 105),Z7564⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z186,(R Z7571 u105 105),Z186,Z186⟩,Z1486,(R (R Z3152 u117 117) u121 121),(R Z6894 u105 105)⟩,⟨⟨(R u9 Z524 9),Z7852,(R u9 Z524 9),(R u9 Z524 9)⟩,(R Z1843 u52 52),Z3616,Z7106⟩,⟨Z967,Z2209,(R u97 Z4236 97),(R Z7276 u105 105)⟩,⟨(R u119 Z1184 119),(R u112 Z2485 112),Z6341,Z7409⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z7644 u98 98) u101 101),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1522 32),(R u119 Z3254 119),(R Z6937 u99 99)⟩,⟨(R u9 Z631 9),(R u118 Z1970 118),Z3661,(R Z7175 u75 75)⟩,⟨Z1023,(R u112 Z2287 112),Z4957,(R (R Z7310 u75 75) u98 98)⟩,⟨(R u96 Z1238 96),(R u49 Z2700 49),(R Z6454 u98 98),(R (R Z7446 u98 98) u105 105)⟩⟩,⟨⟨⟨Z380,Z7686,Z380,Z380⟩,(R u96 Z1600 96),Z3357,Z6981⟩,⟨Z721,(R u112 Z2061 112),Z3759,Z7200⟩,⟨Z1070,(R u48 Z2352 48),Z6042,(R (R Z7335 u75 75) u101 101)⟩,⟨(R u89 Z1340 89),Z2946,Z6752,Z7489⟩⟩,⟨⟨⟨(R u9 Z466 9),(R (R Z7774 u99 99) u101 101),(R u9 Z466 9),(R u9 Z466 9)⟩,(R u96 Z1652 96),Z3496,(R Z7055 u75 75)⟩,⟨(R (R Z904 u2 2) u17 17),Z2156,Z3849,(R Z7229 u99 99)⟩,⟨(R u118 Z1134 118),(R u112 Z2430 112),(R (R Z6254 u75 75) u98 98),(R (R (R Z7370 u75 75) u101 101) u105 105)⟩,⟨(R Z1411 u75 75),(R (R Z3046 u115 115) u121 121),Z6794,(R Z7528 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7594 u98 98),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1502,Z3158,(R Z6908 u99 99)⟩,⟨Z588,Z1873,Z3635,Z7117⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z2241 u75 75) u99 99) u105 105),(R u97 Z4492 97),(R Z7293 u75 75)⟩,⟨(R u119 Z1189 119),(R u49 Z2499 49),(R Z6362 u98 98),(R Z7414 u99 99)⟩⟩,⟨⟨⟨Z309,(R (R Z7652 u99 99) u101 101),Z309,Z309⟩,(R u96 Z1547 96),(R u112 (R u96 Z3300 96) 112),Z6947⟩,⟨(R (R Z666 u69 69) u73 73),Z1988,Z3668,(R (R Z7180 u75 75) u101 101)⟩,⟨(R u116 Z1028 116),Z2312,Z5064,(R Z7318 u75 75)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6467 u105 105),(R (R Z7453 u99 99) u101 101)⟩⟩,⟨⟨⟨Z391,(R (R Z7739 u98 98) u99 99),Z391,Z391⟩,(R u96 Z1604 96),Z3388,(R (R Z7009 u101 101) u105 105)⟩,⟨Z770,(R u9 Z2087 9),Z3765,(R Z7207 u101 101)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u112 Z2378 112),Z6114,(R Z7342 u75 75)⟩,⟨Z1347,Z2988,(R Z6767 u75 75),(R Z7494 u105 105)⟩⟩,⟨⟨⟨Z478,(R (R Z7781 u99 99) u105 105),Z478,Z478⟩,Z1723,Z3505,(R (R Z7060 u75 75) u101 101)⟩,⟨Z920,Z2181,Z3861,Z7236⟩,⟨(R u118 Z1140 118),(R u112 Z2437 112),(R (R Z6266 u75 75) u105 105),(R (R Z7380 u75 75) u105 105)⟩,⟨(R u32 Z1425 32),(R u116 Z3080 116),Z6816,(R (R Z7539 u101 101) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z7602 u99 99),Z263,Z263⟩,Z1507,(R u118 Z3193 118),(R Z6918 u75 75)⟩,⟨(R Z612 u75 75),(R (R Z1896 u5 5) u33 33),Z3642,(R (R Z7138 u99 99) u105 105)⟩,⟨Z992,(R u48 Z2253 48),(R (R u97 Z4660 97) u120 120),(R (R Z7298 u75 75) u99 99)⟩,⟨Z1195,(R u49 Z2591 49),Z6402,Z7422⟩⟩,⟨⟨⟨Z346,(R (R Z7660 u101 101) u105 105),Z346,Z346⟩,(R u96 Z1557 96),Z3322,Z6958⟩,⟨Z671,(R (R Z2025 u99 99) u101 101),Z3704,(R Z7187 u75 75)⟩,⟨(R u116 Z1035 116),Z2331,Z5249,(R (R Z7323 u75 75) u99 99)⟩,⟨Z1307,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6538 u98 98) u101 101),(R Z7460 u99 99)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7747 u98 98) u101 101),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1608 96),Z3434,Z7035⟩,⟨(R u48 (R u32 Z796 32) 48),(R u9 Z2096 9),Z3773,Z7214⟩,⟨Z1122,(R u112 Z2388 112),Z6186,(R (R Z7359 u75 75) u98 98)⟩,⟨Z1360,(R (R Z2997 u114 114) u121 121),(R (R Z6772 u75 75) u105 105),(R Z7503 u99 99)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z7800 u101 101) u105 105),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1770,Z3519,(R Z7067 u75 75)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z2187 u98 98) u105 105),Z3868,(R (R Z7257 u99 99) u101 101)⟩,⟨Z1159,(R u112 Z2475 112),(R Z6290 u75 75),(R Z7397 u75 75)⟩,⟨(R u96 Z1446 96),(R u116 Z3092 116),(R (R Z6841 u98 98) u105 105),(R Z7549 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7615 u105 105),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u89 Z1511 89),(R u119 Z3248 119),(R (R Z6923 u75 75) u99 99)⟩,⟨Z621,Z1929,Z3649,(R Z7157 u105 105)⟩,⟨Z1018,(R u112 Z2280 112),Z4751,(R Z7305 u75 75)⟩,⟨(R u32 Z1221 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6421 u105 105),Z7431⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7670 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1561 96),Z3337,Z6969⟩,⟨Z706,(R u48 Z2041 48),Z3719,(R Z7192 u98 98)⟩,⟨Z1051,(R Z2345 u101 101),Z5982,(R Z7330 u75 75)⟩,⟨(R u89 Z1336 89),(R u49 Z2901 49),(R Z6722 u99 99),(R Z7473 u105 105)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7767 u98 98),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u96 Z1646 96),Z3489,Z7050⟩,⟨(R u112 (R u96 Z822 96) 112),Z2136,Z3831,(R Z7219 u101 101)⟩,⟨(R u118 Z1128 118),(R u48 Z2403 48),(R Z6241 u75 75),(R (R (R Z7363 u75 75) u99 99) u105 105)⟩,⟨(R u89 Z1390 89),Z3021,Z6781,Z7510⟩⟩,⟨⟨⟨(R u9 Z513 9),(R Z7817 u101 101),(R u9 Z513 9),(R u9 Z513 9)⟩,(R (R Z1789 u3 3) u33 33),Z3536,Z7081⟩,⟨(R (R Z957 u3 3) u17 17),Z2201,Z3881,(R Z7264 u99 99)⟩,⟨Z1177,(R u112 Z2481 112),(R Z6315 u99 99),(R Z7402 u99 99)⟩,⟨(R u96 Z1456 96),Z3115,(R Z6866 u105 105),Z7565⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16614 ok16614)
