import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s42180 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3490065) (lf 548869) (lf 548869)) (node (lf 11879702701) (lf 981897974504865827) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815684) (lf 9372081016405773746266) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727060930667) (lf 137448081276936) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 936845490254913672) (lf 3424567) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 105015642841255) (lf 9372080980121890029592) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804051) (lf 141300398063630) (lf 14832804051) (lf 14832804051)) (node (lf 16175177937) (lf 1098969576328445966) (lf 16175177937) (lf 16175177937))) (node (node (lf 52231030431767) (lf 3359083) (lf 52231030431767) (lf 52231030431767)) (node (lf 8389107757) (lf 7895990176750040891422) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 882796797234806822) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 97318121824393) (lf 954842291477438480) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734143692805) (lf 8043618184630142189620) (lf 46734143692805) (lf 46734143692805)) (node (lf 729169) (lf 16509747233) (lf 729169) (lf 729169)) (node (lf 9445872513900345000124) (lf 129755660517446) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816619602099) (lf 1144052852273938499) (lf 102816619602099) (lf 102816619602099)) (node (lf 130856783569094) (lf 738678858701897736) (lf 130856783569094) (lf 130856783569094)) (node (lf 139104396091621) (lf 11006148620) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1252047977422454807) (lf 3293509) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1515577) (lf 9371657643955939688476) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 137449758998542) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 1126015363751493646) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319065) (lf 3178869) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 137453719216338) (lf 1157560355305472038) (lf 137453719216338) (lf 137453719216338)) (node (lf 69827243630683) (lf 9076689887159191650340) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1532077) (lf 819741998096760862) (lf 1532077) (lf 1532077)) (node (lf 1468220762757849154) (lf 9371909859828724056118) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777825) (lf 1157560360003092588) (lf 1777825) (lf 1777825)) (node (lf 140204310388959) (lf 130857722298476) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 42333143965709) (lf 3162407) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622771) (lf 7526983229984559317008) (lf 12416622771) (lf 12416622771)) (node (lf 16174948557) (lf 1125988426656464904) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574799) (lf 1126007667169984524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028833030774806) (lf 3359055) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 9371765730346996776988) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 90170758299674) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 9076680872263355498518) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9298140884738121613342) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 13154394180) (lf 14832804045) (lf 14832804045)) (node (lf 140204578857147) (lf 134151559610406) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 11879686309) (lf 981879282806915107) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614661) (lf 8855419042361449857082) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 945830694041518088) (lf 15906676933) (lf 15906676933)) (lf 3162371))) (node (node (node (lf 1187857) (lf 3408175) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 9372026932528314974224) (lf 65424767508519) (lf 65424767508519)) (node (lf 133055269994707) (lf 115459526115340) (lf 133055269994707) (lf 133055269994707)) (node (lf 140203773485231) (lf 891795194289242126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270064576834273307) (lf 3391835) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001394393267) (lf 8043744272225569259548) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385289) (lf 1157522971775352868) (lf 5973385289) (lf 5973385289)) (node (lf 1684415537855774774) (lf 13153894426) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12215189671) (lf 3473791) (lf 12215189671) (lf 12215189671)) (node (lf 1548473) (lf 8043618181331607306286) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 1157555959406379078) (lf 14967070935) (lf 14967070935)) (node (lf 68727732019261) (lf 137450899849266) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12819226791) (lf 1116992771199623222) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 9150548944137946316878) (lf 1679437) (lf 1679437)) (node (lf 131956697792680) (lf 7231925392399170682888) (lf 131956697792680) (lf 131956697792680)) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3227927) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 981902372551442467) (lf 11879686313) (lf 11879686313)) (node (lf 61028197523471) (lf 9372081032898448162936) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 90162369511436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670941) (lf 3391803) (lf 14295670941) (lf 14295670941)) (node (lf 135801968418983) (lf 6641539521041959993372) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 1318926) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846332147) (lf 11945787406) (lf 16846332147) (lf 16846332147))) (node (node (lf 104464343359638) (lf 3244397) (lf 104464343359638) (lf 104464343359638)) (node (lf 12685107357) (lf 8043591150937750011934) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 11140382753) (lf 67626341195859) (lf 67626341195859)) (node (lf 13872528070710259286072) (lf 9002758795676143108132) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 11342766217) (lf 1134986279256612880) (lf 11342766217) (lf 11342766217)) (node (lf 11953868503918561476612) (lf 8043618185729653817398) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 106390194915959185433296928) (lf 16778535034) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 69827243729007) (lf 137452242026566) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9740205152083657170948) (lf 3440925) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1089973376620331187) (lf 6862873421732043227152) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465169) (lf 1157532865501102088) (lf 5436465169) (lf 5436465169)) (node (lf 132507057627309) (lf 1125990074983677964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 8043555121041219354652) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 801729254424723478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675407239156768820) (lf 7305649325995941199894) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 417827) (lf 3162487) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 891810593559330866) (lf 6241869901) (lf 6241869901)) (node (lf 13946306041455445885018) (lf 130852890460196) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1925295) (lf 963857187447529502) (lf 1925295) (lf 1925295)) (node (lf 13826064583) (lf 9298239977124063477814) (lf 13826064583) (lf 13826064583)) (node (lf 876611) (lf 1157562559160598638) (lf 876611) (lf 876611)) (node (lf 9445881521099733975230) (lf 134156391448686) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9887652997286160605188) (lf 3309863) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 134702859460787) (lf 8043537100045640073232) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948497) (lf 141297310679052) (lf 16174948497) (lf 16174948497)) (node (lf 61030076637231) (lf 14093533196) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12416393367) (lf 3195219) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 7822257242551085383708) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 108862456250394) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298276040563618382004) (lf 9076689879462610255894) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125356406538405) (lf 3277179) (lf 125356406538405) (lf 125356406538405)) (node (lf 516145) (lf 9371765736944066543656) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1157554859760517188) (lf 14832738461) (lf 14832738461)) (node (lf 138005018534075) (lf 9224434977634488516646) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 15906349229) (lf 918829986596020270) (lf 15906349229) (lf 15906349229)) (node (lf 14027399367) (lf 9372026955618059157562) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 891787497707782152) (lf 15369543845) (lf 15369543845)) (lf 3227907))) (node (node (node (lf 26939175854089) (lf 3162419) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633258007) (lf 6862891440528599253016) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972369477) (lf 135250735710220) (lf 48933972369477) (lf 48933972369477)) (node (lf 1080995317913600174) (lf 213006) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 51129237069837) (lf 3408225) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845889723) (lf 9371927859933582409756) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 11006148641) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672215) (lf 1126007667169984538) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31338833174565) (lf 711647908310794256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1515697) (lf 7600959373956556062766) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 1157562556476244038) (lf 14967038159) (lf 14967038159)) (node (lf 114852675792889672658419772) (lf 9224480020227832070194) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1071961176731410598) (lf 918836583665786938) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132458639373) (lf 9371927887421373104206) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227)) (lf 3326217)))) (node (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 1080983764853276707) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929432590) (lf 141303082745889) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314407980) (lf 114700) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14228553884) (lf 3440961) (lf 14228553884) (lf 14228553884)) (node (lf 135802505322647) (lf 7526983236581629083676) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804037) (lf 141301337702414) (lf 14832804037) (lf 14832804037)) (node (lf 16577880275) (lf 1098987168514752526) (lf 16577880275) (lf 16577880275))) (node (node (lf 999903581619609750) (lf 3309935) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 16980091061) (lf 9371765731446508404766) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185298) (lf 945847192018108454) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445854497302812229816) (lf 97867541135396) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416524453) (lf 981868287690563608) (lf 12416524453) (lf 12416524453)) (node (lf 125358017413317) (lf 9298077847537477845046) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105567) (lf 1157555960211685458) (lf 2105567) (lf 2105567)) (node (lf 115457138711704186634616894) (lf 9224434995226674561094) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 92369178460297) (lf 3408159) (lf 92369178460297) (lf 92369178460297)) (node (lf 1482805) (lf 6198808649475800924176) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 945844441561317384) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167116) (lf 882803388063301644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117658348617879) (lf 3408201) (lf 117658348617879) (lf 117658348617879)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 17248206870) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 97866601611286) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88253503491431971867082756) (lf 3309943) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 8043708244528061857822) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1157540564901183538) (lf 6241820701) (lf 6241820701)) (node (lf 13946306040904549089338) (lf 9076870031144286797860) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 26941055082509) (lf 1116979577059827742) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 74767730311176) (lf 1990885) (lf 1990885)) (node (lf 1056895) (lf 137455329034356) (lf 1056895) (lf 1056895)))) (node (node (node (lf 25840603766799) (lf 3424553) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 8043618164838932889616) (lf 12416622757) (lf 12416622757)) (node (lf 1522263958689046594) (lf 91270269943820) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 13503584176538449985582) (lf 16509747212) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14563877001) (lf 3342675) (lf 14563877001) (lf 14563877001)) (node (lf 67624059232283) (lf 9150422815860589019164) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571222) (lf 1056794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 134150485868566) (lf 2023543) (lf 2023543))) (node (node (lf 10846928735012546469922) (lf 3416479) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1056825) (lf 9371765739143089799212) (lf 1056825) (lf 1056825)) (node (lf 6376087631) (lf 13288128545) (lf 6376087631) (lf 6376087631)) (node (lf 9372081034555501002938) (lf 7748515314347014651954) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 34637770711055) (lf 1080959575597105187) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399365) (lf 9372081006510169096264) (lf 14027399365) (lf 14027399365)) (node (lf 16711983273) (lf 882780298318921736) (lf 16711983273) (lf 16711983273)) (lf 3293443))) (node (node (node (lf 82209907429036952849072140) (lf 3309875) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 7895918115857467949080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200349672429731908) (lf 90170758299662) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 62129856946257) (lf 11006148622) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120958896832669) (lf 3514795) (lf 120958896832669) (lf 120958896832669)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 945846092506480676) (lf 16711885015) (lf 16711885015)) (node (lf 140204310421687) (lf 15838576666) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 89462576903014139050622984) (lf 783705503086960656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 2105521) (lf 9150512897748741242926) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 17248911468) (lf 14966972575) (lf 14966972575)) (node (lf 139105067245805) (lf 130855037943876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3288719377) (lf 1144024264971190339) (lf 3288719377) (lf 3288719377)) (node (lf 12249124504285802504204) (lf 9372081009808703979598) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1630370142700273771) (lf 108860778528776) (lf 1630370142700273771) (lf 1630370142700273771)) (lf 3211535)))) (node (node (node (node (lf 40134925950981) (lf 3490073) (lf 40134925950981) (lf 40134925950981)) (node (lf 11289668611578937106466) (lf 1135039055815114787) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 122059751022790) (lf 88519812939784) (lf 122059751022790) (lf 122059751022790)) (node (lf 132507057873069) (lf 107756703137804) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 8043492070646436053020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 134151224066062) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 16375513102) (lf 16309182643) (lf 16309182643))) (node (node (lf 270361) (lf 3457393) (lf 270361) (lf 270361)) (node (lf 9298010295745849426076) (lf 7822257243650597011486) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967399051474) (lf 1071947981584711718) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 69827377979451) (lf 9224254832549881741348) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6789194545579406164104) (lf 981870486713819164) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 9371873831031705026614) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 1126015366369067090) (lf 2105565) (lf 2105565)) (node (lf 140204578889919) (lf 130855977467986) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 900812294652559497) (lf 3227941) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363716799950966136882) (lf 6198817656675055681552) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 1098966828892192776) (lf 14027448521) (lf 14027448521)) (node (lf 9298226494919463764140) (lf 891820483057057804) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 3391821) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 8043591149838238384156) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 1157559254720086038) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641205941) (lf 107762206408726) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773132750418740527108) (lf 3424633) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 8043735266125826129950) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1157560356110778418) (lf 14832853205) (lf 14832853205)) (node (lf 139105067229403) (lf 9076689888258703278118) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 59927477723149) (lf 1144001175226966046) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933166948361) (lf 9298086856935755857978) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 801715503818178568) (lf 2007269) (lf 2007269)) (node (lf 2105599) (lf 9076897093423981297774) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1215997190170869775) (lf 3375405) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16443154597) (lf 9298077826646756917264) (lf 16443154597) (lf 16443154597)) (node (lf 133605092925651) (lf 108862456250380) (lf 133605092925651) (lf 133605092925651)) (node (lf 140203907735759) (lf 1098993765584617484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949019) (lf 8043699236229295472668) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401685) (lf 141304022384666) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 11006148634) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100617059377319) (lf 3539325) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 9372026947921477763116) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 945864784204152902) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 129754318340146) (lf 2072701) (lf 2072701))) (node (node (lf 11142328850567662002190) (lf 837769590745808950) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13490495625) (lf 9372026965513663807564) (lf 13490495625) (lf 13490495625)) (node (lf 16174882985) (lf 90169080578056) (lf 16174882985) (lf 16174882985)) (lf 3416479))) (node (node (node (lf 96767761850504) (lf 3424565) (lf 96767761850504) (lf 96767761850504)) (node (lf 101717107957911) (lf 9371765728147973521432) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771155) (lf 141298384551950) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194349) (lf 1125990074983677966) (lf 16175194349) (lf 16175194349))) (node (node (lf 52228882915351) (lf 3228003) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094074925) (lf 8043555122140730982430) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 1157560355171254308) (lf 14564368537) (lf 14564368537)) (node (lf 1144050661371822262) (lf 16778215450) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 97318121824421) (lf 900799095143686160) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 9371927869829187059758) (lf 581699) (lf 581699)) (node (lf 778329) (lf 16375513121) (lf 778329) (lf 778329)) (node (lf 139104664527069) (lf 8707809066472044118084) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7583703085) (lf 1135019264605519939) (lf 7583703085) (lf 7583703085)) (node (lf 120960239378628) (lf 9372026971011221946454) (lf 120960239378628) (lf 120960239378628)) (node (lf 16846282987) (lf 129751499767816) (lf 16846282987) (lf 16846282987)) (lf 3375377))))) (node (node (node (node (node (lf 141841429446660) (lf 3522833) (lf 141841429446660) (lf 141841429446660)) (node (lf 11879702697) (lf 1080977167783411747) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 8707809033486695284744) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147990681) (lf 3473719) (lf 12147990681) (lf 12147990681)) (node (lf 105015642841239) (lf 6198817663272125448220) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470319301) (lf 108862456250382) (lf 134704470319301) (lf 134704470319301)) (node (lf 16174948529) (lf 1107976775717404686) (lf 16174948529) (lf 16174948529))) (node (node (lf 86441664369572614550798358) (lf 3457387) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107741) (lf 8043564129339985739806) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 1157532867514368038) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528440393817) (lf 91270471270436) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11879653543) (lf 981863889644052496) (lf 11879653543) (lf 11879653543)) (node (lf 11953868503918762827842) (lf 9371864822732938641460) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1056857) (lf 16509837430) (lf 1056857) (lf 1056857)) (node (lf 9445872513899808129212) (lf 130855172161606) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9740061028098951421956) (lf 3293467) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 133602945179827) (lf 5756068777307456864272) (lf 133602945179827) (lf 133602945179827)) (node (lf 1712209) (lf 1157516372826439688) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 945846087204503564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1252047979033067543) (lf 3342661) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 141304022384654) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305913909) (lf 882787994900316182) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1319057) (lf 3277173) (lf 1319057) (lf 1319057)) (node (lf 4228309039) (lf 9297996769550045495326) (lf 4228309039) (lf 4228309039)) (node (lf 137453853434066) (lf 1125991177113255974) (lf 137453853434066) (lf 137453853434066)) (node (lf 69827243630651) (lf 9224263839749136498724) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 15772115117) (lf 837756396002107422) (lf 15772115117) (lf 15772115117)) (node (lf 118211393167559) (lf 9298140897932261146678) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1126029660020228204) (lf 2105553) (lf 2105553)) (node (lf 140204310388927) (lf 134156257230956) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 42334217707533) (lf 3211559) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025331) (lf 7895918111459421437968) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 1157562552315494408) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574767) (lf 13288128524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84628054252200188107210760) (lf 3457359) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 7379535384781250838556) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 90168610816026) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 9224254824853300346902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 98967590600869) (lf 3187075) (lf 98967590600869) (lf 98967590600869)) (node (lf 9371806279240076607646) (lf 9371927861033094037534) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 17248583748) (lf 16980353237) (lf 16980353237)) (node (lf 140204578791643) (lf 135251071254566) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 15906250925) (lf 1080958476085461027) (lf 15906250925) (lf 15906250925)) (node (lf 119310502125765) (lf 9150566947541339553850) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1107960283042775048) (lf 15906676901) (lf 15906676901)) (lf 3187075))) (node (node (node (lf 9346855575561) (lf 3440943) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 9372080975723843518480) (lf 34638307680295) (lf 34638307680295)) (node (lf 133055538430163) (lf 141301337702412) (lf 133055538430163) (lf 133055538430163)) (node (lf 140203773255855) (lf 10066509838) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1270064576834289691) (lf 3539291) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16845873339) (lf 8855419025868775440412) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 882795697723179044) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672243) (lf 945863679390810138) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12215238823) (lf 3506559) (lf 12215238823) (lf 12215238823)) (node (lf 1548465) (lf 8855274920576303972398) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 1157559257941311558) (lf 14967070927) (lf 14967070927)) (node (lf 68727329366109) (lf 8707809056576439468082) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 16040452263) (lf 1135007169977540662) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162629) (lf 9371909873022863589454) (lf 59928820162629) (lf 59928820162629)) (node (lf 136354744303784) (lf 97865662087176) (lf 136354744303784) (lf 136354744303784)) (lf 3178761)))) (node (node (node (node (lf 2483134469) (lf 3277079) (lf 2483134469) (lf 2483134469)) (node (lf 11879686289) (lf 1117010363385823299) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330831) (lf 10805583884) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930605) (lf 91262015356940) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12080873624) (lf 3350935) (lf 12080873624) (lf 12080873624)) (node (lf 135801968418967) (lf 6715326497336932417564) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368581) (lf 1056782) (lf 14564368581) (lf 14564368581)) (node (lf 16443662547) (lf 13153894414) (lf 16443662547) (lf 16443662547))) (node (node (lf 122056529404054) (lf 3211631) (lf 122056529404054) (lf 122056529404054)) (node (lf 16980091067) (lf 6863008537417445982238) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905947) (lf 11141390374) (lf 52232909905947) (lf 52232909905947)) (node (lf 13872528070710125068344) (lf 9076545771971115532324) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 97318121808009) (lf 1143993478645309456) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 9297996782744185028662) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 16778272890) (lf 1827037) (lf 1827037)) (node (lf 69827243728991) (lf 9002956972751445442630) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 92919001391241) (lf 3473693) (lf 92919001391241) (lf 92919001391241)) (node (lf 133053122248883) (lf 7895891089861657165840) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436448841) (lf 891801246032773128) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 882796790993436684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782161559) (lf 3260743) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 9297933718055750565916) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 1157522970835828758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675405039931916340) (lf 90170020102166) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1351717) (lf 3211639) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8043681222930297585694) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 1157533967831318578) (lf 8389369947) (lf 8389369947)) (node (lf 13946306041455445884986) (lf 134151425392676) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1925307) (lf 981871586225446942) (lf 1925307) (lf 1925307)) (node (lf 14362935495) (lf 9372026953419035902006) (lf 14362935495) (lf 14362935495)) (node (lf 876579) (lf 1157560360539963508) (lf 876579) (lf 876579)) (node (lf 9445881521099197104318) (lf 135255903092846) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9887797112474236461060) (lf 3326247) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12148170917) (lf 7379481334988652527632) (lf 12148170917) (lf 12148170917)) (node (lf 1728595) (lf 10804740108) (lf 1728595) (lf 1728595)) (node (lf 69826438094895) (lf 15838576652) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14563877015) (lf 3227987) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 7896044218846057807900) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 141300532297754) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150688575524852891828) (lf 115458787917846) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125356406571173) (lf 3342715) (lf 125356406571173) (lf 125356406571173)) (node (lf 499769) (lf 8043618178033072422952) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 1157559257807093828) (lf 16980353181) (lf 16980353181)) (node (lf 138004481663163) (lf 9224443984833743274022) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1062952877965025444) (lf 927837185984806947) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081637) (lf 9126920200) (lf 16712081637) (lf 16712081637)) (lf 3252619))) (node (node (node (lf 44531361898505) (lf 3195187) (lf 44531361898505) (lf 44531361898505)) (node (lf 65425170161703) (lf 8043483061248158040088) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995625029) (lf 141297310679054) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144046262788145326) (lf 747687700647411726) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10478164998020239958042) (lf 3440993) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16845856947) (lf 9372026939125384740892) (lf 16845856947) (lf 16845856947)) (node (lf 8120901657) (lf 11007172644) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672183) (lf 13288128538) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 22542605918217) (lf 711647910458277904) (lf 22542605918217) (lf 22542605918217)) (node (lf 1515681) (lf 9371864819434403758126) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 14094180434) (lf 17114587351) (lf 17114587351)) (node (lf 114852675792889672658288700) (lf 108864805060676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1450033) (lf 981886979388424227) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 9298239990318203011150) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 7748515291257270468616) (lf 7449976939) (lf 7449976939)) (lf 3178765)))) (node (node (node (node (lf 13745036271621) (lf 3408153) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686353) (lf 1117012562409111587) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967751) (lf 141303619682337) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845393964) (lf 801723200399654924) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 116560313417880) (lf 3473729) (lf 116560313417880) (lf 116560313417880)) (node (lf 135801968320663) (lf 7600770212876601507868) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482325) (lf 129753177489422) (lf 16443482325) (lf 16443482325)) (node (lf 16577880243) (lf 14093533198) (lf 16577880243) (lf 16577880243))) (node (node (lf 1318945) (lf 3375473) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 7379535385880762466334) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770185242) (lf 1062940782329954342) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2056315) (lf 9076599815166644076580) (lf 2056315) (lf 2056315))) (node (node (lf 11342749833) (lf 1143997876692082712) (lf 11342749833) (lf 11342749833)) (node (lf 125358554284229) (lf 9371864823832450269238) (lf 125358554284229) (lf 125358554284229)) (node (lf 1826977) (lf 1157559258746617938) (lf 1826977) (lf 1826977)) (node (lf 115457138711704186097745982) (lf 9224444002425929318470) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 109961364504713) (lf 3490079) (lf 109961364504713) (lf 109961364504713)) (node (lf 64324987412517) (lf 6862891436130552741904) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1157540562082611208) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007368016167084) (lf 891810587452260364) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419859607) (lf 3424585) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639529) (lf 8855220867485170778140) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1157540563022135318) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 8707664925995200561174) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10773132750418941878306) (lf 3342711) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12819325087) (lf 8855364983772758523934) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1157554858552557618) (lf 8389369933) (lf 8389369933)) (node (lf 140204713140467) (lf 97867675353126) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 33538124849165) (lf 1134993975837745182) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933166964805) (lf 8043699252721969889338) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990891) (lf 74768535617544) (lf 1990891) (lf 1990891)) (node (lf 1056893) (lf 137455463252086) (lf 1056893) (lf 1056893)))) (node (node (node (lf 43432789811215) (lf 3457321) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 7600959357463881646096) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157712302146) (lf 97867339808780) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140203907735787) (lf 16778215436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576115739) (lf 9297996768450533867548) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 2105370) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827109511255) (lf 135249997512726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1324083581899038754) (lf 3441021) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1056817) (lf 8043618180232095678508) (lf 1056817) (lf 1056817)) (node (lf 8523604059) (lf 13288874054) (lf 8523604059) (lf 8523604059)) (node (lf 9372081034554964132026) (lf 108863597101106) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 61026049777679) (lf 1144009971319816227) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 9371900864724097204300) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369576617) (lf 9127018504) (lf 15369576617) (lf 15369576617)) (lf 3318163))) (node (node (node (lf 82209907429036952849072136) (lf 3326259) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 8043492068447412797464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262711230546) (lf 141298250317838) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 111225898279995991998988336) (lf 945846087204503566) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1302559) (lf 3539297) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 1157540563961659428) (lf 14564384921) (lf 14564384921)) (node (lf 135805995245751) (lf 15972810778) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10920724719606218145828) (lf 783705504496336912) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 2105505) (lf 9298086850338686091310) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 15972810785) (lf 17114587295) (lf 17114587295)) (node (lf 139105067245757) (lf 134153572876356) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7583703087) (lf 981896874993221667) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 9372026969911710318676) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 9076689871766028861448) (lf 16040960235) (lf 16040960235)) (lf 3244303)))) (node (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 1378131176279400482) (lf 1144046255204073507) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 130855844044998) (lf 141296371073032) (lf 130855844044998) (lf 130855844044998)) (node (lf 139104127639757) (lf 213004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 3178821) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8855148809891132719132) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587207) (lf 141303619682318) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 16509747214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 7896044219945569435678) (lf 4228341815) (lf 4228341815)) (node (lf 122060556427474) (lf 1098969579348983846) (lf 122060556427474) (lf 122060556427474)) (node (lf 68727732002907) (lf 108862657576996) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 12550791341) (lf 981870486714081308) (lf 12550791341) (lf 12550791341)) (node (lf 12027664488512367419458) (lf 7896161326730020814902) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810593) (lf 1157562557281550418) (lf 1810593) (lf 1810593)) (node (lf 140204578824415) (lf 134154512400466) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 15944059559941) (lf 3260709) (lf 15944059559941) (lf 15944059559941)) (node (lf 11363716797751741530148) (lf 6346391609265000529936) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948559) (lf 1157559253780561928) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007367613317292) (lf 13153894412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759301641) (lf 3440973) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 6863008536317934354460) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 1157560354231730198) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641074869) (lf 7748515298953851863062) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 8043744273325080887326) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1157533969039278148) (lf 14832853197) (lf 14832853197)) (node (lf 139105067229371) (lf 115459861659686) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 11068316686594672459788) (lf 981877083783626787) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12101460473106039095364) (lf 9371873833230728282170) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876165) (lf 882780298318807048) (lf 1876165) (lf 1876165)) (lf 2105597))) (node (node (node (lf 1216014782356914191) (lf 3391789) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 9002857885867424759972) (lf 9371864802941729341456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605361361107) (lf 141300532297740) (lf 133605361361107) (lf 133605361361107)) (node (lf 140203907735727) (lf 1126015363751493644) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738740763) (lf 3424599) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 9371864809538799108124) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401673) (lf 747687700647411745) (lf 5973401673) (lf 5973401673)) (node (lf 1684415537923154006) (lf 1125990074983677978) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 100067236446375) (lf 3359103) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564849) (lf 9372080991117006307372) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 1157540566243360838) (lf 8523604047) (lf 8523604047)) (node (lf 68727732084845) (lf 130853829984306) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11879702695) (lf 954863182198366262) (lf 11879702695) (lf 11879702695)) (node (lf 14027399305) (lf 9372062994310682837068) (lf 14027399305) (lf 14027399305)) (node (lf 16711753897) (lf 9076536749378697986056) (lf 16711753897) (lf 16711753897)) (lf 3449251))) (node (node (node (lf 114359947894920) (lf 3473717) (lf 114359947894920) (lf 114359947894920)) (node (lf 135802102669491) (lf 8043618169236979400728) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368595) (lf 97867339808782) (lf 14564368595) (lf 14564368595)) (node (lf 132507192107217) (lf 11140382734) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 34636696870927) (lf 3260771) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074909) (lf 6862972508620426952734) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 1125990077601628196) (lf 16711885001) (lf 16711885001)) (node (lf 1117028513516011702) (lf 1062964968028782618) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 101716168335525) (lf 918813493921603600) (lf 101716168335525) (lf 101716168335525)) (node (lf 680003) (lf 9372026949020989390894) (lf 680003) (lf 680003)) (node (lf 778321) (lf 16375881844) (lf 778321) (lf 778321)) (node (lf 139104664527037) (lf 9076743947946906239044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3288670225) (lf 1144026463994478627) (lf 3288670225) (lf 3288670225)) (node (lf 129756332400836) (lf 9372081014206750490710) (lf 129756332400836) (lf 129756332400836)) (node (lf 1958123) (lf 130851011411976) (lf 1958123) (lf 1958123)) (lf 3408145))))) (node (node (node (node (node (lf 872488965) (lf 3162391) (lf 872488965) (lf 872488965)) (node (lf 11879702673) (lf 1144027563506122787) (lf 11879702673) (lf 11879702673)) (node (lf 44535523106831) (lf 9372063014101892137072) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478765) (lf 9076861008551869251592) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295474329) (lf 3522871) (lf 14295474329) (lf 14295474329)) (node (lf 135802505322675) (lf 6346391615862070296604) (lf 135802505322675) (lf 135802505322675)) (node (lf 14295916741) (lf 141300532297742) (lf 14295916741) (lf 14295916741)) (node (lf 9445818464107209818288) (lf 1125991174495322126) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 86441664369572614550765582) (lf 3506539) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 6862999530218191224862) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278171) (lf 891803996489564198) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440393785) (lf 8707610890496253411364) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101716168335497) (lf 981863889644314640) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953832472922519257092) (lf 9372026952319524274228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 729121) (lf 17248993398) (lf 729121) (lf 729121)) (node (lf 9445872510601273245884) (lf 134153707094086) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9740205143287027277828) (lf 3326235) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133603213631667) (lf 5829855753602429288464) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465225) (lf 801729253485199368) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091597) (lf 1071946878649925644) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047979033116695) (lf 3162439) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655849) (lf 8043537106642709839900) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 738672810918182934) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329169461) (lf 10066542614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 303139) (lf 3309941) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 9371783745845017919518) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1157562554328760358) (lf 1810525) (lf 1810525)) (node (lf 69827243499579) (lf 115459727441956) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1925293) (lf 837756396606275614) (lf 1925293) (lf 1925293)) (node (lf 117661570236615) (lf 9371927874227233570870) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 1157562559026380908) (lf 1712289) (lf 1712289)) (node (lf 9445881521099734106334) (lf 135255768875116) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 24740957888517) (lf 3227943) (lf 24740957888517) (lf 24740957888517)) (node (lf 103915996995749) (lf 8043492064049366286352) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 10804641804) (lf 16174948553) (lf 16174948553)) (node (lf 62129856700463) (lf 1107994367903711244) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573028833030774792) (lf 3490127) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 7527109337371195686940) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 91270269943834) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618513108) (lf 108861718052886) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026919682631073957) (lf 3219847) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 516157) (lf 9372026940224896368670) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 945863684692525124) (lf 14832803997) (lf 14832803997)) (node (lf 140204578791611) (lf 137450094542886) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 12684992677) (lf 1135001672419213347) (lf 12684992677) (lf 12684992677)) (node (lf 13490512069) (lf 9298140900131284402234) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 1125974681820692488) (lf 16443547845) (lf 16443547845)) (lf 3195139))) (node (node (node (lf 26939175854093) (lf 3457327) (lf 26939175854093) (lf 26939175854093)) (node (lf 30239992635415) (lf 5829873772398985314328) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 141303082745868) (lf 133055538446547) (lf 133055538446547)) (node (lf 1144046262788374734) (lf 90162369609742) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 12819325107) (lf 9150566931048665137180) (lf 12819325107) (lf 12819325107)) (node (lf 5973385241) (lf 891802896977936420) (lf 5973385241) (lf 5973385241)) (node (lf 136905775538391) (lf 1071964470836232218) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1384489) (lf 3539327) (lf 1384489) (lf 1384489)) (node (lf 1548449) (lf 9297996778346138517550) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 1107994370789785670) (lf 17114587355) (lf 17114587355)) (node (lf 68727329366077) (lf 9224317890641246437426) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 16040583343) (lf 1144014369366392867) (lf 16040583343) (lf 16040583343)) (node (lf 44535388872717) (lf 8855419053356566134862) (lf 44535388872717) (lf 44535388872717)) (node (lf 136355549610152) (lf 8707664918298619166728) (lf 136355549610152) (lf 136355549610152)) (lf 3211529)))) (node (node (node (node (lf 4630618117) (lf 3293463) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 1144031961552699427) (lf 16174686381) (lf 16174686381)) (node (lf 12322920488879407095878) (lf 10805583886) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 62129722466349) (lf 107756703039500) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14228357272) (lf 3375425) (lf 14228357272) (lf 14228357272)) (node (lf 105015642742935) (lf 6862900449926877265948) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443449557) (lf 2105358) (lf 16443449557) (lf 16443449557)) (node (lf 16443662515) (lf 945863679390810126) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581619609750) (lf 3244399) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12685058221) (lf 7896026205547059920926) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 11141128230) (lf 67626341195803) (lf 67626341195803)) (node (lf 16712130805) (lf 9224119724561060380708) (lf 16712130805) (lf 16712130805))) (node (node (lf 11879653541) (lf 1143993478645571600) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 9371783759039157452854) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 17249026170) (lf 1827033) (lf 1827033)) (node (lf 69826975227999) (lf 9076743949046417866822) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 110512261177481) (lf 110512261177481)) (node (lf 133053390684339) (lf 8043465042451602014224) (lf 133053390684339) (lf 133053390684339)) (node (lf 7583965261) (lf 1157533965012746248) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590573) (lf 11140382732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 3293511) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 6715398554930970476572) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 1157533965952270358) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407238955171892) (lf 8781388851895389683734) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 8043699237328807100446) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 11946696754) (lf 6241869853) (lf 6241869853)) (node (lf 13946306041455445753914) (lf 135250937036836) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 128655344124076) (lf 981871586225709086) (lf 128655344124076) (lf 128655344124076)) (node (lf 14362984647) (lf 9372062982216054931510) (lf 14362984647) (lf 14362984647)) (node (lf 194620672196642) (lf 1126035157578367094) (lf 194620672196642) (lf 194620672196642)) (node (lf 9445881518900173848766) (lf 137454926381166) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9887797121270329483268) (lf 3375401) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702322573477) (lf 7896026197850478526480) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033618231379) (lf 90170758299660) (lf 50033618231379) (lf 50033618231379)) (node (lf 13503521126143666798638) (lf 15972810764) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 119307280507017) (lf 3277139) (lf 119307280507017) (lf 119307280507017)) (node (lf 33539064487963) (lf 8043618171436002656284) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571270) (lf 270362) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 129752439291926) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368103) (lf 3375485) (lf 1368103) (lf 1368103)) (node (lf 499761) (lf 9372026945722454507560) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 1157560357318737988) (lf 1826911) (lf 1826911)) (node (lf 9372081034555501134042) (lf 9224480013630762303526) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1433647) (lf 963865983540641827) (lf 1433647) (lf 1433647)) (node (lf 14564270279) (lf 9371873840927309676616) (lf 14564270279) (lf 14564270279)) (node (lf 16175112393) (lf 82472499068936) (lf 16175112393) (lf 16175112393)) (lf 3260675))) (node (node (node (lf 26939175837705) (lf 3227955) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633159703) (lf 6198817661073102192664) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 10804740110) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144045712696787118) (lf 882795691481792526) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10478164998020239958028) (lf 3473761) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1126004373065261234) (lf 9372080982320913285148) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384981) (lf 11006910500) (lf 14564384981) (lf 14564384981)) (node (lf 136905775308983) (lf 1071965570347876378) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26940786663433) (lf 756683906732064784) (lf 26940786663433) (lf 26940786663433)) (node (lf 2105529) (lf 7896134300734210031662) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 17248698450) (lf 14967038111) (lf 14967038111)) (node (lf 114852675792889672121417788) (lf 115461874925636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288719405) (lf 981886979388497978) (lf 3288719405) (lf 3288719405)) (node (lf 59929625468941) (lf 9298276019115222040654) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255283307) (lf 9076680864566774104072) (lf 8255283307) (lf 8255283307)) (lf 3244301)))) (node (node (node (node (lf 40133315338245) (lf 3424537) (lf 40133315338245) (lf 40133315338245)) (node (lf 1466419) (lf 1135026961187029027) (lf 1466419) (lf 1466419)) (node (lf 131406606491847) (lf 134151224172660) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104396091627) (lf 10066509836) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3506497) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7822131141761518780444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416773) (lf 141303082745870) (lf 16443416773) (lf 16443416773)) (node (lf 16846315731) (lf 15838576654) (lf 16846315731) (lf 16846315731))) (node (node (lf 270367) (lf 3408241) (lf 270367) (lf 270367)) (node (lf 16980091053) (lf 7527109338470707314718) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 1157554857747251238) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979499) (lf 107763145932836) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 11879653513) (lf 711654507528044572) (lf 11879653513) (lf 11879653513)) (node (lf 125358554316997) (lf 7896134305132256542774) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810649) (lf 1108000967859552338) (lf 1810649) (lf 1810649)) (node (lf 115457138711701987074490430) (lf 9076897071433748742214) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 109962438246537) (lf 3178789) (lf 109962438246537) (lf 109962438246537)) (node (lf 64325524299813) (lf 8043483056850111528976) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 1157554855733985288) (lf 7583965201) (lf 7583965201)) (node (lf 8855504637150434525356) (lf 11945787404) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117659959230615) (lf 3457353) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 9371729701549977747484) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 1062938032812687382) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028053) (lf 9002812831175090257942) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773096719422698307588) (lf 3375481) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17114325179) (lf 9298086841542593069086) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1157559256599134258) (lf 6241755165) (lf 6241755165)) (node (lf 140204713140459) (lf 107763280150566) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 59927477723173) (lf 1134993975838007326) (lf 59927477723173) (lf 59927477723173)) (node (lf 40136939708425) (lf 9371864826031473524794) (lf 40136939708425) (lf 40136939708425)) (node (lf 16242262244) (lf 738665108095467528) (lf 16242262244) (lf 16242262244)) (node (lf 1056889) (lf 9076861049233799479378) (lf 1056889) (lf 1056889)))) (node (node (node (lf 43433863553039) (lf 3506473) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 7896107262643771342864) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157846519874) (lf 141299189956620) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507192090831) (lf 1062964968028782604) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 32437673631771) (lf 3424597) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450035) (lf 9371783744745506291740) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061472918) (lf 141303082745882) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511223) (lf 137449020801046) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1324087979945549858) (lf 3473789) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 96718788214909369626001440) (lf 9371864818334892130348) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 13288611910) (lf 6376087583) (lf 6376087583)) (node (lf 9298289549712696230074) (lf 8781541989675883348018) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11142112670088899641358) (lf 819754092724666420) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14564270277) (lf 9371909871923351961676) (lf 14564270277) (lf 14564270277)) (node (lf 16712081609) (lf 6567779555349635563528) (lf 16712081609) (lf 16712081609)) (lf 3326211))) (node (node (node (lf 82209907429036952849055752) (lf 3375413) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730988573316399126) (lf 6862945483724127797272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262711230532) (lf 91270269943822) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13577380161132323012656) (lf 1071946878649925646) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 17044242358287) (lf 3162467) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124061) (lf 7527046288075924013086) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 1157554857613033508) (lf 14564368585) (lf 14564368585)) (node (lf 140204310192311) (lf 16375513114) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10920724719606218145800) (lf 819734301515366416) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445588753034933305504) (lf 9371873826633658515502) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9371950412022486253726) (lf 15973228654) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 135253084520516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3288703017) (lf 1080976068271767587) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 9372081013107238862932) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 9224263824355973709832) (lf 16846266603) (lf 16846266603)) (lf 3260687)))) (node (node (node (node (lf 40133852274697) (lf 3195163) (lf 40133852274697) (lf 40133852274697)) (node (lf 1378133375302656034) (lf 1144050653250650179) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 130856783577295) (lf 725162012505718792) (lf 130856783577295) (lf 130856783577295)) (node (lf 139104127639725) (lf 747687700647411724) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 3195205) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9150296715071022415900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 135250735710222) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 16778215438) (lf 2007157) (lf 2007157))) (node (node (lf 1319071) (lf 3506545) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 8043618172535514284062) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 1157559255793827878) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732002875) (lf 7748524313849688014884) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1433773) (lf 1134992876326117404) (lf 1433773) (lf 1433773)) (node (lf 1468216364308684866) (lf 9371900852629469298742) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1777873) (lf 1099008062255956076) (lf 1777873) (lf 1777873)) (node (lf 140204578824383) (lf 135254024044626) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 24740152582149) (lf 3309861) (lf 24740152582149) (lf 24740152582149)) (node (lf 11363716799950966136868) (lf 6862900443329807499280) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 1107974028146950152) (lf 14027448465) (lf 14027448465)) (node (lf 1957999) (lf 945863679390810124) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 3457357) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622839) (lf 7896026204447548293148) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 1125988427595989014) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664461525) (lf 8707745990788493377558) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 8855419026968287068190) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 13153894433) (lf 16980353243) (lf 16980353243)) (node (lf 139105067163867) (lf 129753513033766) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 11068532865974057410596) (lf 1134999473396146216) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12101460473106039095304) (lf 8043735281518988918842) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1876133) (lf 891787497707765768) (lf 1876133) (lf 1876133)) (lf 2105593))) (node (node (node (lf 1216014783430656015) (lf 3522861) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1499191) (lf 8855364976076177129488) (lf 1499191) (lf 1499191)) (node (lf 1089990970954121427) (lf 1318924) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 132507191861423) (lf 738672804676943886) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1270046982769180699) (lf 3539287) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 11585104751533025091634) (lf 8043708243428550230044) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901719) (lf 747687708901818404) (lf 8120901719) (lf 8120901719)) (node (lf 1684415537923153974) (lf 11140382746) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100067236446375) (lf 3383707) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564833) (lf 7600869301964008489006) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 1062958374515998790) (lf 6375989279) (lf 6375989279)) (node (lf 68727732084829) (lf 134152364916786) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 16040468655) (lf 981884780365135907) (lf 16040468655) (lf 16040468655)) (node (lf 14564270217) (lf 9372081008709192351820) (lf 14564270217) (lf 14564270217)) (node (lf 136355549839560) (lf 7231871349203642138632) (lf 136355549839560) (lf 136355549839560)) (lf 3482023))) (node (node (node (lf 114361021759633) (lf 3359031) (lf 114361021759633) (lf 114361021759633)) (node (lf 101717107859607) (lf 7896134288639582126104) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785989) (lf 141299189956622) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175194321) (lf 1062940778772611086) (lf 16175194321) (lf 16175194321))) (node (node (lf 52228882915343) (lf 3309923) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107765) (lf 7379481342685233922078) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 1157562554194542628) (lf 14564270233) (lf 14564270233)) (node (lf 1144050661371592886) (lf 1126015363751493658) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 92919941079177) (lf 927820693310300176) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 16375619700) (lf 761945) (lf 761945)) (node (lf 9445872513900345131228) (lf 9224317900536851087428) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7583703081) (lf 1144026463994478659) (lf 7583703081) (lf 7583703081)) (node (lf 129757137731789) (lf 9372026973210245202010) (lf 129757137731789) (lf 129757137731789)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427)) (lf 3440913))))) (node (node (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 1144030862041055299) (lf 16174686383) (lf 16174686383)) (node (lf 52232104501263) (lf 9372081028500401651824) (lf 52232104501263) (lf 52232104501263)) (node (lf 59930564993069) (lf 9224479997138087886856) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14295670937) (lf 3359035) (lf 14295670937) (lf 14295670937)) (node (lf 100617327796375) (lf 6420178592157042720796) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443416787) (lf 270350) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 891810587452260366) (lf 16577896691) (lf 16577896691))) (node (node (lf 122608365592727) (lf 3178861) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685107373) (lf 7600869293167915466782) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978075) (lf 1157533967026012198) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445950812216) (lf 8781397866791225835556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416524455) (lf 1134986279256350736) (lf 12416524455) (lf 12416524455)) (node (lf 11953868501719538221060) (lf 9372080995515052818484) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1056849) (lf 16778215457) (lf 1056849) (lf 1056849)) (node (lf 2089087) (lf 135253218738246) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205152083120300036) (lf 3391773) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 102266796671155) (lf 6198790635077291409424) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965263) (lf 882794046778015752) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 1107975676205760524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 6862963500321660567580) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 747686058896179222) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675407239156768852) (lf 6125057705276382412822) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 319523) (lf 3342709) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 7600959365160463040542) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 1157532868319674418) (lf 6241869909) (lf 6241869909)) (node (lf 67627146502203) (lf 129753378816036) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1532079) (lf 927828389891694622) (lf 1532079) (lf 1532079)) (node (lf 117661570236615) (lf 9150666024534118629430) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445732885817342951584) (lf 1157560360137310318) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 9445881521099734106302) (lf 137454792163436) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 42334217805837) (lf 3260711) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058227) (lf 6862945479326081286160) (lf 12685058227) (lf 12685058227)) (node (lf 14027399313) (lf 17247092748) (lf 14027399313) (lf 14027399313)) (node (lf 69826438324303) (lf 1126008766681628684) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893321) (lf 3162451) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 7600896313666168111132) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 141299189956634) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040563618513076) (lf 7748524306153106620438) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125355869667493) (lf 3244411) (lf 125355869667493) (lf 125355869667493)) (node (lf 516153) (lf 9372080983420424912926) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 1157540566109143108) (lf 16980353229) (lf 16980353229)) (node (lf 140204578660539) (lf 8781713119864653971494) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 15906218149) (lf 1144008871808360492) (lf 15906218149) (lf 15906218149)) (node (lf 110514274869385) (lf 9371927876426256826426) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 882780298318823432) (lf 16443547813) (lf 16443547813)) (lf 3219847))) (node (node (node (lf 44531361898509) (lf 3506479) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 6198808653873847435288) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 141303619682316) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 91262015455246) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 33537051025421) (lf 3375457) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610995) (lf 9298140883638609985564) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901705) (lf 1157533966891794468) (lf 8120901705) (lf 8120901705)) (node (lf 136905775538359) (lf 1107993268392067098) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 26940786663461) (lf 684626312694005776) (lf 26940786663461) (lf 26940786663461)) (node (lf 2105533) (lf 9371783754641110941742) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 1157560357452955718) (lf 14967070879) (lf 14967070879)) (node (lf 114852675792889672658419804) (lf 9076861031641613434930) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 131404458746023) (lf 1144014369366499382) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468997) (lf 9298140911126400680014) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664285675688) (lf 9224173752363426136072) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293449)))) (node (node (node (node (lf 4630814725) (lf 3326231) (lf 4630814725) (lf 4630814725)) (node (lf 11879653521) (lf 1144031961552699459) (lf 11879653521) (lf 11879653521)) (node (lf 12322920488879407095822) (lf 141301337702433) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68726792233005) (lf 108856348885004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14228553880) (lf 3408193) (lf 14228553880) (lf 14228553880)) (node (lf 135802505322663) (lf 7379409283991684235292) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 115459526115342) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846348531) (lf 13288128526) (lf 16846348531) (lf 16846348531))) (node (node (lf 122058542678175) (lf 3285391) (lf 122058542678175) (lf 122058542678175)) (node (lf 12685058205) (lf 8043600158137004769310) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 17248337958) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 7231925407792333471780) (lf 16712130745) (lf 16712130745))) (node (node (lf 101716168319113) (lf 756688304778575896) (lf 101716168319113) (lf 101716168319113)) (node (lf 116561924391109) (lf 9371846809433940754486) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 1157554860700041298) (lf 1827025) (lf 1827025)) (node (lf 115457138711704186634747966) (lf 9076861042636729712710) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 110512261243017) (lf 3359007) (lf 110512261243017) (lf 110512261243017)) (node (lf 133053390700723) (lf 5829873768000938803216) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436448785) (lf 10805641224) (lf 5436448785) (lf 5436448785)) (node (lf 139104127393965) (lf 1107976775717404684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100066162573463) (lf 3342663) (lf 100066162573463) (lf 100066162573463)) (node (lf 8120639541) (lf 6862972507520915324956) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 10805755926) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576213) (lf 91269531746326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139809902597) (lf 3277175) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819325111) (lf 7896134291938117009438) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 17248436274) (lf 8389369941) (lf 8389369941)) (node (lf 13946297033705294348346) (lf 137449960325156) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1417261) (lf 1080950779503992862) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9372080996614564446262) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1157562559697469558) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 135256305746036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9887797121271134789636) (lf 3408169) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16443154611) (lf 9371765723749927010320) (lf 16443154611) (lf 16443154611)) (node (lf 12470404365078758056002) (lf 141298250317836) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13503584177088541343790) (lf 16375513100) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12416393353) (lf 3293523) (lf 12416393353) (lf 12416393353)) (node (lf 67624059232307) (lf 8855274910680699322396) (lf 67624059232307) (lf 67624059232307)) (node (lf 8191327264458147414166) (lf 1318938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040562678857908) (lf 130851950936086) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (node (lf 466993) (lf 9372080988917983051816) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1126007669787672644) (lf 6376087639) (lf 6376087639)) (node (lf 9372081034555501134010) (lf 107764085456946) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 26941189316623) (lf 981880382318559267) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 9372026963314640552008) (lf 13490512009) (lf 13490512009)) (node (lf 16711983305) (lf 8707538817509052563464) (lf 16711983305) (lf 16711983305)) (lf 3285391))) (node (node (node (lf 44533509398537) (lf 3277107) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 6862900447727854010392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 17247191054) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 891802890870751246) (lf 1974385) (lf 1974385))) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 6862945487022662680606) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 17248321572) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421719) (lf 14093533210) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31338833174537) (lf 774698305241579536) (lf 31338833174537) (lf 31338833174537)) (node (lf 1450145) (lf 8043708253324154880046) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 15839010924) (lf 17114587343) (lf 17114587343)) (node (lf 114852675792886373586534460) (lf 129755526299716) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3288719401) (lf 1135017065582231619) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285802504260) (lf 9372062995410194464846) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8255299691) (lf 9224254817156718952456) (lf 8255299691) (lf 8255299691)) (lf 3293453)))) (node (node (node (node (lf 40133852209157) (lf 3473689) (lf 40133852209157) (lf 40133852209157)) (node (lf 32439284441139) (lf 1144034160575987747) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065200838) (lf 137449759055994) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507057873101) (lf 945838390622994444) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 30238650343447) (lf 3522881) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 7895918118056491204636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 141303216979982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 15972810766) (lf 16846315699) (lf 16846315699))) (node (node (lf 270365) (lf 3441009) (lf 270365) (lf 270365)) (node (lf 16980091037) (lf 7600896314765679738910) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 1071947978161569825) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827377979483) (lf 8781532974780047196196) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12416524425) (lf 837755297094647836) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 9150512902146787754038) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 1157560358258262098) (lf 1810641) (lf 1810641)) (node (lf 140204578889967) (lf 129756465823826) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 109962438312073) (lf 3195173) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363464596172608782372) (lf 9371648630159615164432) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 1071945231127920648) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368015970476) (lf 945853783786012684) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117659959279767) (lf 3490121) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639157) (lf 6862999529118679597084) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 1098966829831716886) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028021) (lf 9224173760060007530518) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10773132748219717271556) (lf 3408249) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819292335) (lf 9371873817837565493278) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1107983375673507890) (lf 8389369885) (lf 8389369885)) (node (lf 140204713140443) (lf 108862791794726) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 59926403915789) (lf 1144001175226703902) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 8043708259921224646714) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 747672307484426248) (lf 1941733) (lf 1941733)) (node (lf 1056881) (lf 9003083080138081812562) (lf 1056881) (lf 1056881)))) (node (node (node (lf 43433863667727) (lf 3522857) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 8043681215233716191248) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 141300398063628) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192090799) (lf 1071972167417741324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029859676187) (lf 3539285) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450011) (lf 8043681221830785957916) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798001593970114710) (lf 141303619682330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440148023) (lf 747687700647411738) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1324087980348203042) (lf 3506557) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1564861) (lf 9298140892434703007788) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 17248600134) (lf 8523604055) (lf 8523604055)) (node (lf 9372076526007534436538) (lf 115460666966066) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 11142328850567662002214) (lf 981883680853491747) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 119310502109321) (lf 9298239989218691383372) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712081577) (lf 7231862342004387381256) (lf 16712081577) (lf 16712081577)) (lf 3350935))) (node (node (node (lf 114910844559497) (lf 3391797) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 8043537104443686584344) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 91268122460174) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577380161132188794928) (lf 1107975676205760526) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 34636696870935) (lf 3195235) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107771) (lf 7600833264370896437278) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1098968479837356068) (lf 16711885013) (lf 16711885013)) (node (lf 1144050661371822294) (lf 16509747226) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10920724719606218129416) (lf 837748700024881168) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 565315) (lf 8855419035764380090414) (lf 565315) (lf 565315)) (node (lf 778333) (lf 17248927854) (lf 778333) (lf 778333)) (node (lf 139105067180221) (lf 137452107808836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288702993) (lf 1135019264605519907) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472298815684) (lf 9371927891819419615318) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1941739) (lf 115457848393736) (lf 1941739) (lf 1941739)) (lf 3293455)))) (node (node (node (node (lf 40134926016521) (lf 3244315) (lf 40134926016521) (lf 40134926016521)) (node (lf 1378133375436873762) (lf 1144052852273938467) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1071978771065200838) (lf 1157507576733286408) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 130307900154029) (lf 882795691481792524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1252030385236410391) (lf 3260741) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9076653868811560468630) (lf 9297870667660967264284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470535) (lf 141303753916430) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727597867093) (lf 1062964968028782606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319069) (lf 3539313) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 8855274911780210950174) (lf 4228341791) (lf 4228341791)) (node (lf 137453853442267) (lf 1107976778603741222) (lf 137453853442267) (lf 137453853442267)) (node (lf 68727731871803) (lf 8781541981979301953572) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15772016813) (lf 783713199668355102) (lf 15772016813) (lf 15772016813)) (node (lf 1468220762355195970) (lf 8043744286519220420662) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105561) (lf 1157559260491448428) (lf 2105561) (lf 2105561)) (node (lf 140204578693311) (lf 137453047332946) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 24740957921293) (lf 3326245) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 7379409277394614468624) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 1157560353292206088) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574827) (lf 1107993268392067084) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330428900450345598984) (lf 3490125) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 8043600157037493141532) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 1157562553255018518) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 9002893895968383074326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 9150566932148176764958) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 13154656324) (lf 14832853149) (lf 14832853149)) (node (lf 139105067163835) (lf 130853024677926) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 11068532865974057410572) (lf 918828887084204067) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12101460473106039078920) (lf 8043744288718243676218) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443613413) (lf 9126903816) (lf 16443613413) (lf 16443613413)) (lf 2105585))) (node (node (node (lf 1216014783430770703) (lf 3359023) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339772796967) (lf 9371873810140984098832) (lf 31339772796967) (lf 31339772796967)) (node (lf 119861130461395) (lf 2105356) (lf 119861130461395) (lf 119861130461395)) (node (lf 140203773485263) (lf 747680004065902606) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1270064574955225115) (lf 3359067) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107379) (lf 8043735265026314502172) (lf 12685107379) (lf 12685107379)) (node (lf 5973401625) (lf 747687706754334756) (lf 5973401625) (lf 5973401625)) (node (lf 1684412239320891446) (lf 11945787418) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 11678318759) (lf 3441023) (lf 11678318759) (lf 11678318759)) (node (lf 2105535) (lf 9371765740242601426990) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 1157554859894734918) (lf 8523603999) (lf 8523603999)) (node (lf 68727732019293) (lf 135251876560946) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 131403519221927) (lf 1080963973643788342) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 8855401038958056620110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355549839528) (lf 91268592222216) (lf 136355549839528) (lf 136355549839528)) (lf 3514795))) (node (node (node (lf 936845490254913672) (lf 3408183) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 135802102669479) (lf 9372026936926361485336) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 107762944606222) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175194289) (lf 1071947978161569806) (lf 16175194289) (lf 16175194289))) (node (node (lf 52231030431771) (lf 3342691) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094009373) (lf 7600842271570151194654) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 801732003941990438) (lf 16711884953) (lf 16711884953)) (node (lf 1144050111280234678) (lf 7231871364596804927524) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11342766245) (lf 927820693310562320) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 9371765743541136310324) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 17248977012) (lf 761937) (lf 761937)) (node (lf 9445872513900345131196) (lf 115462009143366) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7583703057) (lf 963883575726948387) (lf 7583703057) (lf 7583703057)) (node (lf 129757137707204) (lf 9372063002007264231514) (lf 129757137707204) (lf 129757137707204)) (node (lf 1941613) (lf 135249057988616) (lf 1941613) (lf 1941613)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p42180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a685480eca19b0d7c2c8810ea19716ec1ca50c98b121e444ad88e690ef21dc11e50c7823e0c241978374a1670cdc0ac90b321594316593851aa18717240a450c18b7a052285dc38b07bd42d62b190bb216942fe2c8859306e942f61c5854107f142ee29c853b072942e62fd8666a16f223c1aa50b5887242d42d34b2788be118434a851e95fb2c9c02a805315f92c9e593805116d142868508354a16b0f0c20c50b3853a42c6349822ca15f1f8447950ad82b20a52855c7db127142a62c4882712a223a226cc52709b1216e4a8885a89b3153c26c50a7823e152407844d989b211342c4847111d242964a888d291df1f7c4778588a147163420c48bf91e222fa850c88d12b725744ad481d903a201e4a28806a1330d5484c8236a13f254443b509d847a426e1aa909990ee25444475097865e0cc40b1509581c6232c40fc92d103d424e2dd8392a12317d431c508f892a096a846c2e70502422e34b822ea11317d431a50878b92052a842c209061a04ec6278c4d06e933f667d8cfd06e9420e09090650b3e0dd2840c68f0b6941fe344907d8bfa16d283dc13b20f30c3412d50778b6e16d283ac30d04120dd2084c11d021141ce2fa85b4a0e3151c3c2506f8f3a199a836c25102f60522679ccf3100d41ae33f8668a0d3092c11644f989f24192833c24b011513f609084fd01a5419609080d2a0c704741998108a0c333cc421505f80be416445450518606414282ec5fb0b69416e4229059925a1fca82bc7970dfd221e4ae8886a0ab17e42da47958f62156c3ca50538f621e52828c7b30a6e0d54076888f209f2544413504d8f6e19d4825c3551232246c44950499196411e4968946a08b0f141d250438b8e16d2820c6930b6940fe4ae88d89183257446049079286241a81ec259029540ee8098152a07323dc2d65037908e202e487880aa06b1efc3dd87b917e2190c5f54b6b8f7e1eec3dc8b7d16f618245b54ba98b460dcc1b8807c90df1eec3dc886f0bf2408c5d45033a04e0e72818c8e511591f263e48002a05f097405b502b9fe62102808cfe5103d1f4e00187d18fa61f423ebc7d71095401e42583a120031f5c4574ba990de17e40a687bb0f7216642c88ba90d1e1d34803851a9b271f1c1bc88a70741331e1bd8d92975321bc2fc814d0f7e1eec3dc85990b220dcc1b6835f052e2ea42d886650cce1d343a78403039a1404165810f202240046638c7d0a3640ac655902d81ea038c02f881d0fe325143f8501186be2ea40a6836d052e34e443785f90f761ee42d8874f05961efc33381cd200a40442c8835f06e6043c43785f90f761ee42d8874d0f7e19942cc851b2057168c2c88419204b130405b5005824e40140ab4ba990de17e43df87bb0f7240945d45001824e099c8008d34a0530de409387bf0f7a17742ef83af02ca0e740a99027915a2394424502590de17e42cc85910a36405634a85b49ff303cc05b4dab86f636aa7e5c5a30b2210626d5c4a11b270e8422a8cf9914e33ce4a288c897531d4c5d3c1a70ccd21be3dd87b90bfa3f2c3a9874d0b621a2434786950d2e21ba5ccc38913bf226c3e187c18f82000a467c00f027121be1658d7706be05341b68297024e1efc3dc88cf1a62364c6cb82671a6a21a4435886f0f861f1c3e78835108623ec5cc8d8f1752277c4f3864302ad2e663df87bb0c6640540d78cf318c608cc0058138919f0dec1658d77024e2e6446688cf0f9e1f4c47d8871174e2ea467c8d2f1a6b049c7fc4cf99a7236847f7901519f12ea62f585ac974f049c6d58d3497332e6469782671b092e661bd82cb1aee0d7c0a6836d052e049c6c28b9908a20dec6978d7f0f7e1eec10f886b0f8e24ac37086df0d3e3fa431f8ba897331efc3dd87b9204a2e9c3698bab17322ebc3228b5f033618cc5a8860b1ae140962d18591083920fe3eb883ea0471a5c810c2eb0e9d407e1bd8452a03b3f7c46350158f7e1eec80a4fd380063f4c09c4fcb8b3216447e5851a9fb7049c7ed501b91ca233a80cc5ad08a623ec80bc90f119940560e38632974f1efc3de87b9175a2e9c3208b96a02716b4421894511ed403e1bd8455043e403646788e510e13f6e0e981569f9717f40a687bb0f720db41af86950e9e0b2c17585b5200e0a5c697900f1fb640448068d85024e1efc3dc900b043e277c4f3886b1aee190c7e5501184ce3fea806d00d1aed403e7df8d771b0a402c806c5eb0b6e35c2805c12704ce3fa62d68fe9043d402620183aca00f1ef43dc836d06be1bdc37c84c30529401642187c710d6087a801c1a1029540060ab8fff9f8621aa7fec21b10d61f1c42181549ff7099465d4dab9b563fe6133821e9fef23ec2d64ff590d23fce4a188349fe33fbc7f485ac9fdf08cc10e47eb92861faa7f6c48501213fae3de87bb090e1b127f4c8fb1fcf243c4374fe5925a1f227f1c48507292fbe36b8bee9fc31ef43dd824d0d8d3f7e4a1889a9fbb1ef43dc84bf0ded3f6e2d18591098210741d64fd98bd216b27ebc24f0d8d3f5609b80031fa720d44a187c09fa316b41d08fcf91ee3f364a288a68f971f2c5b8c8f90b592d763de87bb16ba2dc43508b729f971f1c42181569f931bdc14584ce9f8f13042324fc5925a23e27e1c94510853f063df87b903c6199a7dfc3791aad3ef60938156843304a410c4fbb8252086a227c37b089d) (q (ReplayFast.packedGroup 6 0x114426683c51a8d27962338d3913ca34c23e3c7b90f762f743df8bd90c0227ec4fe87c70b592b0614b8a7984ce04023e3c8f70f8e229c42188f50f86226c3de87b917b61eec5ee86a11826319c17e85bd13f627f43df8bd90b460dcc1b885df0bba05940c9817f075e020461d8d1d14b600140a9815503fe0e141918d4b073e0f146b149e58dae114248cc8f50b59234e2df90d490ef16dc86a46cf904e2544409463b8fba246231bc63b0b5e18da364c37106ce072a2f3c60b007e31922c0c91b1169086e36785b10d9104063dc87bf1756086c5c784310f7a2eb43dd8baf0bce2d4430587af03f219dc48c87dd11da224c48b87db102a2e742c08d9f0d422dfc43b8a79056a046446984e7011203040808ac08bcf1ee43de8bad043616043dd8baf06e20d9c4f286a116fe072c3df87bd028204ec2f34a4f8fc2215a4f2c7b90f7a2eb443b8a79056a2e743df8bab04362e3c27384310b021eec5d787af0b4616646cf870b0c1224f45c987dd116a293c4f283be949f1ee443b8a7904362e3c008801d21ee293a43bc8d30f721ef45d6821b171e139c2c087bb175e1ebc1b8836717422d240438b7f05fa0abc385893703961f6409588769693234c3dc87bd175a1eec5a48bae97432e7446987b90f7e2eac3de8bad0b021eec5d78b510c16367c5a4c6a116912e763df87bd04362d7e2dc85dc9693021c5bf48d38436424c3dd87b9175e2e743df8bab04362e3c2c085a30b324414304837f1a9110b62e2839484371ee410d8b93085a00442d1837306e202045af8a4e843716042d1859918221ee43de8bad04362d2415985810f762ebc3d785a30b322e7434f84e30a5e1c2c49b87d911a611d44f2c37d07ed086e5d2858121ca367c1f085a30b32174c608842d075e16043dc89e513ce1ef43dd859f0b221b3c36282310d0e1a2c3468da11b1e34cc10d88690f86226c8808d49078a357c26684a1174144060048384a1cb16043dc87bd175a1eec5d785a30b321a7c5ce8c1187160fda5d2c5810b4616641fb87b90f762ebc5d287bd175a1ebc1be838b173a1a7c271852f0e1624dc3ec88d308e92d7e3dc87bf17561eec5d786090b0216641b9836718ca01048724b1180ea24e63fe87db102a0312080c0950f761ee45d787af0b220dcc1af8537060616241aa8101021a2c42216c5810f721efc5d587bb175e168c2cc842d0c122e4c49c8b5f08012e963dc87bf17561eec5d7860b16a216043de8bad06e20d9c15982af16922dfc09d81ca92731ee43de8bad173a1eec5d7869f0f7e2eac216860b16a216041b88367127230ec2dc86cf039604ec2ef49398f721eec5d787bf175610b43048b930b02168c2cc83d9080110b62c087b90f7a2eb43df8bab0f762ebc3d78c3507b2440421689170fb624e46088ba5173a1a7c884c4e30e152e963dc87bd175a160461a8c11079e0f643df8bab220210b448b87db10a235246af83af13ce119c5d284dd09d629e40178b4902ee003c1cf838721f33f7c4524c1185660ad45a4802f14f12e962c08c3507b21ee43df8bab220210b448b87db1272205460887bd175a1eec5d787af0e161c243508ba516fe030c87c442d8b021ee43df8bab0f5e168c2cc8677085a44162008b92a20307f40ff8b49005a293a5d2c0950da216043dc859f0b220f3c6af84d5094e2e825afc5810f721efc5d587bb175e0e2c5c9860907b230d22c0c5b70bee17fc3dc87bd175a1efc5d587bb175e1ebc2cf85990b2218c45af8ba50afa160426e84e309ce13ac5d08b9d171e29e41c584970d3a02140438ac10d8e0c0c343876f09a2253c06387d921ee245452781ff0ced2e965af87bf0f7617dc31885ff0f721ef45d68baf0f5e167c2cc859122021a7434f86a1173a2dfc24b808701120df41c58a7915822e3c08c8537060644143ec8827129e03ac3b6851b174a143c6b651058f721efc5d584310f7a2eb415a81190f5e167c2c88813116224dc06083bb0e12025425386d109a22e82880c5ff0f721ef45d687bf17561eec5d787af0b460dcc1b89101158214dc18190ff0ede0d3c15982b5129e2d2453c87d9122a19dc2188435171e293c0178080a2031efc2ff87b90f7a2eb45d587af22021c2c49b8939127e1f643ed87df129e245c40c910514f20464062801121ee293c883c1ff086a19da882c7bb0f722ebc3d7808501062e745bf852f22070bf43b75101856a0abc53c808316fd43fe18185370e161dbc87ec93721f725444a750f9810e29e287bc5a306e60dc40404b5f96be43d63de87bf0bbd43ce41e88a191ca2282878c6990b6943b6280849908c92d7e3df87bb0bee18cc3dc87bd175a2ebc1b690ed0b6a1a6483d8b5ea1df16fc876c68b0b692d7e5bf86a116bd43ae078808aa1d3069c0b150e782c6069c117481b8fc2206a872c0f11581438e06c871f19b143860078cd7870a2e362d6889b128623d25afcc670f72168c2cc837306e20d9c66b80f11582326c866807d1622293c06a803f00a22e345a8819b16bd437e2d8822e9fc3171c3468fe0a1bb115486dc003119a243c3e650d9804e21043f1c9430fc540064259001073d435e26083aca1ab1efc3dd85f70c61434e29f80f0a1a30ccc08750cf841204ec0cc4aaba19e0bdc1798aaaa19f2a9c1808ad2864713743da82a906461b5c1aa87092156224285dc43f2175) (ReplayFast.packedGroup 6 0x4c41c142af80fa2982054c6a1055e08f2035c0870071019e08b80ec80cb1ee43df81170f7a3014409806514fe13ac15a80c080cb1ee43df8065170a24dc3de8c050f760db41af8067110a021c65c8bf3049e02242718c490552040414c868717b2171436240678f721efc2d1837306e2019c53080c70101019e3dc87bd0f7e30140548bf909ba23a441887bb180e14dc08b87af111e0d1c1548101014e031c5a285590b12041403580671835223e49b87b90f7e1ef460280a917f21374699888f0f76301c18181170f5e0d5444287070dae04040538b4506520c7c5bd81a7179134ce1a78c498f721ef43df8c050f5e221438540a98f721efc0328b85126e1ef460287af015604041548885010e44245f94065911e20c440987bb0f721efc6038303022e1ef460287af0b460dcc1b886a1055e34cc53f8d470af2137427184e717f22fcc5e78d39015202ac5a28101064a0d5403e8a6100ca312269ccd39197101963df87b90b3e0db41a481fb00ca2d34082802f168a02a48324c498f721efc3de8c051a8e139c5e784dd17f215e44098d3314fe0abc44788310f76301c18181170f5e312405480ab168a04041928355020a07ec0348b4d005e306a6a3c7b90f7a1efc60282af0f76301c35087af126e1c2a69cc089092a2f62699c2af022e13ac0604d278f7a1ee414486930df1214e48d8852925704644954d1d8f7a1eec241868b0d8934561aa80c31122205649d88149a0722441aa4cf58e3e2ff2670c5bb0bb933563df87b92171317e2fd8664962304645884c55902a24ec3fe4c358b4616640448feb0b7e304e2e283f697b716f42ee48858f761ee43df8c070f7a301434f86a117e6021c5c247e18fc2221243ec95d10f92f662d1859907f12f56478881897a730ec1da8d4a976b02ac8324bad860603b25d5c6a122052e962fb8632973b1f7c08c881901892e3e136810097071efc3de87bb0b7e1b142d9863296d716243ffc815127623aa3eec7dd0ffd20be4ae882e96bf17041ca40898b720222495c0c50d9e03b241ac86b0bcf251449540898bce1eec3de821b049e10b404487bf0d8a16cc3438631106a21dc3e348d386e6433405848358f7e1eec2f387bd0d8a16cc318821b04b220d41c145e791a60e0c6b881310bce2e3c3644adb85b23fa2359c125025233822f3c383085a02242f38d7102621acc364817d16fd2b062d1837306e201f4019489b8f7a1ee45af47cd8f9a000a2f3c89b0b72179a44dcac1090e10b404483830f7e1eec2cc837306ce2dac0808b830b6216cc34386b30c621f1c44d80c721d5226e2cf859109a2226c56d4b8395822dac5c78b830f7a1ee437c4b8f8f7a1eec12c85c70d8d2e0e1c188d3106a1f1a5b5c7bd0f720db41af8295052e1a1c5afc4cb0ded2b06216808907061efc3de87bb0f7216e443b85e715821a1c37c86c70bbe0974118825902ca435436481311a2a34cc5a8c1271ff92b062dc85e7085a022443b84870706167c2c8836d06be133414b8101146e2b6c44d90d50f8d28de06380b491371efc3de87b916d520d636481308f87357c6c784a11b41114e2cf85a307be1efc3de8b5e81130e0c3df87bd0f760db41af85b90bbe17741d790d50bce2e7404484530d8e1a1c6a687c30f9e0a5c53c8d028f872e0c6a44453870616e43df87bd0bbe17741d790d5173a02245c78d4882631efc3dd87b915822d44603408982520dc40b285b907061ef43dd87b90b460dcc22986c70d8a0224118825908ce02045c18cf518ca04c40238043146d114e0b283830d12114c1188259170604a461a8da519ea002409b88350f8621a410e82d919a9114e345868906ee1ef43dd821b08ce2e9461a8d8f1b4a00241c3889b0f86231c229850f19a92e961c18ba187d6317a5cec5e7070634cc5ce8d268bcf1ef43dd85e6973b0fac62a413186ee003c09890f3070d2e4e0928fd48f8f34cc6d0836d06be1f1a5c7c25917072e0c3048b4897071efc3dd87b9180e1b245604b7f8b8e05225b5cb550c12301436b8bf896ab1ef43dd87b918121b5c5fd40898f7a1eec36380890d892d463068b5a96931eec3dc87bf180e168c1b9837106ce02040e58a6316b6010c3068c6495831efc3dc8ac095b734e47fd8d20958318243078b5894b71efc3de85a30b3e0f7c2ee442d892a10b24fdc36d06ce423a4f2c3d9072121de3df87bd0312177a2f3c68d1fad0e0e1c188770f721eec5ee87bf17b216641b9837106ce072c5aa8ba90bcd200e3f088028bcf296c2f380f115b50e6e1cd8fcf0b5923ee27580c491eb17ec7e048cd8b8e40f21c1c8770f7a1ee45ed87bb17ba1efc5ec8383170623d447d813b119a2d5456d860b1b3e022434f8bd291f716f487a48f58f720e0c12c8b82919b1ee41c18b8310ee1eec5ee87bf17b2168c1b983710276064c5aa80810bce296a3e7c5bd0f7e1ef40bf85de870716f443b87bd0f722f6c3dd8bdd0f7e0db41af82310d420e0c6cf8fe10d8e34cc34385df1b4205fc3e3cac11a290e0e3de87b90f762f7411885bd13f627f43df8bd90b460dcc1b8836d06be18043e38fe10d8e1a1c34585df0bba064c0bf8081052e296c080811b03fe16b41d782310f761ef410d84670f721efc5ec8bdd0c162d5417e89fd17b6167c2c888f511f61f0c3e7889b119a0e0c4f28217176a066c5b5832317aa))) (q (ReplayFast.packedGroup 6 0x1f3c2de884b078a0aba425caeb09822bac3df87bd0bbe059461187bb0f72287c510836d06be1f0c61f8b5502aa2ebc425829711161a6447f8fd90b691f0e34887c295d730a40448c3b0f761ee42cf85991866125c2368bf490af01943dc87bb0b460dc41b9867100fe298c21a81ff02360314588881911e2247403287b90f76168c1b883730ce201fc531843503fe00ac3d78677055e0f1442b48fb8c7a07a420e8a7e90af1eec3dc85a30b3217fc016840115da01045ee4801856605da338c02b079e0abe3df87bd17b506a63488fdc80572004338837106be1ee43dd85a306e600ac03f8a630b22107c53f8bf1055e16ec3df819d0352043c3198b4700a62d32400c67111ea0abc1b8802b0b761efc3de836d0332177a338c7b90f76168c1b88373005601fc53187bf0b221f3c57584d98bf6106433242af8b4600ac3df87bd0b3e0f7c5ed85a30f761ee42cc8a5b03fb16dc2008b4917b900b61b9859906ce03c2015c7bb0f721ef4604802b055e00ac01683d903fa1ee43dd8ba914c6046c00884d911e2200403980750ce2247c44c885710321ef46048b45169e00bc47d8a808ce301943dd87b90f5e168c2cc86750cee2d642ff86711a752d160b287bf0f7a1eec3dc85a30b320dc41b381770256177c2db840103962f740218b5a89b31ee43dd8ba914c600ac0fe802d00221ef460480650f5e215448e86750c7a2bac0a68189169e0acc0ba41fd8f761ee403283730b460dc421a807d14c500b603287bb0f7207f40ff8b4f005a298a015c7bb0f7200ac5a284d896b31eec3dc85a30b2218f4204841f17e12bae2d1859106e20d7c5754b4581722b02015cac10f761ee42c8835f06e604445a3811500ca2f4421880110f7e1ef43d785e5032600ac53181ff168a01cc40088f1123a2d342ff9106969b31cc3dd87b90d922d6c64a81b7188d2d163dd87b90b461644029841917e12bae20f81e914ff1eec3dc8bf100ca2df43228a7e95d330b40318c5a94ff1eec3dc8bf10f7e2df43358055192d20c647888008fb707fc21a80708f871ef43dc86f68ce30fac2008bdc855f0acc15a8b4f005e2a02044c08910620abc2d785b10fb50abe04482af17b113660638a80855f0abc24a83d90725114e24a8392855f20c415787b90f7601943df87bd0f5e167c2cc859106e20db4229837d14fe12545fa8b830d8a233434486870bbe13340cc8bfb0f861464600844d181e136433888f51b2120c604485a30b3220c424a83f8906320c43de87bb0f720dcc2d185990b220dc41b3835f0d8a1a2c0d0819d0a3603c403e810f09c62df45318b4700a231ba56ac687156b16e42da4a618a6e2eb4530876e88e7130405843838f7e1eec239838295430f1c1c84a7f8b8a3472442c7bb0f722d544428bfa94c3255c416c8f1105927ee1bb8cd6929f1a1c2da48d5878e00da442c09b19751f6e2d185990fb6304c2da48798b8a16d20d1c1a30b69138e2718ae915aa036c55044e389c62c9406b8bc690630dc41b385c70b7e072a413c68b1f8d1f7e3dd87b90b32164428f851b0bea1a543a747db8f7e1eec3ef42af855e1f6a3efc5bf0c651f6e2d185990fb60ff404447db8f7e1eec2df8ba48e93412c33b44e381b203545a142af8b22168c0ce8cd5083a0ea41e285a30b320fe404440eb8f722ad43dd87b916fa2de48718b668153036466c40658f7e1ee42cc837306ce01940788aea81030f1c01940658f761ee43df8c070f7a30142d1837306e20db41b3835f00ca025405480812106298453f80eb0706010460d801d00362f3c5a6808918ce1a845c282af08e718dc0988c64855f0dc41b3813b0ba643540e540eb8f721ef43df8c0506e20d7c1b3836d00ca0254054908314fe0ad427585a306e6020453087bb180e0c0c29b84730d3e2fcc15790bd179e007407544738b4616641fe85ff0f721ef43df8c0506e20d7c1b3836d00ca0254054908314fe0ad427587bb180e1ebc87f40a98f761ee43df8c07060614dc3de8c05002211cc5f982af015229fc275894e81d7045c41340a9855e1eec3dc87bf180e0c0c29b81170f7a30143d785a30b320dc41b38885010e2e140758829105a1f6c3ef887912ae02a43b7812b0bfe072c41842af80ca02543df87b90b3216441b9835f021a2d1406a80d717922ff428f851b0e961d241578a7f110a30d46bf447380ca02543dd87b90f7e301c18185370f7a30143d785990b220dcc1af869f09c623540868b4501ae2ff428f851b0e26112c3b589530fb611ca46ac7b90f7a1efc60284e30f76301c34f83030a6e045c3d785a30b3203ac414882d0fb61f7c46a895708ea1dbc1be83f9070602241f58c66929f045c15a8827818a1b3c07547d984420bb2239c8d508e50abe3dc87bf06be1644032809506e604345a287bb180e1ef460287af0b3e166427582b50132025c5fc810108ae134428e86d10de61c4c2da82af0d3a1a8424b8b850b9208844fd42af860614dc3b590fd0e0d01963dd87b90f7e301c18185370f5e01943ec894f16f617fc3b682af16b21c4c3dd87b90f7e301c2cc859103423122157c7bb0f721efc6038537022e01943ec8827175a168c1b98371007e0aba5bdc5990b460ff45bd4c499792147c67a4b7b8f721efc3dd8c0700ca1f641c188270a6e045c2d1837306e22eb402082ae911f17241c9483187fa) (q (ReplayFast.packedGroup 6 0x2e5a5e6c37907422f2e36f88ab125f243c49748cf824a233a4a4c90f12912f262878b3a978f146c3a64b7796ee2f8a5ddc05500ae290a5d6cd69175a36ba5dccd770812355a5d7c75b1ac52eb62508d9a975304a410f4ba586f20e725c5cd6d0a1e334a53cca7919452d265a48b4717152e8e3de87b90f121b5c5ff4b8b8f7604045a4871917452e1e2f58ff691532dec4544b85833618ca5c1c379200e3ef250fc7bf0f72287a5bec37920663ef25bdc92d12192de639887cb8f96251a5b9c1291fd1055e0ab87d180061f444244adb82522b6a5b7c5ad00061f4447e4b6d84ce0b648024b5b96b62dcc6b34b5b96de2d6a5a7c7bf0f722d3c5b64b77972a1b545f04b739ab612946564b6f8942129c6594b69850e02da5b1c403039a19aa5adcd97094632ea53cc35f06da0a5c64b8c79193e31f43c48a7896b30de41d08b578006229c4a287c496ab404c0aa46518f1219425a7cbe30c862f7a485c945121523fe47f85ac969b12641d04b498f7604045c4871717152d1e392871f00552d165998be90e322f9a599c7bb0f722edc5dd871717712bfe3208b7695672d4c38c8b56815302a4032c64b0c8a0192054c7bf01d619045b18ab30e4a02a252ec64314b92bb6093903a95d71e246c24ac180a601545814a818f7e1ee459b8b330c862bfa53fc7bb0e4a1c5c81a8bb9034e2dca531c7bf0f761ee45f28be717d2190c38c8b6f034e2eda529ca050b59287e5b48bcd0c862f2a4f2cafd14a51fce07a805f00063f943f94939822e0ac406246bd803a07dc01f8b108d5f1abc35e85b491f7082c03e48d98aca1eb2469c0cf011d22d6141822f066602ba442c449042601fa42bc3170f05212e21b8418903310fc29d85a68ceb1edc33a4811888e01f23ffc6c10a861e023e3c7bb05861adc38847af86061db2338c5bb13c9139e2e0839089bb162c2c783fc886313bc2b484390b4d03b608d80410a6a03b21c1c11705fe00fc07640dd8006404406e42af8d16121c23141fd856a13ac0dcc5890ffe03020dad00102a904c608d82b509d624e40394085871e0e4c2e083fc805700ac04280d38f7e1ef4044c3c519c1021601587bb0f720dcc2d18371010a298c03f8011079e06d2042c085188e1eec3dc83730b4616641b380f115da01041fc8bdc810b0dcc2c8835f021e04c401581b9079e0f141b687b90f76168c1b88599010a06640fe90f4810b1eec3dc8b47037200ac2d1837106e60f3c03f8a6300a62fc41d18bfb0ab21ef460484dd02620f141b6859f0706034c05b805116fa019421a811b01121ebc2cc8367050e056412d90f5170e16c42db82af010a1b245768b5b05f600fc85483f70a6a2f72157c02b03720f3c1e283730f721eec2d1837100fe298c04487bd18122fd423086a3055e2baa1c1c7b90f76168c1b88373005606e41e7807f14c60f1409880890b3e16642c8836d06ce0d7c540843115d6125c00d8383169e096c0cc8d2709ce04442688b47110a01445d7815916f9139e098836d06e200ac0dc83cf0f721eec54085a306e601fc53183c508622bac00d8b4f033202241b385990b3e125c1c1825b0b220d7c14388d888631eec3dc8a8100560dcc2c8835f0862130442b44318f721eec2d1837106e600ac0dc83cf00fe298c2c8836d06be04445a3805100a62df45f883a317f61f0c04c8885183e2ebc00d829d02b22d3a1c1c7b90f762e1c01581b9079e168c1b8837300fe298c04487bd18122fd43518c3b055f018c63341b9855e06d63de87bf005617742db87bb0f720ea41d585e500ca2f442188c0909ce0e5c1de88b51236205c45b88f1123a225449f808906e6167c2c8836d06be0e0c0888b47022a19c425f81b51876034c61f8a810e0a03120dac7bb0f7216441af837302222d1c08a81310f7a302403287af06da0624364829d16b62ebc0fc82a9064a19dc1aa81b9036a313a338c7bb0f721ef460480650f5e168c2cf859109a21b44384834f0cea18f420e43838f7a1efc01585dd0b760eac2608aeb018e2b02157c7bb0f722f4401580890f7a1efc1b985a30b3e16641b8836d002201fc5318063003a2a0406983ab0bba13042dd849717ea315c633846d18c504c6157881901722044425802b01121eec3dc87bd181228843df83af0f9e16f41e285df02ca0e0c64d8c81001200a43f4888b11460e141c383e10d4611b45c38c91049604ec26087c3026218dc3e343838f7e16f43de802b0bbe0f141d7881901721eec3dc884b0b460dc41b9867100fe298c095806302ca02243dd87b90f7a3024510836d06be315c633800900521fa444588a3070a0e1c1f086a3070642145c348198f761ee4408884b0b460dc41b9867100fe298c015859106be2a0400e801b17a22d3c40c88d3074629fc0ac88d9821e02ba42bc10f016120663dc87bb0b460dc41b9867100fe298c08d8811012a1ef460484eb056a030440c88f1123a019421a81ff0f5e16441af88fb0ce9204642587b90f76168c1b883730ce201fc531811b00560e5c2cf859106da0d7c069811115022d1c00e801b17a22d3c40883a317e229fc0298c6b012e2ebc856824b034e42ca408c7bb0f721ef460484eb056a0db41af8bfb01321564060881112ba236425586d116aa2ebc3e7829c909719c401587bb0f721ef460483730b3e0db442580d3150213ac15a88569097) (ReplayFast.packedGroup 6 0x1ca47bc1291fdd0876094821c82ab049c0aa4151824e05420a9c12702a50e861bc83a0820b0454082484b8ac6212a46cc7b911b11ffe3dd87fe90af1eec42b48ad824623ea408c12310211f6e08d87da914f1edc883489789ea42ea448c11f21a5223608e90d0910b0afc8674851887e42f23e1c7bb20e11eb615f907a80f7048c03d4079824601e203fc12300fd01f6091807c81e3047c078410d823a0432342c7bf0d091e163dd87848f571ee43d647118f7a1c42085c11d0215043e08e810e8f531ee43d547a78f721ea23d2c7b90f4d1e0e3dc87a48f031eec3c1477f8f761e023bec7bb0efd1b263dd877c8d67048c442459f8626429a26cc3551122108649d885088370d542c490af112d0e76446835486e70d5444c889686e316b47e2890c843f10842c7841a82230dcc2d1859106da0d9c1af84d9043e0e7434887c3098604442fe8bdd15aa16d42de810d082e096c1b88cad1a56358c6658ce7190a03d41198bb9160d0dc610f8111073a1a442fe85b50b6e2fbc43b84d917ba1f0c2de86b31f7e12641b841119aae0de41ce821f0f86126426c81110f9e349c2cf85e9168a0e844a388a68b3f0e740888d270f9e1acc26c8379043e1f0c24c86910b6a16dc6bb887706e32d147e8411189b20dc41af81e9043e0e743e184c30b220dcc1af81110b46136420b87b90b320dc428f8c8d1aee01f46c6840914c629fc5e78b74873b355c1ce85fd17ba087c34a85b50b7a1acc7df84d90b6e1b246bb8b4510ee40e44a288a7169a136410f87b90bfa1eec34a8b450b220d7c1b9810f06ce16d42de8bdd06da16e412d85a3082e16ec3a787bf0b3e0dc405880c700fe0f7c0d38c8d143e2a045e98b5d179e014452e48778bd635c2364c39d0bfa2f7447b439d89b21ee41b985a30b220dc41ce841f115a32146b08d691ace1e2401586c910ee01fc5dc8ae914bd294e2cc859117e523de1b6835f053223da456c39d0f9e22b435984d917de2d1452d849914a6363253ccb331b19296e10f85990b22296c2d88bf294b7087c2cc859110ee296c2428b2694a70de42f78fd091f317bc32848f78b22168c26c841f0b3e13545a28b76915b0e7410f859f0b221a6445685af10ee296c5fb822f050e121426a8460915b087c34c85b5043e1a641ce859f0b3216445fb8bf921bd0e7626c87b90b4616441b8835f073a35846b48d671a0e1e2420b8c8503d22ee40e98b748d9316dc2dc8baf1abd0e761bc84d90f7e1ef42d18591082e1b242f485af0bba177c1d7816514a6363453c8bb91aee0e7445388ad128a239447b88491a5e04a447c8d2117a2054a529c5990b22147c364821f0f7a1efc2d785df02ca17741d785b308ca1264529825d1a1e210e1bc884294a71b242d981ab045d251e4a286b320711b2626c85a30b22105c3648a79177236344a385990a3d23e63dc878914a51b262cc85910a3e087c34c85b50b7a16ec5f185b709b20d7c1b881e906e6167c2cc859106ce119408784d5018e1b2405780f1035a0884045485f92ba217a10fc7bb0f7216642c8821f0bfa23e43478bc691f3355c2c885990a3623e2575cfcd106d23e626c8aeb043e17f45ee8bef168a168c2c884170b3e13343df87bd0f761ee41b9835f0e9a16c40878bfb0bbe02dc0ac88f9169d2bae10f871310de343a10fc21f1aad210e09381b4843f210c5758bdf0f9e1acc26c87bd0f720dc41b6836706be087c14986fd02c212640c48b4719fa310c5a2800716b12d1e3de87bf10861ee4575821f05261be42d885dd075e1f3c37e849909b22f7c3598bdb17e22d141cd421f8b32164428c85a309b2210c20f8bdf0f7e1ef43dc859f06da0d7c26786f70dfa16c42ee85df075e42b410f8da91b3632fc5a284a3169d087e3de87b90b3e164426786fd0b46107c5ef8bdb1aee2d145a78b33073a0b2c453894510d6087c69884a319552bae42184d9168e36a46928ca3168a2baa5a3c35f10862f7c1b38b4695d7074c5f2421f8252097410f48439086363426c8b450b32164428c85a3083e251e1b3835f05da2cca421c84309b235dc5ad8d8c908713641af837103d216442d1841f0b3e13344218da9175a2d145a7484389b235dc2cc85910a32168c26c84170b3e13345ed8d0f17ea17bc09388430b5923e65fe8d84908723dc4a2884311f22ccc5c580651f7a2e8c6c248f991f224b44a385ef05962e2c5758730980304a48074bdf8f7a1ee42cf859117bd2ffe2048daa97fb12846b64bfb8b22167c266836d06be0a645bbcb771b092e5e2fe8bdc96ef2e5c3de87b916ed2fe614384d517e52fde34c859f0b32164428f846509aa0a1c8744b4785da2d1a5adc59f0b2213341b98bf516b60a1c86680b697eb16642c887130a321ee46c28b8b0f122fda437c86f1b192fce28f846496f317bc3c48b7897e317bc6bb46f3815e1bcc0584b478b32164438985190b46136420b8b33168b2ee46464b3396662d1c5a24bef89b235da5a2c7bb0f722d1226cc7bf0f72168c2c884d897d33f344354be796920b2c8024be5a05216c43de87b90df21bdc12e849917051fde47287f697c71efc3de85a30b3e0dc41b6819907be17925f0c4a707412f7e3498fc90df12f2607a8bc897bb1eec3dc902297b70de41bd8d5a97a334840e98da6979f2cdc0288a5e972f1ef43dc8b9717de04025cbc6d30db2)))) (q (q (ReplayFast.packedGroup 6 0x1eec2d185990bee16dc1fc8630a06740cc10e502ba056054a859c5bf0b6942be12e82310455355e0b28d56a15b17cc2da50a9824a003c8385011a02219ca850cbdb0741423e07a805ea10b0e14841d0f3027141ee8188ba4a0eb0a640b04ff58932251a5ecc871175129e64a487308fbf074c0a9436788da113a032cff51aee1efc3dd8bd90bee16d42e085a30b320fe431b8ff50f7216441b381a101e21d3c3ef841d00ca29e2838cb8d070d41be2e185b4a0a343ec44a504b825216b25ecc11101a62f62821c12716e140f62d18591083a0ea257fc26516e503ae45083848153003c09a40658f7e01940548aff01d52f662d887bb0f7e16cc5ec8630a07718fc2d6503589961bf2819d00d203d40a641b8fc302a9408e3e881548fd31fa445750118c762582807c17d02bd40263fe9007902a0312800cb9d06a93ff624c8c569ff743e45d24ff58f7e1ee42f986669fdf17cc3324feb8cc61eaa7f4c11b11d2239c3ee881500e60d3c0624fe580fa01ec10780369fc303c4187808e9fbb1514184c30901e13f6629c851e9faf1a5c8344fd5840e1a127e8c33d021d3f3e1d785e09f931c0436f4fc5839a2cca7e0c4a107413efe5f48fba9d5315bc20b4daf8ed643ec85b4dab894a11426d4c25d02c1369e0bf81609b4b16f40c983cf1a42051c1d4820d18b5368613381549b3f09b40aa4d9b8932365e23384609b2315c40874d8f84d22ea26b4c30d04020dd2631c7570e9e14f46654c6198c631841ba4d678bf2079c8374d6388da1ab26b0c2671f75357e0b281529ab708343424d57846205226a6c26718cf05540b28c669a9724bc4234c6798ce05226a4c0c7011d351e12e81549a771d94295841a986b129461a4d3989420e7a699c43b075134c60bf815e9a5742843c94d27849a08aa692c44311591cfe39f86cc9a4316f40c983cf0bc1347622883af09320eaa683c499074133f6242846099eb130486b83ab08720eac63c83cd1921339e7f387cc99c31a542318461095a324266cc7550e9e0cec46c4cd78eae1d34185878499ab149c1c44ccb86221e1265fc2bd0e2132ee20983c907510a7e34a846085370a7c1ac829a997307347de4cb38d2a0f241e68c9118f2118c25c847f0b4d32b62dd8cab878a0e42651c48108c5327e34a848508c2118c1c784ad0782324264dc4852125325e1638710992b065c3884c918a2a145c2d346118cde1842642c7550f0a0d5c3d54c81920e246263ec48308c131e634a846498e7061c0af49df93be0e12637d031074131ae0c3827d02c1319e1188fba98cb00243e44c5b88761a1262bd031073d313e2fc895c9893077c0c1815e988f1a2455a4c438e22177a61fc26917e930ee1ec9092986b09b40524c33878e0e4a616c2b5083530a61e083a88ea70f141d447518ea616cc3a84b4582d62d12611c0070fa5307e1368fbc983720cc1aa4c13875e119c8494c0f8d2e2fe2604c26b04c2106a461c8c311d1301e1e283aa980b119c1ca4bfd8bc217741638bfb89e21c425fcc5bb0b692fde063803697eb08cc7dd4bf3875e2fc6233839297df05ac5764be584ba08ba5f1c39f075e2ee41c94bdf82fa050a49cc9390b592f761cf8bdb99f211425e9c0a310161f325e8c0090fa52f3e3e98bc790e23eea5dcc46708a12ebe34485f90eae1d543ce877306e92eb627f808e975709540a54ba38e6616d25bbc5b1029524de49b90fb0ed52dd64398fba96bb018c0264b5b846208725a7c3af073d2d361da839e968f12842528ea8968b001c09a4b3384ba058a583c49920112ba60b2815e950311448068fba94ff0ebc20183a894c7018c00287c90fda0132530c23314bf3eec52ecff50271296e34b8287045d287e005813492bb1a2443c4951a072179c36f494788da11424a2c0c70119250e4778962927717241ca4939a0361142496c3af07c20e42491c7c512433f341cf491b88a240741c4490f8d12410a36dc7870db5243633989098c7623a246ac0c711a902a628080a8822f045c85446bd88661af20fec11903f9241608b8a6092071ecc87f4901822e4142478c4e512711ebe3d987ae91cb1ed45d548c5857e41d244cc2b921590e261bb83888e171ed438547098f6a1c223c8c7b10f211e4e3d887928f1f1ec43c7438786ee0e1a1c2c37707091c1e3da87068ed31ecc3b44135824a04d21cfc379073d04e60928138826f049409b4133824a04ca03ac11b00e901c608d80708cef1edc33b40c582320312060c119018102fe08c80be81870464061476b8f661daa3b7c7b30edd1d9e3d987668edb1ecc3b646738f6e19ca42ec89910b922de47888c4911723c445b483391e220ca001c88b000521ce4458872904b222c412480f9116203a3f4c88b0fd1208e4728822901b239440647ef91ca1fba3f3c8e50fcd23ae48d88ea9187246c46148bd923622f2432c91b10c9236e49d88da916724ec459488192762202470c95111c122e64a888b89113254444448ed92ba23b246fc95d11bd23f648789229043243c41048fb925a24223f6c92d0fd91f964a287e491e7250c49045f1920a17c2476c9010be123ae48185f08b5b23f42d6458991e61622474c8ed0b11239e4758588912b23a42c4489391ce16221aac89506a91f56449835480071f5400147c58f8a000a228c37b08a111561bd84548207045408140738236) (q (ReplayFast.packedGroup 6 0x441e2249105842601f2881c4ef1031440634590f38b7e43862fb85b4a1bf0ae418340ad867202b42b6810ca1a7159c08750c9867215c410f841d021a10e405683aaa18f04940948f10a17b17ec0f190bd1aee0ce408750bd8ae215cc336430784120c1c1ba50b582fe178a838c3a30831419e091812120cd21de08e812110ed419e0be8030a07b40f482181291a59410e08f812120cd40f60928ceaa06b0bac28e4fcb919a125a663c4a3198d29f608f8121011928ae091811d024229f4515805314e136be09181210061363634c846080cb0de40324d858c6618d41888d7f8a8e1dfa6bbc1e302c516ae2d585a9000a1f126b8c5c1090a0e541c9846108c60f5c2b088189adb15b40854d69814a0e84407c80f115d350e3cb86f69a5f1a5c1164d0f8d2e08aa67ac12704ca408a677ccbf0dce2d52670c6ed197d334e276845709a132e62fc8c468b0b15f42c185850e320c846d74cb389861a442304cb190b606fa64fc56b06761bd43d34c91862a18bc3c045d38ba616d2646c5cd0b6a300e30c86570d092fb63428beb8f0217e45f3cc470f092f9626583ac8d9f1b3c0604baf8ada22325d3c6b1062216d42fc8780972f03441eb8032971f19e45c6833f0cc92e3633c8668971714ec2a0846296cf024404682c120c92d9633c863496ab17d483b4187830e09fc0b0402b805635a25a4c02b193d2be60158cb295e700ac67a49fb80562eba4ecc02b19c1246e0158c90903300ac40c4431805610c247ac02b2169231601588c490df00ac86345a78056169a1bac02b06e91f3e5298b408f7f035c56947bd96ca2d9c38b8b608f77406c49247b9801e0e1c87981368b4705940a445998abe0cb48644591865a1e4a28cc80b013d0db6236891a820304041c4435f92b61e4a0dacad9165a03545d941a9950a2be406c8af28347115c28d41118d1e41f2080c1251719034e0938b5480cb049c253826d036900b61328fba805704440698d4306ee00b43e78cef001e049401587bf0f7a17741d785df02ca01946b881a321a61eec08085ad107e2284054813717ae0e1c118860d0c1e119c10d8c030d4635fa0d1c8f5005904061bb88fe805b343c437802d1a5e0444687836d06be068c0d48d85052e099c08041a3991a00b40d187bf0f7214642fd85990ccd14660888c8d005a068c6978d0f0b4616441b6835f1aee10740e983ad0a32226e26582968b3304446978d0f039a146412e900505b2334a28cc5990e26164428c889b1b0a099c5f3489b8f7a1ee481a41a39a5e1c4c68787bf0f7216642c8836d06be32c414a8265020214645a482cb175221ac7e18fdb1aee17ec65c8666820304040328d710bda044409387bf0f761ee40d48d850f1235dc2fd8667039a3ef48028fc30e32278c81c402d8222343c01585a30b220db41af8b971b1a00b40d486991b0a16d42fd8d77083a1e2486b8cb1053a2e3a016c1a313f635b41bd8599172e164428c8d8d00ca35c43dd87b906be043c6698b8b13b200b42718a530eb61c6444d8d7e94a72f1406a8ae693f72e5c6c68d6d06f601946b885ed05962e2c44d8d7f0eb61cbc823904291372e5c6c68111024e00ac34685b5113617ec6c28b791aed27660328d710f7e1eec2d18599167a2d0430483fd1659068e2cc8b970b2214646c68c8d00ca35c401587bf0f760d7c0868cb113b2334c5c580f5167a2d043ad860b1afe2be434681a293b316645cb85910a3236343dd87b919a62e2c07a8b4316821c6458e402b8f7e1ee42d785b1005619943338403039a27646c28a531136323465889fb20b2423c66949fb805623d468781270f721eec2d785b113f61d3c6c689d91b0a294c0d48d6d06f601946b885ed16e1294e2d787bf0f7200ac7e5866493b300ac47a802b0f7216bc3df87bb0b6227ec3a78d8d0da201946b885ed0cce07341b6835f1a1e049c5298d2f052e099c0808fbd1f8640e44f1871913b1294e687802b0f7216bc3df81270f7616c44fd874f1b1a01946b885ed0cce07345298d6d06f623fc3eb8be51f79294e3dc85af02220d7c3dd85b113f61d3c368836d21be0a742608a5293f71ee42d787bf174e00aa4fcc7f100b900ae81e85d3005521de14380ae87ef3fcc09b402b8f7e1ef42f283af217a2fac1fb860d1aee27ec01581110b7a019443b85b10f7a1eec67781250b7616e46a18d7f06ee003c83885ad11fe228441f8387027211b43518d6d17da0e8c23043f79aee27ec2de806510ee1efc3de87bb0b46166467781250b7617941fb8d43075e27e48704beb93f600ac3df87bb0b46164420e8bea97af003c1c24ba1a156239a015cd77217a01943df87bb0b4616644fd802b0c8216ec1fb8d4317422f5a838c5bd19de350c007812500ca35dc43b846720e127ee2dd85bd19de350c0078065024a42f46bb88770f7e1ef42dc8d7f0bca0ebc4fd860f001e0ddc09288ff123220fc7ef81390d4a0e1a1b8c37111f143fe00790fd88da0e1a87bcff721eb3f9c7dd481d81ea038c40e80a4a1d7049c8098fdaa1d32c6c585809b14dd439638b8b24a1c7121c23050d58eca106a67ec69919f90e6e369839aa1a717ac6bb50d18d2a41f24a8c26912a1433e3688790a19b05f401b50bd80ca35c281ed03d022132066408612a177003c1c450b982fa051a032d0b90b8201943df87bb0bee067431950b98f7e) (ReplayFast.packedGroup 6 0x1d8440d839d112601bc061475f823a047c7f442738736166c1b287130f02047408f82730ebe3fa606d80d90e3e2a7a3afc7130b260d743d386d10f52048c08f8aad0ebe29a406b8a33086a10a45678659158d1d7e3af87bc9b3b048c08e8a3d03fe2c7a556c11d023e2c8406b8ad08f7f047408f87be94d3048c08e8a3d086a10a458f8659162d1ef608e811f024229a406b8a6e8ebf143428381130f791c560918113023e04845668ae715ca28d45358ae305a20b5c3d982b509d607fc21a83731282247c383875b0ce509ce389859306ba0e6c3d386d10f52166c1b28781023a047c38a82d905a20b5c3af8273127b2b9406a8b3e84e729cc36881230226047c3da82b509d61c2449a893d128221f431d83731b3a1ef47f480d50aba156407c8a3515ba2b8413981f10cc61bd45564fe98c7a048c08e8a4518aa07c459e865b1605367631e8123023a357406a8a4518aa10a459e86591661357631e8123023e28d462a842915c6196456e475f8b360d943898781023a047c5598ae70eba1d7c6ce8ba18bf62b52559c0d50a6e2d02539c11d023e048453980d514d51ef63da82b509d62e8438447158c7a048c08e8113023e048458e8a51178a2b3453d8bc30f6614dc15a84eb0e1224f449f863b18aa2f0432c8bb70aba10a4477439b8b360d9438987810246047408f85a50242138c3d891bb23722c745288bc5159a29ec2af8537237e0e6c0fb81ff03f607c45598bc116961ef46ad85d70bb219745e18bb1176e13ac00e843300a63fa21cdc11f159a166c1b287130f022f1429b8303023a2c742af832d024229ec0918a510f62044c8e0835506e625944a0905323862f041cd8bc30baa2ec421984e908350e6e08f8acd0b360d943898781178a14dc38a811d163a157c0908a7b024629444f687b1207a044c36984eb177e23bc385843308521d6c5d8839b176e0e8c6ae51c382260dcc48f812318aa29428e0c11d163a157c0908a7b024629443d8811305620ad45a58bc30bae2f0421a85db0cea2ec448e84e911dd46fe2cd83650e261e0408e811f09c646ec8dc85930b4a0dbc31e86851782190420e8bb6a37b01cc3ee87d49837025c1538c1b020946ee08e811f0e4a1c643e751b9823a047c38b87bf8f7e2c8a8dbc5930b4a107235cc6b90b6946d6349822ea3670adc14e51b1a34e22bc5d251af85be08b28d6c561099d46ae40f80dea35317ec334448f8f4e32e43d544898912123c2d351a7824e000a8d2c3ab08720eb2302c6050d5942ce34390b2a3471a3c8d0c5f50ead467e2fa86890ee21d528cec53b07f93f8e2e48fe2a337036410e51178012445a8ccc4670121465e2b987a6a26314ec447843f2261437e197814b21be2dfa8cac4772125412680f90490e5d04061bb8100a0330dec80c5193878a16ec2f04d939b26232250fc1b7143d226e1b5811d06ba0484057889b016146463cb8664a31f078c334518d875e05942f1518b8b4a166c5fc85b50b6e1002239c11d024211ca8c4c70d0d8d461e34885b499031d6c6405085801e42128c2c0c1102a340a367c345068e1b3c033518386061daa8c0c70d0bc545fe346822aa2fb01446384ce799ce2ea28bdc46701251d163a287a8a2f31a5c170874ea2ef06148a68038a2eb10f45015173857e0adc0b05171849643020d1c5390ac2068a8b7c50f08a945b61e783a8888f00c401b8447115945ae01b803109de111c2d34c5583fe10d433a44d7856a13ac0618c5500e5134e26b858d09a545a627784cca2cf0ddc7b540ad8d3202b411790630666043c25e9166815b1a6419c80ad021e459e2b38464a2cb143c80f51638b66058c0b0822b045e0cc410182bf04920dd28b0c4f509da0eaa8afc5210a3e158c25c83aca2bb162c2cb841ca2b7114480ed01d070d456619d856b0dea1eaa84dc3110ffd08ee84d823aa25f0e8c89783910a82223a8abc3ad0cd219ac2fc8c9ea2ab1f8c0135153851a058a8a8c4a308a1453e0be85bd1a62052485c8161066e0adc01550cda19a453615d8160a19b00c440890cca2971df43c2858b0a7a1eac3ab5149a0da0dd28a3ce89228b3d6c2048f5293970d042b9810e933f119c047497d8a7a1e024b8c251028525a64b889a7133e25a24b8c9cb12e2015c4be49cb80a2267c4e5511f811e3f7404550c7a23e4504863514383c20dd28a0c17f0b7a051c0ce8d30a27f071c2e18634a27b16f4088513b8b8e253a501c20500f9274e38c8725142927464e9913b13a2192c501513b8c8619044e54a1b8aca1d1c3d349d3940a286c32289d2a2730cfc7f551378ea21d5c3448784a26b15bc899c33b0f4d44c62b085a709de13b4447512f886215a444784ed0b4d440e2b09102a25b15b47e8499f80aa014c4cf512ba0a21daa894c04d224f018401a512582960afc0a3512384a2063c0a4512189da135250cc17d1431261e3ad89c5133a00fc4c3511f8252049c799511d8a82169a50cc147061a05224fac17f028d270e2e185f7038a0d8c1ab81ad028e05fc0f449bf8622421a1ffc43708390fee1ff859707f5183630689f5137e182c4fb460d9386183430489c49387270c3078a18a23715bc3d451199102340a88bc3b507093fae2b78feaa22b0b14057511388c23f64232511183b6443e108815ea21b0494093801b056213640b8510b8312057a884c5fb0cd9))) (q (ReplayFast.packedGroup 6 0x166452987810f0a1a243b080ff05f62e0459fc6bf20f91d8608e8b1d023e0cb43b084e281ff03fc21a81ff08360d54074883117aa1f6c07a80c081ff07fc07f459983fe13ac15a83030b3203fe07f80f9230916661818537086a07fc27582b5083603dc0fe455b91e209cc0908a7b023e2b340918a51023a2c7403785a106d6044c1b2859b1b5a156c15882a7055a2d2c5c48b810bae35745e084e3086a157c59f87850e22176c52986d1176214dc2748598967f048453d811f159a047458e81130d3a1aec35b8bbd14a614c4272912a91e309cc08e8b1d00de047c1b2859b0f621ecc60b84e314a61cd45f3455b84e646f46d6855b024229ec08f8acd0246294408e8b1d00de044c1b2859b06de0d5485b8d0317aa414c87d8421176245ec5a5801b11e22ef459f878514a6175429b87af02ee2f04095860b03962d4a8bdc273237a36b42ad917aa37b047458e811f065a0c942718d5d171136b608f8273159a047458e83650b360bec1818b811b5a294a8bdc12114f6048c528811306aa414c2ed8bb0a0a72f542748ca8967f1a7435a8a530a6e1daa2adc12314a207ec0ff8b4b0bae2f02139c06f02460474089811f14e609cc06a82f5148a156c2bc85830afa139426f84e909d62ce459d8b2b167e2efc60684e3110e40041b981fb03fe2bc42ec8b3ca003047415885db15e1221e2d0836b023a25944ac87910da21c4434e86b5110d30362d0859306d60d74374848f891e1c425dfc11d023e0c6c1908b0f15833574271455b823a09cc06a8123148a0bd45398113023e156c578801b03f60ac45df84e315822cf43db84350f1e0c6c5878d5d167e2c4415881fb0036047408f836506de00fc0d480c50396205c095885310011e3e158878e9583048c08e8a45022616941b786850cb21b045988b0308522b0418e8c0d23792efe53982b10246047406a8a4505ea044c3d883210f1d156e08e827301aa048c5228a7300de044c08f83650b362efc2ad8347054e0ad41568b0f167e2c242eb8b3d086a3574271878d0da21bb459d85570f22258c4778ab31b5b1adc3c2478d823a047c06a8d5d09c6048c522843505ea168408987c7197e2acc5a087510d3a36b43b5895512ae18ec477878d18a935762d0859306ba1bac2478cbe8ab709cc06a811d00de047c2ad831d06360c845818b0f09c6056460188d70cc235747f4c59306d60d743d382970d2e1d526aec7971b11235e2c9835d11ad300e1b2859b0f022b9e3b0878491af1eac3d4868f04511b062d2836f0cb61a122adc27301aa2efc091811d148a01bc089811f06ca16942cd836f0d8207dc0f881ff03522c0c59e8c030d0a176431e865d0cb62cac59884e3226e10cc2ad87810f262acc4a146c184e603545df8123023a291417a8a730226340c40a8ca916561b042ed8b3e910f1dac5a046c184e6035408e8ae7161229cc0918a4502262efc17a8d03102a0d546548b2b0bb22cf4416839d110e0dcc46b8959135a40f41b2859b1aba1e1434e86c1167214c423a4ae7822609cc06a8bbf05ea340c40a8a7315ce031223ac0c501da11d400989de9abb09cc17a80d500de047408f8ab316821ebc3b586a10c161a7458481a90f5a085416e4ca9803a03125dfc11d0f6e1ed459e85d7167d2b9e08e827301aa0d942d2859b06de2b9c3db87b3167a2fb45a04ae784e6047406a8a730246291400e8b2b04620bd4089811f0b4a166c1aa882d01da06d45738c1116712b9e08f812122f52b962518454926b1adc35a80928f1f006c0fd900084e7047c139878f15cd23763c087850d121d8a3c7c59b06ca1e043c286890ec21d8e2fe87568ec3164c1ae873515aa123a139c11d023e2a6418f8123146a29cc2d2875905ee09cc57282b509d61d843a8876303ee07c40ff8aa915622b8c32d8d5a8ec71d643a884eb056a1ecc08f8123146a047454c859302260d741b9839d1282247c42f87090da21eac31e8d5d209a2b8c32c865b15ba2ac402981d88ec3047c08e806f0b260d746d187610f4e138c08e811f1532157c3d98123146a044c3c78ae303fe10d41b9841b12821d8c385478f823a047c54c855f0f66048c51a81130b4a0dbc342863d0f26257c4b1896521560dcc38581f10ec62ac4477865d08522b723b0c7b3023e048c51a806f023a044c2d286d10e1224d44a0895b06e607dc0f881ff15522ac45718d5b0cb618f43c784e284e71d6453982730ea21d8246dc6bb15bd1d86037811f024628d435c8c41003a006c56b85db15491ae609181210952176c01844a982460484019439b8072006c62042738eb216842c9836b06ba09cc3d587a70e2217e4344875484e71d6408e811f153229cc03781210dc61bac3748abf0166025c65e82298bfa1d52037c593023a047c1b2859b06ba0484389878107361e9c3d482730dc61bac37480b300de12a416c8a730d7203545298ae1157e027411446b9823a0484059859b06ca1c4c3c08b41161e2cec04d8229996a32a43ad82290bf61ae465b44a9823a0484059859b06ca1c4c3c08b1d178a2efc5c4809d196a1d6c3868cb680df1c4c2c9835d0f4e1b443d4859b06ca1e0408e81130242141c287850d0ebe1ef43df87b300de035c53490e91636137c47388db095101be3d9811d024202cc0918113023e2a345198abb1596025c153832509be12a465a88dd207e) (q (ReplayFast.packedGroup 6 0x2e9a23ac15104e6036c06c811d023e154c27185511526198c543831d0c7a0484532854f152e303454e82b5024628bc2008a9b086a07fc089904c880309cc0a880d901b6047408f85a506de1a1420085530aa2138c32c8a92880309cc0a880db01b211d4200811d023e16941b7868517ce2a7c17b852b0f66048c517812114ca01bc2d0836b022623bc2c4895710361dac34e8601151e00743308a9d0bae1c4401c8c410f2e1d42330c11d0242047c53282b50189180623a811d023e048c517812114ca17542ec8a9d15060ad400d80c488eb0474090811f14ca13a42758a8f0baa2a72200c151023a09cc06d80d9023e16941b7868517ce2a7c17b87b30c7a048c517812114ca01bc089857b085210cc5498a8f0cc219742ea84e3150e2a7419081f1056a34aa0a8c27300de048c08e8113023e0d942d2859b06de1ef40a88a8d147a1d8423a8aad056a10042bd843508522c7c58b86850cc219745f6863d09c62bec3df832b03e20c0c695440184e61ef423a8aad09d60ad43b0811d023e0544546852d024628f4089840109c6154c2c4881b0c0232a43b28b1300361764577460184e61ef423a8aad09d6044c08e811f02a22a3429687610802138c2a988ef123a162415a8123147a269481e8b1f0eca004c3e9903b18a9100613987bd08ea2ab427582b50ec2047408f8151151a14b40918a3d134a01bc81e859302260d942d2859b06de0d7438288ef0b1224fc4ab84010d0a1eac58f86d10eca1c1c009869d0f0a1efc3d7860116dd10063b082730f7a11d455684eb023a047c0a88a8d0a5a044c38285891036200c477893f056a048c51e88dd162e10043608be715f61c2c3df81f100aa1a7c654807116321ae458948dd8cc210023b2c81b0189105e3d585930b4a105c25f8d6a8e0b054408e82730aa22c5c330854f16361ef423a8aad09d60ad40918a3d0b2616941ae84010f561b44384893f20a62c4c1d18ea88803054408e8b1f04e61ef423a8aad09d60ad408f8a8d0a5a048c51e806f0c7a2f9c62a87bf122a0c0c87d89370f5e1a7c35086090c162c645828b15080206a2330c5a506de196434244758ec204740a88273023e198438284750a9e154c58d8c0d09c51d8608e815100de047c1b2859b0f621ecc60b84e315ce2c8a382c11d02a2047c13987bd09ca137c2748b1916362c4c60684e30d7217546ce811d163e19840918a3d06de0d742ed8aef00360ac403a87fd1062108448e81750cea053431e864303d22bea35cc11d024628f408f8a8d0b4a166c0208c111629198608e8123147a123e21a8433163e1754589447584e6047408f8151151a14b40918a3d0f7a044c47788950b12255c42a904f214a206c23a8b1f0bae17545778b13056232a223ac273023a047c0a88a8d0a5a048c51e87bd00de0d942d2859b0cde07fc23a869d0f0a1efc3d786090c162c540d4848f1632100458282ad19523044589440186ca16942cd836f039610042de813b07161782247c11d024628f41b2836f0d4a2c140e5812b02762bbc00d82b102ed11d608e8123147a047c54689a5207a0d942cd918316461e1435a86b716322c1415682fb195211d20a8c48f0b360d9446e8150873717f489b41518246047c13980d714660e6c567843503fe047424784e30f6205442aa87bd00de044c3df87510a56368c3308aad056a13ac20d88ef0eca24fc38546618246047c51986b91882007400d8ac30bb62a8a2adc79312c218ec33a439b823a047c24784e30f620544091827301ae28cc2aa87bd00de16941b781210d0a18f45f387930f7e1d444af896312ca14ac6d190ab0ab62ab42eb85d507362a8a2adc123023e28cc08982b509d61c2c477876508520dcc56381f10cba2aba247c1510246047c13980d71466155403785a106d6044c2d2836f091e2b3c34286c10cb2194c5f38aaf158e19843df81f100a210a46498ca10f661e5c65c8c9d0e22326455687030e0a4352247c11f04e6035c3de806f0b42164c1b5811d06ba04843b0855b155a35746068abb0166025c65e8797091d156e31e8123023e035c519843503fe1edc2aa87bd022613ac2ad811f06ca166c2958ad314a61e023b0c27301ae047c0a8859306ba1eac3d486d10d1e1d8455688f10a562b4c529c7350cc123c613987bd09d60ad4091811f01ae28cc21a87b70aaa044c1b2859b11de24fc383869d0f0a08a23b0c59306ba1eac091811f01ae28cc21a81ff0f6e15543de811d02260d942cd81211aba303455d80b31596025c1538cb509be1c343c28cb71a761efa330c11f06ca166c295852715a62b2435787848ab723bc48e867482a3048c08f827301ae28cc4cb87bd00de40f408e8349065a03ec07b8329064a138c5578abb0d8235745678aad086a135c00d80130fa62a8c4248c0302b2054446b8d230cc21e5c7f44273823a047c1398b1d0ec22f042ad832d0652138c3608b608ab7047c1398acd023a2c742d2836f0ec22f043428be714a60c0c29b863d024229ec2ad8bc309d60ad4478812314a201bc0898beb09c6157c3c9896312ca23bc1b9842903e22edc32e8b6097d716941b786850246294408e8b1d02261b0432c8b61176e07c42ae8429083516462af8590926f24dc3854be786ca166c5f54761824209cc53d855b178613ac15a88f1023e2b340918a51023a2c7408983650b36) (ReplayFast.packedGroup 6 0x1ed42ff89030e162f144a0862706e607dc5a942fb822e019c099812314a2048453d8ccf00de17fc08991bd05f630543a48bc10bae17545a58039003630e217dcccf237a045c0338133024629440908a7b023a2c7403785ff0226047c2df919f1616138c3d882fb178207fc07f83730afa13944ac8bbd0ede1ad45e242fb823a047c667806f0b7e467c5858b1909c5045e0338133024629440908a7b023a2c74667806f0bfe044c08f8351054e0ad4156895f127a2e046ae84e30abe045c35b86bb0f9e2ef429b84e50ede24144ab803f008223bc5a981b5086a18a45e04117824229ec15a893d054e257c1588b4b069e01bc2d083650b36175c6778bc10efe0c0c3e74067824229ec03785a106ca166c34e8117178a1dfc03382a7056a257c677893c80cf048c528806716a607dc099812114f6333c08982fb0b0615f42758383127a20b48de835485f701bc1b2859b0d3a045c5e2877f0bea048c528806716a600fc0fb812114f6333c2d0811d023e1af45d882fb0afe14d42988b11036a2ef400d838b1696125c34a85d285f7048c528812114f6019c5a986bd176200fc0fb8133023a2c746678113070624ac414882d003620545a580c10bb603dc49e87b506a9045e0918a5100ce2d4c01f81f7024229ec08e8b1d199e14dc08b893d09d60ad448080f70d9d045e0918a5100ce2d4c0fb830317821ecc099812114f6333c08991bd0bae17545a58bb10562414c1aa40678266048c528812114f6047458e8ccf00de0bec3e787b30a6e20ac1a781fb03fe2d2c5e085d70c5224f45d984eb085e01040338117105203e440a80c090570bec3e7812314a2047458e806f0b2616941818bc10c522ecc217804110561f74038805100a62d845db865d083920ae0918a5100de0bec3e78303178218a45d98133105603b2181c5370f6604cc0918a51024229ec08e8b1d199e01bc2ff8113023e166421a893d237a229c48e891f0c7620c41b98b23054e2d2c4af85db1aba2ec427184e90abe23a217dc1330246294403786270c5e2f045d980410a6a0bec415806685f7048c528843500de17fc45e83f08267333c0918a51024229ec03783650b360d3417f80e705f60c0c5a98b81178a189c30e8bc113da006c00e813316962ec434e87ad0efe1a5c2e949ed8246294421a806f0bfe01d4418891d0ced04ce5a9806f0c3a2e040918a51024229ec4f6903d003600740098b4b17621f4c09d883d0266174c3588cf697131dbc21790508e9307fc21a8748967f047c0918a35159a333c03781f703fe2aa43138ae29617164c1ae87a90f4e1a1c85649358c4a46e2484c4351212229a45cc42f0082225445c83f08ecf333c59f806f233e1a742ff811d023e048457384e3126a047408f8a8d065a15540918a330f7a04843df91b90a561d9c4a6895512b618ec3c887930da218f44538acf0bae17545858aa2967f01bc8cf869d199e17fc091811d023e048406c80db145e299457384e30e4a154c1908b3d153e0bdc3b4894d12aa256c31d87910f261b4431e88a71536175c2ea8b0b15052cf6090811f12692bee08e811f199e01bc8cf8ae709c62a6418f8a730d3a044c16891bb05b21adc55c82ad216e427c11c4ae3823a047c57180d51679295e08e811f199e164c1ae87a709c629cc0378123024219e42eb85d500722cfc57d801b0042295a59fc11d023e2a9406a8af096331c3458c4b2380360ac403a80e706e52c660918a51024229ec03786790bae17545a58b0b8072006c57dcc41187a1e2461b4ae78b260d743d487a715a717cc859493d999e24f45e147cf999e047408f87ce95970c843c84abb9ffe0552529c1c70359258e06a8ab8927b047408f893c92bf333c08e811f17122c2c06b8aba8c5717d43158ba2926f1d543a8868f1fd5235e33188d6921b16dc2fa867920ee1ffc399863091e3126405848dd8e662fe23ffc5f30cf2199a3b5c691097e11923b0c5f320ed1c7e0ff86728e0f07fc21a890c8e0b13ac61646c18f121b8235cc68d049e08b2330c22d0ffe118a304c193028d156e33191b6882f16e438685dc8803078c0af439b8b721c342ef42738bda32020a8c1510e3e1c645a14151a1ca2c72037cccf0246047408f806f04e6054406d80d9145e100454d81ff086a105c1cd863d0c12138c190855a8c130e6c31e8417023e09cc0a880db0246047406c8a2f08022a6c21a87b702260d942cd847518aa2474477852b0a4e2a7c54a87810f0a1cd43574601a00e239a2c2d0fb0ed90e6e20b811f04e6054406d8123023a03645178401153610d40ff87b70242299403783650b4a166c1cd8785153e14ac17b858509c61d441908da30c122a4430084e509d22a546088a8e8c030474090811f14ca168408988930836256c15382b50f222a2c54e86d1197d16162cd83650f0a235a23ac11f023a048453284df09d62a5c6068a9c8737105c08f827302a2036c091811d01b228bc2008a9b086a07fc3db812114ca01bc089869d07362a7c29582f70ed6255c47784e509be13ac54a8a97153a1aec6068a8909c60ab42c2439b86ca166c3c08689167e166c1b287810736047c2cd83650f02048439a86af0125105e139815101b6047c08e80d90b260d742a785530a16154454b84e31526105c08f827302a2036406d811d06ca166c23a82f705e22a7c54487850d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x17d408f8067159a047454c831f024229ac667836b02260d7427191a30eae157c34b81051836025414c8abe868f048408f806714d62a9456b85db127a0ad427583650b361dfc34e870a813306d416b811f00ce2b3408e8a99063e048c51a806f0b420dac0898073106202641a3893d0e220bec3e3919f1572305c1788354868f047c0918067146a0b5c0398831036a2b3408e8a99063e0484535806f06d6044c1ae87b5056a135c1aa8095012e0bcc1788abf15522ae414c861d0c5a0c0e11185b48133047c0918067146a0b5c03987f912b620c4566811d15320c7c0908a6b199e1b44181893d09ae025c04c80f9157e2b843c886f509c50c0e0da811f00ce2b3408e8a99063e01bc08982fb06060d5417982f115522ae430e862d01fe1b8c2da4303823e019c5668ccf00de04743db87b1182e2b8c27185f50e6618842da42fb8242047c0338a6b054e0ab455f8ab91aba03fa0dac2d7023e019c5668ccf023a2a6418f8123146a1f3c17d85770a6614bc0da8adf06060d1c271875106a2106c03987f907e2256c867441b8242047c5358123146a266c81e801d00262b5c4ef840b8716353a1f8c2fb0606047c0338acd0f9e0bdc3d9811d15320c7c0908a6b00de17fc2d0836b02261fec41890fb06aa1da415a869d0e2224f21a8c11d023e019c54c8123146a164c2d2805315ba1074033811f023a2a640918a3500a62b740288ab1199e0d1c27182fb06060b5c566806f0bfe18f432e859120222b8a1a3c11f023a019c54c8123146a0d1c56e835100a2235c558435180ce047c1a38add0f9e0bec2978adf023a333c29981b50aee2b3417b87b305ae2a6418f812114d6048c51a811318362afc6ae893d056a1f541aa87dd106601cc0828011003a026456b8ae10746225a1a3c11f00ce1f3c17d852f15be04746678533036a15dc56682f70f660b5c54c831f024229ac0918a350226014c60d8abf1aba24f415a87d50fba01cc00e885115ad0c0e3e7811d023e019c54c8123146a2b34667806f0b260d7438987190eba03b42718add0f521e9c02985f32166326217dc11f00ce2b343e782f70f660b5c08e8a99063e04845358123146a333c08982fb0e32138c0768add00a6157460d8705157e357449e40ed8e26164c1ae811d023e333c3e78067159a1c6427187a70da21ea431e806f01da197c38a86e320ed0bee08f8067159a0bdc3d982d7023a2a6418f812114d6333c03785ff0b420dac089876d129a255c4ac895b06e60a9c15a82ad157e24f455c8d5d09c6157c3c888ef0da2139446d871085af047c0338acd023a2a6418f812114d6048c51a8ccf00de17fc08985870afe10bc21a8429036a2b8c56e86290c4a1f3c55580ed0eda25641b982b1056a2a94099c5d7127903b66678593023a047c1ae87130e3203a627186590f51019e667806f0bfe04740338a7301aa03b409980e9068e0b5c5df893d09d60bec3e78ab30f5e254c40a80c5199e019c06a811d0246291453980ed026603a41a3806f0bfe0b5c17d8ab30f9e1ebc4ab90531656255431d801b15e217644538ae285f7333c03380d501da04cc074811d023e0c84271831d1606048c52282f500de17fc1818ae3086a0d440d4862f0c5a2cb4020853505f6247445f83f085f7048c08e8a45086a164c1ae871f0c7a0bea1a8c435007e06fc42d89150ced0c0e2c9835d0c42196c17dc7a902221eaa099c123023a333c03380d5148a01bc3db87b315c62d043128b2d0082302a076c123023a333c03380d5148a01bc2c9811f06ba07dc0f881ff03522c0c57186190c4e03b432d87a90f56045e347875481db048c08e8ccf00ce035452281ff15c601bc08f81f7035218a4596862715661f3c17a85ff02a21ebc4ab882d01d903a608e8ccf00ce035417a8a730226047c1b2859b01d215e42be84df09ca13ac2748b3b167224f45958c0d2002138c1b988870e2646ec35a877e81d30474667806701aa29cc03785ff023e03a415382b5055a2c3c49e8b091aba138c07f87cf15661d448dd87af12ae25344ad81170aae2cec3768a570f1a2b8a08bc123023a333c03380d5148a044c47784350f222b8c3688a5681ff01bc2d083650b361f1c35b91a30efd03a6091811d199e019c06a8a4505ea29cc03785ff0226047c3ea90b706aa18ec82980ff0f1e03a408b841b156614d40da86250e922b8a08bcccf00ce035408e8af1165601bc2ff81170ce617645714117823a333c03380d50b26169431e840b083a2cc2074c11300ce0bd485b80ff06e625643ea863b0fba048c08e8ccf01aa291403785ff0b26047c1ae80e900e215dc01f8041035206d431786290f9e2b8c3b6871f0e26054431e87a881ff048c08e8ccf00ce035452282f500de17fc08f842f086a06d45718629035200fc6584067999e01bc091811d0226047c0908b1d14f629440998067022e0bec49e87b509d60d442df919f1616138c19680ff06062f02074c7d508361f74074807086a3048453d82fb127a13ac3da81170266048c528811d163a333c0378113023e0d942cd8351178216640ff843501fe2f1419680fb01ee1dfc27184d70bea1ccc00d801d1696174c5d84351823a2c74667806f0b26047c1ae8351065a0ca42718b610cb614c63d487ab07071a3c5aa4351824229ec17d893d09d6045c03381330246294403781130607) (q (ReplayFast.packedGroup 6 0x15fc2178ac50c52189455587bf06e625643b6409980d2333c03387bd056a13ac0378123023a047c51e8a8d0a5a0264577801b017e03e42178435162a2c7c07ec62903520bfc01f892a817f047404c8aef024628f40348067199e01bc2c9835d017e10bc21a8a69162a2c7c3d587a90c2e189408b40bf8f7a04740918a3d0036047c546852d056a13ac3da85ff02260d942cd876512b2162428687af0f7e1dfc3998b54813304740918a3d199e01bc08f80991b3a07dc0d48629162a10bc05f80f88133019c08e811f151a14b40918a3d00d2333c3de82b509d61ed403785ff02260264271855301da030458940f9999e019c08e811f09c603e42a98a8d0a5a01a43de84eb0f6a01bc2ff85a10b260dac08983650b360d7409088ef12ae1ebc3df877f0bea468c3ab86970d2a07f404a829909a243a207cc3650b361c4c3bf91b8818304740918a3d0226176406040ed803a10cc300409980ce047408f8a8d0a5a048c51e8069199e1ef427587b500de17fc0898099017e03064848b1e817f164c1ae86790a610266667806700d201bc08e854f163615ec2ff859306ba026433b8b1f0cf21eac3d486ef16a9026608e8551162e143408f8a8d0a5a1ef415a84eb0bfe164c1b2859b06ba245448b90fb21561ebc38487bf0da21dfc3158feb121a1eaa034c067199e01bc2ff8123023a044c08f812100d2035c29680d9147a29bc59080990bb6175c589848f163e13a43db88a7123a414c47782a70aa62b044af409980ce333c03480d7023a0364590812114de048c51e806f023e2bbc00d80990b7e467c5858b3d09c646e46d78c408133333c033806901b2048408e80d714de048c51e801b03f62c8403785ff0b420dac08f8711091e026403a803f008206a458a862f0c3e462c3df86e30dce1b94347815121d202cc65e4099823a048c51e848f024229bc00d81fb05621ff44188815123a19dc58f85d501f22c4a034c067199e01bc2ff8123023e030404c806901da1ef451980bf01fa10d42198acf0baa2b0a07ec123023e28cc551801b03f603f403940bf8246047c5198aa300360ac408e8a8d0bfe03d40298ac702662b3c453891d17aa02fa099c5930246169409085d50cf200e420f8c1d01ff132c1d540fd8246047c5198aa3003607ec15887fd1062205448e8677159e175456180f989d20312076c06701321b44667806f0246047408f812101b628bc53280ed15060ac40fd801b01f22a6c2ea867900722a3c61b84e9086603f442a817501fe402403940ff829a047408f836f06ba074c0f48a8681fb047c091811d145e10cc0908a6509d2164c2d28831111601cc1de83970812107c54940f9823a048408f8ccf00ce036c5328123145e006c03785ff114e244c48e895b01f211d42718725159503e65ea82b1018901a66678067018201bc2ff80690bb603e481e8123023a044c08f87bd1466265c5468acf158615543db81ff086a229c274801d123a20c444588ef00ea0efc2948527001a2e6207cc067199e01bc2ff903d02460474089811f0242036c517899514ca2a6c54787b703fe10d445384e9003a247431d8831111601d41df800d0006228c07688e90a523352076c067199e047408f85530a9e138c6068a968183047408f8aad01b62a7204cc0670b420dac3b3871080d3047c03485d715a101a60338ccf023a047c06d85d71539019e6678123023e019c5668a35013207ec0ff8aa515c604cc03780670132333c08f8acd024628d40ff8ae300d22cfc3e781f7155218a456c8533085e188c30c81fb154a07c4558834f06a6047454c812114d617fc089835d09d603040618095012e03e455f88ef1132255c4728303157103060338099167e1f3c08f8123146a07dc554806f199e2b340ff8ae30c522b64299842f069a0d4c08e8a990bfe044c409881521f6239c3b6855d01da2b72036c0f501fa2dac0614069823e048c51a806d00d2311204cc11d023e019c54c812114d6048c51a8acd199e06d404c80f500a2014c5588add0ab60bec1a582f1157203fc49e84eb018201bc08f8067036a2b3417d8ccf05e62aa43138ae305ae17fc40b863b0ced0bee08e811f199e019c0da80991532048c51a80511562014c56e855b09c61ec420d80fd01ea2b3418f812114d616841b58113068e0fc449e82fb073a340c4ad88150f22030c36884e50e221ad456f43f189d60ad468a43478836047c033811d1532048c51a809900a22ac466780fd036a2b3418f812114d601bc089801b003a2a9456b85db127a1ed415a839d1a06256c85583470bea135c1f884e289af047c1b7835d0f221e4c36a863d157e05640f4441b823e048c0338a35023a2a6404c8ccf01ea06d4566831f024229ac4cd806f207a044c1b2859b0e260b443bf85bf1616138c3d8872315f624f427582b51a0620541a880c2813306d416b811f00ce2b34667811d15320c7c0908a6b024628d44cd806f207a044c1b2859b01321c4c168877f0b7e2c2c27187b10e462bec49e82b50faa1f74039835180262dba04cc11f00ce2b340908a6b024628d44cd903d0132006c0098aa50fa620f41a882f305e22aa409a8ab9027631c21a8c121023e019c53581b5024628d404c801b154a007456b85db127a0ad43da8acd023a2a6418f806f02260d54681883321560d1c2fa835107e31ccc2e9435180de) (ReplayFast.packedGroup 6 0x47408f835d00de17fc6678067007a036406d806d09c601d403485770af615445498073153e0bdc3b689550c7602643d487ab0bea045a04cc11f02460474517863d0cb21c7c54d4073823a047c667806d09c6019c01e80db01b201bc0918a2f00e617d4399862b0b6a2a4431681a900863172039c3650b3601ca03ac3650b361c4c3af807395ce1dfa034c11d023e333c03684e300d2019c01e80d90242036c53284eb024628bc3da806f0bfe164c089835d00ea0d1418e8a87018601cc54f876d12ae23bc217843508522a4454d8a930c2e196c49b87a880e701bc03487b5199e019c01e80d901b60474090811f14ca13ac03a834500da138c06180c110ba0d240918a2f0bfe164c089835d00e623a431d8099152203a405f81a881d3010c0df40998bfe047408f862501322a6a061c11d023e0d942cd852b0a52149c54f8a91152a186c31586af0efd026608f8123023a229c5174075823a047c667806d09c601a4033803d01b2048406d8a6509d6048c51787b500de17fc2c9835d00ea247c04c81a905e607dc060857f0a5614a454f8a910c4a2a6c339863d0c561ea2060c9590bfe0474089811f0b121db40398a9e8133047c091811d145e044c04c8589085e10d454886291535026608e811f018101d60348ccf00ce00f406c811d0242047c06d8a65056a048c51787b500de044c04c81a900ea03062958529153e18bc5484075999e047c08e8067007a036c08980690f6a03640918a2f0242299415a8099035201b427184eb00de17fc2c9835d00ea2a7c05fc61d0c4e18b454d87070c7a2e8c3d4409985e607dc1b9407580d2333c033803d01b20474090811f01b6299415a84eb024628bc3da806f0bfe044c17b876d06e6255c0ff81f711de2a6c0d4842f0c522a42036c069199e019c01e80d9023a048408f80db14ca0ad42758123145e1ed403785ff02261c942a9832100da2a7c29582f70eda255c4ac88ef06e610bc21a81f715222a6c31481a880db00f4190806700d2333c06c811d0242047c06d8a65056a048c51787b500de17fc089806d0a522a44312862f153606a4179874880db01bc6678067007a036406d80730642154c3928069023a048408f8a65056a13ac3da811300da2a3c449858912b6237c40d87930f221b443698a9700ea112c2884075823a048408f8a65132a048c517903d0b42164c26684d10746025454980c30c8e0d42039c11f02460474517842f086a2a443128a9a80db00f419080670aa61c943c38069199e036408e8121023e036c53282b509d6048c51787b500de16842c9836b02260d941ae801d0866224c2c4895b10361e4406186d10daa1b4c04a8a8b152e134414c86992342198201ec0690f6a019c667806f02460474089811f0f7a13ac15a803d0b7e467c03680d70a5a28f458584e30aa603b4033811d023e333c037803d0b7e467c03680d71616138c2a98123147a14b403487bd09d61ed42ff81131172019c667806d01ae047408f806f007a16fc8cf8b0b09c6154c0918a3d0a5a01a43de82b509d61ed42ff8b1500e603f408e8123147a044c58f84350c0101ce08e8b13024628f427587b500360304577406d80de00f48cf8ccf00ce1ef481e8123023e28cc4cb806d003a004c56180730a52149c2838ac513be102c564407380ce333c08e811f151a048c51987bd00de00f42df919f1616138c19685550d3a01a415a84eb0f6a044c0398075127e25044778373085e10d45628acf0c5218945554075856a13ac3854073823e048c5198ccf00ce1ef4036801d1586006c55181ff0bb22b3a036c11d023e333c037803d0b7e467c58584e300ce2a342aa812314661a7403487bd056a13ac3da85ff022601cc03a8acf00da0d340fb8aa70c52189c5628b890f7d01b608f81130f7a048c519811d151a155403a8acf065a01b421780bf126a2b1203ac1ff086a01b2039cccf00de00f48cf80670a0e14141578d98807b047c0338ccf0132035c01e8aa7024628cc0398acf0aaa01a43de84eb0f6a01bc2ff811300ea1efc3178ac50a52242203ac067199e026406b811f0f7a048c5198073159e155403484eb0f6a01bc2ff81130a56242201ec123023e019c667809901ae28cc3de806f06ca166c074852b0a52149c28287bf158a2b243bf861b007a006c07c8aa2807b01bc66780670132035c08f8123146601cc567843503fe265c03487bd056a13ac2ff903d023a03dc07a805100a6030c5578ac7102e156c3ee863b09c601d4339863f007a2dba07cc11f158a265c0918a33207a00740098ac313be174c1c586951a8903de091811f146610d40ff813081d3048c08f8067199e026406b8a3300e62b3c2aa80690f7a13ac3da806f0bfe044c4844073823e019c667809901ae155403487bd09d61ed4037811301f201cc55180f70b12206c091811f14661ef415a84eb018a007407440f780ce333c04c80d7023e01cc5518123146610cc074c5d9158501ce0378ccf00ce035c07c8123023e28cc2aa80690f7a0ad427587b50b260474089835d00e610bc2148ac5158e18943df80f70e261c5c07440f781ae047c0918a3302261ef42aa80f900e610bc56286250f7e18a4555801b03f617fc05f876d01ee254c40a80c281f3047c29585290f7e18945624073803607ec036c06d0b12200c03940bf8246047c51985ff0226))) (q (ReplayFast.packedGroup 6 0x388a585c26519cd2c261d78467070d0fde0b283f6960b0f845eb4a3d947a2ea2581c4150759193e3c3864e95f73d042df8f3c814308c4072844d012602e405043718bde0dc2578c27706e92bbe424815495d31afc3a74a7b86ee29ea573c3150e9d1d9e3b3862695c70ddc5cc4ae181c602745d44adf9042038a56ec0f515b7425480f4ad98462153a56bc8d111462b3a568c8a120362b3e68e8386918709947ed440d91861032566c5b91f09250e07780928b23250c2c84acb8df62b2619d911a958f0fac5614ac584d21b021e6c3cd09660eaa561c1b714c52b062b0851a957f16dc7ac433388123ca2086c33302192ae61bc8b6e956f16e47a04ab38b723ea2558c5b10b5e335a460c8c10b92170479348c19ede170c78a440f912623042074aaf916622ea556c5eb1e7d2aae2f58fa8955317ac7b84aa78b7216ec7b94aa588da14d2547c5bd151d2a8e04e80e2953f16dc2de8f26953b0de45ab88e8953716dc7664a998b6e3bc254bc5b70b723e8a54ac00f001a38823f7c7ef10792a4e81888e8951f16e47954a8d8b723bd24fac0f513e92a2e2018d0695130fac0db804e950f1e5c3ab4a8388da454253dc3eb1731240e0948379120529ce4748cf922a129be251846d17b623a2535c20f022d29a60cd8bde8f9704a428782d90bda1f2c4164a658062204401b4a5791e61af2529c1e3201d29460b2840091bf237c2894a4583c6030a02dc7f100b528f6071882310e128d6438821c9467417c5d24a1b894e09a46b449fb86f210240e987f293eb129c05249ed90923ef24efc5eb16dd266e2f6854e932b09944b8c16b12c740a409b4939876a24e24afc165224d25662f68ada92af0de43e94955a06e30d24a9c0571f7925461bc8002929b063c4b8494b880624124a0c75b1ac524fe0b28da0927b099c421410188da08cc08049399ff6445a49bc25d1aed24d6149816092570b642f6852c923f21cc4a5491d876a11b44804917876a2e9248ac4a3074124261d7838e920b128c6c991509207436c8a84901870e43e4474c4a3073d239e2b18fd891cb031c51b912d015d1d9e8b6818902be0584151876691b713041d548d7851602d245fce9908da3a4a45ec5af20d522e622485e4914f096c187808c81c30394070489990e223da445c305037d221e09b80290fce20f242ec28902b9215e0b2813690a345cc12d4839a2a200241da901c905b1d6c397482b8272184c47d88388c430dd419b81be8c3f09041ba4605801e187a080c00f020218843024829a01a114240dc3b50f71205e84190ba902b131420e481386b60da40c1907490070cfc37c47fd865e0dd23fdc3cb00651f762d887dc81b31fec3fe8a8901b22c223fec0db12c51fee55b8b8101ae2c123fcc83f039a2ba409b47dd895a458423047cf894e39da3dfc27d222a05823dec5af03ce058c19d866c8f771e5c3a647af830a05823c8c8a3070d1e3e2f58e948cf7104c33d91568f1b048408f808a8ecf0e8c3b3878c8b0f228c44f887311fa3eec2c386aa8f1b0e8c2f2843b0cba1a123b7c4ad079a0eaa3b6c13721ea20ea3b4c33f0f511d9e10385e48ecb14f4364475f8832158c2b4841e8ebb1e1c37c474991fa1aaa3a3c83f10e61c52399c2330e291c7e41e88710e2b04dc0b28da91f751c2e144822a8e13062401b4707850e08aa382c5cf0df51bbe1bb812511fe003c00146cf879a12d41d546bd8e021aaa2e6c5af0b991ad61198d608b9b0f342e685a70aca199233bc4b108f6118233ac0b9005119ce7fd83868cc30bac0d44659870e43e41cf463f85d608b231dc40322d918be29c85a68c5741842284627879e0eaa312c807014500b6119802c8c3f040430f86058712228c44f883f11fa181409c461f8c0e180c09c861f0d590406007812506ee3fdc47f810111fa20fc356860f0271188e26b88fe8c43003c30386030272358c30fc8fd1075187674e85ed1d29180675085ed1d3d166624c858784ba1c0437d458387c242ea2bfc3b502d61ee22bec6630dfd15ee16c850f180115e628e803c8aef08cc2ab455b8f761aaa2abc2d90a1e40ca2aad06509fa13cc1d244f9811613e4048455191a245922a7c12921ed14de09489508a6b0dec49c453386ee277a298c0f7035914be09490dc8a5b04947f84529840e323218dc11b221904ce2e1813280e70c6c03945238252000a290c17d2199040600781008a23171c86f450d8b9244ba283c37718c913ae0928c2289c700f44fd44df8d1631f2037c1f300dd135e1bc91a6891f00145ae44758bf24202229c5f714a510d61bc8be0885f1714229441f8d32119220dc5fb231d102e2fc919087e30f548ca43bf8be62e321a9c56119a50d462f98b8e869f16f44fa434d8b7a42d21a5c68f20ad0d263478d42868f078c88443458d3241a2036c33500d90c0e1a0919685f70de48b342d7a0ce453a151c4f119c107fe19a8a1a83fb151c64841bf8d3208ba0dac5c9072106a634c822c82a3152c42b4133838e052a098c16102c605ec0bc9142822f10f403e41138cf2177a07ec40903a62e0a07cc5230b16148207bc0c7146e2ebc05740ed894e0e7a074cb7b1089030e149816281831a4c145822a817f14f43bf409986161cec3bf407582320ab485b407385e20a8c3ea406f8c8a19d2036c74700d315943d440678f0a2d543bf403d8b26) (q (ReplayFast.packedGroup 6 0xab411884d91cd616f40a481931b6d136637086df183e05543d881ef09b220025cdc5bd0292064c6e14b4b96962b742838377182a11b4728812919622b5a5a5cadd08da0854283809505362c44006844b012a134c1be8e45094a09a45c484511736232440380a501b62e7c29c84970b1a146a588c50706ee30547c34add8a0e2b740068e4e95bb0ddc60a8fae958f16e40884ab3a0ca16540784a7b82522c42283c50714f62acc09481110b7a2a7c547846d16ae3882559c68f02520ddc5598b55156e044454b85b90ece37f474c8ac71c9d2ade007846d04661d1c56b4ab3822216e40078377156611b45a54ab3956e2a5c007812906ee393c5d381b707d61f2441e8b45015214cc3f68dfd02ca0ebc8944a7b94f616f45668b1502023c6a53dc1110a0d166623682330d5611442cc8fba94bf17ac7c0491f81ca08c4048472d801e3eec52f8871035e22842c186388a0f141c670850715663e243968ca11f61232e00780091e5e380412c875d83264302396c46d0e5a21c43ae8f4503c635dc698825d17ea3cba3aec12904ca00b47dd8f2f046243040a58193038e38047298fa7001229ea396c1292036114424c862717a23802283cab30a1e0b6439685bd0b72388c2838ea08e5b0b642878ab315ba1a1c48f870d0d0e0b6428791650aae232c4688231208e21cc6d68ba90eb209743ae872c923f119c48f8ea98bd216d256ec2d90a1e3aa456e85078a0e0b648b288d110e624dc5d44add85b204a456e846d1e8209942bd8ba9093221c43138bd11bf92b7616c916515ba23444398ba904ca39ea750c2d906ee3a842368f411e56003c5704ea985b23e14711846d22ca155c468823110e62ea4860826502fe3cda750c2d922ca2b7446888731752099473585771d012b6e1bb800d15c12ace5598adb19c316dc2dc85bd1f623cbc0808fa695672b6c2de8ce1156615dc7944ce185b22b6c2dc85bd06ee17bc57f8ce11c460b6428785b70b723a84283c46d0a0d3a8616c850f15ba412474c875b1d29388e78d85771f09338655b85771e052b6e56d8fad15b6143c16c8e2308ce11b46708fa89c472b7474b4ce1929e17a448f4b6b81ea099451e4add85b2143c56e4adb95b6119c2368e231d4236247d886870e1a253c5b58ca9030e3384188828f06ea060c0af820707353a861bb8fb11e8a1a1c5b58265046236bc2a74e2395b611b423383770a1e0b642f78aff123e3d047c285079c9e00342838dfd18fb45b41e7818918f9247e3438b6b195208c43ac821d123e1cba6d7c5e915a92b6e0948e2309322b6c7c486271c0200246d78ad69d3f3c8c16b8df495b7143c16c916511a221cc5d4809d15b5388e094845120360ddc2d685ef11a236be6588e529b5b1a1c8c44c0b981630b26d4c7712121368e33c85dc9b3b12846a14d99817202ca6c9c8ab115e3f9c6aec7d71a992cb62508b2c985b3f347e18ba5185a054a6a7c46d17b935163c386fc9a87003c8ad4d3b84b21b32695c0c50c49345611888569a0f202c681c0db014920d636686c504621c047dd88350dbd2cb64148451119223447e18873165a3582323c6470dc133e61d78cf78e02178a679c26518cd2cb61188217165920a625088291a6933be2fb8f0499cf17dc7c04119822a046404f4ce18b661da60b186f90df615ac3b44cd582ca1782669c5e304221a1265ec4a108a132de818901b11d20e048a84cb58bd63d2a658c377001a000a654c6870e1a1b12416c5ed10593286343905c962f1a1c7f38949043a2c5c3974c9984d212945d14c938a1e3e22648cf2f0bde3ca2646c127024a3b5a640c165230131f60af917500693196107807e98ab15ac3c14ac98d0e1c345644c4199e6114261cc68d0b6930de33c85e0985b05947e74ba786ee2e9a611c23102ca2d4260ec2b9052d306e16c8ae0982f12942368829187d3056252826902521f34297880b1fce029406d8d8e98231dec10d4c0d84d212945404b8f8bde2e3a605c66f0c991f463e88fda98072274600cfc31fb52fb65c6914891bf099c7ed487591be21d25d5c4a508a209945d54beb838e23325f3cf490bde3d1a5f0c5f721652f461bb8bd097b703d40714b0b9f4e17bc7d04ae182522c2a283c12906ee141c3e6852f103e3f9c5704bcf8bde3be25e2c46d15ad2b3e2368ace895740fc255457788da15da2bcc35d0b360d94176857897873b542f78ece978340a409a4bbf8ad61ea25dec5eb1f592ece2fc9014974703d45d187cc9763143c16c8adf81ea2b7c3e64acb95961bda5d7c70d082e178c1088c5a8c57307c252862a975723244688fc310e605546ab8d60974f00343e94ba3901602925c7cff7125e1b025c6c1c517552e2625288291b1d28668338a1897071a1c5b54b8185b22ea25b5c70d0d952d8634786931ec12d761f5861296af003453d4b538e1a1bda5a5c52315ad2d0634b9054967f0f243424b3d8bfa311a59cc69720f9286650c900f02fa42e40b0814904020cdc8b98374966345b432a8d20965b168c0aa402ba2e600aa595c5fd121d2b2637d86f715920eb2590c12920262c82591c3350f552c86132854f1aae055258ec12716dd2c6e2fe8f44962f1d6458b4b199f921b2a58bc2310d991e46233879082af09940ab4b158b6e3e02589c33f0cc6446a3d7c571083909f613e87ae962309945e74b0f801a) (ReplayFast.packedGroup 6 0x4160dd8f231421040e06a82f505b501c6863812706b607ac1b18103139e01c44c182130416083c4dd81bd054a26ac0848fc9139608042b88a170cd60cac68b8104854b273c09381150652041608281d682a305444cc41bd80e2260c1098a110206273c0ddc63d0c86191450b8a01087a15bc20e410594221edc4e0812510c2217c42d810513320bfc1ce81bb037a0aac15980470bfe182c4eb8a1313e6285435b87c2820b270409280f10a92152c50a860d060206f2038c103139e0d8c0f58127020a26ec10482111382284403889ab00a20ca40ea886710621f6c01f80431332429c4f9410586b6041408481650206273c092812713560144152815f1cd50a9608189cf024e07ac4d580510652075442f810502ca046c0e089c11d4231dc72f832d13ba025c15289911f9e0e72196c9c10206273c09381eb1356014419481d510be04140b2811b00c2431c63b832d0442275c17c841185560e72196c9c10206273c4d5832913d60bcc417410582ca040c4e781eb218e04940938201065a39ac0e089c100e226ac63b8104865b040c4e7805100e226aa100c28702b504161948095020a21347e7899080e3040c4e7835b218e02b44e5810f142e15342b8856d0822280450480711331041604a811b024e014419481d5109a219c42f899110660e7408282a50ab227740558a0882070d6c86381db03ba081c1028203040228444e087b70852043c4d58103142e1eac3d4869305d627ac18f82f3045e0a2c417410386b610a40ee8201040a260c10189bb040e28443db810f135627040ed90c7024a049c19681a713d60bcc417809502060304697814303f73c2c78687891e0d040e19681fb132207ac081482f930626ec08d90c7024a049c41789d70496323473580f51d4d20be0f5812502520aac84c41039ce6157c196811b218e049401f81bb10b2216c41790b702060a9406a89dd044227aa7e7c2f905fe275c739c0831331213686381250252049c00d82b103f605c417c82f3109a275c4f5887d044222de13789dc885308144c182030402076c2c589c106c6431c092812701e2266401f8e1d0496050a208c58b06c603c2038c42903d6049409380550656192c0eb886710ca20c445b896100e210443ca803f094227040e08e729f930d6c0874f4d818e02c22b9c58d024e15cc85e856d142e28247a48f429e971a4c82e4f49a18e1b4436986d91426277461c8cbe95e3431c17282df207a44445788d769e47112403e4ed785ca0bac3d34ea183b6057a74fc51104593a4634584629d073eec4358fcd01d9369619b820706e92cc60bf90c08c3316f45988da51a42064c30c81469b4716dc6d146358b6e19e431a8631062a388e2a1877e8f7717e43dd4db78a7213b42b085a69a6734cc1c94dad975a1b2a699c3952206118a695c46d1a85341e0b2876c9a070e4c1c884ed223933861e48d330bb91af635e85e29953143c56f47d1824e1f4261cc5b91871308e0c99170983f08c48194c1b81e6017a60bc25916fd2f561da816b10852b0e0928ac28f970dec3e549fb824e27ea294c37923610c6e222852883f707ec18d452186d214825d8d13112752c6e2dc8dac90af16e465444278d221c2a037c42700dd044e2db811282df215c2f1416d82de05b484e4adb81462b6c7dd4b058172267a1aacbd5059a0d52465c5eb1c9922fe0e385c3109f052c611814690130734229452f83ba0dd2283c6890b7e41f226cc7710e99055e094815686670ebc58240a182521f347f3880b08ce03d4050423d83260f3c2f14177847a0024007800d02ee2ec411e800f001a05dc26c82d703122b7412e84a302be07340f18e0901ea029440490590666017a06fc50101bd08f611e837709b204a460a81770946141c4278dfe8a0f2b7412e8ba31d3508f628384d906ee08f4297884f876a04a454e452f8b7214bc0888e008a5f2e6c6e54507847a136446581291bfa0ed454e423d86ee1364094817709462b7412e8ba30af63a742fe8ad5089622fc481417789b208f4283837709b205dc60a8f4282ef0ddc0bb8b108a0f1364283823d82ee003471641778012003c2518265196e21244388fbd02aa2ea47dd81ef059a0aac0bb8855109e2f5484f823d150629bc46483b31a55141e283837709b22c44251852f0a1e2c6c56a4b1184ca128c09487cd0a5e341c5704adb846202e4047450789b2141c72788cb88da240a283c3770252128c3e689030a5e202c2368f4104ca340c56d44d9812a112c28384d916220034007800911962e7c5d8d1411b692e7e5cf85b91761232e5888009001e13642838c1711961294134857b167a3a7a465c4a504d2232c07a80a5100e2324228846d1f09305e79082d71be52c461bb8c1516212ec63b385b7173f45b431383cf031215a42f184f109a1028656f80dd01420872588c50706ee2c442dc907f1d363ecc5cdc12917612c462838b1106ee148c56b846d1f5d2b760c4816091973a4460b8dc905ae39ba26cc50709b22b74004800f001a2e6c2dc907f094a09a42bd88ca9737389c12c8b9a95bb13642838adc9697201c464845495bb0ddc60a85b920fe04a41bb8add1e9a143c16c8adf1d052b762dc907f06ee306c7d944d98a0e2b745a5800d001e00242368e51094a09a45c4845105a60b3446488d1100e3f0c2f38873014a028c08c8fbb01ea)))) (q (q (ReplayFast.packedGroup 6 0x4940b840fba18e054486980fb00ea40f409280f903520adc09481ad061a0dd4105820d02e605c62b185650cd605c20b9d0c701f21a648898173193e199a094c0f9024a049c2fb85fb034a04a428f87a90b2e14f429d915d03aa06f44b4820f220a057c3068cee83ab147c2cb807d0d0a05ca094d0c70d3204942c785630aca1584230909b025201f43428170825315942b1858f037a25a4107910502be04a20dec125024e39d4735910f13a105ce092851f0f5245740b8c96913a239d20a8c075218e049409380fb05023c0a03ad0c701f6054419c807482a3431c053823f048a114c81e812706ea07040d685af0bfa17ec0a3897d042205e409487a90a3e14ec8ae809c8253049c26e85630aca0272053c1a91a5e03e203ad0c701f6114c0538075035903ee0df822f0d2e03e203ac35b218e049c19d828100ea03ec28f858f0ac601f44b4866d1cfe356c4e840fb8d2e34bc1268c6280eb431c03a85bd0b6a2d0434c80f8814f0d6c1ab8453218e049c2d985fd0bf60694117897d06760a0407d851f0b2e14ec8ae80a681f7049c2c784dd0ac6029e342809d8c1a27447a34075824e165c8ae807d1ab625a44e88e7e80e705e4750407185e21042037c6990455006e863807300de03ec03990c7049601bc0828071207a431c172837500e601bc00d819b047e052c86385b1045501be039801b00e2431c81e833702a20dd411f82b900de27ac0cd814280df01c400d8337207a431c039815106ea0af450987b504f2029c4d5823f057626444eb806f02520bc418f8075013a222416d4151848a05160d3819d02372ddc1164105844e431a081d0c701f70b7c1228226813b26ac08a801b066e01cc0378071218e40f41ba82a1047e0af415c89d71426027450a80fb05d6066c0a281330b8e1df207dc9ab13d603540eb8998814f0cdc084409d824a04a417e86a1047501ce03981251ce101ce039801b00e2431c81e8125014e078c04e827705120dd416f89eb01f6088c18882290f4a285c4e98f2e81f7431c0388073207a029c04e827706ea006c0ac89bb05120a1c0f1806f13ae0aac08490c705be27ac1778125025226ac08a831f01f642dc444810305ba266438983170f4a274c50b40fb998603d4652409d814e01cc037801b00e2431c81e81250252277407d89ab064a041416f819b06ea2704150809d110621fc429909f0236275c17c823682370a840928127057e05cc4dd4105814e03ec4d5801b03c601cc03889eb218e40f4092822f044e1a4c34b87a5142e04141ba830f062226644e980d51db503ee0398071218e40f407d8227020a091c1ba41058482431a07dd0c700e601c481e82df20c631ac1ba40a780e6006c038903d03d218f405389ab020a277407d8375225a3f444e58a090ae2285c50083270db20a943ca87e112c903ee00d80fb225a282207dd0c7048e03ea082c073003601c40f485fb0036431c0848fd1051615ca07dc073003601c40f485fb218e049409391af0d263f444e58f0b0b1a3d2450b40a780e6006c03881e90bf6431c81e8125024e323407a80fb1d4e029c13c837505be27ac06a8999061e0c4c18b8d2f045a285478685b10d1a1c647848a170eb6196c3198f04814f431c6468125024e337c66d807300de006c038903d13ba029c16f82eb03360dd44e082a1013a21f41ce82f906020bfc4eb8a151332090c2a5877e814f2774092812719be336c863903d025227ac113908b01aa3c344cc82d1061e0dd4150911904dd01ce00d90c7024a049c1ab82e5067a0cdc0f0833f13d626ac6468a1701aa266484581d713a63c32037c06f130607dc4e0819d003501be00d81bd142207e40ce89c08037273c00d81f303e228440de89828037273c0828071218e40f4092812700de260c05389ab00a207544318421110201cc16f82e506ea0a8404e89dd05720aec4dd8991003605c204ec2a1218e04a4093826f04e2027404b86d1141226441648a130daa285c2b58ed680e7273c093810500de260c05389ab00a20754430888910be431c08d8071207a04a44f581031332020c0eb8a150f660bdc1ce82a100e60dd2041c313061e06b42d9822c80e704a44e78105014e26ac093806f130601440ea8861111227ac081899910ca217c08d835702a227744f581d7142a1ecc17b8073073a275c15380831321075e2a580f082a327ac4e7810500de260c05389ab00a2431c03881bb024a049c19d8281142e39ac7338e8508a603540a889d2814f273c082806f1306046c03881eb024e272c50b80a703ae18f4321864b1422280421d87ae814f272c50b87b113d6431c81e812910c6218442f888111120a9413a83390212043c1ba80a7051616341778991073a0b7415a82ad13a6284c3e389d684eb218c44082a510ca25844e58a1713ba09d40858d6d0ae2282450086d90c961e5213ac9dd218e04a4093809504de09d411782a9054e1b443468a13132213fc38842a5a18e04a409383590542042404a8279116d07ae0828071218e40f4094812705be0b948318375021e025415082790ae22774500826f00aa220c43281d4820b0cac1948a17139626aa037c105139e049c03781d6837b01c4791410580e204144e741bba18e40f434b85fd05d61d5c0d68755045a08bc18a82b706760dd2037c9cf00e2217c489811700fa2804224806f1421) (q (ReplayFast.packedGroup 6 0x57c10891568a5f1df44be82b30f0110a633384150f4d10863d588d90ad6107a208c6930e1504f609d813d0d990cb62de8608865713b42a185a6865317d42fc8c5a864f0ce405a810a864b0c443bf431f886e0fe41fd85470c650c667758c931efd0bfe44a88e10a250bf62e1814685ef1a2c36642f58b92051a177c54b0f090b760e082db8316051a126c68d049a3a7a168c3391839082e1058146856b031c04542b388fe3a42103c2bb040d0ab615b87fc85530dec3e942a78ee217d48cf874f0aca14e428d42a584f6090411542a183ce454a13ac7e7114200a4582838684e3031c223423d8b7a189c30c823d0dca16d2137c5b9090e3a443458461170615846d684d48477022c047854501e108de250893c840f13cc5da41bb8a7215942d34151800e05ac815813680ef01dc0ca83db007104a68cd901e824b079429741039dc2029e7b6850f1eed01d61758fd68037006c03a90c705d60544053401b8036431c03a869705d640f408181e103b60dd413b822e8037431c03a8697003614041758229062246ba081d0c70036140403a85fd05d606ec0d6820902bd01d6081812902c6431c0948125003601d40a281bf05ca0b7c0378103207a076c30f4129824a01d40948ed883f717ec88886668253431c092801b00ea051434c850108ca327c0818289050e07dc09482071d5639c407a89b703f61c9438b8f29134626cc2fd82df0d5e388a103c12500ea3cba0fdc7891e5907ce12381a8828b3b64797850f1e4904a608190c702520a0414381088253431c08181290ada40f40a281e103b6042405a8161058a0dd416f81bd848e089a0a2c163020504a60878fd122a6042a093d0c90ae23f440b1411b968e128c7904103814e01d603a8361020607ec07890c7047e006c09381f900de0aec0454103a18e08fc0de817b0342050a04ecf3d1e6a0fac7164075a18e40f403a810305be0b941ba8073013a1e043bf824d0265027600d8501218e049c2a1809c8207431c08181c5048a046a081d0c700ea07cc00d8501024e1dfc2a18129013b07dc0fc4075840e01d411d809d218e040c0398281217e07140a24103a07a040c098409d8036049c0fc823b040e01d42c7801b0a02431c34c8465037e15a42b5823706b60cdc229809d04de44246ad426f824e27443358f3e813b163c0d685fb0d0a137404e423b840e01d4863824b218e0b9481e82df06ea01cc00d812704761a640fc423ba18e0b9481e82df06ea01cc00d8501024e08ac0fc823788ca12f425d829c840f431c81e824d0b8e07cc16f82e506ea07040a541f3a18e0934082c68d045901d6863903d00ea07040e2837505ca07cc19b824b020907ce86382e50036049c0d281f3028204ec10390f103f1081e140815a83e706a4113828103f101d6863807505be05161228319028a020a03ac01b218e40f4093812900ea17dc2e1817903e6081c6d2837505ca06fc0fc41f3a18e40f40d682e506ea08440a34129a18e40f40398375050204c203ac01b0a02431c81e8127025207e434c846503ee07ec27685a700ea10dc22180f107f617240a380ad03e625a40d382030c4101d60fd80f1024e01d47a241fba18e006c280812703f21a646514075824e3cf4716875b00e907e679d8f450a1e3b720fbc69908c504a60938f4080eb26744fb80471389014e21d865d1fa9006e863807505be006c448812900a60bac863824b1fb202420f9c1271d0a3a0473e89871c150276093809c82f3170c3194129814e014c863807505ca043c09490c700ea006c03681ff02e3078c1448162825301d40d38075025217ec57886668253014c863807505d60b9416f801b207a058c13b851f02be0dd48ae8211041e05c207dc5950a3d014e863807505d60b9416f801b207a04942c585630aca159c2b081f302f204a4037805322be0d1c5b481eb04ee0dd40ed80fb03ee274488389691cde1f3c72e41f79d5a3cc42538f1e80a701d400d85630aca159c2b081f302f2163c86382eb05ca0b7c165903d191a07dc0fc837503ba014a0fcc0750036158c2b2856703e605e48638c8d025201bc12e82cb024a049c13c827b057a3a9c7858e6b103a03d44db86d3136107de092812703ee39ac88289688253431c03a8221048201d400d85630aca159c2b081f302f2431c17582e505be0b2c81e8375025207e40ee81db00a632320fcc125024e056c0fb821312d239aa0fbc125024e19ac4e88f068253159c101820f042204a20bcd0c70496431c17282df207a049c03781a102860ae41ba8203041e08444b4866b13a205e473f41f38036431c03a82eb01f107ae34982890dfd03ee09289a913fe28344e6864b00ae39d2029c125024e39ac78390c7039a07a4103820503e63a9c0f58053140a03ec349828b0dfd014e09281271e0e10240298f0113162f9407d41eb936e07ac4d341f381ea40b44db81eb8c8226ba0b9c1bf236606a2053c125024e3c0a03ac07502e604940938f03218e01d40f081db207a07ac1ba8277014d07ae0f58247218d07ae86381eb03e31a5c8d741eba18e06a407c801a83ab2d2c05241bda18e08fc13b810482e7431c0a2824b218d05467eb90c681f7049409381fa814f09041134075803601d4863903d02a203ec2fe81ad014e2314092812702be3c0a0b8d0c7024a049c4b48e751cd6274414487aa8253) (ReplayFast.packedGroup 6 0x974008887706d6048c1b780d512da28e206ac6c30b26048c2cd80d701aa055442487d312ee40d44c2470b80a21b0c2c98123023a047c2cd8121003e00845118a2501ae03545169035145119ce02886c30b26048c08e811f0b3604843c6870b003e00845118a2501ae03545168a2905d61474339904319c919ce02886c3076a19ca385c0110d8621dc1b5836f0e1625b6821819891e3119c447470b8f1a1b0c2c98123023a047c2cd870b00a21b0c08e8121003a29b48218ce522fa27da3c6c05102d60dbc361887706d6004409581990b26048c08e811f0b361e3400e870b946228e406a80d7148e1c2c524478d8d86164c08e811f0b3604845338a6d01aa035c53a8a770e170bac28f405186de1b0c43b836b0e160044821819900a2048c478898718b234143c68ce500c605ac4b689b0930f1b0c385904310ee0dac08e836506de0d740908473015e09744c38c6118a231341bd816b000e006a4efc37b1363009c4d1c7e30f81261e478870b00c6001408e81210d8602bc12e80b1093211cc4c3904310ee26c44d18d1106f61f344e990170a021d7c4ff49a382d6268a4d8c121023a1b0c058849908e633c44e985010a1e00f41758cfa934743640aa49878e1623c4361904310ee04740908cc518962804660806302d602bc013825d0fce2bba478c6c320861c2c0288877023a04846418c4518ea31c4239800502d6323c05782a904ba2bba3afc2eb00791c2e028870b0d8621dc091811d02421d7c6828c2b015e0974018895102ca006a44dc50f13a51d7e090811d0d8602bc23985930b36146c4f9803c8e171c2c3c6875f1832002c610478d98b2002c672475f879e12a2385d0430d8519ce821899919c5014608e812111361b0c43b805118ea1b0c43b89a300a2410c66e80070ce612644e6467380a21b0c43b89b11a222664680904319ba268c00383970b4a00442d083df06de0dac0cc89871b1a1e342338487046219cc68d8711081218142f28d190cf2344a028c11d024223c44d1801113620e5c36185a10b4a0e7c42188af02d61f5c7de870b0ebe01441ef899913bd0146091811d14aa0144594475f8d862794647470b9346261c1cb86c30b42164c26689e50b420e5c2c98987099a0e7c45787d71f7a07344d180110d8616944cc83df0ebe1c2a4d9c5fb17f1268e4c383971366047409088f1139a268c60c800d1332309a4d1c6c310ee268c628800d133234024d8c987072e16842c9811d0242112c4d84987930e1b0a500c005189527fe3618877198a34448b78d2293ef0de44f581528d871b0c69649f384421e324f5cfc30f892796821899918e22f5463f49d386f6274a4efd04319e127767e687f293af003c09b49d3934e11524e6c37910c525863e98bc68d872734361811d023e04844b049d18b26166c28f49cf8bfa069c0f18cd8939b08541b2835d007a0bb436186950bfa08541b5836520fa311c2de89b784b61e32490c92110d5266608f8121090a0232361c215136e1b0c4cc8578938b017482d81529383001c0b58b92903711b440d499986d60d943c689990b92096a4ddc5ed10c115e608885788d871b0c1cb89b2936f1b0c1cb89b3042a2b1c2bc49b38b42164c08e81211363133405846c38d86047c090808d0f1a119c118811d024202bc058825d135f126454049ab878a424a4d4c0050fa5269e00188d08d871b0c6ac489b84ba02ba361c215023e048444d8999011a1e34361907f0af11d2e3a58c46933316842cd849714f9226e44d8999042a16841b5811f06ca04843c6808d092a1c4412d85c9078a42d22bcc5930af1226e10a889a9347048c0908031006605941d78842933b1be432985dc930f0474090898692cb1a3c4b24999823a048426580b09307128c2538d94812f164c2d28419023a260c5158b95012e2cba4c8c17f02b9262e132826d1a6d261e14580ae9307354c2048d7492fb2e9400188ae92d317cc83749658bea41ba4b0c0b108ae02324abc37b1ad525461bc8d52927b1f4c41e49238bde218200dc01b20450aa600d82a89233006c5524913803632c247fc01b171d238600d8ba68c47006c31148d980362d5a45bc01b1745222e00d89de9113006c55c488380363f4a440c01b12a121fe00d8a9c90fb006c5cc48678036255a431c01b124509ce00d827290c3006c5b7485f8036406242dc01b170d14d600d853486e3006c1b8485980362de2429c01b2075213600d8bd28f8b006c3e247c180361f023e4c01b0f911f3600d87cc9067006c47f483180363fda417c01b12311ff600d8b708b5b006c2d647f3803640e23e9c01b0fa5000e00d80028fc3006c3f947db80362d6206ec01b01b91f3e20483a08f8f006c5e847bb80362b7a3dbc3b50a651ed600d8c75194e331467f8d111932347a3d9c68f0f751e9600d8a628f2b006c654477f84b21e32385c123023a1c2a299c01b0a651c9600d8ae28e172bf43858a4b00ae28fa385c123023a2792369c48b0922169a35bc69304551abe3468d2682f705ec0b046a18b76178a335c56909a1196e27b8bac8c97080c0b1833d06e9191612e8642841717240c5820b0071190e125806e8c8345d401c46218a020aba30fc2891116109a30cc4fb197d18362b2841e8c170a2410146098ac207da2b9c77d0f0a14542a181f68407058410181628ab317d466c454d83be))) (q (ReplayFast.packedGroup 6 0x3f0c1d08b631f79146628c87cc94c70c2c0eb47d984220ae41b74325860a0cbc3ec40bf817e0c9418b809094ab1e5c2fc8666949b0b9c3ab833b045d292e2b1841c94930cfc3d346af865e0c1a009c0130d5d291e174836e94871a2c8714a4187aa424a1c8c5bb07211e362df878d0d891ce62a0843f06e90b2627f82c90e211ba63748bfa80cf019c39c80be86630c14198836e947f1a4c8564a3b84561a4c76b4a39a2ae058a518c15f02c2430c17a802b866e00aa325d173050e091c32580ae945f19e47f74a2d99761dbc1ba84b9160528ae23b8374945316bc5fe4a2786f2277469c4a25801200346da4a2394f220c250bc40903a6271250ac5b7186d284e7688eab04663ac2508c56d099928362b680af09a528262098374864f0c9c0874a058cf218c2484c48512112806063808b062608ea4ffd0d70982168447349e58ace15b420f49d99f7a40dc05249d18bfa17ec3d449b78bde43aa4cccfa304663c9a0c2c181030a0dba4c7c56b09a9262e34785f9150d261e21b83d10721260e2b48391086e23d2473c46111ce11924abc69516a925461e7803492470d8415f823a923b13b426649099212118248dd02707410936117822b212e0c141b7401380260932484c0131a6500ae009802a824b004c09248f58026340a369c0130da50cae009832a918b004c6d241bb802606ea43ec0131b6d0ab600982ac8c97004c325486380262fb22e6c0130b99122600984888263004c0984819802645aa3f7c01322051ed60098bb08a23004c288475f8026458a286c0130a1918be0098d70860f004c18345a780262d222d2c01315f116860098af28b37004c4ec45938026246a2bcc013103110c600984308953004c47a445d802623121bac0130b4d0dbe009837486d7031c3844365802614e42d381bb0ac61bdc2e783a486bb004c1d68563234a11843ee862e852b002448e411d97e214d206ec28b2369035617a85bd036a18a42f040a187123f7c41740978fde123a01fc3af072500f62e2894e802b05940114013999e03744a885930b36004c28f80d50b42005426a835d06ca00f4176841f023900ee2e08392802700fc4cc803b08ce03746a980d50952260c06e895100261f3480b84511ad500ee06e895101aa168400a859309aa004c254836b0b4a0d7401d803d05960dbc22e85b30d2e1d0414c84190142260c14a87d3012e212433681e3039a1ed44c58fbc88bb03542d080150b26037426a803b06de41f422e859b0b4a00fc2e083fd12a203542548983002600fc484886288bb03746a940a18952037406a80131aca34a46ac8cc9190602845c4436f8d2a117214ac0d5002612a463d8c9d18da323c08fc37b182900ee01d803e81bb164c00a85a101aa03742688c07007d035601f8999023e03542c9859b0a361d7a091c9dd122904861bd8922823f274401f8999199e255c01e811d8596004c50240d586d600fc06a85c906ca17144db40dd933200fa06ac03f133215e201dc5930b36266428d4013807e004c01d800b000a0354610403b802600fc626800701aa3062009c03f0b760dac1b2836f06ba2664821803b18a63184009842f0af200fc44784670b7612a42d0836b18d21c445d5834d18a1004e01f8999007612a41e280dd002500ee08e9043007e266408f80051862309425480150b42164c1b5835d0532134461e84a504d200ea08fc03f208626642dd8578823b00fc091812107b2064c01c403b8246047c55e803b1499004e1ae836b06ca0dbc63084a9002a16842c984cf18b2128c09584a9002a0dac091811d06ba04845218a71002630644c7906718a60a5462882651619037606e8c4490ef09b4577403f8b3616941fc803e8eff17ac2d6467389321f6a153c5ed0b5900fe69f803f001a317206ec0f51895011e25187da807f333c06e8c5d054e12a41bb85a1023e166c0908d7b191203d401f89e5008e0fac6b781c719d6220c1188233012634b43308496808f0ddc339887c807f048c08e811f008e2a4401f8a40808f048c08e811f008e010c51742a78952322407a82a710ee23344f28d6f036e33aa153c77f035e1a242548377023e0d941b78121039633ac44182310126121c6b582a702ee0bac69648778b7e36a206ecc5d1a7e261c43b85930b36147c0068377095227fc6678c8901ea280406e869908ca011c24c88b720860974675822b046214724ffc00d06ee27fc6678a05991228066b584a90f2a36224ffc5930b36147c0fb8467001a1c924f9c4a313a527b625289d293cb048c08e811f15ea2a140208a3a934b03d44d249b1876a14a24c7d0431899261e16589d10079261625387da92db03d48d587c890ef164c1b2859b06ba0bb428f803c8f1b16cc31c470b8b7e42b2361c83f106519ce2338a7c8a3b002c44144a9802a32ba239c3af111d0bf634786fa81af071c17e40d5824604841ec803280a308cc3b6401d8d2e0bac117401985d606fa00bc7d313d9005600a8c2f00a20ebc25440158d8621dc00a801d1a15005600880510d8621dc1b5812306de048400b8015003225b4513401d999e0044028811d024219cc23980af04ba1c2c06b851d01aa00744c7801a8a3b048c08f81211462007453340d7823a048436180af08e621dc2c9836b0b360dbc0cc85bd1672147401e82212005035633984730e16047409086c3015e) (q (ReplayFast.packedGroup 6 0x33162d8818915ba442c19b81db14ca031c067829906de091c8d740698e1a2d4c37d833b00d1330e1f5853297cb132c5f28f4d018e15c41934971800e25c2660c4f503751e4e2a9879298f70fec1fe854118752c9e2b490708e73158c39c8c7b0a762c9a652c5bd04961abe5d591710d6e1abc0a5499d8e1a16e41cd84458bc611141ef40bf8a7a02fa2cfc5c90b3d019e29e806686cb16c41b2497d8b5e26723d8c37912f904563d8811486bf16741af4c7786f231da60cc37918311ede00487b690570034415405b800a016a51dca3b044d046e04a811a8f2b0dec3ca46358be618d2588c37916212e6e1bd8b9a96b3329484344cd8b1e13324d4c3791351261e4c38b58949b1a5c5264a63892a298a658c3790efd2d4e3438b52968f16e45a349878b76261a288c2590a2132be2fb913e9953003c1c341fb83b607ea041c2df01052e0e2dc8b828d5f0ae4357473989ea1ce240bc00f102d05b60b5816c8c470de431145cd87921732431c07310c51b1638686870b721b141888b82994f1bec2b586f8994b0bd45af81b52136176431b4c9da1b2054a636cc6d0369269e1bd89a69933059450f4c939f9a0e7c7e18807014600840aa4591836e2d1208ac1150abe1642647c33d066e02ba646c5690ad619b2644c4091f4101f603e8032899f10ec33644cd8b3a133c14884cc896712cc1ba420f8346024203ec37509e601f403d820f1031196e32d871099070dec154904a9127164c63c44ab8956224a640c43d00692c8e2b58b2298ff2be466c832f052d20d6134883498f714ec2b1851a98ef10242f789dd0741315e25f83a494bb08cc0db88f70016297261ecc57186101ae1ec8c3b0eba064c03548dd85160374261806d0cc5109e21382891879198e34c86fe81f7158407d84d48cbf0a2c34980dd0cbe16d2184c48108bd0bf607f8be509960a4c0618935016e176c19e86fd0cc60bf2124c28f04fe0dba121c24304920dba049c24f020a121c15780930a7e0c2239ac73511b931d6450901b159d31c634884648317062c0a14bb184ba2ec2636c5f701ae176489f4c698b922c82630c19307b2035217ecbe509960bf488d86fc8c7f1a5c31f4b97878a16ec2ee84f7135522a645488f88c9b10243ef81d3108a2dec32643d7818e00ca1c4c69121590d7e1eb8b9701a201f40c08036809f1fac7ef804f071203948cc41d7862e075a190c7b106420d7c038461b8a8e186c3c04c5d89de10fc25d88570a8e0dd262dc699050e30f411544cf8b1e16742674c5987ea0fcc1ba4c538e1a16bc20b85e318a308440cc4c4d86f620ba26cc6890bea1362625c4091209311634889fe82470dec0914c4180de30f661281be986f120c7484c3186f216b25dfc6fb0df20cd45df4c25860a425c1018c24985f16ec4844c2b848e07c223ec46508c612e423e8374984f17241258307045530968b9836e983b1a2c60e4c218d1634ea60ec5c512111b2e2d785b30d9512261c9841708821222264c6870e1a1bec25b84c906e930663bf840918dd2d662dd8b588cd70eac33583a8930716ec4c148f5888223d260ac69912112fc634a890897db031c0574be987262f4e2d884608c9728dc06384110c9628348b4839297a305948614a09882a28225e6c4a5188230d25e3c7e5004511260bf8c168683093c06042578d0e16e438684170df211241a0837506de095c5a34bb58b7232025d8c23122fd2ebe127917e975b12845e683a121421a8c7df4bab849642c25d3c5c704b2121c157868b0d9a024418b889083cf00240068dbe82f705ec12581e7045a08ac27c807310dd2e8e0078a2483cf092c383415d83ce05725ccc2691d05276613689d8971f06340a34b8984ce03f2454c8a9074105ee13b817a970f16748514a038312280a02dc06300b61f125bcc0f3093202da305c25d12c1104634982a508220a24305822f0662058a5bbc4bf16e311943a2c461075a46942b1853922c20dd232fc5b3075a1bfc2b783350cbe1d125b7c5ef0b590ab618282ac89f713ec3884b3f8bc62cfc2ef4b6386f61f125acc56911e92d5e2dd8b4b8c4e30ec550916d09da15042b4898706e92d26236800f1a5608cc1c38ad7113e21cc47e8fbb0dae1aaa56dc80b1fce2b6a565c70d0b721a1c56583a3175d2d1e38686871706150c3634b2f8b7a16d2183c32f0296052415c83069653172450c49a7934e1142501c15f07b219c401a844314052c362f68831129220b2239c46708e5260e6038753078a260a582c43517d2363a531c68d0b8a1b340828a6301212bf61f5911695f308841118cd895eb0a0c172822695e72e340a4814b04120dba53bca7702a51436107807884170ea41d584370a1902061c580c70102082c221807c95df023c15b88a68b3f167c2a48aef02952bc6107807c95df0c3c0784ac7818e2b1a3f4c7e900512ba6119860495c705944eb4adf818e11947a68567064d2b1e1938f4c957b20f44eb4ab9818e118c230808f011a12f4187853f04b60afc40c48a7914e023a415c3eb036e20aa552c36306d2096a54ec3eb036e4212548cf1d04663e2a543c4c106b92a1635588f3105d29f653e8ed309823e1a53ec4bf09863b1253ccfe1011929de02a802686bb16c41ae84648c97031c2d8864b0e0d29d62d885af04422ba2538c435094e22ac4978ac494db0a1c0b14a679f9a) (ReplayFast.packedGroup 6 0x7c41ab836105322fe42da8f731eea3ae47a785bd04d23c5411989d48c2f335c5918c848967131425940e181c202422b5c37b06f23dfc1bb83791ed616ec1bc837717e23daa218c68f17f10fbe1e2842e877715ac2188f1d0bfe0ddc1bc8e83097212fc7ba86b30d9a27a47b987791eee31641ba85250b6e1e9c2da90ad14523dc462a86170f1227f44f8899308560fbc16488bb143a22cc38183ba8ef30ddc4ab8e828d9b15ac1bb84311d0612fc7ba84c11d72126465589330b7e1a2c23f8779106a1b341278f4e926732ac29286b30ad60ddc2188e83097e3dd42ff83790b6e255c7bb87a70b6a42b45148f7118aa185c3c489fd13e210ac27483ef155e0eea3d3c56b06ee3ddc7b986b308623a0c25f8f7509823ae425c86991e9e09a449982a317f60d6416387a7142a310a499c3770ad610c474184c11d7212fc7ba86991e9e09a422c8f770d6612646d18f7118aa1e245628a1d140e24cc3518b749e171a54651c515194532ae359856b06ee10c474184bf09723c741ba89e917f9319607a8ee098b315ac1bb84311d0612fc3598bfd8b6e1a045fe49e986ee15ac4f44c439ee21e244f346b386ee15ac35989e98b7e3a0c34590e08d6710c42b5837707461acc4bbd16d1bd11ace21883c906ee15ac71d801108623a0c2608eb9097e3dd44cb8f1d0b6e1acc4bb499786ee3a0c12e826d04d23cd46208f4e92ef15ac1bb8e830862255c1d1897700c63a2a4bbc56b06ee3ddc2188e83097e3dd44ba8c9f145e1b064c687891ee11ace03f8c650d660da4621456b88623c742b583f507e60dd42b487528ad710c42e08caa88630de41bd84311efd01064f489770082265a218c37706f23dac2e0843107e60e541bc8377090a3daa218c6c101720ddc1bc8f6b0b823c7424c8485182a2fc41ca8de500763d4c7c483f51f0e10c41ba856b097a3b1413480a3101a24c45628f1e8d830ddc1bc8f6b0b823c74360848518b20e521e9c3f307a6139a360c37706f23dac1bd8499097615842b4856b1e1612f4762848506f207dc7a9826906f207dc7a983771ed617045f88f89011e08c47dd886b0bce1b0478fca2f1f053c7627784ed00760ddc1bd82fb095a3db2293c52705fd3c36345870a9e173e7425c8f869e1314d45f98a26896b12d41ba4f078b922fc2782c1c7210d3c062e08bf09db71a541ba8593097a11926f3ccb1081241ea6f2c691121124f6003893c978f379c2f68de48137274c04d8bc69daf05946cf46f18de244ca2aac0910aaa02326d8c00d001236c2756c46715b5387e117830504552c3e0078b0e9a9709b46cf8d4b0dc1375e0068cc29b7736ec00580051bad36ee70f80071b751556160855493af05ac4eb4ea780c6285a750c2a3057a13ec1d54e9f8b721a343af8c4904ee0a041b78243045a0c2c3664e918bd21bdc52bca57105d1b1e34487730d8d3a164748bf322a129d62d7869714ea06fa5dec5af0d2e0b9c0df81a9067629d653a8c628c6f03c418b81c90c6d2c2e58585ed17793a0e1bd8f6c9d033bc47668f5902ee3e5a73fc0c7006139d616f8e749cfb072c0d642218b6244cc76b822e841b16bc11087d9035a08343334e75861a06b20c5c1c1031534a62d888b721da1eea683cd291a0d34662d885af05be3462739c1db17bf0b7c1b7455b88da156c4a3419b8b62403c1258bdf033608b2534d00f049629a41a24e6f8eb2358a733ce6717ed39ae450901b1a3b34746544e67875229ae53583d69cbf0ddc41788331fe61f5c4eb81551c4708c412e806e9c1711b46dbc4a5134d250e1238481128536762368d9c9b5316c481888a11b520e7a6dac0b9109907ae22b81eb02e201b246bc0c711ad36b62d885af03e21d326d4c4991b2e32a26d2c2a917b136561198b92924324845fa4d898b6e392a6bdc46d234e2b5a329c46d0ca535d612e8530901f11b41bb865281db03b4136880f13e935c62ca8a789adf0a5c1b48a649a170b2c0d6465380062b5a2b9c3af01fd11e623f8374840b090c6884031806e00c4102881083771a4423084650b722b545a980690e1a11e432981bb07b61772170c35706c60b8468587510bf210820f8c573062207c23d9c98b0f660b842b94a63849e298a6b5c3b51a9d35962508c31203645ba3eccc9f1ac910a62d7836f0a9a077c0af87d90851359689a83ac9ab303d44ec4d5381ea34fe25180a49a7731d42d64d37897e0d72699c23312c111be23783b3070d34b60798bec927b24f45a24d2b850e0932198c2bf066134a615c82bf00dd160e2df86cd0c72119c2c14d2787d606dc04b8a1e9a4717cc2db8b649a3f06140af4d1b8b620aec160822a9a3306b422e822c9a2f0b94152836e802f0de400b80a510161f3200bc37909ae22bc1d08057002d093610185b1049a45cc115457d82c615f41d64d13881210d2688c1f11a1e09dc1b74d0b8d2e08bc3aa822d06220adc1b7424198560dbc12082791a1d341e0ca836e9a0b1a8c36f4d03878612b41d549a3934600a2680c007001636e2555caab1f45042e6b6810b0ae20eb267fc2c5229933ee7ab8cf18a1e3d82677c2a906f616b2177c31705dd33ae12e8d069577099c55d4ce590d63eea671c5b70b721d9a66fcfc316c52aee55d8bf499bb099c4b84cdb83c20dba669c1b70a3926be4d78626999f1724043825109fa0e4a664ccd30bb9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8341bd8f7504da099c75c8f4f204a363400c841f13ca3f621bdc25d06ee11c410686910dfe0c2475c82651e9e363400c841f0aca3f62184c20d06ee0de42388c451ed50c160e38b58841b0dec1bb8e8306f20e347bf41a185b20872028c48500a20e3c1e383c3090a12e4260838f072a0f041d185b108fa15541ba4051890a2f4c1ca404180820e2c1c88041078a0e2c02090cb06f210dc020c041039a0ddc0288085034101461bb8041039a01440d0c15f034101461bb804100a2068679a81d31d1501461bb837b1eda0de47b5810d1e9e2dc41bb81cd02c609740b2837b1eda00043458f7302fe014478a410d8d322dc2020c37708e23a2c1bb84711ee217ec1bc8f6b06f63db40e6820d1e9e01040d08085097212fc260815f1eea0a6c75c810d1e6a099c63289a083430ddc2fd820d1e9e010416583771e9e17ec1bc8f6b06f63db41c581a1075a0d747708e3b082a16d45d9888d0d221a2c7ba8f7306120bb4182830b200618e478a8a5d1edd0c261bb837b1eda0de47b5832f212e409479a8eb904da169a020c37706f63db41bc8f6b035a3b8402082d91eee096e12d822186ba4342020c3771c760dec7b683791ed60e2c11091a5115a01041898891061203c2110c3771dc20dec7b683791ed6130475c8d6d134908362fd837706f23dac1bd8f6d0d3216d411081bf035206b40a08e7506ba34dc1dd856b041a072a110c37706f23dac2fd837b1eda1a642da8d3706ee0bac7bb82df0bf63b841bd8f6d06f23dac34c89ff1d7203d405685b509ea140420f83bb097214bc110840c89eb0ddc7ba82cb1dc203d41bd8f6d135a07fc33688e70932265c40e44ef89ea13bc6c644718716432c1c68379086f0dec2428f7e878711dc1e1838e871b32b41c5c37b06f210dc1c58f7f180e0dec1bc838b1efe10dc0428781086e0f14238438b886e0de42d487791d1e3bac3648737071a0e2c6c68f530d66290c3a98bf11bca140429d851f1f0a3e247c385670aca0b643d38ec5205e2ea44369047105a1cc47c087891e3d1e9e07a826914791cde36484370db312145f446c986f21de421b83bb0ad6021436484710b2e163c221851f186e1b6401a8df08d930de43bc856b1f120eec7c08eeb1d1e10dc21f84ef0fde0f646f88c371f0a1d6c36485471c8601ec39b46c986f215ac7c483bb1f023e143ad83750d9215b425e89b501ea3b123bcc437078a10dc3bc808508e21e0622091928ef310dc1d687538d66121429d856321891d3686b84c107560e2c39c845e886f0ddc3a984370e991d4e3a983770e9b1d341bd8f6d0dd20fe23a9c3770e9a0de47b5843f074d1d361dd83fa8e2f150451546e98a76150422f46d986f215ac7c480851f023e14364875b131227bc00f89bc8d9b170460a41fd83fa26fc3c046b3890a117a2aec7890aba283c36b89e68abb287450586d913c114363458ab488e3424c2a083bb07f9108e2d785b3121110364da871713710fb62dd8c1486071b3476842fb8b92379205ec4850dd10216359816507760ddc24c808505f63dbc71d84ad098212fc75c8f75017a02e41629065132e028c402880b1fe6211c50f8d9f1e2a05f479a40bd86062bc4359808505f612e4256830306ea0ddc25f8f7509823ae471d83bb07f63a2c2b58f7707da0e8c4cb840d0f1602f40198de8817b14941bb8d3d1a820dec031896712f625e405e842b112a120485284711301103604283770d660bec25f8f7509823ae471d83bb1ede059424c8d4b0dc23cd44948ff3143e05fc78a43ed810a0ddc35982fb097e38ec74583ed0d82018c4bb43ed810a1d3424c856b010a1acc17d84b9097e0ddc2608eb907da1e1c2ec8c5e87db0bec1bb8f7502ca352c79a83a90bb2265c51c8a4902b2279a181c08506ee1acc17d84bf1eea130475c8e3b07760fec745856b1eee3dbc69e8d4108461d4c6f4850d00c6259c4bd80bd07da1b0431e841312fe10343c5855d131a0c0c4b5440d86f21032360c3771eea15ac7bb8c550d811d4e17d83cb0e9a10f43fd474d87520bea042c6b3090a0212366cecd0eb63b52042c6cd078a02122aac53f0aa9021636686b307260e3c2d88b8b075210dc04246e9878e1c0c619838f010a16c45c546cd8dd230ec37483791c863a3c1dd8f810ad63e243598df10a1a018c36689890eb630747c246cd8d6615ac1dd8c1d0d9a1b242d8854707291cde03189888dd3121435946cd86f23e047c48f850eb626243b284628d670dec1bb8e8306f23dfc3a983771d060de41bd8f7f078a261a352c1b71c911a7e2fc8bf88ad70ddc12d8e83130615aa12dc56b095a12e412d8f0b19760dd22d3c0f5134108a62fe822916461d3212dc695194617f412d445785862fea12dc56b097212fc2608695167a0eec1bb861708ae169c8ac8b230f561cdc845835706b21ba4352825b0f6a3dcc7ba8eb91e9e09a434f46a58ad6169c8ac84b9097e1eac19f816307762cf434a86170e6e115c260837717f216d43528aa68b4f0eec59e86950ad612e425f86170a02130424c86b30d9a15ac25684b90b4e0dd2381c3c10e060e3a2d3c5a70e0710dc61446cd8d2a1d3c16583771dc23dd475c89970d991a961bb8eb91eea3cd413686a50cc20a6a34fc9e113c61a7c4ed46cd903a3a2a352c9e313b61a944ea46b387762cf434a856b097e13041bb8ccb0f0a) (q (ReplayFast.packedGroup 6 0x148474f8cbb08f114860008ef311fe20c477c892f12ae169436f870119c2332225ac45b1dbe12d476c8ca5000212d476c8eef08b63b7c34c85bd0b6a17a44ff8ea51dee20cc3eb8d9f09ff05948b844b59dde116c76f8699096a2ddc77b44b58d3227fc752814d04da12d434e82131ba605ac4b88e5f046217a42da8a990bda198477c44b59dea30e425a85fb1de512d60008ef5187217a4546869913fe3a941368e5f02d6374c86886271df2126447f445b9dde13fc22d8ed9096a450476e44b59dde116c76c84b51d4a16f413285210d2a3be429b85ed1de214ee0e3884e8a6f0004590452188b63b642de85b50002116c76c85e91dde12d475285bd164112d600085bd098227fc36785a1075a1a443458ef908063bdc25a8edd02fe369c6988cbf039a177c1b8865d1de512d626086271ba600244ff86911dee0eb42d08ef90b660eac1d786cf0b7a12d47798a090dd2386c6618ef1038e2d9225ac00104ce26dc734445b9dde116c25a84ff9dc213d61e28c9a896b000425f8ef709823a941348499001e13d476e84b509fe1a2c34a8ef51df208cc47f876d14a23bca27fc5b5000217a4134854f0a6e08c411987011dea121c36544b58932130425f8ef709ea3b742dc85b7151a1d9c11984b51ba513d60008ea504d2053427f90d11df223fc77985fb0b6a1a2c27a8ef489ff05342dc8a8d09eb084c1198cdd1ba5116e777845b086e3bda23ec0071329116e77784f508b616cc5b8445b8002189c6e9823319ba3b741ae83ad0806001c2da86951df213fc7798a2d08fa0d742da86e909020e3422d853d140a3bc227fc0010bde0dc43fc883289eb3bbc5218ef489d317a4419430780de0c1c0d44367800211b409b8605107a20ec7f98a99203623f441783671ac617a438d85b50d2e3be225ac0010012130423ecea504d22582109cef51dba3a94007826d0da2189c8b683cf08fa045476f8e0b1dde12d4118845712c605944a885e50426045a25ac06f03520cbc14e82b9057600da23ec62722da15a41e78a991de22ff4238819717f6368c20e4471806e0b242f1445b8b621a64345869508b63b7c77a8ef908e208c41198ed9171a22440484471800217b477a875b1dbe14043fe8831208e23f439486a90daa153a21bc69116ed0456000811511163bca08ac001086e3bac238811508fa26ec77c447d997626ac7708cb90b363bd42368eee88e3045421b8eeb135611c221bc001022a09a421b4115800209a4233847d1dd6129c4338903139a1f6c42687cd12623bbc21284e910161b84052811507cf1214770411580021c944308cb107ce17b408a447d93063b8423388d91c3511c6770872507d6386a21bc4a715b61f32206ca371e9a0ce46c883ac878f057c7ea839a87870a4c56e43c19b4628bc38086da8567145415943bb86ea28241e583a8874f3094115439185d603721c7c36f03060a721c6c4c108bd0e2e13382651da50dee0008aec86f33ff442443778ade1e0a184c91b02a90af62b484b50831096e6378c30844313fc453420d875e05f600090a882130c9c05840858462013a03fc56f0de101e604a80f502122c92020c10316960c62015c00108da2a12000c00106ee0de42388f6b041a0e2c03c817d1eee01fc79a80410776021425f84b909823dbc0af816108023dd43c181e11ee20a643c4836113fa14bc015404186ee11c403c8f4f02fa3ddc03f8f3506f23dac10683ad07562dc420186911eea010412e8d7702c2058c7b885db16261572020c37708e23a2c000804107163b8471d82d9175221ac3f8890b00ba23e40218f7103c627220bec37706f211c47b5825b041901fe020837b06ee11c403c8f4f200a0b64770407986ee0de42388f6b041a01e479a838d021901e6106869900020ddc1bc84711ed60e2c086842718820eec2b580851eea327c13b82811ede3ddc0af84011ce6076c7b8822d06de1e2418889fd0057183c510400186ee0de42388f6b041a088479a80010d3204342138c410ad602147ba8c9f04ee0a047bb815f080239cc7b8822d0f1200ac4e3400186ee11c403c8f1506f23dac1108f35041a00047a7807f0776021425f84c102be05840f0825d053229841b09173057a3dcc2b5852f090e086a03fc37708e201e478a83791ed6088479a820d00020eb48d28b7114861a447b98f7514c2265c12e8eb91aee1ebc812407986120ddc1bc84711ed6088479a820d00f22864534817d201e148469b816103c20a6203cc37708e238ec1108f3500e60de47b5820d1bd201fc04284bf08023a2c03c80630d8101fe1bb84711bd238ec1848eb904423cd403983791ed60834020835d234a2dc403f86910d163dd4745899700c625d44b789731d4205640e381e3167d0c261bb847104423cd403983791ed6083402084c1150e0eb48688a190612100c7bb8de91eea3a2c1c78e3b00c601744b987f703c6244447c8f70871f204408b83a684430ddc2388ee106ee11c41bd80411f7a211c7f3838f1e9e2ea41bc8f6b071a083416c82211eed0e3e020837708e20dec7de88411fe60834000838f0cc208c409c824b1e290e3e1bb8471041a0e3434c83791ed6239c1d6438d80820ddc23883791ed6083424c84bf09823dd475c89d91dc203d4745437b86ee0de42388f6b041a0dec25f84c11eea09b475c437b84ba0ddc1bc84711ed6) (ReplayFast.packedGroup 6 0x374c10380931dea0c04003820d1dd63bbc34c852109320ed422b8b4d0cb21a8c5e540939dde024c76f4261800203dc290826115ba3b7c6e980070906190e6998ef48c23148424c8eef08ae2d341b9869511563be47f3892f04321c8c37044839dde1a2c2dc848312123b82290c52104ba369c07b452184ba098407b852102c200040b28ed91dea3b7c119860f972616a60058e1a8aab031c453453f890a2ae2290c5211dc2307477745219db209741308edf01ee12641068eeb15ba374c2418ef5046609745a688a51fe62b8c0b0448381ee2b746e98499041a3bac777868b0b7215542da437380020dca22bc001041a3bac1da8b4d114a3f347f98fdf0fe6233c5eb827b8bd2181c54c85b484c33bbc0df8699074e03de76e80f71dc2120c76f845700023bbc1308ef504f613c476c84c30d222fe475285e918d1115e13d85bb041a3bac24c8eef1dee115c778853f1de62ecc77c85ed187a0ebc64d44579dde098477a827b09e23b64782820d1dd6098413d85bb093208c422b847f19c913c611989711ba6121461d448381ee3b842dd8c151ddd09ee2dd8eef0906305476f40f79dba03dc13d8edf0b7a3bbc27884c30d221482278ceef04f63b7c24182610b7a12641068eeb1dee14fc7798bb31df216a46e9875d0326115c27881130bda3bc22d4c3b5108630f40b2856b8bda035c778453f80023bbc47f90d11df1120e13382651dee130c752446389063bca13dc4631dde1a642de82610932083477585b504f617a415184f088ff3f3423f44f1800230c43f9903108ff3f0c1cf918d02a9118e3228eee84f7190c777412d8e02000454240f780023b640078edd04c23bd477780f71dee130c752812d1dbe068e1198a7a825b000424c8edd04c203dc77b8eef098612ec23186911db23bd41068eeb0ad63bcc3b08ef104f6119c0d187b31df21d6c2f684f10c0a1fcc4178e5f0dea04b213dceef01ee3bdc24c8edd04c2130c25784bb08c615ac77981f708fe1bd4142827b1dde07dc34887611de214fc2cb867d0a3e295461581248a7f000477781f7041a3bac2c983751df214fc2f680910fe6091c533867f06dd169e1ed867d0bc916968708ef088c73a9477786911db23bd476e825d04ca3b7c23f846308ce13c6000806f04621a443028a990b6a17a452b84f088ff000477781bf05961a4477a85010b4a1d847788b0d08fd169677786911de6083477581150ac33bc460c8e68822b16dc87040f79db23b741308ef509323bbc07b8edf04ce15ac779811508ce116457487611de10456000849904c23bd476c8edf04ce3bbc119856b1de6003c4b181650da2045477c85610226266c77845618592115c04741159dea3b6476f823319ba374c007869512ae2ae477881151d4903de0008edd04c23bd4368820d1dd61264777869901ee2f546e9856b1de61d84778856108ce13b40d184810c0a08c403781a9065e169477c8c9f0bda1d6c3f9882f1cbe04b65338907025a18422d2c6990ec22ecc03b898f1b59158677781f70ac21b4410685a50a3e03ec29f89448b4b3bbc0fb86990ec21b445d98515177a169403b829d056e234a03bc4b11db6090406380768b4b0064777456b841a120c77540f7893208347758eef04ba01bc118855d1ba606fc13680f71d4915765a68aeb13ad14960098ed8890703f4734447f80323be2130ceef04c23b642ae8ef708fe3b84241893b18ba223a23fc49904c23b640098edf1dde157477b84c31d4a099438684bb095e16e4106856b032616942f1847f0a4916962ae8ef704c23b642c4c259170515ae1be8eeb1ba626741da8165108515761308ed91dde1a2c24c830100263b7c2dc8eef0d1616d41068eeb0002099c2f485551ba62b643ae4555800217a41b9c9dd1699098677782611dee130c75283731dbe09942dc8eef0d1616d42f4848700022b645c1452587b60dd21b9ceef04c23bdc25d85b90d1616d4243837289e306fc1d9c6f9066a27421b9c85703ee14f439e851e84c33bbc3458261060330bc7704261800216e4777868b0b6a17a41068eeb0932098476f8267106620c43f987d7125e3f340aa86df073e059467c4261801e1b442dc8eef0d1616d42f4820d1dd612642aa8dd304c23a94136830108c6119c1b98658860316e42b080fb09aa32e44ab859d07ba13c46644261841a3bac24c8eef001e09842338659075e16e434585b50bd2397c180816504ba178c35d822a84c33bbc25e820d1dd612642dc868b0b6a17a40fb8261187a0dce1d78301800220c472f892f02ca09ae67b86de84c3000428085b91dde1a2c2da85e9041a3bac6668cd104ba0984135822b037e08c4165874b1df2147c61e8a230a4a20bc4188e5f07620ecc3c585891fe625240b38373119e0c04397455597aa09745d745218b6a3a942f48536860f092c18344b580021f4222dc5ed038e3bc21e4c68b0e8a209a1c7c69913fd0836777845b1dbe08341f68ee0841b3bbc22d8edf096a3b741068ed902fe45c2106cc4104ee0a0408684b90d322ddc3b785210d3a0834624876119760dbc3b38375040e250a106c001197e097477b84990d3227fc779915911fe3be44ab81f11de217ac10685af1b5a45e42c9836f071e0f2434185e4841b255c670859b1992119c10645218d322ddc77b810d097212643b78ef5151a30e43af85e904ba))) (q (ReplayFast.packedGroup 6 0x3a94777802100721a4459785e90b7a14dc065415982b23b820d1c7431fb105660008eef007232cc233820d1dd60ed4004869100420e1c45085ad0bd22cba05fc75d1876021c0ac4039817e008401c82d71db900e606581a31d4a3bdc05f820d1dd6008401b8eef148616f4196875d032614dc22d823104a23be45cc8c79053e145c1d7853908f6021c1ba8711117200e20d1c021017e0b5c01080bf0196085401b819f946e3d3419c829704a228044a640bf817e067c76e40bf80023bbc05f80211dee00dc06584df07e217246178fe30d661b645f885b30e7215e477c8565034605942ec8da10cca3f0c7798bcf0fe5068e00083e11dea172486182f504a206bc38882730bbe18a477840bf817e067e8a08020817f3b840cf80cb1dee3b746e9820d1dd60ed400480211dde02fc233847b070e22747e18da102ca06ea05fc00100423b840cf8eef0b7a3b746e9820d1dd60ed400480cb1dee00dc230845f053e02fc2d98ef9034606ec0b28da110923f0c45082750fe60e1444285ed07c218e477841bb8b7a430412887110601068e2ca858d218905660c9867107b2318426e8717088600e207bcea90fe5032e7778edf004216f418340219dde00dc0108c7101ee056477a869108c2119c6178ee101963bbc01086911db22ba40dd40f78042374c7778691006e1184233802101963bbc3488ed9006e08347758a43185e3bd477082330b0e05d2065ceef006e3b7c6c683e700423b7c0d18ef5019608c485882cb03d603dc77c41eb800200dc777841f0a022c34777869103772a642d240f78cc23bba065ceef006e3b7c6c680211db2068c77a80cb08ce107c34880f7075e0f6c6608ca90dee227c380874881ef0004777803700423b7c036825d1db2003c6c6841f01ee3b740d18ef512c6059423386910c0a2a642da85e30dd63a42036c41f1b1a06fc331856500da1e5c7ec41a381963bbc0108edf006e107c0acc1bb15aa1d0c5a940cb9dde008476f80371b1a107c07b8ed90196374a07bc28903d606fa065ceef006e3b7c6c68467041a3bac76e83e702d605d42bf889d04623f0c6a3806e804303dc0658ee114063b640d18ef7033e3bd41068eeb1ba600840ac8ea48043001c1198269094e30fc5cc876d10d6008431241599ba6000477780cb1dc216ec76c80070346067c77a8233006e12141ca86b30db229042bc85670c1602da065ced9041a3bac77b81a3019603dc0cf8ef5001e0564752886710e230fa0acd10b031239fa065c1a3041a3bac77b8ed91ba60ed40cf8ef504662e647528001006e3bbc76c820d1dd6068c6e980f7033e3bd41da823303ea0974130846708c216cc1468c6b001e0a7c77c80cb02ca060c0ac813706de20ec7f98fe7105e08642f682cb1de20ad60e481ac819700dc7778ed9041a3bac0d18dd301ee067c77a83b5046607d412e826108ce11842d8845f051a0df415a82c901960c0622285de856b434c05842618466083477583b51dde05d40be86051146227c778887311fa255c10c86ad0e3a3be20fac00f02c202d40b280b9110d068e07b8ed9006e3bbc76f8d8d07ce000477b81a31ba6067c7778edf041a3bac56e818918b609740fa8ea51de6129c47f8ef912ae15820d1ceef006e3b7c6c683e7000e08347758eef006e3b7c6c68467076a19642538c5b1d4903de77b8ed91dde3b741308267033e3bd407b84f11dc103de76c82611dee3b7407b8267033e3bd41198215006e003c4b1816503460a8c75241a38002003c0cf81a31de90a8e7a680c7146e0ce46b742619db23bbc76f869906023bdc76e8eef1dbe03dc0078261054605940cb819512c608c403781a9065e21bc15a829c85473bdc07b8edf033e09841068eeb05463a94253846303eb000477a80371dde107c2808d8d08ce1a643b08ef10c0a08c423d806f035232fc16585a7161a07d2151c0371dde2fdc6c6841f0a720f6c277837504ff159c7a64261806e09741368a371d4907d64498ef8833f3bbc01b8a4281ef374c0b580f702aa212445081f5033e3b7a0fac0371dde290c77a823312e1067e01b820d1dd63bbc34c8d8d08ce0c040bac3b5195103de01b8eef04ba09b41338ea51dbe363403780870169024e4c8819f069d00de01b914101ed00de76c8eef006e1a44180826101ee0a2476f8eef09863a941068eeb04fe1bb425d84af0a42053424c800f012600440c4910b05463bd41198a611f761db40fa886b10e2201c45080a308de0ac40ba8b9d10a90a8e2dc839b0bc623141ed84790d89024e1be826101ee0a2476f820d1dd6148424c8dd3076a024c4908ef4812703dc77784af041a26740c18249090e1b1201bced904c203dc29084991dde3bdc01b80930312442c5018ee106363bd41518233090617a466285b50d2a3be45e785ed09ab135477944838002153a18dc0010d1616e42da85e9105e1fcc7ef85e70dbe1c042ef85e30636195c1d783db02fa2f5c7ea846707c218543c640939db200dc10a82611dde374c103809309063b84617845915dd13560898ef08907024c77a803704663bdc10686111dd5024e1068eeb09323bbc34585b90b6a17a41b98300806f00041068eeb01ee148424c8eef1dbe316c75280930312280c770800f090636d401b448389320ebc277865909aa119c30444579de623fc77c40939dde3b7c34c8ef704c2) (q (ReplayFast.packedGroup 6 0xac01c8ee1000204ac0088021065a308c3ae8193047a3b7c11882591dd63bd423680bb0a9e3eec540845b10d621c4434849f1f86406c47981551f7a407c6b186ab03de14ac2898801149e238a05dc02104ba09947528a3717ee12641d78d4e80733b8476c80391dd602ec77a800f032a05bc76f8233043105be007819504223a94145816e842300842518234832b097405d8ef5001e00840b78edf046609947528a370932353c4a383af118e0fdc5fb416f804202ec77a846d001e1a4c15286b70462181454c81951d4a2a0c2518a6f118e156c1d78ff30e0205ba0cace1f018e28dc45a849906de353c0b6c195075e2fda05dc02101763b7c0078211043208c438685b91706119c1098ea5094605b2109cb1b018e075c0454211804202ec76f825d04ca3a9451b849917da08441d783db1a86132423388570a962512108ca370ada12dc063841717ee00cc108819704ad05b623f88c922a102ee343869d001e008412782a5175e1ae406082851d4a2a3438680bb1636240418583af06de06542f140399dc2084c77a816d1dbe000401082131dea003c5f28ea514f6000c118803915ad084e000800f1af600820b6c69d049e2a34386862717062c6c67084c5065500ae0098ee11dba008477b816d1dbe00ac1308eeb04263bd423685bd1659084e77b8edd002605b401582131dbd09ee24c840c84eb000413389610fa608c4424893f16fd09860c98d21220e2542109c267004209644668c17140205947528d9f094a2124423901b17722b6a015cef71dba05b476f826700263b840108ed9042600ac77a846d046626ba109cee1001e3bdc76e816d1dbe099c01080131dd6128410c823104263a9411ac0171cd1084e10980c7133d086600089608427128465e8bdd11920ebc7e1893f17ed00ae7708ed91dee3b740b68edf002600040078267004216e4313802b09321a2477c87d30dde274c43887271a6905b60098c231db23b84007802102da3bd477b8edd0026084c7758d9d075e086411a825d004212845fb828302ca065412081550612034c77c8bcf108e100c2f68ef3125e0f0477842199dee00842258219046b382c7524219818e28dc5f68a0d142224746b842139dc2004c8b683cf042608365358bf683eb20f450f416d9dee004c76e8baf02da119c12786b9011e033c19780c7053905b634685b9175e09740158eeb0042128422888c90bce1b7c380847e80570004313916d079e16d424c85e9106224bc36f87010bc617740ca86550652115a009cee11dba004c77a80211ba600240158eeb076a43f426b88a2805700043298020802705b4009802b1dc2374c76e85c70d0e0084004870d037607d477583b517ba126437d825d070e22744518fc310e6319a0fac1bb0b8e1a1c01085b50bd203de00080f68377119c2c4416d8042004c0158dd31dc23b7476c816b02da3bd42368233103611f43dc8eeb0ae63a920b6cee11db23b74009802b1ba605ac0b68687156a17a4069417986c213e2069c00101a505b638686870042097413286fb1d4a12642658eeb076a15746a182310073119c5c1401380563b846e98edd1dbe004c77a8039194a3b6201cc02108da1a4c01c825d000205ac0048155178221247e188a10fe609ec85d4039804211b434986b70462275c41e883b203623f435587011fea1bea009cedf00563b840098edf1dba374c76c8693007102ee233824f170500ae7708dd31dba008477b80bb1db200ac76f826702da3bd423685bd0a76386c46c8ef082db3b746e9817901763b642e3869d04ce333466886891df214ec77885ed0002099c2a78b730fe60bc416a8fc302da36820bccab50bd2000434e8267199a33442a78b730fe60bc47e18da11f7a0c740b640f795a216b2015cee101763b64004802101ee3bd42de81591dd600ac0dd85e90b6a1a5c0bc8ef88377000405d8ed90fe63f0c27f815480573b8401585b30d2e3be40dd8179979e17b47798ef1197619e40e38caf02f207ae2a383f88377000469d8020805709742de8021045616d411885e9005505662508d6a8057246436b802a81ef02ec29240a180020fac05040bb800200240b580bb019727ac6d040bb800205ac010800901963a94252826d1b3e352c4b88bc110923f0c17c880d20361fcc61a80a31b56251c22a855f017611ac11c872110e9032e0008edf02d6008400480cb1dea11b407b86971df205f47758159178205540d788491f8622843f990bb0bda2f3c1f08ef11a463bca0bec3b51b39056612e80f70d2e3be42d9816b004200246668cd102b217b45e78ef11de605f458180b713963f443ff417d8cf2008424c84c706ce08c41138a3b05be19943ff83a3024a28541638da282b30004236816b0b5a20bc576817d20363fcc1d783b9076e2d144eb83ab03da08d424c844f0a06142460440f7800205ac010846d001203dc54c8605046208ac12e8bc102aa21247e188a10fe6181c85d40f7800205ac0ac8231045609740aa8fc301ed056600089d71fe616d42f4882e81973b7c3468039807217a455a4093979e17ac2838ef0807300040b587f3105e3f0c7f981551762275a01bc00d1c35008601080931dde00e401b82d71dba032c3488ade812700e40ac80211dde1a445978093051e16f443141599ba600e40108eef05f605620d1c5650345056676e81590197) (ReplayFast.packedGroup 6 0x47476f82871b6e3a92109c28504263bca142c037004217ac5e78a990bc62ce41d78b491dbd093677b812d1db23b841268eeb04ba004c16a8dd30312024c14242d5804212840078037199a33441da80c91a862294455846908d63f7c80b892f070a115437085010f0e1c842a98ef905fe13641f18ef0849b3bdc126812c857f031c500808b011e3f740d64093812600da126c013006e17a46238ef9179e1f642f68ef31de2078c3ff412d9dc23b640098021025a05940f68ef5049a3bac0be81891ba5093601b85e90026008408e8edf049a16d434b81ba851f2b6c455420b815e44b405a41ed806e17a40098c4703772f3c147412d82c2004a01bc001002600dc0968b2903d904f610581b4806f3b840008013057e04b4010813d1dea20c42d69017006e3bac5418ea502fe24d201bc02108da00dc568413d825a0afc09e81bb1dd50b3e49a8293016a059433a41bb8026171c50c8dd3076a079c010817f037624d44808ea4827b000400982bf025a171c50c81e70d0e00842d68ad108ce305c12c88cd0122075c09e42bf8002008477b82bf1dea11b44189017059e32f477542cf8002008415f8ef5105e3f7c096801305ae369c0f38ea121fa0ebc1a642bf8026112409640c1926a030c06080dd03060cc2147cd771de50a362508f0884af001c4304253875e2732121c24302ca095a102d08d04090926124836f1006058a0aec013126a3a94010839b0e1a16e42f183af1202119c3628b8304a60a34779867f049205741b7428d952632c2142c4011de5095e0098021023a104476f42438042004c007816118ea0a2441e8871046b1ccc76f42138802004a08ec46d001e08cc5688abc820b00040af8161039a09741b88b0711fd03262508b4c807f285430c81128057090c0824013807e032400981930509004e00080c90042004c015803f02de3b7c2e48edd0426059459085ad0fe63a948188fc317ca3bac0aa825d146e12645a7811c84270004064803f00260bd4015816f1dbe172476e8b2104e23a920f6cdd31c36001443040c9802600ac01f82130b9203242f490811df22f3c2f68ef31de219e478281c71b0903260008235002600ac01f82131dea3b74010816f1dbe172466689831dd616b44188aed01a640c47f388fd129209740648ef104ae3be43ad828d075e0e7c24c81ed0462085c861872b0bb635120f6c75b043a09e435482cf03d90a3600087fd11f620c447e81b5111e0f8423386130a6a1ab435382f903db07b41914257807e44f401540c9802600fc01582350426374c4b28257019108d60b28235050b004c01f85c9005617a4840856b1df108d60008013007e00ac0b282f5035e430c11882131dea172441888fd046a3bc413c913d1df109e600082730eb60f8460286ac84af17242fb823d9e0a035c0e385d91b0903260648eeb1dba004c015803f036a223c2a083f30916386c1ba8005135227dc42481cd047a3bcc3ef8e68847b1e843ff4235807e059406b421384b212545c1416f8d26309c5d5412d80023b642d48860810317140638495072a2514047830f214d00fe01f8ed900263b740108c3b16ae119c77580811dbe04b477a823302de3a940cac4a304ca2a020b7ced901023b7c0968ef5046600fc00983d917ee0594000860e825b00fc00983d9085d0206000803f00262d5c7758c3b08ce16ec01580210d2641042f4816f1dea16b480d91511d4a0374060828b046204b4040416f8056004c2dd90410bd21a4c01f8b571dd630ec23383d90ce200843868489194e0a2c75284a30a6901960008cf4807f01947528edd1db2374c0b5802b002600fc76f826502de065477a8211846611f20cac6870e1a2b5462986a106b20ae415f8ca70df225f458d87350f5105be0098edd00420ebc1e28eeb0946210a01fc0651d4a000400985bb005641042f4802101923bac25187f30a6a3f34233803f11d1019676c80651dbe00046e980071dba05ac0b780131ba6001c01585c50d0e00042da85e910c105be6ca8ef480cb019476c4081994e0eca032c02b018208c43498dd3000e3b740b58137107e000400984e917f100ae0098edd00423bdc01580650b9205bc76f80bb1dd630cc23380811d4a36ac60688c904623f0c76b90c2810300ac009806500423b7477b816f1dbe02ec77585c915420204619416f80ca308c01540659db200ac0108ef7002630ec5ab84671dd632f44688edd0b52135a015c0211dee3b74009802b00ca3b7c05d80c91dd502ee2e48d93017501966e98edd0042004c0648eeb094213fc0b78ea504da324c03288c9075e23c4228416f802617248b881910197092c57a8af28193260c00940bb8b922cb42398d38807300043618590805700046e98ed9000e3b740b58ef70056032c76f402b8026374c76c80071dba05ac0108ef714c63bd401c802b1d4900e6252826d1b3e258c4248847203624bc6828daa80573b640098edd1ba605ac0108ef713063bac250802b04ba09e40aa8843108e0ebc49786df0e0200e2015cef71ba63b640098a631dea260c775802b046200840038edd02d6089c88f80b90592032401c83af0fd234e201cc5bb0d4231442ee402b8002008425080130b76001c76e816b026e054441b883d10763fcc7e6901b11fa20bc69c83a1075e19248498ef308ce2d0422786ad0e363be2009cedd0026)))) (q (q (ReplayFast.packedGroup 6 0x141c7c2846d128e1ad487e90bb0856136c25547698b22287c66182851be11d9e34b85fd05d608b435c8755046239bc7c2475f967a393a3a9c2650a411d3600683e28e97455426347498466054204bc1b7012e16423a2c26509691d0e20481d316fa28cc12e8d2c8e8339b40068e088e7b0ebc661444d800a389a070c467089a0382059c0f301651cee13382188e7306dc2784737a062406c398473591d61f52398ccbd17e634e20bec16b02f91cbe6878231069d1ca62338c3a81fb097407e4723801e05ac48b83b514ed1c862368cbc8e3b129c36e4085810a13c238bc26d13e91c2e22183d68e0b119c46c42d584ce0b522f2c035220e17922c1c7710b051c0e2f584ae8df7367c07a89548def119c2d6c5ad203d1bd613384b48de308cc2b546ed800e05ac375c5930fbd1b7613685208c1708cc30546db85fe04d22cdc7030b351b5625080fc8d97074c47c46c98c1e245a361c007046624dc10c46a18d0e1a82360c5fb03c6204c6bb8c7305320d5c1978e7c8d77128c63b46a38e2232fc161822a8d431c343b4469d88d632c2341c4670b8a2c5a33dc26908ad19d61d784990db1198e25089d28cbf19e4319465d80160f8a32cc4670d8905762db815d20f918662fa869705d600748468d2f04ee18622f0c2e31a3d080e119800709aa1c7a029c18922161d9c1e7916d0b72014c2f041bd98d60a1c536820303c239cc0de836e8caf06dc40b415d8bfa057232ac1af08c5194e63a84728c9308cc0e4464591ee187e235887085130a2430f8171037e178c172870f06de39cc0c1885c8c870a2400e43a78d2e0a1c1d38a5a8c731f643334429850209dc0f184011a3210a2314c25d08ad1896235871e8a9b28242a6461b99d635da30cc61902be117622e81ac8c33076c4e7877706dd0f0620183af0781072623f84891fe63f9c38a415d8cf231240f1815d1ace31cc0d681c906dd18562fe81f10cc22be400c407f80fe35da034c69100d1184e7e18fcd0f2e17e40aa815304ba07341a58a8b0cd918462e28495049e1cfc35c460f9f9a11ba01bc01d0cc2097401b460b835e1472304cad5085a1254362861b10ad18162358a348bc71a4c5df822e8b5b405c25b45a98d260a2c26580ff0e0a197a2d3cfdf08fd169634881148b2711ac42442f984620be46c24589846614b22c3c003114501a625f80690ed50006000893c8aff00044d14579800234a22b9c001172515b60008bee8ad700046694561800224aa2afc00116dd1576000877e8ab7000458645198002146202dc00100b515660008a228aa700044db42a780020a9a2a7c00112d91476000851c8a9700043dd41578002055a296c00114f514ae0008afe8a4b000447f452380022b82290c001116d144e0008b1c8a13000456145038002222a27fc00112b113c6000888289df00042914273800209ca275c00110b50dc6000837089d3000442c44d98002214a26ac00109d5132600087c4898f00043e044bb80021f2225bc0010f9912be000883289130004418447f800220ba23cc0010ff911ce00085ac88df00043f9446b80021f4a001c0010005118e00087a488b700043f0445780022dca227c0012015112638086a6888b073452a44178d1e1d82206c40312710fe6261834a83770ed40dd89d687ef34dc86843f183e24082157c5b92102121c157873d10ad0f9e4858c0a87c7000443043c98b760a321dcd0931b4628542458c96876f1d3402843b3817200a63f3802884af000412b43a3a32602245cb8c9687431704870439b8b8242b21b3c25d00390d66119834f8002270209bc001106620fc0b58007012642bc09b434d942a32546d1433384663372198c5c120e50cae2dd8b3886530efc89a87fe864716fc34690e086371a34385430f818e3f941eb430b835e28541998d2286030b2c17fc1af03590be60d788ce85af000429642d59f7a05540e681650ffe044c3c387010db90a5626083c8851f434434a89ff05360bac2d885fd13fe0a3c0b98559066e18b40d6428f85d643442fe869513fe1f740b981e5149a19ec2c94285875e07b2135c3af08e1093634b8b5484870a6c11ad0d105d62ef40b942138e02368a0f6c16517ed06ee6d4883c815f031c0578a11016905f6133801b8002006a0aec6790b6e17d43a0873b170a1ffa096c16b0183099c069409382d6034a01bc23112e100862f4890e802700848a080128043024c01080370bd2004c5018bf91ba6030476f8c0f1df22f3c2f68ef31de201fe0f1807e8183000476c80070126097406086428127000476c80210026280c6e9800701823bd401b85e90126303c76f823302c205945c940c1806e004c0608ef9179e17b47798ef10e16078c096807f8ffe01fc1df412d8126030601b85e912ba0082049c0370376004a010ced900260084770812d02fa3bac0498ef508da030412e828905263b7c752823309462a02060c02108da05f47758013001e2b746e9829502ea3a9445180c1107e21cc11a40939db23b84096817d1dd6003c00981ed04ba0a241498edf1d4a0084009870d0426374c0c4815d01261352109c4a3076a20e44748467051d05f601b85e904862b5477a412d80423b8476c80131dee04b412e824d1dea11b41098eeb094236740be8cbd075e374c4648189198a179c13542139dea3a84009802108da3bdc007821302ca) (q (ReplayFast.packedGroup 6 0xc9a234c4c11e990eee1ae84b90775112653a81a886cf0d9c02640779e161a5403b436786ce1a540a689ff12ae189c24c84bf046a3ac436e8f5e86cf3d4c33082311c8615ac58a836680ef031c45a80771e9910ce005800f1c1903f634b861112b9013607e804d0723002c70841b381ea286a07ec04d001639240268007001636fc026840b0bfa002c07e8390825f08cc0ca40fd809a06cc20580fd094204bc3948450872310c472840fd809a002c0d9840b01fa103c71a40fd88660e4470a84a301f90e4671a83911ca110ce25080fd9c6a393407e801c881f17e4607440b8016003c71d412f91a221cc4648fc31b4204bc6b043bd8f2e1a3c2fc898b05e71d3c29e878485ab002c72141b3809a001c005800f1b7e390c5ab8e3a809b0b54749804d05aa06cc7ab84b709923f9c7e1840f1f3a1a3c1de8f97084a3e6c2dc82f31f32102c5da8612884b08cc2b58e48877b1a3c26485b705e60ef2207c26711be2fd47cc8cb91f350ef67cc85b7081619e466a8612836706cc7cb869705d608b472482310ad506ce2db81b316823e62185c16506150b5602682d5077a3a6c347840f1d12109474a85fd17f23a2c0808ad51d3110961de83831d35103e1de8e9b0d1e0aa41268e9519623a5c2fc879705d62ce411685b918c50ef66458c87077a3a5425086630fb627344d385030a16141421284e1081d0ef62db84a109ae269c45788d10a0e3a6423687311d150cae50f8e3485ab0134195888111a2219c492887109921c4c2fe82d508660ef43478bf908922c44234851d0c2605940b5840b0b0208cc2cc84f11ede06dc71d45819da22fdc6fe440b875e1ec44e684030932102c2ea83488a3b3e847d481011ee111a626487f10812074c25a87db00be097424c80f30a0602dc7664449924a3d647ae8f4f08da251c3778cb10e4a12647ad860308920d221dec88111a222bc23483bd1f4a3ebc119856b1ca10ef643388710d6a35e41de446988d216ec2fa44338bfa2b54389843319723eac7ad8d7307790b5619585fd0b6e141c84082d485e7219c48884c90812074c25a87db185a097424c866f0c9e1bfa16ac5b70bfe220446888af10ce21c438984330b0217d416a8faf1b02360c728823317ea23dc311851d04be098c17988eb03621f5216ac93110920b522facf5f0e6211a67af8f5d0e423d3a219c4c90fe22204457840903a627ec25a87db1f82017c76983e784ba2de21dec867126221c442484a10cc6142c219432b90ce212434b85fd05d60074116823984ba08c47de81cd01cd047e20481d307cd013611c8e930472047c0268f7f0b762d5c59c832b077a38dc6e0834f0dda08cc72b8cb91cb10ef60db80011bed0cae7b18e0302d611ac42481111b423ed211cc11f009a08e4747832b1c220aa44388849107a2d5c2dd83bd0c7a32e423443bd9d2a140c74b4239823e01341de82a910e2212441e85bb16ae0cac2fa87351c6a36fc726816b08ea08e239acb570b7641fc234c73508ea11a40b585911eb236847d247359f4216446fd45f58dda140c6fc43bd823e01342dd8367077a16167218f811ea61bc47c243bd99723e0c37686eb077a37c40b2870d07b217921dec4b51f0e099c7a9411f823e0ef4749411f809a0ef42c285f51d360934744811f1cc6141c74c823315760d3c0b288d51b95161674783bd809a0ef42358871049a16122fac68f066116162e085f516ae311c84083a30cf211a437685819eb63eac35a8fa888d3378c6fe86b51bfd0ef62e083bc88570ebc01343bd88d621c42fa90811f0e0d9c7a986b50edd0d9e5a08f8303670d9c25a404d809a06cc71d8f6f036e13c411885fd188e3dcc119863f1e9d06ce02681b31ed50bfe09281ac836711ac438824d1e9e141c7b98233005a1ad41a78eb91eea2f946f4404d885601340d98e488473368472841b3896e405c2638fdf159e1d7a042c085098d039e17f84f0809b10ac073846b10e201347cb824d1eae141c7cd8bf5046600b4133834f1d963e745f28df6809b131c3f5846b107a06dc2c883eb1986287c0268df7075e257a073c42b098e12dc3f58fdf202e039c0d98acf1d32141c11c41b3898e1fac0d984b7202e131c7ef84690bfa311c1de44db839a0afa234c4b7202e131c7ef8d1d08d621c4424871308da141c6bc8f5d1afa11a47d788df1b4234d41f1816902ce0b34169873488d31a3c3bc443384ce237c6d08d351ac21b840b3832081cf131c3f580e7049a08e674a81b3836e236454484f108ce247a073c4b7202e10ac073901f01ce131c7ef88d9096e405c0d98239077b2b3c7d14239975e32e412e84b51f4106ce28280e70e4a0f942638fdf1952236434b87130bea1dc40d982310c7d06ce25b9017128e136c235892509e21d9c6b181b30b0a22c2073c215098e1fac235883d08ce11a4236873f036e16441f58cc31512287c278804d01ce05a42198239077a160443d473f8d2e1de454b8fa30d72093c39f8c468ef317fc2fa8771952e16d2255c5f505d6070c0ee81ac885710ac2558f7e8ecf0d3c1de44ab9c8612dc80b846b124a20f43b88f5309561d9a3b8c1771d8a407c3b4846d1f021dbe2838f84895712dc80b8c2b1122407c233846d1f0a093c048442b9efe140425b9017098e3f7c235892510e220f428585051aaa354472187671ea605dc76287691f02) (ReplayFast.packedGroup 6 0x186e00480051c31186600982d9089d184678c800d1c51182e77f800b1c55180e006800f1c3917d60b280d28b9b099c45f454d80ca153429645a38d320c1c1258345150e08ac197829d06c2346c125823a8b3f435c2cf8403108a2dec7728ee71dd2074c328459f8982469486b841d0ae2409412e8fdb1dc9166e2d38386874719e41d1454d84622f42282c251218111ee2d18d9e86cb1384009850509321d4c36e8f12851f2ecc25f876b051e3634209847b06c914161ae8bb287b712fc34c8f4b11ce0a3a1d2c6a30bc902f647380bc86131a64009852109322dc2033d0d70d9e13042db867914121ba469186350c620c54033838c85671a4469b905c851f1dac34884bf08c214e4184419b84ee0a04282836f06222be20bdc19b02f5081610282b30a9908d634c90e7086e0f6a0efc36f03be347a087c235051e007205ecd8d16120e92046c1270ae20a8408740518b9202f4681906d090a0144832859f011916663e384728b2708cc312442b8c36100209eca31027a0594215459196060422062cf0b018906ee36b81bb0d51163e16588088b0b043462084990b03097429043f18d2a0fc22bcc44118f5153e32186188143003405043b9885e0ee22a3c2df1a2d0b16162892286cb21f41b2452786ae346228ec1e11ce507f62a381fc8a0b423468844f1974636ea21cc439164d0a9634982a489c304ac01b404f801a013a267c2b718fd1276143864a885308cc38f43c5878a16ec47a8cac880b078c2008d770bb218e21fcc46b0abd0fde0f18d77086e1f643ff86c087b717ec21485b487770b2408943919f4a17ac7d543738cfe072a185c003114613c4185857286cf37ec2f58df886b712842518ec0810b06dc1f5808486ab101420384e10a4d0c9e2dd81111be508368b683cf041909be0d78000806f00dc00942398bf21a3c3cb8ae7077906ee479847e813f36847ba40778d2a01361da80070006273445184991b2e05d201bc077064e027c0268695185e3a2c01b8e8904723a6411981bb21a108e634a8c2f1d16141c5218cb91d2a126474b85eb06e501de04f839100ee0c9c04f804d072e398c11c8e890a5a08c4119826f1d3101de04f804d00ee003c0058695185e383203bc04d013e01dc78586950cee3b6c2c78dcb1d12031c1ed810917ee11ac26181651092368474d4077809a027c05680771b950c9e026809f064e3a3c1aa869513fe398c744800702d601921aac69513fe255c0a68234864f0c9c005800f013e01341aa850b1c190d560058e0e864f027c6e58355009a3c2c04f8e8f064e45b431384b9095a0dd421e895102ca398c0328e8886ab0134056809f029a01dc7478957046905a62c98d9e813f05a404f833b8016001c6df43098b9a315a157c5c11211090e7c189ff1d9d05a604f804d06120abc2648fc30fca000c4578695185e090c0b587231b420554032825d1d7205a41fc8f7484871a541218cb90ec237f46fc82330ad636fa121c95704850abe184809f009a13247e1833b02d63684235883d096e3f9c34a82af13fe17f48688ab506ce00b469b8fae855f1a546178f871ed60abc4eb82331f090cee34a84b71fce37c44ff8dcd0ea600b424c8a431bf90c2604f804d061213247e187e5000622bc34a8c2f067605ac391815504ba1cbc7a7433b8472378a184c04d013e11ac41e83090676255c7ac85911c690cee01b83098d2a05346f88de312ae27fc11ac3f70469090e6fc85031bf505a66f486ed1ee104662fc8797099e295204fc04d013e003c0058695185e38ea062c6950775027e12184b71fce202c02685fd00220cec184835b055e42041b380f504ca1d4c0328157005a046404f8579093a05a40b381d11afa0d540624367842a284c54d856b1c290d6e25b8fe706b6141438e802d06ce3eaa282ced31d9e099c65c8bf51da10d6e2648fc313f6237c769430989923f0c78585fd042a1a5433b830906b63b6c20183db17ee0f5c0b2910715be27dc6d084c3039a19a47d5433b896e3f9c2fe82150676141476286270a1a29f45098d608a0b1a54617846b107a13bc4518f0b042a27fc06386771ed629e476d8e4308ce121c3b490bb0b0a3e1458a83e10d02182c844436799723eba1adc4c90fe210241ad433b89923f0c25b8fe7005a230c3a984990c4e2b345d98f8286133c2c2fe8695018e19dc53c8edb090e0f6c1eb8bf700c22b7c0b289c50932073418482bf04ba1eb4298424384860cec0058e348677013419d82431e1617f434a8c2f1e9e0d9c75889fb0e3a3d6c7af8cb917661d843cb8abf156214042a5854f05960394631809108ce236471a43678d2a30bc7a78f0b018e0d9c53c8bb31c6a119c46c8abe86cf13243f88397228a3d6c1adc1d318360d6a121c04d029a3c2c61580f106ce003c0058e3b003a0bac3308695090a30543178d8d128a29d4121879722b10d9e11c804c86b710243ed84b5093240ba19dc04d06ce003c005851d067602f4718433b8bfa1a540a680ad05d60074282846902e60d5c1ad8337067606b43a781cb0c5a242471d451d829a38cc2fe8695003a38e460e84850c5e3c2c6c68a7907e2031c8ac87970469142e242859a877741543ee869507764152282cd3720810d8e1b18aa5047508e6330801d05d617f42648fc304710c9e34a832689af126436e43279f8e130406384690a2e))) (q (ReplayFast.packedGroup 6 0x4de1ed8f74817b0814014806d021a0a6400786990ec21b441c7801305720b841518ecd0bda11cc09b8e5f114237340b285fb017a0f3c61c84ad07490b86007801305721a643b08f3d05a3000c20542b9871e3b547a282a380061b74451849901790a661c78eb91e6a09b43148308840b00a40368235021b1384102810d051e3d0a086c38f0219081634c80c5884e439c8468277018a28b462487610a2a0dbc0f882e0818b2d043ee8699040a439a036c029071e00a4009806d1e5239c4062810f886e3cb2062ceab011a3c0c13686c109690236360858480db004c014808d018a01b474b84331d163a6c35a84bf1d3a02f42f785a680db043c0078013072e0a647678ed314fa193c757806d017a09746014299801e000c4518299017a12fc7d58f430dda074c6ff863b08b502f634c80bc8533138421b8f42821f10dc7ba40c5811a031474b8e8b0d6a01e474e40c5811a00a4062800f0d3204341f1811516150436368810e818b3dc475c8f3509c208a47bb408d80520e5c213810d011a3a6c53e8f75001e1612046c029021a1a64873915904ba12640468e970a4a00dc74e408d8052043434c90e722b2097424c808d001e14847678525006e3b52046cf710a4a3ddc01bd0d10a9e0bac2244029806e0234062829909822c0c0848f33052a27fc2d984c107560ebc78884e11ec23d3c00780b900ce189c7ac8de3054e05ac0144299806e02340628f111e9e003c7588f111e663a2400981d705663d7a0ebc46b10921b746cf849902d6189c6f140c5806e023421b8e89002603144ff85b30b42075a062ceb11e223d3c00783f717660d7424c89370a41023601b808d0866004c06286b51cf63a7416c829913fe0a5421b8e9b0b66113c033861c8533148c73140c5806e004c0468e71086603142d08298818b00dc0468e710866031414cce9d05b20ae2062cbb30fba34dc6bb81e318e60a643de8f0b141102361b280c51d5610dc79685a11e5e004c16c808d1e061b0430c408d8b423cbc00982d921ae1b04046902504ba168a062c365072e004c16880c505b213a42be8295086e0a8c3228fae854710dc30c8f4111ee21c426a82a31bbd186630f8d348afb3abc23588711a6a23dc53e8a431da113a601b8013018a0b64389836505a20ae62fd8d7703c6100421b825d057205945d488691fe604d40d781ad212e0a640ebc4c1080a0eaa062c36505a200dc06281d709d23d1411984370e763eca062cd7703c6100412e81650bf61db4180823309aa0314274ced5052a3ec2062c5a1018a3732180c83d10e204d41808ba885a3003c0038eb91bd22f9486b82d10545102e2f684ae86cb00dc009840b09d23c0c1b28f2f0d820f2a1b2c0370816004c2748f0305661b041b244e99e2a13a479782d90d8211ac0b088711e5a2ea425f869104ba15f2274cbb306ba34dc24c8f2d04d2148406281e6881700dc009861909d2102c1e544e989c213a4235875310e212640168a431f61186601b80130c4210dc16c840b08d618645ec4629801638ea310c03709d210dc30c846b10e214845fa849906ba2dc45d9868b1f61186612e82691aee3d0a274c00f000e3ddc0628de886f7074c2f7837a89b308cc3ad882a82c30b640b043cb85b2148a03cc5ef0ddd00de03c8037079601e401b84d91cf63a7474b85ef086e186474d44d98d8201e401b84d909d23cfc21b8fab0c2f099c00982d90b4711ac5ec44e98bde13bc25744d99e8a3eb421b86f51f6512e67a287451f59117e7b887451e690f2e7998f611eb63a240e984371ebe0dc411483538806435c758422984da154a0b3c16700e10606132855280f300dc36080791e523c4479785ef086e3cb400982d902c23aac86b808d0c5240920b0c61f1b1d01e6360803700f23d841fc8f5a80f3004c03c8161086e06041148ed28303004c11481811d9d08a626091a511b6435c52583af08be13bc3c841819daa2f0c16c864909d2188476841619ee23ae47bb82950bde0b6416b8f7280f310dc03c8e9d1d2e3a6c2f782d90cf501e621b846b00f22dc434584291f62157c7d4407988d603d404a810b0932315431685210806097413483a902c2058c7d58fb30bb207840d382d900f2136458f4037830200dc0ebc5a10c9d00de00986c1086e1ad4235884903ae02542d18499006d075e7888f0311863ca201bc46b10e200dc7a18f33148630fc7a041818bfa1a545b884b9095a27fc21b8f0b06ea060453c8353090e08a430b81d70eee2144045418199fe41941e583a90302320238fc8d91e4d1b0654a8e3b00163c5235ace7b006e39c2327ceab006e3aba2d1c5210b463d0c1348f328c5b14847e2845a8b4713847948f2d1d56074c6ac417b886e1a64183817b0b45111e1c7810e86af193c2234181830217f41ab81e1034e44e40c287630e9e0c5c1a987770ee6332c0484357a0fa17f40b1829922b20d5c174874f035a18b40e546a384ce1a060698d57090511a60f38ddd000a38aa168c08d08d10a8e2608469146e0b4415146778cee003c0048dd48cef3c3c0038de08ca336c46e380051c1910ce21987408c9f00240068db8888f37840028e30814709941ae80d30912120c24c8165101608c405181430172111a325c64b1bde00346e2464b800a002472046398c3637440068db28c5f18bc6f6800d1b8518be00280091c7d) (q (ReplayFast.packedGroup 6 0x984360427b833e077c289800d0d82171c72741df83be08161308f1483bf16c401484e1014e3ddc16c844f1eea14ac22b85591d7209743c382a2833f02640cf8ce31e6a05dc75781df1e06171c2e18f411c5a0274006827b06d9077e79a800f040a16c455680a316aa3cf20cfc1df19c63cd478180990b8e3d040bb8eaf123212645f2819e840b3cd42d886270ec216e424c809d06da3d020efc12b01b31b041f1409981322d2c01480991eae17242e285c11e4a3e6c2128f96813300a47ab8f6d0132077c06c82611e49036601480d91e76003c2708f9f05b211ac15988711f3a23dc6508f9a81b300a450c8f25001e03642f4812681b300a450c8f25001e17ec6bb840103c609740b283010eda03644508231075e00bc4cf8ca883bf00a47ab8f6d03be3cec102827d1e4a170c7cb8e491d2600341f58533075e0eac73384990ea63b2a13ec029001e13847cf82d90bda3e5c2df846b11323e6a102c0291eae3db425782051c91077e0148f57013200a47b681df14a63c920efc00f0b5e049e6bb840103c609740b2846b060103660148e9307520eac2018413093218b4765827d05420af40ef86491f36124c077894481330f3c16880291f323db415c85e90bde17ac7cf8f971c92003404c8f3b09c23c9406b81650dd63a4a04cc0291eae28641d583a90b6a141c79285691f364574093841d07fe08cc28d843b087a4224318863722ee41e404c80d885c30dbc0f0915285a300a47cc8f571eda16c415c85ef0bd63e7c7cb85c321e63c945878f9b09c208cc3128f3a857300a4155c47311c23922151c4cb0dfd0a564898e36848721cc6ae41ef89b63ef2055c0290c4e0f3c8b68b9f15ba062488580ab0c81076617481e30bc105ee24c80c70b2104de1628a64821f0594180410d9bf603ae2f78e0081473cfc2f78f4480d32f9c2f68cb480cf0efc5248a2e80a331541bb83ac805301440bd802880a301a408680691d1200a403383b70b92398c134850b00a239ec087853680cf01a474480291d1603ac73185a11d3a028c73d826704c227fc14a88db1b9616cc1d780091c2204dc30e85ef00ce3a5a09bc47311420e141f588bf1d2903ae03480eb1d15043e45f861c81d701a47448269190e322c01480a31cf63844006873b02ae05a429182f105560c740f787d5117e0f8c4328e950bd60762051d141005101ee00282d080d3260c034405180520edc0284069805216f4034807b0d32417203dc0a300d20ae401482610b7a0e5c087905d06121a4434581e707f6090c0758a7d026e39447d28dff1f5e1b3c8d290d700c60fac3ad807b06ba2822075c2b905c201a4051810f005216f4184826103ce4174345824307f61a448a082a311b60ebc1a98f5901d638d21a9c1e70c2d0ace16c861885473ac414d838b1c2a3b3418183eb17222e343be42439daa394c7d3873d11b504de1598ed2821f028c03482e1057200a47bb8eb91e9e31141848f751ede099c13640a3805216f4183806905c20ae40148261021e0acc0f380a31f660a8c7af40a3805201a40878309026e028c7ac85ed04850c262de85fb0cf2071c6578cbb03d707ac3194243805209840b0c1e707c5028e17080690572028c087413780d20ae4170810f01463d82087c069057200a413085bd1eee37a47a7905d0d2238ec7ba800502c101a601485bd060e0c2417082b9005209841cb836500d2090c7ad8dfb0d2200247d58267021e144a034c38d06ca0c2417082b9072e17bc09b8a7d06a61a440348c450b4a1dac23083031d623b44766850108ce13ac2a9855b11fa085c3564353805209842cc8dfe826f0b840e9838d06120ae4014813706a60dc21c6c30905c20ae40148fad1ec23b5462281371f650d9618482e105723dc47bb8eb91e9e074c2f78c450b3e2db47ba4309805216f418382e1057200a48a0826106120d941c68f5b0bde08a47af84bf0d2216942308f5908ce028471a438d86ca00a4130914105720b8418481811bf600241514365805209848a082b905c20c247008f61001212e2184cf711eee37a47a781d304ca401422f82d90c350b8615c8029228209846ef8f351e8a00241848eaf098227fc3678295234a435c2d98f411c5a01ec03182e11412019c3748f3d013a1d6c1aeca590eca150c1c642e1805245041704309805216f4183802922823cd41308ddf00120ae47a285bd1e660c2482e86911e8605860b08012861300a48a08f3505723d141308ddf00120b861fc8f3e857300a42de90d085470f2c00940eb854e0fac07542999daa17b4766426d89fe004a051c26d0052028c14c85b10a760a3c006846b0a5a2124118847a853300a42fd89690b6a0a3c006835d09ae004a147ce530bda392a051c02904da12bc24187d7046211ec1f180a303cd08d62f68f6e840b0034277413784ce237c7e1846f021f22fc58540c59196392a05ec2d9002500a627a80288127126467e408d89aa157a036cc550c1a1e0a014c02900da024c738810f011a08d4781838f1d5609b43608308811b0e3c755808d051e111a046c08d0025024e014806d071e1a6405e8e63018a08d473d87610c3a024c1ed8e9a812709b4069809308de05946e585e7079e189c24c86df0e021792086c4371d35031605e806d00521a6406286b4817b01b4014810d017a04dc00786990ec20f6c7d982d11f49) (ReplayFast.packedGroup 6 0x3e14693857301523f7c7c08231035e160a226c3c31d89111e0bb8012887b00a434a843d121230742e08f851f0208cc2b58e42887b10f40148e42887b10f40148e8f1ed600a486884471f0206dc1f58463198a37c2223c0290bfe2c5221ec0290222002c2c98acc810b002c04244379f3217ac7cb44318016001c6de442594be3e0a100c7071a2a08021fbc00705510f7e22a80e1203d0db67cf85ef1f310d7e67886631ebd075625181d4856b20541d442a380061542144c37114fe166a0ebc75b054502be0578f2882f70b7c15a40af815e0d7c54a8f14815f075c0bd8013015e39c41ef8f0313f6193a057c0af03ae05ec00c825d050e13247388c011e0505ee1448f2f07ee39c4781817b1d5627ec009417b83a602bc0eb817b06d90a2605781d71ce210941448f2c884b1a6462d8eab022a129c60c8f2687ff08043df851c87bf0fdc175864314b63cb44c28eaa86bf02bc1f681d684b70d7c78b41d79e52075c54a80af04b6075c34a8e71071e1264230895708ce1c7c710425b83ae2a5412d8f1086db0dc4796425b84b602bc1b68f2f1ce23c0c07485a51e590db612d81d7015e3cbc2f783f70b4a3cb423783711f9a073448b910b1bb1096e34e8f2683af02bc12d8f151ce2075c6f386751831096e78a80af06da32441fb825a86db0db40578f2f1e223cb41fb8a7106cb3aac710800506ca37621edc4a718310db678a836d015d096e348848508c2126412d436d87ee39c40ef86750fb502be0578f2886bf003471241ab876a15fa057cf2506da02bc0d5835f07ee2a54023436d9e4a06ac78880af06da0f6c2f583831e4d0f6e54a8c8286db2a541ef43098186076c17041ab992202bc1be80d8814311b405040af9e523c5479280af03560c2400e83f704ba004c1af84a31ad203d4738435f803a09741af836d05163aaa1b6ce711e061b54796435f85d6296c7554309815e3c420d5cf2503560fdc0a28cc683573aac1848f110d2603740d58bf886130c241af84111e210d7e7558f11072e05141ed83df06be0db2170cc6b05c1036e13489f4815f3c9406d80af084a044425183fe884b0fdc6488122883b001471040db9e2a02bc1fd80da87ff39c460c88c087f717f421840db9d563c941cb821f1922004c0a280f901b60f0c2dd8c3b1e5e3c0c7388467023e23248b240db80260fdc79782d9176e069c06185bb1c423c0c6ec80051ce2047c26440af815e3c9479683f7198e286c58280db00250fde2048e70815f3c540578f251e5a12847388b891e0502be79282151d5602bc2508f2c815f0f7c1cb8e711c42102400290a11bb2119c04080c715de02ba1efcf2d09420e3c73843db97fe39c2184cf2d094239c479783091e050ede64883e2875b00241da82f188de3f341cf8d9b0b3503a646f80e905e10e960fb9121083d0e3e20487da871b0f7c66443859a5630521bbc4c318e10d7e1438411018e127451b8a0d123902be1af80ae86db11346ed4365983a1214063853f128a29e42d8854907290d76002806313f213221a9c2930d410c762428b5e85471adc15185e2861310240e988a885e3102436542d188123f0215ec47711250ae64688730854708c438086a883d7143c33141df88121ec20ebc8c117e105f600283e282f71a6426188dd08c903de003817c815719e40f58d22814f0c7c691409984d2129425b8ead134d0106020801280fb00a431383cf22da08342b4866b0b3a014e279859500f901065ab809900823d3c05380531e6638d4006891311a2228c5678f5d17c23d646eb83af075612648b78f6109c22cac788405380823d3c04c8e35001a029c00188d111462b3c0298f5c814f02640208f4f1c6a00340538f1101563ccc289891311a2228c5678f5d16563d842f68beb1eb102ae02080a71e223d3c04c8e35001a286480785c70b86078c7ae8f591eb631d42ae40a7808202647a78e35001a3d7c01480ab1e6613847b08cfb0a2617bc7ad8e8903ae274c0bd8eb08083026407b8041014e077c1518be5013205dc70a8eab001a144c27785e911a2228c89d8acf1da10a8e08886ef0bd216d43438be502ee3b542bb8ed083bf029c020820d03bd09f600d8d57043109ee3c78e96840b1b0428941df813205dc0a68e151da600340ef82610c9d077e1598ed4814f010407b802903be04440538f7705b23a2c5f28b6b1d71077e02080991eea081413384e11eee15ec0cfc4990c4d010602082bd01ee010404c819f02ee077c17e80aa8083010413d827d013205dc1068eae84fb02640bb85e901ee2adc05582fd129e3b4213dc12b01ee026479a8e8b04f60bf40888eb91eee1b045cd404181ee0264020817704fa077c5f280f70132010413e82a305720af61308f02857328643608652854702640bb81df015638b47a08f0317d63cf4050846704b23522150c0e108a909f6377804181ee00a41cb8f35033e09f47b98233054201047bb82d9034209ec43882fd10463ae45ed8e8a854303dc08880aa84fb3cd413d805397c2014a13dc0ab1e69077e7578a191d55067e79a8a191e2903de04c819f01ee077c13d8a8f04c211b436084ef15ad09ee04c819f01ee08140efc12b0d82077c13d846d15d22b5c4898d8884f705dc27085b91da23ec45f282b31f5d077e2708f7705b217b47b785bf0c8a3dca07bc19f0132077c13d846d01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3d3a061c881115e3d5c6f18f4f049203247ad8ba11ebd01de60e83971eae01dc8a285fb189e00f41af40779eae220445785c51f823d7c0888ca119e20d4c14f405f8102007c061805f059e219c6f18f5b1e9e01dc7b0804d054e01fc7ac42cf910222bc124c2491bc5017e061801f0102219c02f82cf1eb50c263488bf8859f17ec2dd8bf9176601fc0aecf61054e3d6202fc05f0101030e00f80810186378c7ab888111a20b3c0ae84a109463d7c7ad8a451d610b3e44088af049301747a740c3803e3d5c040801f1bc6030c1248f5b148a1134678829f93e63ac2124c881115e23447af81759a72304c65e40c3910222bc433840905a2011c7af8eb1018616ec23981cd02220d7422f415b8b0e43f202fc1df0cea0e3a02ec409122d007e19d80130102007c02e83f905b212dc7f38ba904ba35dc74b405d85b2219c44084b710e222bc4688821175223dc12e8d7700ba3ea46fd805f1f32290c60e8499169a3dc202fcb9b01c63b3a02ec8670abd007e00f8e9d003e020402e810f0d2a372c0268e8a80bb01746e58e931d1605dc1da84c9139a398c3f2849909420b3c74d405d8bfa25746e58e931d320fdc214401f8102017400f805f02b63eb42fd850c82b73eb47d886c31c01017e433805f1f5a10147bb405f910222bc02f842f075e3eb47cf85fb007a34e47d9405f90ce21c441e87331f61007e0ef83af071e1264204886710e2007c2178e01076a3dda00fc01f1f610176040886710e220f402e805f02b617f4286410f8d2a30ba02fc08110ce21c441e87330102219c02e81750bfa043c02f41758bfa219c438883d12ba056e39985fd10ce043c7d4405f9f523e644408f7102ee228c4578dfb1d9e05d4064846704923eaa02ec08103be0ebc1c7849908122204451886710e2007c18486d9053d007e26487f104662fd42b9825d02ca056c0e6805d08b6017c00f8ff91b990c260ef85fd0652311c184432983be0ebc44088af085e0fec180429f853e290c2338dfd02ea3dca184cf73076a37f2180cf9b05a23eba17ecf9f1f6244047d342e183c6059412e88670601049e204835c81530e3c7d54081810202a478d408181523c440208081005202a47928e71083a004c5cd84ef08d612dc23d8eaa810302a40408f2e815302a40938f528527030c149820a81d720847f380ea84931b1418440ef928a29e40778890824f02040548f891c86002c12485fb024d09267c185ef0407197472141c99c8606dc7c041058976207c28782a301c2274a054c10501523a22082c1c9020a080c054808105c2061c0078041000623447ad85fb03c6004c639916504922b5423382fd079a41944534249880205946bb81e306520922170c0a9011a061a124ce351a4e3d62101c0a913063d3a0e4c02901523d5a0c3c0411bc504160408f6101530204054810506fe3a741f3800f1d2e35dc202842b002609744118ad104620b64070857a830708cc74c410586fe3a7431e82030b7204140c3868717c21c345648acb19c212cc1d483c7168e0ebc0b2818304621ee432c8248820b0f9c2f782030b72003c74d855f020a12bc23781c915a205940c18e11107e179c1188467026a287c23b81af1d2a398c2fb849305c1080e1be820287cf00a4749437f93063a2a075d01701c502a6040898307ce03ac054800f00520dfc7cc85fb03c635dc200825d02ca119223dc8d110e22084071437f88f60dfc726447b89aa10121bfc00f06fd038e16c850f22de038c5d44405801e17ec087c1e31aee100412e810e8153010423d8029015237ec6fb85b90bf635dc6508013080a09741d584990af503ae04083e701d601e40148f9f001e394c1bfc06309aa000c25d84c7107a21c456b87ed0fc60dfa075c04101d5124e3bd8c110bae18ca23dc0411c010f9e0208983005202047b683e71bd2001c7bb8f711aee004c12e82d91b490f9e4c1804101020f9a23bc4a51589119626a830081d7003c07583e287cf37a400383f91eed038e1f380e288bf17bc7294457831200fc56e444d8d1e1a7a223c9271cde1cb221ec3af0e110c4e1f584628413018c3a5408181023d4c040898300523d5c2fe8c47008219dc10480030932228c1d583af1e223d7487f8f4e8413000c468815d88a23d742368f4e8103020478d8983005217f4792804109e210f40f18d770802097427782a9043221c41188ba9059606b4104815d03960c4c048846715ae3c5221ec4f109de23444518f291e2a2b3c79585070a063c9a20ec41d1bb1080e0148e991d162adc74940a9805237a46fb8ab71bf9020605489831c8602a44c180a9087a3dfc04085fd1be2080c4ae8f84810317f400584471f0a020401e8ec501323e1a223c00b0b2502a621e80a91c86392471d8ab70ebd04262c58499021102a621e80a9008217f42238de90406311c7b944478bfa111c7498ab7188e3a62223c5fd0016111c226806309aa12ec2648003107a21c43f687e508ae2b5c1bfc7150462119c048808f01ca02e4025837f0049115e6238f9a889b17f46238dfc888f2adc1018df6815302a47b584471efd02a67b58e8f015217f40058f7f089a3e143448acd20f911367c3823308da10ac3a388d1124e072408089471ac61aac2128b150eb21b5c39640a98bfa1134054444f87d61422054c68f00163b146f8893509aa080c0b284c7107a) (q (ReplayFast.packedGroup 6 0x1fc00f80e71f6603f4769830100f23eaa07ecfb3072e025425184d318ee3eac85e801301f22f22073c01f02ea039a015c08300fe003c00f80fd02ea04840b883011da605c40f18f8702c6004c14087d90f2a203c0fd82cb00563eba090c17502e23eca041c6d100fe003c00f8083072e04d40ba830109a6048209ac0830da201fc00780e70026128444d835e81cf01fc007801f0d2e17f400e82eb045a066c11881db01cd048616a801282031ae47d440818102007a041c07f001e007c07e81e30602004c0808ec5060205d40f186d102be058c3ec8c73050207ec1b785270106417463e812082031294599852081fb03f408040778a9e2ce46978cd90d7e01da080c07f003e104409a800f030503f607e807f001e007c63e8add050e04047624323850e239453640fd81fa007c09a81bd011b3b54767808d1b9903f607e835b00fe003c00f83e3064607d60fa8f888647129400783230026203c44d8fb086b703f458586ef00fd0d4e44d801281fb129403f801f001e020607e801c80ff01fc7b6807f1d160a4c040432b9aca004a040c07f0d82020403f832b0206198c7ba43319ee231dc7bb432b803e05d400f82eb14b60d6c1c78f7080ff01fc501833a8583000c4578d131f31088e1758a5b1d963e641a98f9c80ff088c160801f02ea0bf403f839a85fb000c7cf840b1f2d0b0611182c1003e09340c442c184460f1a112c2870a3a0b041054223803e1044040801f044617ec0f18867107a26cc6bb8401044a059436d42d58942078c85e86630fb6143c2018ed5083603d4883832a84470b5400f822303050b5604085bb03b1020604082fd05a90cae5dd8b0085fb260c360808181020bf474742238bfa1a5c198822285fb02041bf42e182ea007a13bc0db07c5088e4ae807681030b840408f7e824309dc11184f88103048400f817105c20484040801f05fa0c061438d7685fb0c647c389ed1d890b860908081003e05c40f185fb080235dc536801304ba1f6433385d913060eac24c85211d710a4e208801e824304847bf812101023e2467781f58bde3e0a090c08113063db47bb81211ee106261b683e283073eac1fc8fb28103007c0408175a11a17e40f182eb0802117431f41358c8609342fe8c3900ed0206040801f1eda0e9c75c86431eea0074080c4a501fb16040094081803e03f400f86970662104403bc69705d617f400e8cd90502452c1888d2e803f007c788801f1ce2020400f80af00ee040405781e302be442c0b28dd91c420ed4104410187be079a03bc01f1e2a280c00f8077083a020400f886710e20404797410f9e5e17b47934077821e01dc00f841c80ef020400f80771e5e38846ec89a910e20406040801f015e35dc009825d170101de26484b71f9a405c00f8f25010202bc22681751e59011e251916e803f007c1fb86c0803f011c744804700ee007c08085f721de060c06d86491d3104060408047003e1874444401f803e0f7c0408889008e01dc4ab827a80ef011c744808105c2011c03b80db19de3a4a06dce9d0bde3a5a061c3eb009d01de03b8047003e3a4c061850704f633ba061c5fd01862b742db825d1d3208cc2368747088d030e74c81011d2901de02383f71d15011e03b81f5003e011c7868188808f030c03b804703ea255c1be86ee8187011c1fb8f4e80ef01dc02381f50102007c0098f57096e208400188d110ce20f42f9840103c6059409a857280ef011c040801f00262b7412e84c9100e220445780c3078601da061cf5b1eae0b447af4047879a011c0fa808107ee007c4338871107a030c06d8be10e660c0206dc5f710ce21c441e844b0bfe442c4ab850d0e66073417e8fa91f5e017c1b840c39ee20e3c24c84c9100e219c438883d0bee0f8c2f78f770186004c75c80db1eea42cc14940c398f2145c563404781020b8419581f5003e011c040409989461284769404790ce20f4438873301862f8437780470a0e0db2023c003115e011c7d58d3901320ebc1b58ece808f000c4578409008e0b443d88ed3075e0daa061c0c306033ea403c83831f61030e02f8003115e030c1808fc11f6d0cae0fa808107ee0cac2fb90b3000622bc7b68f7105a23dd2195c867107a21c4149c7331ee506263b0818915ba115c373811283eb07d47ac81f50102219c41e8cb11eb610040b2832a83eb07d404083f705260b841fd8fa110ce21c441e838f0932290c3998fa287f70b844338cb1010a3932149cf6f05c213bc3818f7083eb0204149886703ea3d621efc189080107d60408cb103ea3d6a149c08105260b841e342b995523dba149c08107ee007c170886707c60ae400188af002605dc1ef80c705260e4421e8d3887bf3a046588ece85733dbc6588f7083b3000c15c4135846204d40d781ad0596076467d83de83eb10040b28f571eb238d415481f48307060c21543f79406007a1f3c4011f2e326472443cd85c202021e3c43707c50b866bb84010bf60b821e0cf590bd63d6a1becf5b0bde3d8215cc8af05710c5e7b485ed1ecd05e633c85f31a4618cc6c28d7f062e05e21afc38f1f590d4e253838e865312847e083c11a710b3e22f8e4c853f381c2f68e0484931c9c6c740c389923f341808fb880bf10247d4401f803e340402f40779eae354c758405f8026017c00f8e8880bf007c040805f00ee030c3458de3009a) (ReplayFast.packedGroup 6 0x44a036c4c90cf21ec41d78c2d1b46073437187fe80cf005c792403b842a02bc34d89b28033005c01d80191e4a3c54795846d021e051442f4019803202bc2fd8f1100a31a4c5fc403b803202bc2fd8f110b6e410200cc019002e00ec796810f08e63c9480d8f2b0942251c78a403b802e3c947968019015e0e5c79584a11e2a353c0ac83af1bb20d342c68b8700cd00de3698a4106e9006600b8f251e5e3cb400c810f0655006679680af07720ebc1ec8d39083a3f345b1401780ee02bc00b801f0bf6006401b83091e0600ec34a869f015d00ee0288f2c806f005c2e08bf1003e02bc00b85c1071200647818f2f1e5a121401d83af042a004c07683650565006605785fb002e3c4434c8bf8802f00a478d8037015e005c00f806d1e06004c360847509923f0c00c849909861d4c327406d815e1e5c23a8f1105d61694224401986960d2412e85cb088a3ef200bcf150032007c01b806d1e4e3cb403f83b51bb21b047818267015e17e4264873b002e3f0c11881ef0c9d01fe6eb8e2080333c5401b801f0d2a02bc2fc807f1e4e3c44056801905d619846238bb3056e0fc40f88bbd1c421e6c3aa817307d614546158241024a020445e840d1bb102067a680c71a0e206203fc03700db1a540364037806e043c00f82051e0500de01b869100d900de796802b006e3cbc3608616806f00dc788406d8ec202ba00bc267094e005a028cf2f04ce09b47934037815e1a6401b8761021d00de01580ad1e2a1a641d6846f100e3cb40098dd90e2e3aac5f686c104ba0bc414280d280573c0c00fc037003e00ac208806c805700ac014805100f302bc78d4051803e05c403f4037806e00ac7928051005601de0148f1a80a300ac0578293003e01fc0158f25006f007c208844b003e00dc0ba802b00a239dc22580371cda399403b8e5d094a39e48b788d11226382203bc301003d01460158f2d089600dc015801f00ee00ac0098051028a00dc25280f508aa23244038937014901b60158e7100563c9401b802b003e01b403bc3011d5501b601b801f0b762d044c1802b012a046c2698013028a03e407a90bd167501461708037805639c401580af00f200ac792802b1e52007c036802b064600dc03b8051028a03e40098f2d02163aac07a89ed16861e24308407980563c6a036c02b1e4a007c0de802b006e007c03b814509e23aac4f68f2c806f00ac05789831e3500ae00f802b084e00ac03c806d003e020401b807f04ed00de0ba8036810301b4219407980f201b4015801f070a398a03cc01f00561b3400f802b00f201fe0ba808080f30254036801f005601fc13d8e9b1d2a3a5c09084a71d3a1e24292847904ba411c0df82cb00f21cac3ad8e9880ff00a47474079805201e2036c01f00da05c400f802b00da01fc040cc5b0d3200a40f185fb010603ec0408d8c810700a420f8c8d07490206473808280ff007c0ba806d803e00ac213806c80f330dc07d84de80db007c015806d00f2316c7674079803e00ac03c806d015a00dc040800f01262da424c87cf114a3fcc03f409397862222040c01f005601e403680ad006e1a640408385050e1c1c5b481bf1c3e126411283ff05ca1f3c0c288a509e23fcc100408197863ae4049860f0f9d01b6015801f084e00ac014821f010201e400f80ad0026039c0078037015212646c6841f0a0201b2073c0e702be12646c6841f0a0204d4036c06d01ea152c16581a921363ecc7d58409166e1c6459a415f815204d60058e5081cf17f400e82eb0336076c0d681c302423dd2040c079003e00ac34c80810026003c2538521071e013412e8add1bf5020603c84a701020cc4015801f010201b401480e7043e01e4056801301ea1b346448fa11f4e1e2459b408180f2007c01580810d823c0409040e7805601e4253801f0026039c1ed8e4c8243307430a40e780161ce47118520810714e428f8565068d01e600f802b00f205d401480831f121a6401480e7022a3e02073c5ed0ddd020e00f802b00f205d434c80291f123dac1cd8f810bda080a03fc00f0d320a1c3df82010a3a06fa03cc01f005601e40148f831f1217bc014820280f301e432180291f0d01e63688037a11a108401b402b80563a4c00f802b010601e40b88f9c80f300ac03f800f00f2039c1b6888881cf020c015801f0c863e72041c02b003e020c07383011d95039e0738079094e020c015807f001e078c17e87db08060efa073c01f02ea020e03c801f00fe00ac04180e706da3b2c7cc828708121b2456e8df681cf007c01580790da201fc0078222810700ac03c807f001e0b02040c4a7010101e600f802b00f210447ce407981061b44015807f003e01e47bf81e30bf635dc6398e4905021f6447081fb107a0dbc0bd83e680f3003c0c4402b80f200ac00f80e71d3a048473184111d36007c18080db0655048603c802b01ce3a7403f800f01fb004c28789f281cf00ac00f80e70c863a6a073c6d101cd01e603f801f005601e4041800f1d1e398c2d4828714da3a6c87381cd0d1a3a6423681e31d3a036c1448e96810701dc00f4079805601fc007801f1d1e104474d84a500ee3a7403c81e30bf610046bb8c730026059414087d922de07ec463836f1fe60b7c36d40799d3a129474b80db0a4a246412e8baf1d3101de2088697003a0bac0ba85fd00ed00ae149802b0106))) (q (ReplayFast.packedGroup 6 0xe62f680391c91015e4d985bb002e015c34d8089013205cc03683d91876119c09380bb1b461b8c5178403120a004c7588a130aad02ee09380bb0bda0a647ac8999032902ee24480bb11fa284c76883030d59049e7b08ed5025e3ec2036c9b30112026402b85bb024e01b40b141739366022404c805702b2049c0b9816382c617b47ac8fa306b237e20b9c159136616ec036c02b01e600dc03f87a100da28ba0b1c2571bc637f46fc81358ac2004a093cf611f620d64700409980ae3d4c7c28f8904660264762847d005a37c443483d9187623cc23386ab0d5a1c043ad8da31f0102667a98f8502b20d646f840899356122c2488a09208a131437283c50111015e2dd8f4b024e04d40b1809907b230ec085861d08ce0a644828057028b3ecc2f68fa480af2f3402b862a813304d42dd8f4b024e058c04c8145021601fc1294145853205142f68fa51bf21cdc0b5887682c7058c1ec8b57021605c67c085ed1f11058e2dd8f4b02c60e8c0bc826f1be1058e4c1833b02bf11ac7c082a71f1104d609385bb1e96056409a807f02be042c1d782a9098e1ec40ec88490fc63a6c6ff816b14ed057e03f815f0bda3e94250835282bf16ec0a2cfb31c02001c0ec413582b2260c6f88f891d1e05ac00385ed1f02390c0858063075e277a093c127026a16ec7a580bb1da60cac76a4135824e05642dd8f4b04ae04d408583af144e37fa09ac47f1fe611cc81881590b76051409a415987b219c4385830e828b36fc6fc8dff1bfa06dc69c892d04e504d67d38fb31ca600e450f8d391c0205941354127930611cc093810b07b210c4154412788fe3fcc4c185bb1e96049c0e48f811f0a09cc5a283e10ce237c2093c9830b763e447238039143e37d40b283d908e1048608f8f7e82373ec47b0802d1da9042e2e08a3f077103ee0b5823681e70fcc1e884e680db100c03640e78496039a041c00504f9008e2ff8023002e02a404140e7984e08b2041ce931d3a02bc04140bb88de02ec24440839d32020c74440bba02e3f3474240b3909221c46794023802e17fc0548023130602bc34d89b30bfe2c2c05980fb01ce3ebc7c280bb1eb9039e2e480e7095e3eac1218f5a81673ecc7cf8f8901763d82057c5c9171a01ac033824b019613e411d90a709fa06d2011c017004617b44c180b3015e03ca07dcf9901ce3e6a079c06b1c9237dc0028512815f005c2ff80a9015e005c03580f31f523e146fe8e4f03a6049a079c0e7054e37ec7c189a91c9902be2e48b8d02de019c2fd81250026143c16c80af03820dbc3d1866d0cce10ec20c84dd036a0e542ec8467183e0522076c005190502ce2f680b281cf1724275837b11fa05940a48147046206bc13c40b382de01ac71a8f531bc6001431140af8bf617240a58147035a08c416582ed20661e8c23386670bb20e4a011c16f0bfe260c7c480af1ec23e7c03585c91c02394c2d5800504fa3f3425b854d202e0a640118be2815f260c7c480af00d63802057c4731352394a035c671065a349403540a9892a10bc60b842d04b2176c0fe821a814b00a43354093800a082203fc33b083901de301860a80e31a4c2a340678322141202dc00f061500662fd868b10f1005e73880171e4a007c00c8f0280571704015401980323c6c0338b3d00b5019e02d807100fe019c03b8071076d01fe5d7825d14c601fc308855304b501fe25a8f2880ef3c540208a2480e3016c65c805b00ce1b042fd80711e2201dc56a8f2c80ef185c79740718636043c1f1406787de016e00c8f1b13063cac78a86c1101d00ae1fa84910729009e1f086548033005c792801f1e0600640138cb9015d009e013802b015e3cbc78a8f2d0942004c8b7889b11923f342f3839f06520e040878534807711cc818839f070214d2015c019174202ba013c019015e009c4d9868d1e21009e00c80271e5e3cb4250826700fd009e2e28ca1015d006600b8f25003e3c0c00c80271e563c54236803b1e2200ac59c403b9e563c542368ce90e2602bc31e803b1e5a12841338829197a428454088c9080e3f0c2f38da11f7a1b840e7832080773cac78a846d015e11d4015ca9f11b23882013c0171e4a00ac00c8027015e103c7884027804e006405785f90b7642040ec8f2c804f107401380190e2602bc31e8ced19d200ec2ff85c111da11d479682670e6e212443881551f7a2ea47dd81d1039e01c201dc01919d233b410a80af0bf21c4c31e803b04ca128c02c884910e224c40aa8fbd17523eec0e681d1039e0b2c0098071035a03d44ad823903aa1e4c3708f2c80b3128c818880d203624544748d5308a20d5422a403b803e193c063836314ca0b142aa84910ce20f6438583fc804f107400c8473095e11bc40687d700ee0854057801f0c9e031c1b18a6502ca36843098f2c8047126412e84c70fc612ec82c806300460e640138025029e02e405980588047097400284c70fc6018c1ae805b029e03cc6cc80228033005c00c8f251e563cbc78a846d015e1b0471088d908d60f8c0018f27124a2344451901f21fa1c6c1d782130d4d006600c80671e563cbc01d8f2701071f2c0094077824609944a98d3e8077007c781801900ce02bc00b803b0742170403b407f8af6004a03bc077083a0f4c1ec8c3b0da60c3c23387a11d56252c517407790ce21240368403145e0efc37181cd1abe) (q (ReplayFast.packedGroup 6 0x6340c982590d12019c2de8b830e1a022424683490d8e1e5c1b786f9052214448d684e281131a245c1870d091a1b1c1b7879916a61be4266838c806f003413e402b8a6e3ae2011c02309c200ac5f885c9002d00ae01184e1002e008c04480370056260c7a940899306022204cca3706723d32046c4af0a6e090c76440898112008c2e4802b00ce2e3401c836f00d60ba40468f0501ae114c1188165039a054c4238fe71ac23e1a046c097084a023204bc2e90bfa1e740f2866700a219f420c858b0ac644da046c5c90d460c9c0be8e448107099c041408980461724088408784e2051a036c165012501661cf8ba50932100c2ba40378d2e039a015c02309c2005c2fe802b0d1210bc2e98c168057008c27080170b9244f4033802b0b3a0f4438881b508821772015c02309c2005c2e48b8d00ce00ac0da893b08ce12443698c6d09c2005c2e4803906de1e7c89e84fb05d217f489b85010952159c01b81470bbe356c028c1250cd900de1d781650bb219940288037109101460aa815304ba07341a14037a062406c5d2901f1d2610247cc402b8046138400b85c9171a019c057803906de0ba489e806b072e00dc1d7889707aa13ec028802b01ae114c0788b6702ca073419e833702a60de405b4051971a019c01c836f05d217f48ce83fd0f8615243a8879d067e1a140d685df0f5a024201bc02309c2005c2e48b8d00ce02bc01c836f05d244f41cb888f09161244369871107fa1e7c6d18f0501aa114c10f808702ca0734647833d02a6134c42485752036140401b8f5715ca3ac201bc38b117d00b608383428047008c242802d111e3f8c21f80370846307402880590b920ff42a48091046210e424c8b8d00ce0ebc183802900da11bc2578fcd073e01fe6f88f531c860014277406d875e0f8430e8b0b024a46a42ec8147035e01b41cf817080db22ac7f388a50fd6004c147848f1bc6068470040518b9208f201bc023017e00b601183ed004600a400b85bb1bca121461d8c1d005a18f407b85ef08de01fc08f8e890bde11bc08f8099025a3a6a016c02319360f44016802b006e00a400b84851876432c60e8051097a1acc4258565145e3ea407d8dfa80a3008c64d83d1005600dc2428c3b0b7630740468179033a01b2016c0170046121460e85bb1876379401680510bda005c24290cb1876326c01483e1075e11bc7e6805909320e7c6f88e8f012e390a02ccc9b07a2121486586e907f901467d98e011ec20ccc7d8402d802e3d647d18df906663e92011c02d00462fac0544047991a1bf2011c02d0b92011c01180d70bee3c140e3816513063614337867906da3e647bf864d1d25008e023802d0256008c7cb4047805a17245c68067015e00e41b7806b008e014406b802b0bee3c140e380f302ca08c44c18d85006e19bc2ec888f20de119c043869b0176016418c901f11923f0c04487df02aa3a1c1328e6081133bb47aa85571f25016602c80891d3902ee08386f28113004c2ab8e8880b3022402c8fad1d4e3802044c01300b2155c15180051bc5016672682cf0c990146023802d00d602bc09580231616392c7ac80ed1bf1011e01685c9171a019c057803906de01ac09580230bf626cc092869b01121e8c3ff86670cda392c33e8403083213742b481b512760ebc2ea84670dfa0a447c0852914e600146e7403983822e3a016c02d092a00e400b804706da095c61d8df6808f125461d83ef008e10bc1d78a630b8a1824028805900fd02666e580e91bfd01662f7828d1d3601646ff407f9be23a3c02cc16b06f5014605d8f88808f12541f78c3b1f06298c7ad842f075e37ec0b582370c123eaa016c0990072005c016836d1f323e7c23780471bee3a4c2dd8b570241011e0b5837b1d2500b603f80470082014408580590bde12247f3811b005a060474c411b9ea6451c09140599b16361c7b0811b1d3a3e24132805910e1042e093805180823ea47678f5b1f0608cc3948194808f042c093812f0bde31344798b57008e3e140288e8e808f011c24440518aa608a412e86bb1f0e01440eb8ce6825f3a745ab8f890e52312a093cbc31cc611bc2dd8b57023e3b12085cecf02162c2c2e08e4d00162d8c25b8fcd202e3a145ab8f8282170f8c0058e4c811b3ea47678dfb04223d6a03fc10b00fe0232023d017008e004a03fc07f0bde11bc12b89831f9a372c6f884091229042e6fd80071d9e3eb44c180fd1f05026601c801701320db47cc8e9303a615b40ac8df681f70d647ad40f79f5a3ec47b08e9d1c02074c3a440998072005c0ac80991bf604346e5846f0b76260c08f8df0813301fc0b5800704ae036c00982cf0546304c049407f9f5a3a7470081d302d6001c02bccdf02a500e600b89b300721254304868d1876015c7cf8f9d1eae37dc003861680af00e400b860913661a3424a8c3b085e0ebc4d5809901760f442dd80f7005600dc03f806d039a015c0ec8dfe81ef03dc6ff8df90bda289a07bc16b04ae17b47ac82371f4902ee7b08fb301f6380204ccdf11f0e03dc7a9405782d6001c0a88153046221241d9808e8073005c02b8f9f1f3600e41ec867102b20f8476580991f2e042c7248f570016162204cc6a504e500e600b80571f363e7c6fb816b000e00e47cb802b01e63a4c01b8e4900c601b40e68151193a08cc1d7810b1ead01b61df856f0ffd) (ReplayFast.packedGroup 6 0x20c42f8825203618e411882170541020e25783e310e6192c0d0863880a308d47bb403b80ae008c0a680a1049602940c58059007616c4116822b05ca01c4018829c8077028401d80a50496016402b8b8d0176052c0a480cb04760b940e381650172089c12e80d300a203c430080830531028601d80570142170c06882aa8143029407c80570076029402080d501e2028401b826501f60a62078ce5b0bda395206ac03b014a12bc14a803b0a6e03ec763805f1c2d029602b803b014a170c06880f6814b00ec02b80a5038e17dc5f5814b1b0a19e41b680f6814b00ec02b80a501a33e5c2f68f9e814b00ec07b40a19eca17b47b140519dfa17b477d403b8076014412580a10316016405285b1045a0b945ef40a5849601643578b8d0292032c11d80d1005e0292050c5bd0133092c5c6804701960222028c5bd0076010402b8023171a011c04c808904b2014405081c70bee035c6c290e10d3619e42ec82b5075502860f3846b07c6015c14c80d502b9026601d80570132071c2fb8beb01ae04cc6c290e10d36176407f4099807601040f3804707c62e3402b85e91616049482e812101321a6c0a282750235026607f84cb0f460a4437e85d50ccd00ee2de803a811b2c2c069403b8076092c02b8b8d0296052402381c1038e05941b780cb05ca089c12e808d02e2034a046c15501a621247e18299196e2d8a045c2d908d604144388b5a8113022411d40518b2e167407880f2808f09441628148807716f40238057171a022c05d80510292052c11d8165038e031c04c803b011a3d4a04cc61d0532035418b86fb0025014604580f904b2022c02b805102e20282028d12301762e3402885fb024a00ec02b809902373d642f68f608133015c04c829901ab09940bb80371c350266118808702ca04ec6ba8b50807711cc677800d196e00ec70a84990131014612c823100ae2c2c07d805081172e340238057011605240a5823b02ca071c05c81e701aa057c677811b03562f1a08dc27503560a7a06ac1c70d36417406a408b808e015c12c869b011616d206acb0b02c1022e2f48160808f16f4023405986c2033c11d40318b5e031c018808f01160afc276858d1fa23d32018c0c70b5e04fc0a080310a620c940d64047808e1d7402380bb00ae096407d8059033a0cb202cc23101aa016407cc1c70659016602c8b0b053205c43d1866d0946100c850846d1eba05dc77a405981f211bc7e680510f46199c3369107087610640c98571006a0ebc02c80a080a3048c08d8050824714dc1f1800d1c2901460288e1311c2249206ac5e90bf606940a3816501aa14dc08d40fb8326021a028c0fb1d69011e2de812300ae05240a58b8d038e05842f4823b058a2bcc58581250f4601443338b870876175c83284190522011a091c0570462094412a81270b5e170c0a08161161605c409281ad0596079c091412782c2008c02b85e904a209540f38259046200e41b78127038e035c6c281650cf20df4076c4c9096e3f0c7f380ec824f079c2f48b0b02e204943d180510cce2e1c33e84190b1615c424b80f116ce0a441a182cb0247219c438821d02b9048609285fb05da0dbc088c1c10359042e23682a2820f00340048dbc81f73adc4a08eb281e7125c5b340a98cf23dc2041c00d0105022655984f880af16f4868805680eb1e74044405f801a188a02bc07500ae017c7ab405780ea015a04bc35707c5015e2de805f012e01040118357171a019c01c836f05d202a406b845302ca015a054c0670bfa2e3401c836f01520ba40798125035a06bc7ac8e89030e0c4c71a40f3878211cc020802306ae11aa04bc5bd00be008c5c6809701ae0b140b2803903260dbc1ab82e908a6015e0e6805681873d4c7448e351bc63a9c7ad4097971a019c01c836f227a025c1e0914708de3f347a98fc11ebd02a60118f4e810703d428c405f81f6020c02f8215008203cc0618f9d04ce02a2061c083020e042c31e80c2821725940418436820f020c02f8215008203dc07dc02301063db207bc0f307c5030e0618f9881e700340048dc081db054c2c7821c818716f423a40a98b7a086423584c704622124860814b02ca06bc0e38da11f4a030c728408b818e2804047808b0a8a3f2a041c05f004616f4130913d20fe020c0f384c7096e3f7c80b8acf1c9e02a47d740839c7637a40418f7481cf008c7b6404f801a013c26340d59c2a398c767800d0dd503067288dd71f4902fe063820b0a6102ee5c682dd22460dba05bc005000502a6133803681433e147c080a11c850226179875680bf008c2de80670bfa2e3402f81c701ae00e4196816506de42041748453039a054c42485cd0c5e11aa02fc5bd171a019c011805f182e0964044816515e602a404b8425015f03047c340a980ce16f45c6805f04b22bcc60b819302ca008c04486890b7a025c05b82671b42211c49780a9086e034a02fc5bd171a019c011913d00be16f401c836f012e10947b586a31f2a39147c780a11f19017e03385bd171a085401c836f227a008c0a68097043e02bc0c9808709a60a6c05d80bf04ce1a8c13d843709422cb45ca846d00bd02fe1c885371da502ee15c802a815f16f405780b70d4610dc1b38243115e032205bc62f1f3a0e4464140af857202bc13382b90d0102be3178c831ef502a61338b2d0942119c58c4089982e)))) (q (q (ReplayFast.packedGroup 6 0x105c2f480b8805f0334017834c807f02c405a8339007e065c14b40b98b6e2ce44ab867901960f7401780b9002900be01783ba802b229c0478197002902e624b85410171025e134809719c90226236808881a31a5415e8460819728546d1834d0326065c27b82208187093402040c198760f646d184f7069902f600680aa81731dd431840b38cbe35fc69140af899603fc1d7857f017202d201bc03709560902055c4e1002d0236095801f00ef3ccc034c08d130601dc0348383011a01dc0348be11e823cd47a280a708da08cc2ab801280d301a404680411bbe3cf465683e11cf614247164069811a01dc79a80690bfa311c79e80a71e8238b404e823308da195a034c0691e7902a62278e2c80d301a47a28e2d09b23d04565870d0b722b241d48ce109660ebc5a382311539029e0148f3a811b3cfc04680a7070601da053cf371e7a17ac444809f801638b2046c08d0bee01dc0518f4515aa3d0405e82d6811b01a403b809f014211cc244901b1e763d1400981f9011a0b6434191648143028400940a5983a3d02050cc1d0119027e03486ef1e6902367a28f3d0ac23d0203bc12b003e3ccc095801f00ee17a455680a3011a3cf47a1809f13063cd204fc0291e76311c7a0823308da16dc735811d169224940b283af0d790236095801f00ee028c5568f371e863cfc79e808d1d5e09a404b886b17ea022204bc4a71f9a179c3238434811b04ac00f8077155a3cf479f8f431e6e028c0468f3b094239ec716800b071d023628386951e820abc1198f351cf6003c0ef804d0ae60ebc0f68dde8113141c7a0407780ee04ac00f804104ae377a03bc12b003e01dc79c847310ce002c71740778256007c03b8f371e7e11cc8188e7b08120b443e78ba50cea3cea043ceaf1e763d04134808680ef04ac00f807707c5021e24384a715b5020e011800d01b101fe006801680f70efc1b9866880eb17cc055406f803642bc2b94067800e0d3c711801a80bf1ac432f403b8d2e00ea02cc6970bfa01641758b39045a08fc0a082fe80b309148d7405780620dba01dc2e7006100de1738283211500c62fc80748057143c00940158586044a006c015001a0d14125806f065e00ac0c5805917bd00ae00a800d068a092c037832f04ba0c1c2e185af0d32015c16f823b0576081c1b78089083e070414581ff0286239c0d381650cda0232006c5bd004600347a7802b001a00c402b802301f20142018c4af0a6e1f5c0118eb9002a015c01180870072059404f400d8b7a00c400a80291ea600c401b802b002a02ec02b85e902360df40e381e5230e114c19785311c6a00347448eb100261c747af40378062017c71a40318b7a00c401580150052015c01b80f902e100de0158031006e005401485371d8900de02b80150052021c01c8165015d00c62de802b01f600c407c85e9002a015c30e829904ca02cc8c38037101a051438b8e1a8063015c00a803b171a2fac2978030807703e423c88fb0a6e03ec02b803b035e0cb201dce151d9a0c0c5ae403986ee32cc261827f1fb100c62438c20805716f4023802b171a015c018837d0242049408d8453066a1ffa018c02b00463d3c0158057002a2e9c0148031038e17dc06b814b02ca361433c80c2806300a4257807f08e622846f18f5915fa38d2015c0470056015c5c6802300720dbc050807a8057015c00a8ba700ce00a40118039005617a40288031038e052c6c28679012e3daa015cb8d06de020c0118015006200ac34884c319660ddc148803a812f3ddc7b880e91ee901ee011865107c5019e5c680570046019c01c836f00f6025c050c5e901b6029430e4097802a00a404b85991b91025e01186510c4501ee0338b8d00ae005401c836f0052008c03d85e9012e02840b880a5838e19e4053835081430054014805703e9025e00a8b8d00ce17a40188097024a079c0508867109221c46a68dfe814300542f48031076a219c004884910e2100c6a683bf0181025e02b8b0b03ce071c06b814b02ca08c4076407b80f6020a004c0091361020e01184af0fae21cc6a6862f09dd01ee00a80290d22417403d84af020e13ba03dc3ad08de047c6fd403b83461bfa018c691165d005602b8023029a005403d85b1006200ec125822d0456062c02c82e500e20a7201dc02300ae00ec03d80150062170c0418f511efa3de475d85ed0a560b647714083804600ec7a7807b002a010401180570076171c01885c3012e01440818473203611542518f6a80f7005401d8057004602ec03d824b05ca052c0a48227038e059412e805101a501ee011803b1eda00ec0118f4f002a03e402b80230076014401d801500ae008c081847300f6217c80d80c708ce11540848a7880f7008c01540158076015c0118015049602642d885c3045a08ac17282df04ba08ec15d836f0382050c02885f4802b00ec02b8023002a170c0418f7d1bd638f403d8f78810700542e18057004600ec7a78051020612bc239808307c6217c412901b0462192c31c845505b2038204bcebd1d7e3a8c3e58ec2802b2e3402b80230076025c7a88e8d1efa37ac71e8ee300c6001416c84c90c0a1f94118823b029202e400a40978076008c7a780970bd2008c01d805700a2071c5f580d7029605941188d8501da192c2f780a8812f008c04b80230076015c0818057004612bc23983e30d02) (q (ReplayFast.packedGroup 6 0x12f42408080809f0b7c0f94045818e03bc0fb4039802a00cc79e800d002e00840118051001e00bc7d3802d002600ac08589f30cc63e8c14c8341028900b600a8021023600cc01080391e8a0054016403f810a0a3a01cc021002a00cc2f68f3d1bf2003400b803f00a2003c00982b305b20f2c0a28605053200e411881051f2d00fe00a80330bda008c79e402f802a00840b8802f008238042f68df8805f008400a8171006600bc2f68f3d007e008c028403f802a00cc2f68f3d001a00a47cb8017001e004c4078fa30d72093c1658104805f008400a80331e8a00b67d3802300fe01440428e52802b0054022804f005a004c00b80211c020cec0178de305b20acc25b86051bfe2b4c01f83cb142500fe70080eb0b4a37da017c015009e005c19d802d00261d840108e01008a1a643468df71bfa042c0118de8802b013c016803300a601f403085a500d21a2c017803f08b20052034c04f0ec200b2030c05300d202c4744807d011e018402780790026025c2d28086816301840348053009e01e40168013002e17a416c846b0c0a148c4388231046634d45d4825d01623b4456980868163280405f407d811e01840348053009e01e4009807d1d263a2458884b701d6398a03ec08f00c201a4029804f00f200b40098021004601f404b808715a602c41e582d914261812058cf571e9e042c7ae409785661c7475840879ebe0f2c769407d8046010403c801300fa119c1518f571eda13bc15988a31f3a2b4c043408f80c201a40298041009e01e4016801300423d4c1e582d905663b1425b86051f0e03ac01c8ad3152101e601186c080a7013c016808f00c2013c0168013002e01e404b8f7f1d26392400583cf07520eac73384030826105424c8ecb00a61344290845b0d26053c037409780f2013c016831b00d20184009850f00461b04058809702163e12058c50f0d823dac04bc19f13a501e6027802d00d20184009839700f2039c28780230d8216b44f9846700fa3ae2043c467002e42ec1f0863480fb031c4a28a790a92162c2cb8419010d01e603c804f002e003c03084c71fe600b401085e900fa14a4299840307c2021e1df819d1a4501f618d83af0b6e19e46d18f4b05f2196a034c061009e00b4009863d002e17fc0108e531b16361c2f888ed001601a47b0831b1f6201f47cf800311a2008c7bb880f128e11b40ad8f890936127c39283b107d223ba03ec021009e00b400b80131ca618f42ff88ed00d2023c7b040698016361c6c5846b107a212443880691f622b4c7d9873b0c323684169816680d3002c1198bf511ee04e412f8263059a06c41ce4061806600847a2804f002e00b401985e9002638b4005806100d201047998f3705b212dc302823104660afc0828f41010e2b4c7a14069806601a479b804f002e38b40058013005a01f479d808f8d321d8203ec50f03d6274c4f98f430932235c7574069809e005c0198e2d001600b40148f3b06363d045ab880f1e690186019804f005a069c03080691e6e023c858807c80d300cc0d3804f005a005c716800b004201a4047c079048e0492034c1a921623cec0fc86631e8501860278017006638b40058013005a17fc79982d90c0a08c41198079020a3d0457d81251e76121c3bd82f6809f003407c80459bbe00ce8a0801e80630854034402d804200c41be801f014600b406d8017002600cc2f78e4d0046002c7b880451786031c027836d0546119c236808f049e3ea2027c02100620df45858699022901162f78021161601141b6802903ea1c742d28faa808b008c7b8879505460b2c23681008067036c7d68e5303a6002c0198bc313f6116c31d8f8880673eb406d8033041a3e22019c743075e0f5c5fb806102ca285a018c01f0042028c01880230d8200b42f7802100260acc1e5808b1f562f0c01c836c8063007c01080a301b63eb40e9802d042a01040fa80230d8212d41c7815704ba126451b8bc2805b0434010c021016200cc05a802d001a38b40c780d71e6a0274128894d035e013a016c5c9224500860588033001a02e40228ddf0bd2003404b8e7b0182049405d80130f3a01640208f371e66008401883bd1e821a547a1866d0cce3cec201843b175a06cc20c825d005a3aba060c1c5065902ee1b781250221025e2e1845303ca02ea022c0330bd202e4058800d006a377c0e385c308a60b6c0a581cd03d208c419b833d067e0074020821f1e6e02fc01a8f3f1e6638b40098e7b1d5e102407a809708b6423c57b8f430fea01148d1882101bd02e601980ab03820cb405ac033016200346ef40b1a28200ca055c2e3148d01e61b480cf026d00ee39c8e2c806700cc00f8ddf09c23762019c01f006600ec061807909c216dc59c808c807702ac01acaad1e7900ce0588035136616ec61d867107b2313c347854107fa15e422185dd059200ca01ac5e9016200ec05a81a703ba1e5c347898b0e9e14f405c8c6305de420406083490b9e172c2e88035022e1992060c20f131502e62868ac116a502d63cb868f14aa19fc05a874f035a0c540e540b594aa19fc3cb866d02320b8c17482eb06de01043878419191a0d2201dc01f0076015e2f48c46807702c40558f031e8238b479a8f3d00761bc4799403b85d61a5c615822f007634bc11882b7153a015c0b6829c8163105c05a80c1016102d634487608163) (ReplayFast.packedGroup 6 0x400a800f000a007c7818f3b00521a6479b82af009a3cd2003c0150b6e000c59c800f00060014000801f1e06001c00b8eaf002a3d1405180091e6e3d2c18d8f431e82382c1d18f348013005c00080fd1d5d001600a800f0022170c04c40038012006c0008f031e66003c00080151c5a071c0018005006a04ca001c00f002e00047578e2d000a13247e68f3f0146004c0018f3502ee00340148f3700ba39ea001c0150002028c009800f0b8638b40028017098e1fac00188d108d621c40088f0518da08c466783e107ea2fc453c8e7b1e76119c03181290095006e00a801f038e170c039800f0296449400e82ad015635dc16780050596006a00ec073004a114c4e18cda803708c400f8073055a02ac6bb860506f9002600080170256007c757801b0256007c00080151e663cd4046800900ae3d04119805a8013003c003846b10e217a4095801f000200547a2805b04663d048778f3b1b5e002200dc00f0256007c0038001002e005400885c11e660234235883d10e2006c7a08233187e04e47a181af070605e200dc46b10e2000400a85e90a0e307401e8f451e7600267a1824913d90006011800f00fe05ac2708007002e002400e80011daa3b140148ecb0026022c00d880f1d6209745d78ed08003003c03f800702d601942f480130f8e05a400d8001096e21240d7882102a607340d682cb004e008455189d2804f009c7a980291ead009e03f800f069e08c4003816b0036097403386b71f390086009800f00fe05ac2708007005633c47d98b6100dd0076004800f00fe05ac2708007002e3dac75c80291c763a2c7b68103003616ac031809a8013003c03f816b000e005c0048eb900ca004c7458f4f0e3a01bc3498f748013003c1da807f02d6001c00487b70e9600040218e10801b3cec00684e11e49005e0078017004e00741378020803b005c01384e101b6005c01384e1005a0df40078011003a0034278800f02d61384009801d00de019c375868d06da3dc47d6810b1f5100b6270800f02d6004400e800d09e217a41ac801b04ce036c3758fa915aa3eaa013c07f002d008600b800d0066007400a800f002217a42db86791a4601d418f843f077e28546d181dd058e066200bc033002e028c01380211e05009e00a85e90b862fac0e3802c8043005c0198f45003a3cd4009800f002211a40138f3309de008426a84b711a23cdc438882101c6029a013c033002e007479a8013001e0044234802700423cda013cf4501460054014831b1e76042c7a0401780660054017801700620934799401780663c0c013800f00220074234801500423cdc01489651e76005c7a1402f802a00dc0198f330066003c008801d08d200bc01080151e6e13bc28380a7178a3d02010c033001e004400e8469012a38b46848d0d004239ea017c033004f3cd400ec0150b8200741fa83f3004e00bc011803b00723cea01dc023004e260c00a85c1001e00ec7168f37000a07641c18f428077005401385c10073007c023807310c602ac0f08452805f3b6c25880d0804f008c013402d971a02ca013c00f003a00cc71683e11cf6018c00284c708c61fac0d7804b004e03947f680911e7607e437b4027804e00cc05180150b8217a44d9805f0165009e01980a3002a17042f4830d0622197a012c1e308a5007600a85c1072a00740118467004e007c7818025001e001c79d81f90b59009e00e83050029009618e8014803b007400a8d23033a243200ec02308ce005400785e9004a007c781808d0c7e007434b82eb01ba08c426785070eb213547a089250d59009663680148043003c03183b50992000c3db80930f621f9445183e507d2101c012838709ca0ac40dc4017800622bc00a800f01923cdc0448ad6802b00848a080171c5a004c007802d00c6001400b80150042009c02c8f331e7a131c3f5802f035e181c02580e5006a421c04887051e6900d62f4823104a2095430281251a1500be00284c70fd611ac43884ef11a2018c231804907c20274017893b0462119c24281291e7500be1f0809d036a430c1d7806c805b005c73d91410041009e13d8027004200542f4802d086e1a54597402d805e00e40168035084900e60078005018900d600b80350f62273443f840909423b3c49a8390804f00bc01684250042003c1d783b5057206d417a8027018900be010801702fe00d2016c017006a008400a800f0bd200a421b827b121e0314555800500c6203c2d582b90fca04f2010c01f002e00b47998f3d006a3c0c00a80211e82313c79a8e7b0152003a016c00f003e005c79e8f03000e005431f823100750086007801f002e3c0c00382330075005e05e8015802e00540b880210236003c006810f02d6001c032801b0532097413380af02890086007800d021e05ac0118051002a05c430e8013004217b46938e528043003c006810f02d6001c0148fa71f2e042c037868d1f45005600a8017802e007c0bf84011615005e7a285ed1e79005630e800f00460144006810f02d6001c004c3b500121d2c02a89f6801f008400a8033001e17b47a2800d002e008c01f8050801f008400a80331e7a003430e8017005e37e40168b0b0bd2008c028800f00723e5c34c8013015a4174027804505321c740a282a5024a014c03d88bd00e206b2029c4030ce6239a022c04f0d32031c7a688b5008a))) (q (ReplayFast.packedGroup 3 0x3c0098e2d00d6377c4d480068007000c0208f371c5a002c002400f801e3cd2009c9831e6d004600084ae8007004479d8699000500460098f430896260c0084013800205bc781809f07c5000e00182af1e7900460008f3b07923cda006c00d1bbd003e71680010e99000e1f680031e8a3ccc0078f0300ee006409a8f40801f003c17d8f42801f3ccc0088f030b92003a008c0031e6617fc050400f814a00a479b80031e8a12140008c3120621d6c1c98395075e0f8413981af029608c41cf81bb0905000e716800300163c1c781400d800205f4716400980021bba003c00108e50016000888880070f8c000c0070006) (q (ReplayFast.packedGroup 1 0xc039825504a20dbc0f08011201e08c4098825d000a38d405b8de2800f007c00140018002020a002c0010905000e00680051e0600240018f34800b) (ReplayFast.packedGroup 0 0x10006001c59880070496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42180 : (runProg 6 (evenMask 217) (s42180,get4 s42180 0) p42180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h57 h69 h74 h85 h115 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s42180 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1229 96),Z4629,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1976 u70 70),Z5868,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2736,(R (R Z6862 u37 37) u101 101),Z2736,Z2736⟩⟩,⟨⟨(R Z405 u70 70),Z3575,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1397,Z5056,Z1397,Z1397⟩,⟨(R u74 Z2169 74),(R Z6132 u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u116 Z2878 116),(R Z7104 u71 71),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z743,Z3801,Z743,Z743⟩,⟨(R u32 Z1534 32),Z5229,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨Z1021,Z4023,Z1021,Z1021⟩,⟨Z1727,Z5603,Z1727,Z1727⟩,⟨(R u48 Z2465 48),(R (R Z6621 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3207,(R (R Z7771 u37 37) u101 101),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,⟨Z1281,Z4731,Z1281,Z1281⟩,⟨(R (R Z2029 u71 71) u101 101),Z5974,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2771,(R (R (R Z6951 u37 37) u70 70) u101 101),Z2771,Z2771⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3639,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨Z2203,(R Z6166 u71 71),Z2203,Z2203⟩,⟨Z2959,(R Z7157 u71 71),Z2959,Z2959⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3842,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z5265,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6444,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3119,Z7537,Z3119,Z3119⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4207,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5697,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2483 112),Z6684,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3254,(R (R Z7808 u37 37) u101 101),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z262,Z3498,Z262,Z262⟩,⟨(R u74 Z1336 74),Z4775,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2070 112),Z6026,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2795,(R Z7000 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R Z588 u10 10),Z3680,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5137,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,(R Z6294 u77 77),Z2230,Z2230⟩,⟨Z2991,Z7360,Z2991,Z2991⟩⟩,⟨⟨Z927,Z3864,Z927,Z927⟩,⟨(R u96 Z1608 96),Z5305,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R (R Z6539 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3144,(R (R Z7609 u37 37) u101 101),Z3144,Z3144⟩⟩,⟨⟨(R u85 Z1122 85),Z4349,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1845,Z5743,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R Z6724 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3317⟩⟩,⟨⟨⟨Z353,Z3538,Z353,Z353⟩,⟨Z1369,Z4900,Z1369,Z1369⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6074 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2828,(R Z7059 u71 71),Z2828,Z2828⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3735,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨(R u48 Z2253 48),Z6360,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7445 u37 37) u77 77) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3884,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5537,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z6588,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3167,(R (R Z7711 u37 37) u101 101),Z3167,Z3167⟩⟩,⟨⟨(R u85 Z1185 85),Z4503,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1924,Z5825,Z1924,Z1924⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6829,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3425,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1238 96),Z4673,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1996,Z5872,Z1996,Z1996⟩,⟨Z2748,(R (R Z6887 u70 70) u71 71),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z504 74),Z3591,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1401,Z5060,Z1401,Z1401⟩,⟨Z2176,(R (R (R Z6138 u37 37) u71 71) u101 101),Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R (R (R Z7120 u37 37) u71 71) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z3813,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1548 96),Z5242,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,(R (R Z6417 u37 37) u101 101),Z2307,Z2307⟩,⟨(R Z3077 u52 52),Z7498,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u116 Z1025 116),Z4043,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1737 u50 50),Z5658,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z6626 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3222,(R (R Z7775 u37 37) u101 101),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3454,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1302 u81 81),Z4740,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2039 48),Z5992,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2776,(R Z6958 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z545,Z3645,Z545,Z545⟩,⟨(R u32 Z1420 32),Z5097,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,Z6250,Z2212,Z2212⟩,⟨(R (R Z2968 u50 50) u57 57),Z7311,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3850,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1580 32),Z5271,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),Z6498,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3126 u57 57),(R (R Z7542 u37 37) u101 101),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z4229,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5703,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2500 49),Z6700,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3260,(R (R Z7812 u37 37) u101 101),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3505,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1340,Z4794,Z1340,Z1340⟩,⟨(R u112 Z2076 112),(R Z6040 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2803,(R (R (R Z7009 u37 37) u70 70) u101 101),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z594 74),Z3699,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1458 96),Z5141,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,(R Z6314 u77 77),Z2234,Z2234⟩,⟨Z2995,Z7368,Z2995,Z2995⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z3870,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1629 32),Z5362,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z6552,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3150,Z7626,Z3150,Z3150⟩⟩,⟨⟨(R u85 Z1130 85),Z4387,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u116 Z1850 116),Z5749,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2558 113),(R Z6739 u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3321⟩⟩,⟨⟨⟨Z359,Z3553,Z359,Z359⟩,⟨Z1376,Z4910,Z1376,Z1376⟩,⟨Z2138,(R Z6094 u70 70),Z2138,Z2138⟩,⟨(R Z2836 u115 115),(R (R (R (R Z7074 u37 37) u71 71) u77 77) u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z680,Z3759,Z680,Z680⟩,⟨(R u85 Z1507 85),Z5186,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2260 48),(R (R Z6369 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3031,(R Z7452 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z991,Z3981,Z991,Z991⟩,⟨(R u96 Z1652 96),Z5543,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z6600,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3180,Z7732,Z3180,Z3180⟩⟩,⟨⟨(R Z1199 u71 71),Z4519,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1942,Z5831,Z1942,Z1942⟩,⟨Z2681,(R (R Z6840 u37 37) u101 101),Z2681,Z2681⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨(R u96 Z1245 96),Z4693,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2002,Z5934,Z2002,Z2002⟩,⟨(R Z2756 u50 50),(R (R (R (R Z6893 u37 37) u70 70) u71 71) u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3616,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1405,Z5064,Z1405,Z1405⟩,⟨(R u74 Z2180 74),(R Z6144 u71 71),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u113 Z2933 113),(R Z7142 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z775 u71 71),Z3824,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1558 96),Z5257,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2316 u37 37),Z6422,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3101,(R (R Z7514 u37 37) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u116 Z1030 116),Z4101,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5678,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6640,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3234,Z7790,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3462,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1307,Z4752,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6002,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2781,(R Z6982 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3653,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,(R (R Z6264 u37 37) u101 101),Z2219,Z2219⟩,⟨Z2979,(R (R Z7345 u37 37) u101 101),Z2979,Z2979⟩⟩,⟨⟨Z904,Z3856,Z904,Z904⟩,⟨(R u96 Z1600 96),Z5287,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6508,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3131 u57 57),Z7562,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1107,Z4241,Z1107,Z1107⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R u113 Z2508 113),(R (R Z6713 u70 70) u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7816 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z308,Z3510,Z308,Z308⟩,⟨(R u74 Z1347 74),Z4854,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6050 u70 70),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2813 u51 51),(R (R (R Z7014 u37 37) u70 70) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u74 Z606 74),Z3706,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1476,Z5145,Z1476,Z1476⟩,⟨Z2238,(R (R (R Z6319 u37 37) u77 77) u101 101),Z2238,Z2238⟩,⟨Z2999,(R (R Z7374 u37 37) u101 101),Z2999,Z2999⟩⟩,⟨⟨(R Z958 u51 51),Z3875,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u32 Z1638 32),Z5453,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2403 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3154,Z7690,Z3154,Z3154⟩⟩,⟨⟨Z1165,Z4405,Z1165,Z1165⟩,⟨(R u116 Z1856 116),Z5788,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2669 116),(R Z6783 u77 77),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3325⟩⟩,⟨⟨⟨Z377,Z3560,Z377,Z377⟩,⟨Z1382,Z4931,Z1382,Z1382⟩,⟨(R Z2158 u10 10),(R Z6114 u71 71),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2843,(R (R (R Z7087 u37 37) u71 71) u101 101),Z2843,Z2843⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3763,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6374,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3038,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3038,Z3038⟩⟩,⟨⟨Z1010,Z3993,Z1010,Z1010⟩,⟨(R u96 Z1656 96),Z5563,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R (R Z6612 u37 37) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3189,(R (R Z7744 u37 37) u101 101),Z3189,Z3189⟩⟩,⟨⟨(R u32 Z1209 32),Z4587,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1948 u37 37),Z5837,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2705 u21 21) u37 37),(R (R Z6848 u37 37) u101 101),(R (R Z2705 u21 21) u37 37),(R (R Z2705 u21 21) u37 37)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨Z157,Z3437,Z157,Z157⟩,⟨(R Z1275 u9 9),Z4713,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z5954 u70 70),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2764,(R (R Z6936 u70 70) u77 77),Z2764,Z2764⟩⟩,⟨⟨Z519,Z3620,Z519,Z519⟩,⟨Z1409,Z5068,Z1409,Z1409⟩,⟨Z2189,(R Z6158 u71 71),Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R (R (R Z7149 u37 37) u71 71) u101 101),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3829,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1570,Z5261,Z1570,Z1570⟩,⟨(R Z2342 u101 101),Z6434,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3109,Z7530,Z3109,Z3109⟩⟩,⟨⟨Z1036,Z4169,Z1036,Z1036⟩,⟨Z1770,Z5686,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z6650,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3250,(R (R Z7799 u37 37) u101 101),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3491,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1330 u10 10),Z4768,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2061 112),Z6018,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2785,(R Z6992 u70 70),Z2785,Z2785⟩⟩,⟨⟨Z565,Z3672,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5122,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z6284,Z2226,Z2226⟩,⟨Z2987,(R (R Z7354 u37 37) u101 101),Z2987,Z2987⟩⟩,⟨⟨(R Z908 u50 50),Z3860,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1604 96),Z5293,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z6528,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3137,Z7603,Z3137,Z3137⟩⟩,⟨⟨Z1115,Z4251,Z1115,Z1115⟩,⟨Z1833,Z5730,Z1833,Z1833⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6720 u70 70),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7849,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3527,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u74 Z1353 74),Z4874,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2112,(R Z6066 u70 70),Z2112,Z2112⟩,⟨Z2821,(R Z7019 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z628,Z3716,Z628,Z628⟩,⟨Z1485,Z5160,Z1485,Z1485⟩,⟨(R u48 Z2243 48),(R Z6348 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3018,(R (R (R Z7403 u37 37) u77 77) u101 101),Z3018,Z3018⟩⟩,⟨⟨Z967,Z3879,Z967,Z967⟩,⟨(R u96 Z1644 96),Z5505,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z6574,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3158,(R (R Z7707 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R Z1172 u21 21),Z4471,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u116 Z1860 116),Z5813,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2673 116),(R (R Z6798 u37 37) u101 101),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3566,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1389,Z5001,Z1389,Z1389⟩,⟨Z2165,(R Z6120 u71 71),Z2165,Z2165⟩,⟨(R u116 Z2867 116),(R Z7094 u71 71),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z737,Z3769,Z737,Z737⟩,⟨(R u32 Z1530 32),Z5217,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6396,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3047 u115 115),(R (R (R Z7467 u37 37) u77 77) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z1016,Z4011,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2457 48),(R (R Z6617 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3201,Z7749,Z3201,Z3201⟩⟩,⟨⟨(R u32 Z1216 32),Z4615,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5859,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u113 Z2718 113),(R (R Z6858 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3399,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u96 Z1232 96),Z4633,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨Z2742,Z6864,Z2742,Z2742⟩⟩,⟨⟨(R u74 Z497 74),Z3577,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1398,Z5057,Z1398,Z1398⟩,⟨Z2170,(R Z6134 u71 71),Z2170,Z2170⟩,⟨(R u116 Z2885 116),(R Z7105 u71 71),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z747,Z3806,Z747,Z747⟩,⟨(R u32 Z1535 32),Z5230,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,Z6412,Z2301,Z2301⟩,⟨Z3055,(R (R Z7493 u37 37) u101 101),Z3055,Z3055⟩⟩,⟨⟨(R u116 Z1022 116),Z4029,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1733 u50 50),Z5624,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z6623 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3208,(R (R Z7772 u37 37) u101 101),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3447,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1284,Z4733,Z1284,Z1284⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨Z2773,(R Z6952 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3641,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R Z6168 u71 71),Z2204,Z2204⟩,⟨Z2962,(R Z7297 u77 77),Z2962,Z2962⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3847,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1577 32),Z5266,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6446,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3120,Z7538,Z3120,Z3120⟩⟩,⟨⟨(R u85 Z1077 85),Z4209,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1796,Z5700,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6686,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3255,(R (R Z7809 u37 37) u101 101),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z263,Z3500,Z263,Z263⟩,⟨Z1337,Z4778,Z1337,Z1337⟩,⟨(R u112 Z2071 112),Z6028,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2796,(R (R (R Z7001 u37 37) u70 70) u101 101),Z2796,Z2796⟩⟩,⟨⟨Z590,Z3684,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5138,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,(R Z6295 u77 77),Z2231,Z2231⟩,⟨Z2992,Z7361,Z2992,Z2992⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z3866,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1624,Z5306,Z1624,Z1624⟩,⟨(R u112 Z2386 112),(R (R Z6540 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3145,(R (R Z7610 u37 37) u101 101),Z3145,Z3145⟩⟩,⟨⟨(R u85 Z1125 85),Z4353,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1846,Z5744,Z1846,Z1846⟩,⟨(R u113 Z2555 113),(R Z6729 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3318⟩⟩,⟨⟨⟨Z354,Z3539,Z354,Z354⟩,⟨Z1371,Z4903,Z1371,Z1371⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6076 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2833,(R (R (R Z7060 u37 37) u71 71) u101 101),Z2833,Z2833⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3741,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u85 Z1501 85),Z5183,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2254 48),Z6362,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3026,(R Z7446 u77 77),Z3026,Z3026⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3885,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5538,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z6592,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3175,Z7713,Z3175,Z3175⟩⟩,⟨⟨(R u85 Z1187 85),Z4507,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1936,Z5827,Z1936,Z1936⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z6831 u37 37) u101 101),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1241 96),Z4683,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1997,(R Z5879 u70 70),Z1997,Z1997⟩,⟨Z2749,(R (R Z6888 u70 70) u71 71),Z2749,Z2749⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3613,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1402,Z5061,Z1402,Z1402⟩,⟨(R u74 Z2177 74),(R (R (R Z6139 u37 37) u71 71) u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u113 Z2927 113),(R (R (R Z7129 u37 37) u71 71) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z3820,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1549 96),Z5247,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2308,(R (R Z6418 u37 37) u101 101),Z2308,Z2308⟩,⟨(R Z3078 u52 52),Z7499,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z1027,Z4045,Z1027,Z1027⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R u112 Z2472 112),(R (R Z6627 u37 37) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3223,Z7779,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z184,Z3455,Z184,Z184⟩,⟨(R (R Z1304 u73 73) u81 81),Z4745,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2041 48),Z5994,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2777,(R Z6961 u70 70),Z2777,Z2777⟩⟩,⟨⟨Z548,Z3647,Z548,Z548⟩,⟨(R u32 Z1424 32),Z5100,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2214,Z6252,Z2214,Z2214⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7312 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z883,Z3852,Z883,Z883⟩,⟨(R u32 Z1581 32),Z5272,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),Z6500,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3127 u57 57),(R (R Z7543 u37 37) u101 101),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z4233,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5704,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2501 49),Z6704,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3261,(R (R Z7813 u37 37) u101 101),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3506,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u74 Z1341 74),Z4816,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2083,(R (R Z6042 u70 70) u77 77),Z2083,Z2083⟩,⟨Z2807,(R (R (R Z7011 u37 37) u70 70) u101 101),Z2807,Z2807⟩⟩,⟨⟨(R u74 Z595 74),Z3701,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1466,Z5142,Z1466,Z1466⟩,⟨Z2235,(R Z6316 u77 77),Z2235,Z2235⟩,⟨Z2996,(R (R Z7370 u37 37) u101 101),Z2996,Z2996⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z3872,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1632 32),Z5368,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z6560,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3151,Z7629,Z3151,Z3151⟩⟩,⟨⟨(R Z1147 u70 70),Z4389,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1851,Z5764,Z1851,Z1851⟩,⟨(R u116 Z2665 116),(R (R (R Z6740 u37 37) u71 71) u101 101),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3322⟩⟩,⟨⟨⟨Z360,Z3555,Z360,Z360⟩,⟨Z1378,Z4916,Z1378,Z1378⟩,⟨Z2141,(R Z6108 u71 71),Z2141,Z2141⟩,⟨(R Z2838 u115 115),(R Z7082 u71 71),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z694 u10 10),Z3760,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1510 85),Z5189,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2261 48),(R (R Z6370 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3032,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z992,Z3983,Z992,Z992⟩,⟨(R u96 Z1653 96),Z5558,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R Z6602 u37 37) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3181,(R (R Z7733 u37 37) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z1201,Z4533,Z1201,Z1201⟩,⟨Z1943,Z5833,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6841,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨Z152,Z3433,Z152,Z152⟩,⟨(R u96 Z1247 96),Z4697,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2009,Z5942,Z2009,Z2009⟩,⟨(R Z2759 u50 50),(R Z6921 u70 70),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3617,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1406,Z5065,Z1406,Z1406⟩,⟨(R u74 Z2181 74),(R Z6150 u71 71),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u113 Z2934 113),(R (R (R Z7145 u37 37) u71 71) u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z777,Z3826,Z777,Z777⟩,⟨(R u96 Z1559 96),Z5258,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2319 u37 37),Z6430,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩,⟨⟨(R u116 Z1031 116),Z4119,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5679,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),Z6644,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3235,Z7793,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3465,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1316,Z4757,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6004,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2782,(R Z6983 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R Z561 u73 73),Z3654,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1431 32),Z5111,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z6268,Z2223,Z2223⟩,⟨Z2982,Z7348,Z2982,Z2982⟩⟩,⟨⟨(R Z905 u50 50),Z3857,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1601 96),Z5288,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6516,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3132,(R (R Z7580 u37 37) u101 101),Z3132,Z3132⟩⟩,⟨⟨Z1112,Z4245,Z1112,Z1112⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u113 Z2515 113),(R (R Z6716 u70 70) u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7817 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z309,Z3512,Z309,Z309⟩,⟨(R u74 Z1349 74),Z4860,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6058 u70 70),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2815,(R (R (R Z7015 u37 37) u70 70) u101 101),Z2815,Z2815⟩⟩,⟨⟨Z616,Z3708,Z616,Z616⟩,⟨Z1478,Z5146,Z1478,Z1478⟩,⟨Z2239,(R (R (R Z6320 u37 37) u77 77) u101 101),Z2239,Z2239⟩,⟨Z3005,(R (R Z7375 u37 37) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z3876,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u32 Z1640 32),Z5459,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2404 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3155,(R (R Z7697 u37 37) u101 101),Z3155,Z3155⟩⟩,⟨⟨Z1167,Z4417,Z1167,Z1167⟩,⟨Z1857,Z5801,Z1857,Z1857⟩,⟨(R u116 Z2670 116),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3326⟩⟩,⟨⟨⟨Z378,Z3561,Z378,Z378⟩,⟨Z1383,Z4932,Z1383,Z1383⟩,⟨(R Z2159 u10 10),(R Z6116 u71 71),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2864,(R Z7088 u71 71),Z2864,Z2864⟩⟩,⟨⟨Z724,Z3764,Z724,Z724⟩,⟨(R u32 Z1521 32),Z5211,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z6376,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3041,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3041,Z3041⟩⟩,⟨⟨(R Z1011 u52 52),Z3995,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u96 Z1657 96),Z5564,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R (R Z6613 u37 37) u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3191,(R (R Z7745 u37 37) u101 101),Z3191,Z3191⟩⟩,⟨⟨(R u32 Z1210 32),Z4601,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1962,Z5849,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6854,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨Z158,Z3439,Z158,Z158⟩,⟨(R (R Z1278 u9 9) u57 57),Z4717,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z5956 u70 70),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2768,(R (R (R (R Z6938 u37 37) u70 70) u77 77) u101 101),Z2768,Z2768⟩⟩,⟨⟨Z522,Z3632,Z522,Z522⟩,⟨Z1410,Z5069,Z1410,Z1410⟩,⟨Z2191,(R Z6160 u71 71),Z2191,Z2191⟩,⟨Z2942,(R (R (R Z7150 u37 37) u71 71) u101 101),Z2942,Z2942⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3830,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z5262,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6438,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3113,(R (R Z7531 u37 37) u101 101),Z3113,Z3113⟩⟩,⟨⟨(R u85 Z1070 85),Z4171,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1786 u51 51),Z5687,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2480 112),Z6652,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3251,(R (R Z7800 u37 37) u101 101),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z258,Z3493,Z258,Z258⟩,⟨(R Z1331 u10 10),Z4769,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2064 112),Z6020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2786,(R (R (R Z6993 u37 37) u70 70) u101 101),Z2786,Z2786⟩⟩,⟨⟨Z573,Z3674,Z573,Z573⟩,⟨(R u96 Z1445 96),Z5127,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z6288,Z2227,Z2227⟩,⟨Z2988,Z7355,Z2988,Z2988⟩⟩,⟨⟨Z920,Z3861,Z920,Z920⟩,⟨(R u96 Z1605 96),Z5298,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6536,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3138,(R (R Z7605 u37 37) u101 101),Z3138,Z3138⟩⟩,⟨⟨(R Z1116 u21 21),Z4293,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1839 u52 52),Z5731,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6721 u70 70),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3528,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1355,Z4875,Z1355,Z1355⟩,⟨Z2115,(R Z6068 u70 70),Z2115,Z2115⟩,⟨Z2822,(R Z7021 u70 70),Z2822,Z2822⟩⟩,⟨⟨Z634,Z3719,Z634,Z634⟩,⟨(R Z1487 u21 21),Z5164,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2247 48),Z6349,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7410 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z3880,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1645 96),Z5508,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),Z6576,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3163,(R (R Z7708 u37 37) u101 101),Z3163,Z3163⟩⟩,⟨⟨(R u85 Z1175 85),Z4487,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 Z1863 116),Z5815,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2674 116),Z6804,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3568,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨(R u74 Z2166 74),(R Z6126 u71 71),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2869,(R (R (R Z7099 u37 37) u71 71) u101 101),Z2869,Z2869⟩⟩,⟨⟨Z738,Z3771,Z738,Z738⟩,⟨(R u32 Z1531 32),Z5224,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6398,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3049 u115 115),(R Z7469 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z1017,Z4015,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5583,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2458 48),(R (R Z6618 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3202,Z7752,Z3202,Z3202⟩⟩,⟨⟨(R u32 Z1218 32),Z4617,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5862,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z6859 u37 37) u101 101),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1235 96),Z4645,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1984,Z5870,Z1984,Z1984⟩,⟨Z2743,Z6876,Z2743,Z2743⟩⟩,⟨⟨(R u74 Z498 74),Z3579,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1399,Z5058,Z1399,Z1399⟩,⟨(R u74 Z2171 74),(R Z6136 u71 71),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2890,(R Z7106 u71 71),Z2890,Z2890⟩⟩,⟨⟨Z749,Z3808,Z749,Z749⟩,⟨(R u96 Z1546 96),Z5236,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2302,Z6414,Z2302,Z2302⟩,⟨Z3056,Z7496,Z3056,Z3056⟩⟩,⟨⟨Z1023,Z4031,Z1023,Z1023⟩,⟨(R Z1735 u50 50),Z5649,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2467 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3210,(R (R Z7773 u37 37) u101 101),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3449,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1293,Z4734,Z1293,Z1293⟩,⟨(R u48 Z2035 48),Z5986,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2774,(R Z6955 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3642,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5083,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2205,Z6239,Z2205,Z2205⟩,⟨Z2965,(R (R (R Z7299 u37 37) u77 77) u101 101),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3848,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1578 32),Z5267,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z6448,Z2348,Z2348⟩,⟨Z3121,(R (R Z7539 u37 37) u101 101),Z3121,Z3121⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z4211,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5701,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),Z6688,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3258,(R (R Z7810 u37 37) u101 101),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z264,Z3501,Z264,Z264⟩,⟨Z1338,Z4779,Z1338,Z1338⟩,⟨(R u112 Z2073 112),(R (R Z6030 u70 70) u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2797,(R Z7007 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R Z591 u10 10),Z3686,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5139,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R Z6298 u77 77),Z2232,Z2232⟩,⟨Z2993,(R (R Z7362 u37 37) u101 101),Z2993,Z2993⟩⟩,⟨⟨(R Z931 u81 81),Z3868,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u32 Z1627 32),Z5309,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),Z6542,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3146,(R (R Z7611 u37 37) u101 101),Z3146,Z3146⟩⟩,⟨⟨(R u85 Z1126 85),Z4361,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1847 116),Z5745,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2556 113),(R Z6730 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3319⟩⟩,⟨⟨⟨Z356,Z3540,Z356,Z356⟩,⟨Z1374,Z4904,Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6084 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2834 u115 115),(R (R Z7068 u71 71) u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z671,Z3756,Z671,Z671⟩,⟨(R u85 Z1503 85),Z5184,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2255 48),Z6366,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3028,(R Z7449 u77 77),Z3028,Z3028⟩⟩,⟨⟨Z989,Z3886,Z989,Z989⟩,⟨(R u96 Z1650 96),Z5540,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),Z6594,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3176,Z7717,Z3176,Z3176⟩⟩,⟨⟨(R u85 Z1189 85),Z4509,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1937,Z5828,Z1937,Z1937⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6834,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3428,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1242 96),Z4689,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1998 u37 37),(R Z5883 u71 71),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2750,(R (R Z6891 u70 70) u71 71),Z2750,Z2750⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3614,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1403,Z5062,Z1403,Z1403⟩,⟨(R u74 Z2178 74),(R (R (R Z6140 u37 37) u71 71) u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2928 113),(R Z7130 u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z773 u77 77),Z3821,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1556 96),Z5252,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,(R (R Z6419 u37 37) u101 101),Z2311,Z2311⟩,⟨(R u116 Z3080 116),Z7500,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u116 Z1028 116),Z4047,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨(R u112 Z2473 112),(R (R Z6628 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3228,Z7780,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z186,Z3456,Z186,Z186⟩,⟨(R (R Z1305 u73 73) u81 81),Z4746,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5996,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2778,(R (R (R Z6963 u37 37) u70 70) u101 101),Z2778,Z2778⟩⟩,⟨⟨Z557,Z3649,Z557,Z557⟩,⟨(R u32 Z1425 32),Z5103,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z6260,Z2217,Z2217⟩,⟨(R (R Z2971 u50 50) u57 57),Z7316,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z894,Z3854,Z894,Z894⟩,⟨(R u32 Z1582 32),Z5280,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R (R Z6502 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3128 u57 57),(R (R Z7544 u37 37) u101 101),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z4235,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5706,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6710,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3262,(R (R Z7814 u37 37) u101 101),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3508,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1342,Z4843,Z1342,Z1342⟩,⟨Z2084,(R Z6046 u70 70),Z2084,Z2084⟩,⟨(R Z2810 u51 51),(R (R (R Z7012 u37 37) u70 70) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z600,Z3703,Z600,Z600⟩,⟨Z1472,Z5143,Z1472,Z1472⟩,⟨Z2236,(R (R (R Z6317 u37 37) u77 77) u101 101),Z2236,Z2236⟩,⟨Z2997,(R (R Z7372 u37 37) u101 101),Z2997,Z2997⟩⟩,⟨⟨Z936,Z3873,Z936,Z936⟩,⟨(R u32 Z1633 32),Z5414,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,Z6564,Z2401,Z2401⟩,⟨Z3152,Z7632,Z3152,Z3152⟩⟩,⟨⟨Z1148,Z4397,Z1148,Z1148⟩,⟨(R u116 Z1852 116),Z5767,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2666 116),(R (R Z6771 u37 37) u101 101),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3323⟩⟩,⟨⟨⟨Z365,Z3557,Z365,Z365⟩,⟨Z1380,Z4921,Z1380,Z1380⟩,⟨Z2144,(R (R Z6110 u71 71) u77 77),Z2144,Z2144⟩,⟨(R Z2839 u115 115),(R Z7085 u71 71),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z697 u10 10),Z3761,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1515 u77 77),Z5192,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2269 112),(R (R Z6371 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3035,(R Z7457 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z995,Z3987,Z995,Z995⟩,⟨(R u96 Z1654 96),Z5560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R (R Z6604 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3182,(R (R Z7741 u37 37) u101 101),Z3182,Z3182⟩⟩,⟨⟨(R u32 Z1203 32),Z4535,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1944,Z5835,Z1944,Z1944⟩,⟨(R u49 Z2686 49),Z6846,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨Z154,Z3434,Z154,Z154⟩,⟨Z1254,Z4701,Z1254,Z1254⟩,⟨Z2020,Z5943,Z2020,Z2020⟩,⟨Z2762,(R (R (R Z6924 u37 37) u70 70) u101 101),Z2762,Z2762⟩⟩,⟨⟨Z512,Z3618,Z512,Z512⟩,⟨Z1407,Z5066,Z1407,Z1407⟩,⟨(R u74 Z2182 74),(R Z6152 u71 71),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u113 Z2936 113),(R (R (R Z7147 u37 37) u71 71) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3827,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5259,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,Z6432,Z2327,Z2327⟩,⟨Z3107,(R (R Z7523 u37 37) u101 101),Z3107,Z3107⟩⟩,⟨⟨(R u116 Z1034 116),Z4123,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5681,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z6646,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3236,Z7794,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3488,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1325,Z4763,Z1325,Z1325⟩,⟨(R u48 Z2050 48),Z6012,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2783,(R (R (R Z6984 u37 37) u70 70) u101 101),Z2783,Z2783⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3656,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,Z6274,Z2224,Z2224⟩,⟨Z2984,Z7350,Z2984,Z2984⟩⟩,⟨⟨(R Z906 u50 50),Z3858,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1602 96),Z5290,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z6524,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3133,(R (R Z7589 u37 37) u101 101),Z3133,Z3133⟩⟩,⟨⟨Z1113,Z4247,Z1113,Z1113⟩,⟨Z1822,Z5724,Z1822,Z1822⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6717 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7825,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z310,Z3514,Z310,Z310⟩,⟨(R u74 Z1350 74),Z4862,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6060 u70 70),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2816,(R Z7017 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z621,Z3710,Z621,Z621⟩,⟨Z1479,Z5147,Z1479,Z1479⟩,⟨Z2240,(R Z6332 u77 77),Z2240,Z2240⟩,⟨Z3006,(R (R Z7376 u37 37) u101 101),Z3006,Z3006⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z3877,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u32 Z1642 32),Z5480,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3156,Z7701,Z3156,Z3156⟩⟩,⟨⟨(R Z1169 u21 21),Z4423,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u116 Z1858 116),Z5806,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2671 116),Z6795,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3327⟩⟩,⟨⟨⟨Z379,Z3563,Z379,Z379⟩,⟨Z1386,Z4941,Z1386,Z1386⟩,⟨(R Z2162 u10 10),(R Z6118 u71 71),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2865 u52 52),(R Z7091 u71 71),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z735,Z3765,Z735,Z735⟩,⟨(R u32 Z1522 32),Z5213,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z6384,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3044,(R (R (R Z7465 u37 37) u77 77) u101 101),Z3044,Z3044⟩⟩,⟨⟨(R Z1014 u52 52),Z4003,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1658 96),Z5565,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2453,(R (R Z6614 u37 37) u101 101),Z2453,Z2453⟩,⟨Z3192,(R (R Z7746 u37 37) u101 101),Z3192,Z3192⟩⟩,⟨⟨(R u32 Z1212 32),Z4605,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1967,Z5852,Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z6855,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨Z159,Z3443,Z159,Z159⟩,⟨(R (R Z1279 u9 9) u57 57),Z4727,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2027 u71 71) u101 101),Z5966,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2769,(R Z6946 u70 70),Z2769,Z2769⟩⟩,⟨⟨Z531,Z3633,Z531,Z531⟩,⟨Z1411,Z5070,Z1411,Z1411⟩,⟨Z2198,(R Z6162 u71 71),Z2198,Z2198⟩,⟨Z2946,(R (R (R Z7151 u37 37) u71 71) u101 101),Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3831,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),Z5263,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2344 u77 77),Z6440,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3114,Z7532,Z3114,Z3114⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4181,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5692,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),Z6678,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3252,(R (R Z7801 u37 37) u101 101),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z259,Z3495,Z259,Z259⟩,⟨(R Z1333 u10 10),Z4773,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2065 112),Z6022,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2787,(R Z6994 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z574,Z3675,Z574,Z574⟩,⟨(R u96 Z1446 96),Z5132,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z6290,Z2228,Z2228⟩,⟨Z2989,Z7357,Z2989,Z2989⟩⟩,⟨⟨Z922,Z3862,Z922,Z922⟩,⟨(R u96 Z1606 96),Z5303,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R (R Z6537 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3139,(R (R Z7607 u37 37) u101 101),Z3139,Z3139⟩⟩,⟨⟨(R Z1117 u21 21),Z4307,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1843 u52 52),Z5733,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6722 u70 70),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3534,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1360,Z4879,Z1360,Z1360⟩,⟨(R Z2130 u97 97),(R (R (R Z6070 u37 37) u70 70) u101 101),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2823,(R Z7054 u71 71),Z2823,Z2823⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3724,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1488 u21 21),Z5167,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2248 48),Z6350,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7415 u37 37) u77 77) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z3881,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1646 96),Z5513,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z6582,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3164,(R (R Z7709 u37 37) u101 101),Z3164,Z3164⟩⟩,⟨⟨(R u85 Z1178 85),Z4493,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u116 Z1864 116),Z5816,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6808,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3572,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1394,Z5030,Z1394,Z1394⟩,⟨Z2167,(R Z6128 u71 71),Z2167,Z2167⟩,⟨(R u116 Z2872 116),(R Z7102 u71 71),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z739,Z3773,Z739,Z739⟩,⟨(R u32 Z1532 32),Z5225,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6400,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3050 u115 115),(R Z7473 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z1018,Z4017,Z1018,Z1018⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R (R Z6619 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3205,Z7753,Z3205,Z3205⟩⟩,⟨⟨(R u32 Z1219 32),Z4619,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5865,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z6860 u37 37) u101 101),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1236 96),Z4671,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1995,Z5871,Z1995,Z1995⟩,⟨Z2744,Z6883,Z2744,Z2744⟩⟩,⟨⟨(R u74 Z501 74),Z3589,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1400,Z5059,Z1400,Z1400⟩,⟨(R u74 Z2172 74),(R (R (R Z6137 u37 37) u71 71) u101 101),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2921 113),(R Z7119 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z769,Z3810,Z769,Z769⟩,⟨(R u96 Z1547 96),Z5239,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2305,Z6416,Z2305,Z2305⟩,⟨Z3075,Z7497,Z3075,Z3075⟩⟩,⟨⟨(R u116 Z1024 116),Z4041,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1736 u50 50),Z5652,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2468 48),(R (R Z6625 u37 37) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3211,(R (R Z7774 u37 37) u101 101),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3452,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4735,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z5990,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2775,(R Z6957 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z544,Z3644,Z544,Z544⟩,⟨(R u32 Z1419 32),Z5091,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨(R (R Z2967 u50 50) u57 57),Z7307,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3849,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1579 32),Z5269,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6496,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3125,(R (R Z7541 u37 37) u101 101),Z3125,Z3125⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4221,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5702,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),Z6696,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3259,(R (R Z7811 u37 37) u101 101),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z267,Z3503,Z267,Z267⟩,⟨(R u74 Z1339 74),Z4788,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2074 112),(R (R Z6032 u70 70) u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2801,(R Z7008 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z593 74),Z3697,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1457 96),Z5140,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,(R Z6308 u77 77),Z2233,Z2233⟩,⟨Z2994,Z7363,Z2994,Z2994⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z3869,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1628 32),Z5312,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z6544,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3147,Z7623,Z3147,Z3147⟩⟩,⟨⟨(R u85 Z1128 85),Z4367,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1848,Z5746,Z1848,Z1848⟩,⟨(R u113 Z2557 113),(R Z6738 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3320⟩⟩,⟨⟨⟨Z357,Z3542,Z357,Z357⟩,⟨Z1375,Z4905,Z1375,Z1375⟩,⟨Z2136,(R Z6092 u70 70),Z2136,Z2136⟩,⟨(R Z2835 u115 115),(R (R Z7069 u71 71) u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z679,Z3758,Z679,Z679⟩,⟨Z1505,Z5185,Z1505,Z1505⟩,⟨(R u48 Z2259 48),Z6368,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3029,(R Z7451 u77 77),Z3029,Z3029⟩⟩,⟨⟨Z990,Z3975,Z990,Z990⟩,⟨(R u96 Z1651 96),Z5541,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z6596,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3179,Z7725,Z3179,Z3179⟩⟩,⟨⟨Z1192,Z4511,Z1192,Z1192⟩,⟨Z1941,Z5830,Z1941,Z1941⟩,⟨(R u116 Z2680 116),Z6838,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3430,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1244 96),Z4691,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2001 u37 37),Z5926,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2754,(R (R Z6892 u70 70) u71 71),Z2754,Z2754⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3615,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1404,Z5063,Z1404,Z1404⟩,⟨Z2179,(R Z6142 u71 71),Z2179,Z2179⟩,⟨(R u113 Z2930 113),(R (R (R Z7137 u37 37) u71 71) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z3823,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1557 96),Z5253,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,(R (R Z6420 u37 37) u101 101),Z2314,Z2314⟩,⟨(R u116 Z3087 116),Z7512,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z1029,Z4059,Z1029,Z1029⟩,⟨(R (R Z1760 u66 66) u97 97),Z5671,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),Z6636,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3233,Z7789,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z187,Z3460,Z187,Z187⟩,⟨(R (R Z1306 u73 73) u81 81),Z4751,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),(R (R Z5998 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2780,(R Z6969 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3651,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5104,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R (R Z6262 u37 37) u101 101),Z2218,Z2218⟩,⟨Z2978,(R (R Z7324 u37 37) u101 101),Z2978,Z2978⟩⟩,⟨⟨Z897,Z3855,Z897,Z897⟩,⟨(R u96 Z1599 96),Z5286,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R (R Z6504 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3130 u57 57),(R (R Z7545 u37 37) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1095,Z4237,Z1095,Z1095⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z6712,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3264,(R (R Z7815 u37 37) u101 101),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3509,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u74 Z1343 74),Z4848,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2105 u9 9),(R Z6048 u70 70),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2812 u51 51),(R (R (R Z7013 u37 37) u70 70) u101 101),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u74 Z605 74),Z3704,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1473,Z5144,Z1473,Z1473⟩,⟨Z2237,(R (R (R Z6318 u37 37) u77 77) u101 101),Z2237,Z2237⟩,⟨Z2998,(R (R Z7373 u37 37) u101 101),Z2998,Z2998⟩⟩,⟨⟨Z941,Z3874,Z941,Z941⟩,⟨(R u32 Z1636 32),Z5417,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6566,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3153,(R (R Z7689 u37 37) u101 101),Z3153,Z3153⟩⟩,⟨⟨Z1154,Z4401,Z1154,Z1154⟩,⟨(R u116 Z1854 116),Z5785,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2668 116),Z6774,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3324⟩⟩,⟨⟨⟨Z372,Z3559,Z372,Z372⟩,⟨Z1381,Z4926,Z1381,Z1381⟩,⟨Z2150,(R (R Z6112 u71 71) u77 77),Z2150,Z2150⟩,⟨Z2840,(R Z7086 u71 71),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z716 74),Z3762,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1519,Z5197,Z1519,Z1519⟩,⟨(R u112 Z2273 112),(R (R Z6372 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3037,(R (R (R Z7461 u37 37) u77 77) u101 101),Z3037,Z3037⟩⟩,⟨⟨Z997,Z3991,Z997,Z997⟩,⟨(R u96 Z1655 96),Z5561,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R (R Z6610 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3184,(R (R Z7743 u37 37) u101 101),Z3184,Z3184⟩⟩,⟨⟨(R u32 Z1206 32),Z4583,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1945 u37 37),Z5836,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u49 Z2692 49),Z6847,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨Z156,Z3436,Z156,Z156⟩,⟨Z1255,Z4705,Z1255,Z1255⟩,⟨(R Z2024 u101 101),Z5951,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2763,(R Z6925 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z518,Z3619,Z518,Z518⟩,⟨Z1408,Z5067,Z1408,Z1408⟩,⟨Z2183,(R Z6156 u71 71),Z2183,Z2183⟩,⟨(R u113 Z2937 113),(R (R (R Z7148 u37 37) u71 71) u101 101),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3828,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5260,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,Z6433,Z2333,Z2333⟩,⟨Z3108,Z7527,Z3108,Z3108⟩⟩,⟨⟨(R u116 Z1035 116),Z4147,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1765,Z5684,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z6648,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3248,(R (R Z7798 u37 37) u101 101),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3489,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1328 u10 10),Z4767,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2058 112),Z6014,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2784,(R Z6985 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3658,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5116,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z6282,Z2225,Z2225⟩,⟨Z2985,Z7352,Z2985,Z2985⟩⟩,⟨⟨(R Z907 u50 50),Z3859,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1603 96),Z5291,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z6526,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3134,(R (R Z7597 u37 37) u101 101),Z3134,Z3134⟩⟩,⟨⟨Z1114,Z4249,Z1114,Z1114⟩,⟨Z1831,Z5727,Z1831,Z1831⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z6718 u70 70),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7827,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z320,Z3515,Z320,Z320⟩,⟨(R u74 Z1352 74),Z4863,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2110,(R Z6064 u70 70),Z2110,Z2110⟩,⟨Z2817,(R Z7018 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z622,Z3715,Z622,Z622⟩,⟨Z1482,Z5152,Z1482,Z1482⟩,⟨Z2241,(R Z6340 u77 77),Z2241,Z2241⟩,⟨Z3009,(R Z7398 u77 77),Z3009,Z3009⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z3878,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1643 96),Z5501,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3157,(R (R Z7705 u37 37) u101 101),Z3157,Z3157⟩⟩,⟨⟨(R Z1170 u21 21),Z4449,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1859,Z5812,Z1859,Z1859⟩,⟨(R u116 Z2672 116),Z6796,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3328⟩⟩,⟨⟨⟨Z398,Z3564,Z398,Z398⟩,⟨Z1388,Z4947,Z1388,Z1388⟩,⟨Z2164,(R Z6119 u71 71),Z2164,Z2164⟩,⟨(R Z2866 u52 52),(R Z7093 u71 71),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z736,Z3767,Z736,Z736⟩,⟨(R u32 Z1523 32),Z5214,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6390,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3046 u115 115),(R (R (R Z7466 u37 37) u77 77) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z1015 u52 52),Z4007,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5577,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2456 48),(R (R Z6616 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3193,(R (R Z7747 u37 37) u101 101),Z3193,Z3193⟩⟩,⟨⟨(R u32 Z1215 32),Z4613,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1971 u101 101),Z5856,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z6856 u37 37) u101 101),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨Z160,Z3445,Z160,Z160⟩,⟨(R (R Z1280 u9 9) u57 57),Z4729,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2028 u71 71),Z5968,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2770,(R Z6949 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3637,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1412,Z5071,Z1412,Z1412⟩,⟨Z2200,(R Z6164 u71 71),Z2200,Z2200⟩,⟨Z2958,(R Z7153 u71 71),Z2958,Z2958⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3832,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),Z5264,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6442,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3115,Z7535,Z3115,Z3115⟩⟩,⟨⟨(R u85 Z1072 85),Z4197,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5693,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2482 112),Z6680,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3253,(R (R Z7802 u37 37) u101 101),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z261,Z3496,Z261,Z261⟩,⟨Z1335,Z4774,Z1335,Z1335⟩,⟨(R u112 Z2067 112),Z6024,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2789,(R Z6999 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R Z586 u10 10),Z3677,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1450 96),Z5133,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z6292,Z2229,Z2229⟩,⟨Z2990,Z7359,Z2990,Z2990⟩⟩,⟨⟨Z924,Z3863,Z924,Z924⟩,⟨(R u96 Z1607 96),Z5304,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R (R Z6538 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3140,(R (R Z7608 u37 37) u101 101),Z3140,Z3140⟩⟩,⟨⟨(R Z1119 u21 21),Z4333,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1844 u52 52),Z5738,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2553 113),(R (R (R Z6723 u37 37) u70 70) u101 101),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3536,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1362,Z4882,Z1362,Z1362⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6072 u37 37) u70 70) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2827,(R Z7055 u71 71),Z2827,Z2827⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3733,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),Z5173,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2249 48),Z6351,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7436 u37 37) u77 77) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3883,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1647 96),Z5531,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z6584,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3166,(R (R Z7710 u37 37) u101 101),Z3166,Z3166⟩⟩,⟨⟨Z1181,Z4499,Z1181,Z1181⟩,⟨Z1866,Z5824,Z1866,Z1866⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z6810 u37 37) u101 101),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3337⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3574,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1395,Z5053,Z1395,Z1395⟩,⟨Z2168,(R Z6130 u71 71),Z2168,Z2168⟩,⟨(R u116 Z2873 116),(R Z7103 u71 71),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z740,Z3774,Z740,Z740⟩,⟨(R u32 Z1533 32),Z5227,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6406,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3051 u115 115),Z7491,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u116 Z1019 116),Z4019,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1723,Z5597,Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3206,(R (R Z7769 u37 37) u101 101),Z3206,Z3206⟩⟩,⟨⟨(R u32 Z1221 32),Z4625,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5867,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2734,(R (R Z6861 u37 37) u101 101),Z2734,Z2734⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42180 ok42180)
