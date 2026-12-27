import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s39357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 747687708163620886) (lf 57349)) (node (lf 14832345229) (lf 981874339434151964) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 9298239960631389061144) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 909815644944941070) (lf 6376087631) (lf 6376087631))) (node (node (lf 79791760605869320014209028) (lf 3375401) (lf 14093533210) (lf 79791760605869320014209028)) (node (lf 11342749833) (lf 819750800632234030) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082829) (lf 7895963155152276619294) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081639) (lf 15973228654) (lf 16712081639) (lf 16712081639))) (node (node (lf 81605370723245044590043142) (lf 3424597) (lf 130853024677926) (lf 81605370723245044590043142)) (node (lf 134702859460773) (lf 981894680869027912) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522263958689046546) (lf 9298239969427482083368) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1974481) (lf 134151425556488) (lf 1974481) (lf 1974481))) (node (node (lf 954862087519273092) (lf 878285499884830736) (lf 1098993771087544390) (lf 954862087519273092)) (node (lf 4094124061) (lf 7822104113566684741648) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 9298086864632337252424) (lf 5973385241) (lf 5973385241)) (node (lf 1702428837122097210) (lf 1126034056657453068) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1098969578610147350) (lf 1597579)) (node (lf 855771900802154638) (lf 918823944785068062) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834057990151) (lf 7822176177757792567324) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587343) (lf 141303619960854) (lf 17114587343) (lf 17114587343))) (node (node (lf 1138699) (lf 3375413) (lf 134156391399450) (lf 1138699)) (node (lf 61026184060967) (lf 1135002774548742190) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 8043618172535514284062) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925323) (lf 1071965570347876385) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854093) (lf 3490145) (lf 9224281855247157641254) (lf 26939175854093)) (node (lf 135802102669463) (lf 1144026466477916236) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368595) (lf 9298059828740921819182) (lf 14564368595) (lf 14564368595)) (node (lf 1117027414004367540) (lf 134149545803784) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87421443301511) (lf 981874338628845584) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980091053) (lf 6715371526736136437776) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278171) (lf 9372081013107238862932) (lf 51133398278171) (lf 51133398278171)) (node (lf 9298289549712696230074) (lf 945833992576516110) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1543577607) (lf 3277079) (lf 1125982378402398230) (lf 1543577607)) (node (lf 99517413531813) (lf 783718705078321192) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 9297978754052024352796) (lf 5973286983) (lf 5973286983)) (node (lf 1826977) (lf 1343649) (lf 1826977) (lf 1826977))) (node (node (lf 42334217805837) (lf 3506497) (lf 16510124150) (lf 42334217805837)) (node (lf 7583703087) (lf 918841538581725238) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 9298140884738121613342) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 5534653800828964536328) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 3252619) (lf 130855172161606) (lf 114908697043081)) (node (lf 3825639449) (lf 1117009266760155220) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 9150422830154240180278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 9076437672385918910476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573015638421454856) (lf 900809545872900120) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 17114325179) (lf 8855337954478412857360) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 909815644542287880) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243729007) (lf 1098969578073276430) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 130852890460186) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1144006675268616232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 8855364982673246896156) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 891803996489564198) (lf 1925315) (lf 1925315))) (node (node (lf 6346382602072256233604) (lf 3195211) (lf 134153975922762) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 927843788759089210) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 7600959370658021179432) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 738672811387830280) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10537345171) (lf 3342715) (lf 16510779510) (lf 10537345171)) (node (lf 1531963) (lf 1117012567442522202) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 9372026953419035902006) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259286072) (lf 9224119711366920847372) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 32437673615371) (lf 878297595318222876) (lf 32437673615371) (lf 32437673615371)) (node (lf 96718788214909369626001440) (lf 7600770210677578252312) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 17248124940) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 8781541969884674048014) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1161938600137375748) (lf 3326211) (lf 909817294749253654) (lf 1161938600137375748)) (node (lf 17044242358287) (lf 1116982328255512604) (lf 17044242358287) (lf 17044242358287)) (node (lf 5704884297) (lf 6862900449926877265948) (lf 5704884297) (lf 5704884297)) (node (lf 8523604055) (lf 1157555955648282638) (lf 8523604055) (lf 8523604055))) (node (node (lf 110512261111943) (lf 3506473) (lf 16778215450) (lf 110512261111943)) (node (lf 1417261) (lf 900827139535339566) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 6862963501421172195358) (lf 14027432077) (lf 14027432077)) (node (lf 15503794345) (lf 2105588) (lf 15503794345) (lf 15503794345))) (node (node (lf 96217938927759) (lf 3359063) (lf 891803990382493734) (lf 96217938927759)) (node (lf 1499191) (lf 1135017068199903304) (lf 1499191) (lf 1499191)) (node (lf 133605092925651) (lf 9372026947921477763116) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 7305658325498614562824) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447000599) (lf 774708755769425936) (lf 1108019662040252486) (lf 47832447000599)) (node (lf 8389107765) (lf 7822122127965194256400) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 9372026963314640552008) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140411) (lf 675618012786769934) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 1089541) (lf 3162383) (lf 111060741341206) (lf 1089541)) (node (lf 8191210140627843072142) (lf 954852741804097566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118211393167559) (lf 6862963500321660567580) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 1318938) (lf 778329) (lf 778329))) (node (node (lf 1812062219) (lf 3506485) (lf 891803996690890790) (lf 1812062219)) (node (lf 131403519221903) (lf 900818892459933748) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 9371783745845017919518) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161517) (lf 1107994370789785670) (lf 16175161517) (lf 16175161517))) (node (node (lf 44533509398537) (lf 3244399) (lf 9224443984833743274022) (lf 44533509398537)) (node (lf 855785096552431766) (lf 963883583041880142) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16443449557) (lf 9298113871936450363438) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511255) (lf 9224263824355973709832) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118207768879239) (lf 1134996725959720976) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228341807) (lf 7379481334988652527632) (lf 4228341807) (lf 4228341807)) (node (lf 67626341195859) (lf 9372063014101892137072) (lf 67626341195859) (lf 67626341195859)) (node (lf 1711438235534573628) (lf 11007016974) (lf 1711438235534573628) (lf 1711438235534573628)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 9076707893861119770646) (lf 2617368583)) (node (lf 774711505958748292) (lf 900812295390167080) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912455614601) (lf 8855274910680699322396) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 141300533067846) (lf 1810593) (lf 1810593))) (node (node (lf 86321394720907) (lf 3342661) (lf 115459727441970) (lf 86321394720907)) (node (lf 3288670225) (lf 963870386754863158) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 6715398561528040243240) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826438094895) (lf 7305541231908302716936) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850312) (lf 3375481) (lf 115462277578826) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 981902377450422358) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 9371846809433940754486) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 1098960781845905420) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10268893321) (lf 963859940656201752) (lf 10268893321) (lf 10268893321)) (node (lf 12819226783) (lf 8855391997673941401616) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967399051474) (lf 134151224229896) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889967) (lf 111060204470286) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1122313) (lf 3359007) (lf 11140382746) (lf 1122313)) (node (lf 10920724719606218145800) (lf 900827139401121836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129206375243915) (lf 9371900838335818137628) (lf 129206375243915) (lf 129206375243915)) (node (lf 1597603) (lf 1318962) (lf 1597603) (lf 1597603))) (node (node (lf 7527046286980775231620) (lf 3342667) (lf 134154512793682) (lf 7527046286980775231620)) (node (lf 32439284424723) (lf 981891933633462330) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027448521) (lf 7822347321140702724136) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762097385646) (lf 7305586267904576503816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295474323) (lf 3441021) (lf 1071965570347876402) (lf 14295474323)) (node (lf 11585104751533025091634) (lf 1135039058432458864) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8191327264458147414166) (lf 9371846811632964010042) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 115458116829196) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 837759151358033948) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564833) (lf 8855193843688383250456) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 141303619878924) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 8781559984283183562766) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1107975678353915926) (lf 1335429)) (node (lf 34636696838159) (lf 756694358199435294) (lf 34636696838159) (lf 34636696838159)) (node (lf 598021) (lf 8043492070646436053020) (lf 598021) (lf 598021)) (node (lf 8523603999) (lf 90170759233558) (lf 8523603999) (lf 8523603999))) (node (node (lf 110512261177481) (lf 3359023) (lf 135247849472026) (lf 110512261177481)) (node (lf 11879686309) (lf 927848737299611694) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806791) (lf 7379481342685233922078) (lf 61028331806791) (lf 61028331806791)) (node (lf 16711753897) (lf 16778535034) (lf 16711753897) (lf 16711753897))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 8781541983078813581350) (lf 6420178585566483398790)) (node (lf 34638307680279) (lf 927853684363739212) (lf 34638307680279) (lf 34638307680279)) (node (lf 8043744303020015894674) (lf 9371765740242601426990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 9127215112) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447049751) (lf 837759150552727568) (lf 1126034060818202698) (lf 47832447049751)) (node (lf 12685107381) (lf 9297861653864642740240) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 9372081008709192351820) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 1098960781980123150) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 135249997512726) (lf 9463472261)) (node (lf 270361) (lf 981874339568369694) (lf 270361) (lf 270361)) (node (lf 118211393151111) (lf 7822203199355556839452) (lf 118211393151111) (lf 118211393151111)) (node (lf 761937) (lf 141301337702426) (lf 761937) (lf 761937))) (node (node (lf 13624254603) (lf 3359035) (lf 1107976778805067814) (lf 13624254603)) (node (lf 1071961176731410598) (lf 981883685752750132) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439695047) (lf 9298059819944828796958) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517037) (lf 141303620386890) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 13556596786) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 1135020366734786638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 9298239972726016966702) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684415537923154006) (lf 1126034056389017608) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 118209782145159) (lf 734173610880778264) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 7379517363785671557136) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 1157502079175065608) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599029) (lf 1107975677817045006) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 1108019658819026966) (lf 4765048839)) (node (lf 30239724216359) (lf 927833893154439208) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 7896107269240841109532) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 17248977060) (lf 2105553) (lf 2105553))) (node (node (lf 112710479093899) (lf 3260743) (lf 909835987386449990) (lf 112710479093899)) (node (lf 11879702701) (lf 1080963977066709046) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 9297942731852075089960) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 738668413341253640) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422740499) (lf 3473785) (lf 137452510462026) (lf 3422740499)) (node (lf 16711622839) (lf 1117010366271782998) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 9371873831031705026614) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372063017957968363702) (lf 1125976880844062732) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119309428007063) (lf 1116982327987077144) (lf 119309428007063) (lf 119309428007063)) (node (lf 516153) (lf 9372026932528314974224) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 1125988426656464904) (lf 1810525) (lf 1810525)) (node (lf 140204578824383) (lf 135249460641806) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 945847186716147738) (lf 22541666230281)) (node (lf 97318121824393) (lf 963877534184423468) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058123378647646346) (lf 9371927859933582409756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1892551) (lf 13288874054) (lf 1892551) (lf 1892551))) (node (node (lf 43432789811215) (lf 3457359) (lf 1126030759733182574) (lf 43432789811215)) (node (lf 1378133375436873746) (lf 1135014320964337722) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16174948557) (lf 9371873823335123632168) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200722992) (lf 9076473698983914684424) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 14295441541) (lf 3359103) (lf 1108000964973576242) (lf 14295441541)) (node (lf 137451705696443) (lf 1135043456478969976) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798001593970114710) (lf 9371873833230728282170) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16711884985) (lf 137448349712396) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590957989897410068490) (lf 918823944650850332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548449) (lf 7379517368183718068248) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 141298251186190) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 9076870019049658892302) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 7305658333195195957270) (lf 1335431)) (node (lf 86441664369572614550765582) (lf 837759151492251678) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 696325) (lf 9371657643955939688476) (lf 696325) (lf 696325)) (node (lf 14967070879) (lf 17248206870) (lf 14967070879) (lf 14967070879))) (node (node (lf 7379454313395251101828) (lf 3227955) (lf 134153706717210) (lf 7379454313395251101828)) (node (lf 11611185293) (lf 981880387217866798) (lf 11611185293) (lf 11611185293)) (node (lf 43435743043599) (lf 6863008537417445982238) (lf 43435743043599) (lf 43435743043599)) (node (lf 136354878521512) (lf 130849266090017) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7600842271574581174406) (lf 3375457) (lf 7748542329347709157414) (lf 7600842271574581174406)) (node (lf 65424633159703) (lf 1080976071694614604) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 9150422825756193669166) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 130851011411976) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84023517546408279781031942) (lf 927848735286345744) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 7379409277394614468624) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 8855401042256591503444) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134042) (lf 9529671694) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 11074117765) (lf 3490065) (lf 945838390623223830) (lf 11074117765)) (node (lf 1319065) (lf 1116999920575774750) (lf 1319065) (lf 1319065)) (node (lf 8486466154191170060422) (lf 8043591149838238384156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827037) (lf 141304022384666) (lf 1827037) (lf 1827037))) (node (node (lf 15944059559941) (lf 3375425) (lf 13557334090) (lf 15944059559941)) (node (lf 1450033) (lf 837769597188259894) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 8855392005370522796062) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554573144236) (lf 1157560360137310318) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 114908697059469) (lf 3482023) (lf 16509747250) (lf 114908697059469)) (node (lf 3825655849) (lf 963886881576763476) (lf 3825655849) (lf 3825655849)) (node (lf 52232641372183) (lf 8043618184630142189620) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204444672243) (lf 639588116256112652) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7896026202252887867526) (lf 810737553325326360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 9371783738148436525072) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139091) (lf 747686057956655112) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549853) (lf 7305658328797149446158) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13355786375) (lf 3293467) (lf 11006263322) (lf 13355786375)) (node (lf 1324087980348203014) (lf 981877088682983464) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12175256455500821782538) (lf 8043699236229295472668) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1990887) (lf 141304022728826) (lf 1990887) (lf 1990887))) (node (node (lf 112710479126669) (lf 3457353) (lf 1107994370991112262) (lf 112710479126669)) (node (lf 11879686313) (lf 1144014371850010678) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 8855256902879259574312) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485263) (lf 7305550239107557474312) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570453523) (lf 3219847) (lf 137453047332946) (lf 5570453523)) (node (lf 12416524441) (lf 1144031966183538774) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 9371900852629469298742) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 909817294078165004) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044376608779) (lf 878288799225069596) (lf 17044376608779) (lf 17044376608779)) (node (lf 466993) (lf 8855139800492854706200) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 90170759151628) (lf 6241869853) (lf 6241869853)) (node (lf 140204310257855) (lf 1071934784022134798) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 1125991174495322138) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 1116987276527599660) (lf 11342766217) (lf 11342766217)) (node (lf 51132458688525) (lf 6420223629252828135454) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911015) (lf 14093533217) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3293523) (lf 11140481062) (lf 43433863667727)) (node (lf 12416622757) (lf 954873083104755784) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 9371900844932887904296) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 11006967816) (lf 16175194321) (lf 16175194321))) (node (node (lf 954848893111255172) (lf 3473791) (lf 7748542346939895201862) (lf 954848893111255172)) (node (lf 16778772667) (lf 5829855753602429288464) (lf 16778772667) (lf 16778772667)) (node (lf 8120901719) (lf 9150566947541339553850) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 1098989369148653580) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164998020239958042) (lf 954852741669879836) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105529) (lf 7822320290746845429784) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 17248141326) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 10066542614) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 11007082518) (lf 90117)) (node (lf 14832607389) (lf 981891931620196380) (lf 14832607389) (lf 14832607389)) (node (lf 1630403) (lf 9372026936926361485336) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 1157536164438687758) (lf 8523604059) (lf 8523604059))) (node (node (lf 92918464454791) (lf 3408169) (lf 15972810778) (lf 92918464454791)) (node (lf 11879653513) (lf 878301994572759086) (lf 11879653513) (lf 11879653513)) (node (lf 14832738507) (lf 8043537107742221467678) (lf 14832738507) (lf 14832738507)) (node (lf 16175128745) (lf 17248927854) (lf 16175128745) (lf 16175128745))) (node (node (lf 81605370723245044522893318) (lf 3473749) (lf 16375922726) (lf 81605370723245044522893318)) (node (lf 16443220149) (lf 981894683016511560) (lf 16443220149) (lf 16443220149)) (node (lf 1522266157712302098) (lf 9372026945722454507560) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1974449) (lf 1107975677414391816) (lf 1974449) (lf 1974449))) (node (node (lf 1237015) (lf 734172510832263184) (lf 9076743949046417866822) (lf 1237015)) (node (lf 8389107771) (lf 7895891089861657165840) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 9298113886230101524552) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936633724986) (lf 738672811790483470) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 1335443) (lf 3178765) (lf 9076545764274534137878) (lf 1335443)) (node (lf 999887088878010510) (lf 918841536971112478) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1468216364308684806) (lf 8043537106642709839900) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 14966972575) (lf 1157560354231730198) (lf 14966972575) (lf 14966972575))) (node (node (lf 1006739467) (lf 3391797) (lf 135256305745946) (lf 1006739467)) (node (lf 61026049777679) (lf 1144009973803499566) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 8855274911780210950174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 1071965573770756166) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 3514795) (lf 9076743931454231822374) (lf 44531361898509)) (node (lf 105015642742935) (lf 954876381639639118) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206611) (lf 9371864819434403758126) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513849524) (lf 1107960283043086344) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985504407) (lf 981891930814890000) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 7379454313390888255504) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978123) (lf 9298239994716249522262) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372076526007534436538) (lf 1071934784021938190) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 2617319431) (lf 3293463) (lf 7453376400973216923670) (lf 2617319431)) (node (lf 95119098552453) (lf 810740302842593320) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528713) (lf 9371765730346996776988) (lf 4899528713) (lf 4899528713)) (node (lf 1810649) (lf 2105508) (lf 1810649) (lf 1810649))) (node (node (lf 81000833945388945089052676) (lf 3522881) (lf 16778559610) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 927841589735833654) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 9371927861033094037534) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574799) (lf 738667313829609480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559497) (lf 3277175) (lf 16376184902) (lf 114910844559497)) (node (lf 8120639541) (lf 1135023665269669972) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 9371783759039157452854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672183) (lf 6124994649384040972300) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10330573028833030774806) (lf 918823944382414872) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 9298059812248247402512) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 945844441561317384) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 9076545759876487626766) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 16375906330) (lf 13355901063)) (node (lf 1384489) (lf 783720904101576748) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 7896161312436369653788) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925283) (lf 1157555957258895398) (lf 1925283) (lf 1925283))) (node (node (lf 7526974222789667537028) (lf 3244363) (lf 1107996570014367818) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 954865386523361338) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 7896107275837910876200) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017710) (lf 6124994647185017716744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147957907) (lf 3375485) (lf 16779214970) (lf 12147957907)) (node (lf 33539064487963) (lf 1135026963804553306) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653068439) (lf 9372062982216054931510) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693423836756377656) (lf 9395650572) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 50029859659787) (lf 810737553593761820) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564861) (lf 7895918115857467949080) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 891801246301208588) (lf 6241755165) (lf 6241755165)) (node (lf 9445881518900173848766) (lf 9076689875064563744782) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 945846091768283158) (lf 1106053)) (node (lf 52228882915351) (lf 1134996726765027356) (lf 52228882915351) (lf 52228882915351)) (node (lf 630857) (lf 7526983236581629083676) (lf 630857) (lf 630857)) (node (lf 6376054815) (lf 141303619895310) (lf 6376054815) (lf 6376054815))) (node (node (lf 92918464454789) (lf 3522857) (lf 108856349179930) (lf 92918464454789)) (node (lf 1351112876781576204) (lf 918829992434565166) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14832738445) (lf 7527046288075924013086) (lf 14832738445) (lf 14832738445)) (node (lf 16712081609) (lf 16509747233) (lf 16712081609) (lf 16712081609))) (node (node (lf 113810124972175) (lf 3408215) (lf 945847186716246054) (lf 113810124972175)) (node (lf 31339772796967) (lf 1135017070347386952) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410819158163) (lf 6863008546213539004462) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 1098969577670623240) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327059) (lf 783715955024183312) (lf 1126034060549767238) (lf 30238650327059)) (node (lf 4094009373) (lf 7895909104260166680592) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 9371873843126332932172) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229403) (lf 7305586271203111387150) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 872488965) (lf 3211535) (lf 115458787917846) (lf 872488965)) (node (lf 1318945) (lf 954870333990141982) (lf 1318945) (lf 1318945)) (node (lf 113812943986823) (lf 8043555121041219354652) (lf 113812943986823) (lf 113812943986823)) (node (lf 778321) (lf 2105370) (lf 778321) (lf 778321))) (node (node (lf 5033287691) (lf 3359031) (lf 909818395200405542) (lf 5033287691)) (node (lf 131403384938639) (lf 927840490224205876) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 7600959365160463040542) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980467885) (lf 1157540566511796298) (lf 16980467885) (lf 16980467885))) (node (node (lf 82208726765350394861289480) (lf 3285391) (lf 1108019659892768806) (lf 82208726765350394861289480)) (node (lf 1107989974287311014) (lf 981897979403911246) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443482325) (lf 9371900848231422787630) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511223) (lf 1098989368880218120) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782161559) (lf 1135014318145765392) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 7600842263873569800208) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 9372081028500401651824) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227422780) (lf 90169483345934) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 9076743922658138800150) (lf 4764852231)) (node (lf 810740302977712260) (lf 900827139132686376) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270279) (lf 9150422815860589019164) (lf 14564270279) (lf 14564270279)) (node (lf 1777873) (lf 111061681578058) (lf 1777873) (lf 1777873))) (node (node (lf 95117487743115) (lf 3162439) (lf 16375906354) (lf 95117487743115)) (node (lf 7583703081) (lf 963877534855512118) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 7379481348182792060968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740367253550) (lf 1098955284019249160) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 130855440597066) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 981902379597906006) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 8855355989767643299894) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 90169348931596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14563877015) (lf 981874339165716504) (lf 14563877015) (lf 14563877015)) (node (lf 17114325167) (lf 9298113855443775946768) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051466) (lf 141303619846152) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578889951) (lf 115458251046926) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13745036271621) (lf 3408159) (lf 91262820859930) (lf 13745036271621)) (node (lf 1333096279248805896) (lf 918828892922937388) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 8634058124478226456770) (lf 8855419025868775440412) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1089999768120737954) (lf 1056818) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 7527046286980976582788) (lf 3391821) (lf 1126015366570393682) (lf 7527046286980976582788)) (node (lf 11289668611578937106450) (lf 1080966176089964602) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16174948559) (lf 7896134297435675148328) (lf 16174948559) (lf 16174948559)) (node (lf 9372022478413690945710) (lf 7453160220494521352200) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295670931) (lf 3473789) (lf 134153706717234) (lf 14295670931)) (node (lf 94905178124558541550665754) (lf 1135039060579942512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 8043699252721969889338) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 130851279847436) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590831888008332066826) (lf 878304192388087836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2105535) (lf 9297915701458217795608) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 1125988426924900364) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 9076707889463073259534) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1125990076863430678) (lf 1597573)) (node (lf 52231030431759) (lf 783715955963707422) (lf 52231030431759) (lf 52231030431759)) (node (lf 696397) (lf 8855148809891132719132) (lf 696397) (lf 696397)) (node (lf 14967070935) (lf 141298251251734) (lf 14967070935) (lf 14967070935))) (node (node (lf 110512261243017) (lf 3457327) (lf 137447141163034) (lf 110512261243017)) (node (lf 11879686285) (lf 954858789453594670) (lf 11879686285) (lf 11879686285)) (node (lf 44535523106831) (lf 7600842271570151194654) (lf 44535523106831) (lf 44535523106831)) (node (lf 136355549855944) (lf 17249026170) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 1098987171870195750) (lf 7600770206283894702214)) (node (lf 30239992635415) (lf 963882483530252364) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 7600896323561772761134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 108860778528776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84022336846697872777953286) (lf 900809545336029200) (lf 9224480033421971603530) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 6198817656675055681552) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 8855392031758801862734) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 9076473702282449567758) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1122437) (lf 3408145) (lf 137449020801046) (lf 1122437)) (node (lf 270353) (lf 981891931754414110) (lf 270353) (lf 270353)) (node (lf 8486466157489772093634) (lf 7895990175650529263644) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 729169) (lf 16375881754) (lf 729169) (lf 729169))) (node (node (lf 13624270987) (lf 3391803) (lf 1125991177314582566) (lf 13624270987)) (node (lf 1071953480082833550) (lf 1080962877555081268) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717255) (lf 8043699237328807100446) (lf 131405532717255) (lf 131405532717255)) (node (lf 16174915757) (lf 1107996569813041226) (lf 16174915757) (lf 16174915757))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 14093533234) (lf 82209907429036952849055752)) (node (lf 1107989974220062870) (lf 1135020368882270286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426781003847) (lf 9372026949020989390894) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537923153974) (lf 738668413609689100) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6715326495144419672198) (lf 878288798956634136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341879) (lf 9297978747454954586128) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 725157614459142152) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 1125990076326559758) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9597689991) (lf 3195163) (lf 1126034057328541718) (lf 9597689991)) (node (lf 30239724199943) (lf 927848736896958504) (lf 30239724199943) (lf 30239724199943)) (node (lf 972891882211819656) (lf 8855337961075482624028) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 135250937389174) (lf 1712289) (lf 1712289))) (node (node (lf 112711552835723) (lf 3293511) (lf 945864784405479494) (lf 112711552835723)) (node (lf 11879702697) (lf 1116992774085738550) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9371729708147047514152) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735759) (lf 6124958618387998687240) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5570224147) (lf 3506553) (lf 130855977467986) (lf 5570224147)) (node (lf 12416622761) (lf 1135024764781297750) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 7896161326730020814902) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968232630) (lf 11007000588) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12416393353) (lf 1134996726496591896) (lf 12416393353) (lf 12416393353)) (node (lf 516145) (lf 5829873772398985314328) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 1157503178955145228) (lf 6241869909) (lf 6241869909)) (node (lf 140204578693311) (lf 137448483930126) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 1071947978161569818) (lf 40133852274697)) (node (lf 11879653543) (lf 981879287706239020) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478159274122) (lf 9298239962830412316700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892519) (lf 13556596769) (lf 1892519) (lf 1892519))) (node (node (lf 43433863553039) (lf 3195219) (lf 135256306122870) (lf 43433863553039)) (node (lf 1482805) (lf 1144016570873266234) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 7896161319033439420456) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132323012656) (lf 747672307484540936) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295670937) (lf 3383707) (lf 134156391399474) (lf 14295670937)) (node (lf 137451705696443) (lf 1144050655733727352) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 8043735281518988918842) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 891789696731332620) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 918841536836894748) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 7896026202248525037592) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 747686058359308302) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 1108019658282156046) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 7453232285785140805654) (lf 1597575)) (node (lf 105014031999119) (lf 878304192522305566) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857270788) (lf 6715371533333206204444) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 14967038159) (lf 1157536164975558678) (lf 14967038159) (lf 14967038159))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 1107994367903711258) (lf 7379454317793297612932)) (node (lf 12684992653) (lf 981891932828155950) (lf 12684992653) (lf 12684992653)) (node (lf 61028197556239) (lf 7379517371482252951582) (lf 61028197556239) (lf 61028197556239)) (node (lf 136355549610152) (lf 909835987185123398) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7600842271574514024582) (lf 3408225) (lf 8781559997477323096102) (lf 7600842271574514024582)) (node (lf 93696104730989123407855654) (lf 1117004868713644108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820755) (lf 9371783754641110941742) (lf 6241820755) (lf 6241820755)) (node (lf 139104664330421) (lf 16375676936) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 954852740864573456) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 7526983229984559317008) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 9298122900026426048596) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134010) (lf 78068681228302) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1351813) (lf 3522833) (lf 1071939182068645910) (lf 1351813)) (node (lf 1319057) (lf 1134996726899245086) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 7379517370382741323804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827033) (lf 91270472278054) (lf 1827033) (lf 1827033))) (node (node (lf 24740957921293) (lf 3408193) (lf 14094205010) (lf 24740957921293)) (node (lf 3288719405) (lf 900819991971561526) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 9298113863140357341214) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957100478636) (lf 141303754948726) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 114908697059465) (lf 3506545) (lf 16778215474) (lf 114908697059465)) (node (lf 3825655833) (lf 981901277938794580) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 9372026952319524274228) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538391) (lf 7305550241306580729868) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7896026205551489900678) (lf 819744752580083736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819325111) (lf 7600959357463881646096) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 9127075848) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549821) (lf 7453232281387094294542) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10134610055) (lf 3326235) (lf 108862657576986) (lf 10134610055)) (node (lf 100617059377319) (lf 1080956280485314600) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 9371864809538799108124) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1892547) (lf 11140382753) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3490121) (lf 1126008769500627014) (lf 112711552868493)) (node (lf 11879686289) (lf 1144021519950659638) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 9297978760649094119464) (lf 5436448841) (lf 5436448841)) (node (lf 131407411798191) (lf 7453124191697502322696) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1237139) (lf 3244411) (lf 16376512622) (lf 1237139)) (node (lf 16711622825) (lf 1080983768276009050) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 9371909859828724056118) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 756694358065217564) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056825) (lf 6420178589958019465240) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 141298251169804) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 134149948456974) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 79791760533807327459983364) (lf 3260711) (lf 409626) (lf 79791760533807327459983364)) (node (lf 11879653541) (lf 1135001675037114412) (lf 11879653541) (lf 11879653541)) (node (lf 5436448781) (lf 7379454321087469649950) (lf 5436448781) (lf 5436448781)) (node (lf 16577781959) (lf 14094180434) (lf 16577781959) (lf 16577781959))) (node (node (lf 81604190059559036492267526) (lf 3342675) (lf 108862791794726) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 954873085252239432) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 8855401018067335692328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194289) (lf 90169080692744) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087519273106) (lf 3506559) (lf 1098989373040967750) (lf 954862087519273106)) (node (lf 1548349) (lf 6420151563962208682000) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 9298140900131284402234) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 9076707888363561631756) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736280076) (lf 954870333855924252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 7896107267041817853976) (lf 1450145) (lf 1450145)) (node (lf 9298154428528259072156) (lf 88520215904270) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3219847) (lf 82466727739414) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 90170020216854) (lf 155653)) (node (lf 990895282853224588) (lf 1080953531236483100) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1663171) (lf 6198817663272125448220) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 945844441963970574) (lf 6376087583) (lf 6376087583))) (node (node (lf 92919001325703) (lf 3424553) (lf 1998874) (lf 92919001325703)) (node (lf 12416524425) (lf 837765199141748782) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849485) (lf 8855193846986918133790) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711999689) (lf 1998881) (lf 16711999689) (lf 16711999689))) (node (node (lf 113809185431691) (lf 3490133) (lf 135251071254566) (lf 113809185431691)) (node (lf 16443154597) (lf 1080973872671359048) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157846519826) (lf 9372080988917983051816) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16174948529) (lf 91268592222216) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650343447) (lf 734173610343907344) (lf 9224317901636362715206) (lf 30238650343447)) (node (lf 4094074925) (lf 5829873768000938803216) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 9298122893429356281928) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 6124994650483552600078) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 1597587) (lf 3244301) (lf 10066739222) (lf 1597587)) (node (lf 999903581619609750) (lf 927831144039825438) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1468220762355195910) (lf 9297915703657241051164) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 17114587295) (lf 11007172634) (lf 17114587295) (lf 17114587295))) (node (node (lf 1812045835) (lf 3424565) (lf 11141414950) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 819754099167117364) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 9150422816960100646942) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 1157555959406379078) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3539297) (lf 9224317884044176670758) (lf 26939175854089)) (node (lf 135802505322647) (lf 954876383787122766) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804051) (lf 9298086850338686091310) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982617780) (lf 1098987169856929800) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118208171548823) (lf 1080953530431176720) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 7600815242275805528080) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 9372026971011221946454) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 134149948260366) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 9076689879462610255894) (lf 4764803079)) (node (lf 99517413499013) (lf 819747502097350696) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095304) (lf 7527109337371195686940) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810641) (lf 11007172658) (lf 1810641) (lf 1810641))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 108862657577010) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 927848737836482614) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 9298239963929923944478) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 76974940848136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674566190327676371080) (lf 3309943) (lf 135253218738246) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 1135023667417153620) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038389123694614) (lf 7527172402059630149686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775308983) (lf 82472767504396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210760) (lf 927831143637172248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 9371864802941729341456) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 1071945231127920648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186097745982) (lf 9529868302) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 135250937036826) (lf 13356032135)) (node (lf 10920724719606218145800) (lf 819749701120606252) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129207314784459) (lf 8043735265026314502172) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990851) (lf 141303620091942) (lf 1990851) (lf 1990851))) (node (node (lf 7527046280383705464964) (lf 3260747) (lf 1126010968523882570) (lf 7527046280383705464964)) (node (lf 32439284441139) (lf 963872585778118714) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 8855337967672552390696) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 82472499068936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295441555) (lf 3391869) (lf 137455463252086) (lf 14295441555)) (node (lf 67624059232283) (lf 1144034163059310682) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116066455) (lf 9372080996614564446262) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130805) (lf 108861046964236) (lf 16712130805) (lf 16712130805))) (node (node (lf 50031738740763) (lf 819744752848519196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 8043492068447412797464) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 945844441829752844) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 9224263827654508593166) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1071946881334886422) (lf 1138821)) (node (lf 52228882915343) (lf 1135014318951071772) (lf 52228882915343) (lf 52228882915343)) (node (lf 696393) (lf 7822131141761518780444) (lf 696393) (lf 696393)) (node (lf 8523604047) (lf 1157562552718147598) (lf 8523604047) (lf 8523604047))) (node (node (lf 92919001391241) (lf 3375405) (lf 130849266090010) (lf 92919001391241)) (node (lf 164930771066892) (lf 918841538044854318) (lf 164930771066892) (lf 164930771066892)) (node (lf 990906280989769868) (lf 8043555122140730982430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712081577) (lf 17248993398) (lf 16712081577) (lf 16712081577))) (node (node (lf 113811198713999) (lf 3424599) (lf 134151559069734) (lf 113811198713999)) (node (lf 31339772796951) (lf 1144024267454660680) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361377491) (lf 7379517380278345973806) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846348531) (lf 9076545756577952743432) (lf 16846348531) (lf 16846348531))) (node (node (lf 30238650327047) (lf 810737552788455440) (lf 9224480031222948347974) (lf 30238650327047)) (node (lf 8389107757) (lf 8043483056850111528976) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 9371927886321861476428) (lf 16711885015) (lf 16711885015)) (node (lf 139105067032763) (lf 7453160223793056235534) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 73733) (lf 3244303) (lf 130851950936086) (lf 73733)) (node (lf 270367) (lf 963859941058854942) (lf 270367) (lf 270367)) (node (lf 127008023060679) (lf 9297933718055750565916) (lf 127008023060679) (lf 127008023060679)) (node (lf 778273) (lf 108860308766746) (lf 778273) (lf 778273))) (node (node (lf 5033385995) (lf 3424567) (lf 945847192219435046) (lf 5033385995)) (node (lf 131404458745999) (lf 954862087988478004) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 7896107270340352737310) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772262573) (lf 1071967769371164705) (lf 15772262573) (lf 15772262573))) (node (node (lf 82209907356971112272592904) (lf 3309935) (lf 1126034058402283558) (lf 82209907356971112272592904)) (node (lf 1107989974287310998) (lf 1080977171206242382) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098999269854716114) (lf 9298122879135705120814) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440148023) (lf 9224281838754483224584) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145171) (lf 1144003925214478352) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341883) (lf 8855220860888101011472) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 17248976929) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227422780) (lf 1071946880798015502) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 2617434119) (lf 3473689) (lf 1099009161029337110) (lf 2617434119)) (node (lf 810742502000967812) (lf 918826693899681832) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512009) (lf 9297996768450533867548) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 115459728089170) (lf 2105561) (lf 2105561))) (node (node (lf 112709673787531) (lf 3211591) (lf 135250937036850) (lf 112709673787531)) (node (lf 7583703057) (lf 981884785264377910) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 7822203205952626606120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 5534662808028219293704) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1204243) (lf 3424633) (lf 16376217674) (lf 1204243)) (node (lf 12416639145) (lf 1080981569252753494) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 7822347328837284118582) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 9395453964) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462601) (lf 981891931351760920) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 9298122862643030704144) (lf 17114325151) (lf 17114325151)) (node (lf 1126020867820241098) (lf 1107974028146950152) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140204578889919) (lf 130851414065166) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541129293829) (lf 3440927) (lf 891803990382395418) (lf 22541129293829)) (node (lf 92919941079177) (lf 927848737165393964) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043708269824413548682) (lf 9150566931048665137180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 2105394) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 3457357) (lf 134156391841902) (lf 1171471)) (node (lf 1378131176279400466) (lf 1116994973108994106) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14027448465) (lf 8855364989270316662824) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 8781325793804024987656) (lf 1974385) (lf 1974385))) (node (node (lf 12147990681) (lf 3506557) (lf 1107994367903711282) (lf 12147990681)) (node (lf 11585104751533025091610) (lf 1144046257687216240) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076770979996205891734) (lf 9371864826031473524794) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114393) (lf 16375709708) (lf 16712114393) (lf 16712114393))) (node (node (lf 85232590957989897477251090) (lf 900809546141335580) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1548473) (lf 7895981166252251250712) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 141296773840910) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 9076743918260092289038) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 91269531746326) (lf 1138823)) (node (lf 86441664369572614550798358) (lf 810737553727979550) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704884229) (lf 9150296715071022415900) (lf 5704884229) (lf 5704884229)) (node (lf 14967070927) (lf 10066599958) (lf 14967070927) (lf 14967070927))) (node (node (lf 6198790635083801870468) (lf 3211569) (lf 909835981346619418) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 963865988708352046) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 6862999530218191224862) (lf 61028331806735) (lf 61028331806735)) (node (lf 136355549855912) (lf 108862456250418) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 9076689888258703278118) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 981896879892283468) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 7896044228741662457902) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 111059801817096) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84023517438318590189256710) (lf 918823943845543952) (lf 9224480053213180903534) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 6346391609265000529936) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 9298239990318203011150) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 90169483149326) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 11074084997) (lf 3440913) (lf 891795194289471510) (lf 11074084997)) (node (lf 1319071) (lf 1080953531370700830) (lf 1319071) (lf 1319071)) (node (lf 7896134315035445444742) (lf 9297942725255005323292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 663585) (lf 17248976922) (lf 663585) (lf 663585))) (node (node (lf 111060205011083) (lf 3506491) (lf 1343538) (lf 111060205011083)) (node (lf 1071961176731410574) (lf 1116991674574110772) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 9371873817837565493278) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980222125) (lf 134154512769106) (lf 16980222125) (lf 16980222125))) (node (node (lf 79724190736521) (lf 3441009) (lf 15972810802) (lf 79724190736521)) (node (lf 1515577) (lf 1144027565989544014) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 9372080992216517935150) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684412239320891446) (lf 6124958620587021942796) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7895918115861830975622) (lf 756694357796782104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 9371765723749927010320) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357895706) (lf 1157503178686709768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 91268994875406) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10134560903) (lf 3244315) (lf 9224480004834669281302) (lf 10134560903)) (node (lf 1324083581899038726) (lf 954855490918711336) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1663051) (lf 9298059818845317169180) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 141303754293366) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112709673787525) (lf 3342663) (lf 1071965573972082758) (lf 112709673787525)) (node (lf 11879702673) (lf 1135007172595253302) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 7379517376979811090472) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735727) (lf 78074452492296) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422773267) (lf 3187075) (lf 16376283218) (lf 3422773267)) (node (lf 12416622745) (lf 1135024766928781398) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068499) (lf 8855392018564662329398) (lf 135804653068499) (lf 135804653068499)) (node (lf 9150697582724241866934) (lf 90169349128204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563877001) (lf 1144003925751349272) (lf 14563877001) (lf 14563877001)) (node (lf 516129) (lf 6862891440528599253016) (lf 516129) (lf 516129)) (node (lf 6241869901) (lf 1157507577001721868) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388959) (lf 891790796242960398) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 134151558971418) (lf 40134926016521)) (node (lf 101716168335497) (lf 981891932693938220) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 9372026939125384740892) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 13557309514) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 3227987) (lf 137455329378426) (lf 25840603750411)) (node (lf 1387141674337476658) (lf 918844286085726280) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 16174948553) (lf 8855392010868080934952) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200477232) (lf 9127018504) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14295670941) (lf 3408255) (lf 135256305745970) (lf 14295670941)) (node (lf 137451705696443) (lf 1144052854756982908) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 9371900854828492554298) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 7453376395475658784780) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 927831143905607708) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 9371765728147973521432) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 9529729038) (lf 16980353229) (lf 16980353229)) (node (lf 2105585) (lf 1126034056791670798) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 7748380190965030502422) (lf 1204363)) (node (lf 122606218043535) (lf 900809546275553310) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 6862945485923151052828) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 945844442500841494) (lf 17114587351) (lf 17114587351))) (node (node (lf 7379454317793767399558) (lf 3309875) (lf 1126008766681628698) (lf 7379454317793767399558)) (node (lf 846773498580074636) (lf 1080959579020197934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 7822239229252087496734) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958123) (lf 1157536168196784198) (lf 1958123) (lf 1958123))) (node (node (lf 1187857) (lf 3440993) (lf 1098989370893484070) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1135019267223158860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1531274456747122770) (lf 7600959373956556062766) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1135043461982863572) (lf 135249057988616) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 100615582834835) (lf 963859940119330832) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091061) (lf 7822131135164449013776) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 9298239993616737894484) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501002938) (lf 891790796242763790) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 1105927) (lf 3211543) (lf 134150485327894) (lf 1105927)) (node (lf 1351843) (lf 1135014319085289502) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 7822239228152575868956) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 141298385584166) (lf 1827025) (lf 1827025))) (node (node (lf 42333143965709) (lf 3440961) (lf 15973253230) (lf 42333143965709)) (node (lf 3288719401) (lf 900827140072210486) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 8855419026968287068190) (lf 131406606491847) (lf 131406606491847)) (node (lf 138554170245292) (lf 141304023384186) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 114910844559503) (lf 3539313) (lf 111063962566726) (lf 114910844559503)) (node (lf 8120639543) (lf 981901280086278228) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 7896044233139708969014) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538359) (lf 8781289767206029213708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7896026205551422750854) (lf 837759151089598488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 7822320286348798918672) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 10805641224) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345000124) (lf 7748380186566983991310) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 111061680865306) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 1116985077504344104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486237360156401674) (lf 7822347314543632957468) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1892515) (lf 11141390374) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3539273) (lf 945866983428735050) (lf 112711552835717)) (node (lf 16174686381) (lf 900822190994817082) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 9371765736944066543656) (lf 7583965261) (lf 7583965261)) (node (lf 131407143362735) (lf 7748272096877392019464) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1728659) (lf 3277179) (lf 135255903092846) (lf 1728659)) (node (lf 16711622809) (lf 1080983770423492698) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164759) (lf 9371927874227233570870) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693423836756623416) (lf 747674507313201164) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 50029859676187) (lf 774708756574732316) (lf 50029859676187) (lf 50029859676187)) (node (lf 401441) (lf 6862900447727854010392) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 9395511308) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 1107963581577969678) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 13288128538) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 1144008874291871788) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458444) (lf 7600815249972386922526) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781927) (lf 17248698450) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370651179753903570950) (lf 3375445) (lf 111061815083046) (lf 81605370651179753903570950)) (node (lf 16443187381) (lf 963880282359513160) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 9298122875837170237480) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 909817293809729544) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087250788484) (lf 3539327) (lf 9076707920249398837318) (lf 954862087250788484)) (node (lf 4094124085) (lf 6715299469142098378768) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 9371927876426256826426) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 1099009160358248460) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478164998020239958028) (lf 963859940924637212) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105521) (lf 9298059816646293913624) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 141296774037518) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 134150485131286) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 891802896239738902) (lf 90119)) (node (lf 1302559) (lf 1080971123422527516) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 6346391615862070296604) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 1071945231530573838) (lf 6376054863) (lf 6376054863))) (node (node (lf 110511187370119) (lf 3457321) (lf 16509747226) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 900815593925050414) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 9297915704756752678942) (lf 13758980237) (lf 13758980237)) (node (lf 16711999657) (lf 1999009) (lf 16711999657) (lf 16711999657))) (node (node (lf 113809185431687) (lf 3539285) (lf 137450094542886) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 1117002669690388552) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 8043618180232095678508) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 747672308289945608) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 756694357259911184) (lf 9076870049835984470086) (lf 47830836387863)) (node (lf 4094074909) (lf 6862891436130552741904) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 9298239987019668127816) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140443) (lf 82472901722126) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 108861718052886) (lf 7158066364012550996100)) (node (lf 999903581619609742) (lf 927848736225869854) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757849094) (lf 9371702679952213475356) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 778333) (lf 270362) (lf 778333) (lf 778333))) (node (node (lf 5033271307) (lf 3473717) (lf 91270471368742) (lf 5033271307)) (node (lf 97318524477583) (lf 837768497676632116) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 9297996769550045495326) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 134153707462726) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361898505) (lf 3211631) (lf 1099009162103078950) (lf 44531361898505)) (node (lf 135801968320663) (lf 963883580894396494) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416787) (lf 9371873826633658515502) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 9076689871766028861448) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 1116982327450206224) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228341815) (lf 8855193839290336739344) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 9372026973210245202010) (lf 67626206978075) (lf 67626206978075)) (node (lf 1711438235534573660) (lf 747687707626749966) (lf 1711438235534573660) (lf 1711438235534573660)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 1098989369819742230) (lf 1543626759)) (node (lf 810742502202319010) (lf 837761900606865448) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027399367) (lf 8043618171436002656284) (lf 14027399367) (lf 14027399367)) (node (lf 2105565) (lf 108862658322502) (lf 2105565) (lf 2105565))) (node (node (lf 81000834017453136196747268) (lf 3195205) (lf 111061680865330) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 954863187500105782) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 9372026940224896368670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 630578717978099720) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252850316) (lf 3342711) (lf 137452242026566) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 1144030864524427348) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 7896107283534492270646) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 675616913275142156) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028833030774792) (lf 954852741401444376) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 9298086833846011674640) (lf 17114325175) (lf 17114325175)) (node (lf 999920078253867210) (lf 1157555955245629448) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 115457138711701987074490430) (lf 108861181181966) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 137449960325146) (lf 7305658333200028598407)) (node (lf 1333096278779019272) (lf 837764099630121004) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 120410282221707) (lf 8855392004271011168284) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990819) (lf 409633) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980976582794) (lf 3293515) (lf 1071972171041849426) (lf 7527046286980976582794)) (node (lf 32439150206995) (lf 981886984287633466) (lf 32439150206995) (lf 32439150206995)) (node (lf 14027448525) (lf 9298059825442386935848) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762365821102) (lf 675614714251886600) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12147990675) (lf 3416479) (lf 909835981346619442) (lf 12147990675)) (node (lf 67623924949019) (lf 1117024659922944112) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571270) (lf 8043681238323460374586) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 111060070252556) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738707979) (lf 878301993364799516) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 6715371531134182948888) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 1157540562351046668) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 7748542316153569624078) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 134151425671190) (lf 1204357)) (node (lf 52231030431771) (lf 1144003926019784732) (lf 52231030431771) (lf 52231030431771)) (node (lf 5704851461) (lf 7895918118056491204636) (lf 5704851461) (lf 5704851461)) (node (lf 6375989279) (lf 141297310711830) (lf 6375989279) (lf 6375989279))) (node (node (lf 110511187435657) (lf 3457325) (lf 16374972442) (lf 110511187435657)) (node (lf 97318390243469) (lf 927837191689322542) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 6862972508620426952734) (lf 1695823) (lf 1695823)) (node (lf 16174882985) (lf 16778215457) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198828687) (lf 3473751) (lf 7748524314949199642662) (lf 113811198828687)) (node (lf 31339772698647) (lf 1144024269602144328) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410953375891) (lf 7822239238048180518958) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 9224119709167897591816) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 819744752043212816) (lf 1108019662308687946) (lf 47830836371463)) (node (lf 8389107741) (lf 8855139796094808195088) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 9372026965513663807564) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857179) (lf 8781325797102559870990) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 106501) (lf 3260687) (lf 16375791638) (lf 106501)) (node (lf 270365) (lf 963877533244899358) (lf 270365) (lf 270365)) (node (lf 118210990497927) (lf 7600842270470639566876) (lf 118210990497927) (lf 118210990497927)) (node (lf 761945) (lf 141300800765978) (lf 761945) (lf 761945))) (node (node (lf 9597722763) (lf 3522871) (lf 134151560003622) (lf 9597722763)) (node (lf 855780697969049742) (lf 963869287243235380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967695) (lf 8855337962174994251806) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517069) (lf 1157555959674814538) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849072140) (lf 3342703) (lf 13288128562) (lf 82209907429036952849072140)) (node (lf 1107986675685179542) (lf 1117005968225271886) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1761367) (lf 9371927869829187059758) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1108019657879502856) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 734172511369134104) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9297942718657935556624) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 725156514947497992) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711438235534327868) (lf 134151425605646) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 9076870023447705403414) (lf 4764917767)) (node (lf 1368103) (lf 918841537642201128) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 9371783744745506291740) (lf 14027399305) (lf 14027399305)) (node (lf 1777825) (lf 16375906465) (lf 1777825) (lf 1777825))) (node (node (lf 95118293049483) (lf 3227975) (lf 137449960325170) (lf 95118293049483)) (node (lf 91882494582086001678942224) (lf 981891933365026870) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092016033906830) (lf 7895990182247599030312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740299874350) (lf 639585915622244360) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812127763) (lf 3449251) (lf 135253487173706) (lf 1812127763)) (node (lf 12416639129) (lf 1080981571400237142) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 9298086854736732602422) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372063017957968363734) (lf 134149814042636) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 119307280507017) (lf 1080953530968047640) (lf 119307280507017) (lf 119307280507017)) (node (lf 9371806279240076607646) (lf 9298239956233342550032) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967331868874) (lf 1157560353292206088) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140204578824415) (lf 16375726094) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 22541666164741) (lf 3473695) (lf 909818389160312858) (lf 22541666164741)) (node (lf 11342766245) (lf 963864889196724268) (lf 11342766245) (lf 11342766245)) (node (lf 8634004080183119200394) (lf 9298140883638609985564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023655) (lf 13288128545) (lf 2023655) (lf 2023655))) (node (node (lf 25840603766799) (lf 3359055) (lf 1108016361223667822) (lf 25840603766799)) (node (lf 1378133375302656018) (lf 1135009371618508858) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14027432137) (lf 9298086847040151207976) (lf 14027432137) (lf 14027432137)) (node (lf 1657395039200723024) (lf 1098960781577469960) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14295474329) (lf 3539325) (lf 1071967769371164722) (lf 14295474329)) (node (lf 12752224443) (lf 1144046259834699888) (lf 12752224443) (lf 12752224443)) (node (lf 9076798002144061472918) (lf 8855364999165921312826) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114361) (lf 135249326424076) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957988797898440714) (lf 900827138327379996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548465) (lf 7600842268271616311320) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 90169483993102) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 1099009160492466190) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 747680004871340054) (lf 1204359)) (node (lf 86441664369572614550798350) (lf 819744752982736926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 630789) (lf 9297870667660967264284) (lf 630789) (lf 630789)) (node (lf 17114587355) (lf 10805755926) (lf 17114587355) (lf 17114587355))) (node (node (lf 7379382255801213173892) (lf 3195187) (lf 945864778902454298) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 963877534318641198) (lf 12684992677) (lf 12684992677)) (node (lf 61028197556295) (lf 8043591150937750011934) (lf 61028197556295) (lf 61028197556295)) (node (lf 131956832010408) (lf 115459526115378) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7600842271574581174410) (lf 3318163) (lf 9224263840848648126502) (lf 7600842271574581174410)) (node (lf 65424633258007) (lf 981896882039767116) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056095482002) (lf 8855274920576303972398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 115457848393736) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84023517546404981246148614) (lf 927831143100301328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 6862900443329807499280) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 9372026966613175435342) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 747675606019424270) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1155205) (lf 3457297) (lf 909809593067388950) (lf 1155205)) (node (lf 1319069) (lf 1116982328389730334) (lf 1319069) (lf 1319069)) (node (lf 8486430125394151096454) (lf 9371729701549977747484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106390194915959185433296928) (lf 141303753916442) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1155085) (lf 3350935) (lf 13288898630) (lf 1155085)) (node (lf 1071961176664227982) (lf 1144013272338382900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491851) (lf 7896161313535881281566) (lf 131406606491851) (lf 131406606491851)) (node (lf 138554573144268) (lf 141303620681838) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 97316511015053) (lf 3457393) (lf 1998898) (lf 97316511015053)) (node (lf 3825655861) (lf 963886879429279828) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 9371765743541136310324) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537855774774) (lf 78074720927756) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7896026205551489900690) (lf 783715955561054232) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341871) (lf 8043618164838932889616) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439179) (lf 90170759118856) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 747675606824828942) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208302727) (lf 3277083) (lf 1343514) (lf 11208302727)) (node (lf 1324087979945549830) (lf 963862690173468712) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 50033081294923) (lf 9371846795140289593372) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925351) (lf 137449960644730) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 3424585) (lf 134153707487302) (lf 95118293082253)) (node (lf 16174686383) (lf 1135014320695902262) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 7822239234749645635624) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 639585917232857096) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5570256915) (lf 3195259) (lf 135254024044626) (lf 5570256915)) (node (lf 16711622837) (lf 1144031964036055126) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 9298113876334496874550) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372063017957162926262) (lf 891802895568650252) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7969822190145161576584) (lf 734173611149213724) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 499761) (lf 8043483061248158040088) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 141296639623180) (lf 8389369947) (lf 8389369947)) (node (lf 140204310388927) (lf 909805195020877838) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 1107976775717404698) (lf 40134926082057)) (node (lf 12416524455) (lf 1080958479508570156) (lf 12416524455) (lf 12416524455)) (node (lf 5167996941) (lf 9372080982320913285148) (lf 5167996941) (lf 5167996941)) (node (lf 16040911047) (lf 17248632906) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863536651) (lf 3277139) (lf 1126035157779693686) (lf 43433863536651)) (node (lf 169328817668149) (lf 927851485340483656) (lf 169328817668149) (lf 169328817668149)) (node (lf 14027399313) (lf 9298113868637915480104) (lf 14027399313) (lf 14027399313)) (node (lf 1974511) (lf 747687707224096776) (lf 1974511) (lf 1974511))) (node (node (lf 810733705035399300) (lf 3441023) (lf 137455329034290) (lf 810733705035399300)) (node (lf 16778756283) (lf 5756068777307456864272) (lf 16778756283) (lf 16778756283)) (node (lf 5973401673) (lf 8855419042361449857082) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979483) (lf 1098987170125365260) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069837) (lf 927848736091652124) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 8043618169236979400728) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 10805690382) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 747680004065935382) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 8781397859094644441110) (lf 1335435)) (node (lf 122608365592719) (lf 900827138461597726) (lf 122608365592719) (lf 122608365592719)) (node (lf 47834058006599) (lf 7600815248872875294748) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 134151224344598) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767399556) (lf 3326259) (lf 1071967769371164698) (lf 7379454317793767399556)) (node (lf 1433647) (lf 1116988376039227438) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 7527109338470707314718) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056427) (lf 945864784204152902) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 3473761) (lf 9076707902657212792870) (lf 9346855575561)) (node (lf 101717107859607) (lf 1135019269370642508) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 8855337970971087274030) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982863540) (lf 137448081276936) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118207768879251) (lf 963877532305375248) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 8043492064049366286352) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978131) (lf 9372026969911710318676) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372081034554964132026) (lf 909805195020681230) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1006706695) (lf 3227927) (lf 1107967979624480790) (lf 1006706695)) (node (lf 1368227) (lf 1144003926154002462) (lf 1368227) (lf 1368227)) (node (lf 5436416071) (lf 8855256896282189807644) (lf 5436416071) (lf 5436416071)) (node (lf 2105567) (lf 1343521) (lf 2105567) (lf 2105567))) (node (node (lf 42334217707533) (lf 3473729) (lf 1999012) (lf 42334217707533)) (node (lf 3288719377) (lf 918834390481076278) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 9150566932148176764958) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554572898476) (lf 5239505895649074839560) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 97316510998665) (lf 3211639) (lf 115462009143366) (lf 97316510998665)) (node (lf 3825639465) (lf 1080980469741125716) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 8043618185729653817398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672231) (lf 1098956383799328780) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 8043681215233716191248) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 891801246032773128) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 8781397854696597929998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 115459727441946) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 1134999476013858856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1486237360290619402) (lf 7896134290838605381660) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990891) (lf 17248337958) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3162443) (lf 1071967772995338314) (lf 112711552966797)) (node (lf 11879653521) (lf 918836589504331834) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 8043618178033072422952) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 1098956383530893320) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161207443) (lf 3309947) (lf 137454926381166) (lf 14161207443)) (node (lf 9150418326558640242840) (lf 1117012565295038554) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068487) (lf 9298239977124063477814) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872528070710259286072) (lf 9076545758776975998988) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 50031738724379) (lf 783715955829489692) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056817) (lf 7379409281792660979736) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 10805673996) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 7748524301755060109326) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 13556596762) (lf 79791760605869319544422404)) (node (lf 12416524453) (lf 810743601377476654) (lf 12416524453) (lf 12416524453)) (node (lf 14027432139) (lf 7822176178857304195102) (lf 14027432139) (lf 14027432139)) (node (lf 15503777959) (lf 15972810785) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 115459861659686) (lf 81605370723237347941498886)) (node (lf 12685058213) (lf 963880284506996808) (lf 12685058213) (lf 12685058213)) (node (lf 50033618231379) (lf 9371909852132142661672) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194289) (lf 1071946880395362312) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087519223940) (lf 734170311808974864) (lf 9224281872839343685702) (lf 954862087519223940)) (node (lf 4094124077) (lf 7600743184681767469072) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 9372026955618059157562) (lf 8120901717) (lf 8120901717)) (node (lf 13946306041455445753914) (lf 1108019658147938316) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 12684861581) (lf 963877533110681628) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 7896134288639582126104) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 891801246435426318) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 1107967979624284182) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p39357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc46b287e50c9a191c31f86b90d6e10b466e862f0c6615e42bf85871ab635645fa852d02de05cc621871f071e1c1c3d7856b12ca072440692a312662ed416686f49a6f16cc7554cdd8fde1fcc6b187f51ac21fc46b287e50ca20ffc1fe8d37188608bc2f2838f239e1ebc1ec8347069225944b68cdd17ea2034409893310ca1bd40fe84e109ca02dc6a48bb50126052a69bc7f50fe2357435b86b90fde1fcc6b18d610fca4a943b1894b129a254c406880f1026259449a884f1a6e2fd411881c700d24a8c5da92a7859a139437a4d378fe21fbc6b287e502de05b46ac8d370bba0e243d752a586920d0c5fa816d1a6d473e1c785e50ec61ebc732c94b0a13259c4b2442d8fde399466e842d0a12473a951c65107fe0ff495251cf8fea1fcc56dd1cf0d2914263f787f51ac20b2c3f98d63068e1f94034826b110a221c4078811126a213437a863509c213940e38d49176a023c5fa442d8fca1fc43f78d650fe6358c27e8e6519ba0d1c9518d590fea35841658d5d15b22b6c328864d0c6615e42c186f51ab6352449a8509101e19ac442842d04d601a422952a581b6052a951c57f0bba1d8c28e88ff129539967328eb78e164722732c7ef25461fd43f88d5d0d720fe473292451a6d39963f787f31ac635242c187f51ac213843f283fd07d60d0c3b186930ce619b44a68e651d6e203c49a86f505420ac468852a39aba1fbc56c8adb1d121c2c344c6890cd52296452894f12d1394616586f49abb3574744865f251535763f987f11aba197c38f8e509c731fd43f886510c8e0ff41f9829d091a1afa6aec65f0fe61fc41fc83f31aba1c741834d5d8d3e1a843f887ef1aca191c31f83f307d605d462183750b96350c6ae86e983be1dec71c46e78dd2195c37352a182b6089294fc5e5071e4a760fc929b90ca204c4b687aea53302ac22d51dd82b2477294bc7f50fe21a7435b52958a0a23de00488f712562002949c6750dc1480e33b928092ab002403f88190fed21d603e88751033255440c487f90fe480c21252918ab64a02947c06325014a362d68502a5171fcc3f89289860a1c7a943c7ef0c421952942c5ed04094a0e1df8226a4d71d5c9354c2d85b209041434c2998520e0c1bf8c2c985330a41c68c4ca503100c21d527f89de114a931d26303f949f61f5863f044d49e631b92790f8549ee31b921724f325c448c5271846e49c293bc4070ad149c62f69270a4cf0f8493388bc9a3b34742e3519787ea0f948cb4bdb81e603c45ed52758e1219aa939c8cd084949c630a86549ebb0c5c18c8f5ca4df17bc2464be197c203bc5f7526d91760f8268ec5110a2632ae38885ca992332ac07980f1192132ae65580ef1a3949ae143867304c11d5e11e823f050d088e11a82228857100c21580268ea71d4c32c8756a4d31c343a751d7902a249241ed1d71079499e3b09265901e2532931c63710be259c48d4cc999ba0edc6645261846e17dc06f820491ff259c47f49219026248431b525f8c76131a033c42b00cd497619b872f07c2485c45c897192e625c292dc4610b8d49664ac883ca1d743ac2d790e4a4af259c451525586ce2f72929c50324a307c447a885592822152927c69f0d79376e6ed8dd90801493616c839904820a7272bce571cb21002925c23903ae19342005249929e2292923c70d0cd54916120924387320c1a920c35302ed48fe33f866aa47b0e6416c8400844308d4110523b8d3e19aa91cc6190b8d48de7368e69080148d672e8e5f080148ce1dd836ea4631a8c91141d78472075a917c235077e0882415c82b12b22382916c8e311e948ae48b895ea45320b44675227a33e2382912d1ed0a09488e33b866aa42b0e3c90a522190f220b64a0882c8f8f1f9c30487c6a43f19d433548b192e622c290ec7650ea9486e33687c90eb11ffe41687ff10f20952219c403086548663f3860d0f8d485e3f387c6a42b1fa42f283e103fa22ec909c96710bd48463f6920f8de648361f08937127222fa905c8f512b725044ad490992e62422904c93111df25cc47752078cea1d52420c92b108137e61518df8a3f747ec21148d3922e234a8e0d1c110a9201e0048805900e20128d5d1ab0845202e405887ea40b21fc213920390162352900c959105521de43b8258a3ff156c03181bca3fb01443fa87f30d261a5421e8263084609548fdc8d3122e21f28fcc03b004d47de28291f5a3da109a8f9c66d0cd547c602491ef8a66109c8ce91ed919a256447948e39282238a8f5c31505e147a618a853323b9479e02a8026a3cb0bbc8ed850291f3245c47c51e3925623da8ead1d50e123a228f0c05104ad477e0ad8026a3ab1a7c8ea51dd8a0a0bc48edc8f9122e22728ecc049054609628ebc959112d47563f887ef23721e6a43bc8770ff6225c17851d3807605fa8e8c89712b2013443b8256a39f1fd43f986510c9a19c48e6c4530d35472e17982ee9047255441151c98fe61fc4293871ca38f24ac44d51c588ba470e00488e3238325043fe51bf826a014c0578114a37b467c12a51bb815e46ca8dcc3f307d60dba8dbc91711cd46d6056845ea367017c01351b1892e46be22f91ad884e46ae8d188e0a3531fcc3f785590e9d469e0578053004d46960578026a347256446651a18ab6145a8cfc95910ed46760ab8504a337014412c51998cfa1d428cbc23f055d) (ReplayFast.packedGroup 6 0x9a43b0824f0e4e05820d0c017002a002c3fa87ef16da18fc1ff83eb0856017c6cb8db5045203c466341298cda1a52044c7ef0fe61fd46d4808518060d242c380b70fe236ac1fc83f301120f5c1c78389071a31d469d8d0924c2035c5e28bd109be06c403480711a0630b41208065255902263f787f30fea36a40428c030692161c05b87f11b561f941ff80890c6217942f08c75178a037c06c8d0917a20b14094927d198e06843b141b18462071c09981a79096253c41a41a1846225344a9880f102620d445e884f025e0f8410881c282531fbc3fa8c030c9a017c029927f1b122fd40398dca81131fbc3f987f51b52021460183490b0e1f94094808900ba1d8c3f787f30fea36a40428c030692161c118863f07fe0fe41f589531026213c0e1819f844a331c0c28329085905863fa87ef0c9a18fc1fc83eb0ade0cc46d281890859022609487ef0fea0214601864d0c7e0ffc1f58229198e02240cf81871b4a05842b787270fde1fcc3fa8da9010a300c2c382310fca4a2403492e8833f1fbc3f987f51b52021460183490b0e08c43f88dab0fca191c31f8e1b0386212440689650f561dd42e58e0f0b66369a044c1290111067640989048113121c04441618fea1fbc32883ff07fa10c402c842f1b2e05246c48bd100e603c46da408981121fbc3fa863f07d60ffc1148cc71c6a382c1048e2082531fbc3f987f51b52021460183490b0e08c43f286510c9a18fc1ff83fd0306015402d8063038605244258bd1101e22f448e927d198e04a431b860f0c16365c6d284cd036210b41d883e108a60afc69986dd0d2504a63f787f50ca20ff41ff814917a2193427184531b11021605b87f10fde1fd46d587f31b521f9432883ff07fa02140b081a100aa069c0d4805b04ca331c21687531b4a052463a822d067a0ec42bc860b0e5a2f442f2838f242a498c0948dce82c302dc0428161006e1fd43f78b6d0fe236ac5b787e5004e084c63a819b845e17941c7929b25b905863fa87ef0fe636a40cd8161033e06746638c751b4a10b43a9872d1c6e076c8dc8d7e91572054457483392e622aa132d2b504c902161fe83f907e60fac042924a84cb1fbc3f987f51b52069c0d4842d0ea636943968eba84271fc43fa8264810b00c405b87f50fde2db45b787f3042620cc042802690670ffc3f887ef0fea36ac3f987e50c8e18fc1f5815d02ca058c0b082251b3e34ec3928c75198e17741c48dad25ba38d443281dd1026369c4b685c90eea1eaa109c3ff0fe21fbc3fa863f07d602bc1148cc7042631d4132c0d1019e1afa109c22d015e01a405b87f10fde1fd46d587f31b521f941fe83eb0bca0e3c96e885f101a220c45d88331a12084c681834705860f841da8d33055e093c13242138fde1fcc3fa8da9012602346c48bd1058a084a419c7f10fde1fd46d585e5045a02dc96e885f101a20cc057806907fa0fac06580d317a22f1426f8133057e34cc94b82b484271fd43f787f11b56179427187e50b0608bc48d86370c16369445d8833071e19341fc8133025e01a4039821318060f840eb833d035610b2976c7f50fde194432383ff07fa0fcc24684670166118c6d38147040a49f46cb8bd118ea331c07881dd1bd94bae3f289650f5d4ba61a4875f038e4b9e4a992e59246213a971c2c10de94a269448e88a5c302cc02e8026a5bf06ac0eb52dd871e07f296dc15d0a254b663fa87f10d714b5e31b812f1022247a96ac86912314b4e425894f123920de057927c9023204441b4085810e02120d0c63f07fe0fac0d08224810b021434d52d1926221a64b98868a59f19b437152cd8e6e4b2e44b893f92b224fa964c26d256d4b1e28091db05d9229645282f4a58b1fcc3f7867b0ea14b0e3f987ef07f20fac194832b0e0e19ec2b2874ea58321ec8e382eca57f07240ad81b8a57b0a0495b52bb8cba1a4a95cc0cb004d4a26326865108a61fd43f987f10d361a4c95686592511348e69183051c854ade11e824aa56b1fcc3f8816f02da1c92959c72d1b494ac63f987f10e3e4abe0ba871ca39b18dc3b1926512392b6e00c801700160c140bb808504950226691830501122b6c03292ad0fea1fcc326865123992b6e3fa87f307fa0fe41438ada81131fd43f987f101124abc3494d8b8fea1fcc34d40898fea1fcc3f880891b154abe32b86b6a54b1fcc3f8816902ce1c925fac7f50fe61fc45fa869302ea4a92956c7f50fe6194432683fd07f20a1c22986730d254aae3fa87f30ce609e434a52a9902a20ea952c6590e3d4a8e1f088bd101e25343b14eab8fca252c3b14d91860a00ec1264d8f8ca20ffc1fe8091029536363fa87f30ce609bc34a4d6586560c542164bc59aca2f143f887f50d7e1fcc6ae82411b171adc32b86949acb348c7444d5d8fe21fd46ae86be9a471fd43f987f10e3e197c35b4c5b90be259c4244bc58fe21fd435f80b70fde363c3f286510c7e0ff41f586b7252e1a7c3508d6518b6035c5e28233059a139437a893b102620e409780ed056a132c69180f31b1535963f787f11b221f94323863f07e60fac11785e5071e1ebc4b6881310ca07ec1ba85cb1ada077c6c64d63902224da6aec3fd07e60a7246cc95112722362041c083004d337646b894f1269222e40a888a97eb1fd43f987f10e3a19643494bb58afe1d8a216cd5d0fde1fcc6b187f51ac2)) (q (ReplayFast.packedGroup 6 0x1fc6e3408787fa0fcc043419f8fea1fbc33b86e082cb1fc43f78d351a5e1ba468d40b98ca2191c2468d22810f0c1414e40858fde1fd41ff80850c8e0fcc043820518e9021e0b280b9010e060c04287f50fde1944323863f07fe0fac1128cc703b607746bf8da70b96171c3ca91c91bd23ac42468477178905a64b48125901e04920b2c7ef0fea1fc46d5838f0bca08bc3f2929c824f0a7435c40b988aa1fd43f780b91b4e1fbc3fa83eb0c7e021c0c183ff044a331c30281dd0fe236ac1c785e5045e0fcc0fc885d102e24442da87750ef6067a05cc7f10fde1fd46d5838f0bca08bc3f280b925390496480851c81731fbc3fa83eb0c7e021c0c183ff044a331c1f9820b03b635fc05c8d9f02d21dd41ba40b98fde1fd41f5863f010e060c1ff8225198e076c6bf8125024e300c1048171017202cc2338d231c1502e60b287ef0fea0fac31f808703060ffc1128cc703b635fc0928b6d16de02e401341278fde1fd41f5863f010e060c1ff8225198e2db45b7864d030e06146d2842d0a0e049c2b5416b871e17943d58e650ebd05963f787f507d618fc043818307fe089466381db1afe082c3f88dab071e17943f98da90fca19341f983730eea170c0b48d9f02d6059469d8c030686161c0c387ab1b4a25942b5880d0e4e252c3af41698fe21fbc3fa8dab071e179411780850fe636a43f2865107fe0ff42bf87ab12ca25b440688131092246c432863725ba11ec5e284611b2e136426a8bd11b12052c6c7808f00d2340c6018347038d05863fa87f10d7d04961f983eb0d4e0dd205cc7ef0fea0fac31f808703060ffc1128cc7024a021c104818303e619341fc81610172075c56d8e0a817300f43fa87ef010e053c0ec865107fa0ffc042814717a208246e980b900122004401889b002e002c0ed81f3180605dc0c282f305d637f20b0c1830fea1fbc5b68b6f07fa0fe41f983eb00a6017c02e924b1806061c0c281611b4a10b4093c66f0e9219aa092c7ef0fea0fac31f808703060ffc1128cc70412021432883fd07f20fcc0928969101e37c4029805d0296492c1438bd11806340c0d08d8a824b1fc43f787f50249048e32886470919021e3fa87ef0fe236ac1c78087101a259409141259b560e3c091c5e50fca1eba090c38f0bca033611781fc810f1fbc3fa822f0fe636a442480871806161c1a481c2810f1fbc3fa80871a76252c3f98da90fe20fe41f580cd02e638846cf857f02420cf4216832d0e0e1c72090c3f91c420fac3f787f30fea36a43f2875f0e4e0cb42168eb7106d033604287ef0fe61fd432883ff07fa03345e8814b011a023c34d40cd8fde1fcc3fa8da9019a36942bc891b10d61fc46d585e5045e02143f2812107a20cf421681a30392331c30586370432049c0918db08243252c3f787f50fe636a40668da50af2048445d87f11b560e3c11787e507e60fac1f0875f0e5a10b40d18cc707560dbc6bf412187b21fbc3f987f51b521f943b140cd8fde1fd40438d3b12961fcc6d487e5035610b419e8173176a367a043c8bb10d621243f887ef0fea36ac1c7822f010a1fcc6d487e50ca20ffc1fe83430112300c06686290af215fc2c18da51b3e36240b28087034a06ac663842d07620f8410c80ed028e2f440908124810f02143fa87ef16da2dbc1fe83f907e60fac9258e2102e2348c04392ed004d04863fa87ef0c9a0fe41e982c90242340c10c8093198e06940eb41258fde1fd43f98da9019a160c6c485791b4a18a4424808918060d0c45d886b0fe236ac1c7822f010a1f946ea81a50356331c21683b107c2086416481251a06024c6d840cd8fde1fd43f98da906863aaa044c343045e161c0e140858fe21fbc3fa8dab0fe636a405b8085180608c42c38349019a18c406687ef0fea00dc0448b6d16de084c013815b254a3882066c7f10fde1fd46d587f31b520f5c663808518060d242c380b70fca0fe41f58183030a10b419687270ebe252c406885f02d2033463a41698462179496e40cd8fde1fcc3fa8da9010a300c1a485870fca1fc46d580cd1a76060c1eb8cc7030a10b41fc83eb065a1c9c3af894b101a25944518389006e02245b68b6f07e60bd41098027254a05a471a8d9f0bba1eac3ba8367033d212e49c888681a306b494040cd87f2034406683f31b1a0c1a068c7ef0fea0f5c66387f31b52021460183490b0e1fc46d587e507f20fac18280d11c260614216832d0e4e1c1c3af894b101a4ac442540d19a4600dc04487ef0fe61fd46d4808518060d242c3823116da1fc46d58b6f0306056c0e1802710920344406884b98ea17941c792ea906f1fbc3f987f51b52193431f8e230ad64aca217c94f10950f5e21780890fde1fd45b68b6f006e0f5c0134761806e009a318cc750bca4b7462d81c2886322f41f0442f87fe20da1ebc63f07fe0fac950419f86e635fa066c7ef0fea067c217808916de2db48ef87f50fe21fbc1ff83fd07d602bc1eb82af24fa34cc66380ef17a2033406586be833f1fbc3fa8085180638643fa87ef0c7e0ffc1fc83eb033d10be3fa87f30ca219341fe83f9007200c41438d8b08a610ae338869487af1fc43f787f51b56191c31f83f307d602bc05891d506ea172c7068d7f0ef6369a132c69d0dc1084634e86e283430b2403887ef0fe61fd46d483490b0e08c43f2884b110a25340e281830342) (q (ReplayFast.packedGroup 6 0x2fd20c0c7ef0301246e5ed8be0922f08bc90a47e584621f92409c7e9102524563f692e2918b0d4c91e47638fd61d8a3aec7eb0eb907ee11781fa83f308bc0fc47c38fce1f0a3e2c7e70f8904ae119812a825b08cc096475f8fd61d7a3d4c7e90f5104ce1198132825f08cc09746f18fda1bc2377c7ed0ddd1bd63f686f4838f08c40e341c1846207020e1c2310385071611881c48f5f1fa43d747a78fd21e9a3d6c7e90f59219e462886691b7248c48a48b79246236a438c92310e1202645b8808913f22dc44f485b916e216a422c8b71089209e45b8826904322dc4104859922e2162421c9171085207e48b881e91e324e447848ed927223b2449c9391125223e49c888e921b253c4864901929e240246bc94f11ad22b64a788ac9227259c48948eb92ce23aa459c9671165215e4958856904b250441242cf92b20b3a40dc959103518de49286369233247c31b48c1923a18da45fc91b0c6d225648c863687c323041f047f7917e0f82167c895059d00263fb80089013202400447f98ff2002210ac22d0429085e1168216826308cc0984219845a08626c7c4e110c9213e3f7884e902b1fc440a485f8476217a40bc23b102d092e11e824a8f570e243d543ff84660ffa3fdc5d90ff5362e3f692a69b1300d49644d7f80c64a426b8c40725b535be2c8927e9acb08dc9424d5d846a4a0a616c353185934ee277926e9a6f0d4c922414b8476052a0a2c23b0289052611d8148828f08ec0a34205846e0812237c40508dd08a611a8228844b08d41124513880e144a288c4070a2110e62018438886b100c21a4437880610da28ac4070a29145e203851688d710142354473880a11ca12ec23f04b911b6202846c88e31014238425f847e097a130c23f04c11f8e3f787e28ee71fcc3b94249847a0922123c23d048d093611e824c844f08d411347e18fde1f823efc7ef0fbd1f763f787dc8fb71fbc3ed47bd8fe21ef241cc23b107134d61cf92609a67015495f4885929e2212461c3e10c6e475c46148b991720f82697c3e1118a230a691c6770982346e02f92809a33117c9168504899f05648f444c9854643ea15bc4cf0c7a1322159c2b307ce0ada4b9c70b0cd522464b988908dd301443744d1782b2140249bc4e50c6e247c49c8937254d344e46387f50fe6194432686932556114a684c7110cd5330e02591ae91cf1e0c91588e699532dbc24b8e02900320040044c7180c206f23a4c1b30e9206d262dc11f01fd313e46391fc986f16c42814c038b6214125fac53d084d2f462d8919c8ffb1ff40044bc591e224e44874bbb884e1cd446889439256250a4aec92b12b92ed6013817103692dbe5da8b6f1d492ee672f82a31d052ed624d849d1d392dbe24c8eae95b72b6c69b8e3095b716c42d68e2e92cb01448fd919a92532504494494da386117a493c0ad122316cc22f490584b22016004880510f921ae028886a91bb1f044a089290d9d231e8ea88c6919b013c45d48c78cda19bc3398e831d263a343e08888917b1e0c9058504810b02143fa87ef1ade1b146b848bb884e22be00488cd12b21fe2451c7f50fe61fbc6898d1b1a32345c685872b0d863ae244dc95924e5222674683fd07d60fe41f992351aca48da443c7c10d9d21fe4ac892690e7123c22f486ba40a0962428c30904b1021636486c70109027e6488bba813b027c005809c88d311a442848658fda394242fc2db028d213e30b87e2907718742b3483989f20b8c0a4483789de17a432a46f38fda1bca40bc4f7028d205638d85f10f79204e1c787ac830318941e687e30fc21c34337923a82f70604007817a901f162c30d84e90ca92036345868d0131200e31b92d504311fee117838103be07e23f2c57b030e070a125c03b049507f611980bd0bc607f23d5c7e90bba1eba3cfc009238207a23cec70b080e057429385148f2b18dc96981c28dd321fc12b450b8cf6142a318c25b055d142e38791a888f720ec234c8c511b911964278923111209aa21dc6510c9a114a216c93b0857248c41c43ff859a139409743d782b606d21e8c70705d719bc3354245845e4a7a0ecc92310c9067e383866a82cb100c338843a82c31fd43f9842a810f46e40434123824631c462781e51831048e0cf8ca903ba35f205cc4030ce219aa043c647010e100c3f987f10fde18fc05c81d90b961724109870b15e6059438f871d0a16009c122812302c107663f887ef0e121a7c3cd416587e60ff414e8d5d0247119496c40b981721fc43f787090f3902e632383f307fe08143f7865107fa0fac0ec82131afa02e40a3927d177232a40ee8dd71bda02f407880ef178a35c40b282b50966048a05cc0870172100c25a86a108e5094e201815f0e164682109ce2b1d260d9c73641d98fe21fbc63b8c71189e1dec74940b5902a21ca043c087016602e2043c7f50fe2021c05a816108d21ae20d0d20d0de9067e0ef81db1985021e1fe83f3053a363432383f307fe08141f583fd06de02d43fa87f10d421adc23387ef0f3e118c0cf82b502ca4b0c216808704a2397a043c3f307fa0a74961842d07d60dbc3f780b50d421fd43f886b708ce1e7c231819f056a378432383ff040a059423a801f003a003420187f3010e1c94125871f0a3205dc32c8437012606fc21e81a082cb1fbc0b28c36834300bc20d88c70ff6206c72f8df904a6) (ReplayFast.packedGroup 6 0x19b4731c6f70dc939662f485ef0a29395607480e305b60522724c6f70d75369e023920124b2040c6d38198810b02149064e43810a46822dfc0850b7d20de0428836901f021440748c5810a49c232ac08511891006042865486f30214200437786ee0f8c1bc4e3d8096108a71cc59d091e11ca463c8c7198131360ee8c4c9c134b743794df98c220ee493c4dcf87721f12646c9710f8932266038c8d03be32226d2c5070b8d363609a80969a2707640fc4c4f83f60ffc408886297b70d242c3875f17731bcc6b1895090e721cc9404b6f8de610b40984adb8a7a0c64374491f8aca0caa463cd7b03b631ba451c55b0a2d22260b881b88feb09e415847f380ca097a3f8c057004d1fbe03981b08ca3126402591ab2531193603284388c7f02b46d2443b8e1a15aa1f5c03507d50ff610a80b50c6d0fae1368248810b021414f88c70fea1fcc328864d07fa0fac34a86930876344c22982b1050218fc2478e3d189e392221dc43b1b1a390a323c15923c918fe46387f50fde0992285c26323f5118e34e866a8877021446387f50fde0ff41f582b1055e1a7426086e0824f08240814087865a097a042c0870d42021421d8403118e1fd43f8866b0d6e121c09343f98546012412a43f380b200cc013421195461b0c54e4087a3aa021c72c80870876100c042823d118e19ac34f928b1d79021e10880871d050cc628488be8427362c21683fe810f1dd4042843b118e0cc4043888904264a9a198c3eb07e60fe41fe92371cee021421d88c70fe61fc43f7850b258a1d3c73e83090a5e16b40ac850511f6227c17682f30661084e3ba86470c7e0fe41f5832d0426057c2ad85cb0a2d084e3ba83f307d60dc43f786470c7e17141098adb1af90cc638f8e88810b021474440dd8146373a069c0a317b5021e74987c11d19021648f87f50fe2197c35c86b70cce10ec2018211118e194432686470c7e0fcc1f587090e161c1c043848d01b60374069837104260214013815b0ad60894940811109950216328863f07f20fac02f806300ca132c198808482c3118c01340878fe21fd432f86b7090e1c1c384891f010e10ea042c0851145021e7498b6f118e1fd43f983fd07f239540b086930f8211340438065050d2dbe74687c11b1a222248fc2111d0510ee9618df9123e08449618ea51a26398c5b78e090fe61fd446386930ca218fc26291bf08752dbe5b78bb8923f4b0c48f8df897732ee46274df98fe61fd446386950d2619443268453050238e248fc7f30fea231c34a869325861944108863f098a10ec14091bf25c637e448f8e48a5c71fd446387f30d261a54689843b050238f2410c82111a9247e3f987f5118e1a541fe83f9049e313c14391bf123d4b766b18978824f1fd43f883fd07e608f43318126a5b709b496952d98d3e2ed296ac6a10162121c23752d380ae0972964c8f112f14b0e35088c70fea1fcc3f886510c9a0ff41f986930d721adc34a8453090e0a0414e4211918e1fd43f78210a57f1b7c3f143d9846624644608811085e04c41ec81c6a56b08141cd817ca56717cc1ca8204a563179c2e552ad8166009a955c58d0d254a9e0328260a54b0f2411352a18b221624219529f82be144a94ec8af08454a6e21e8696a52f0f0c948c34f06554a2616a814aa50b1d6c39a4dad853e36b2941c49708b549f613791c104be4adc1a583c3065947a602691e8a4e718842624827818e209c47451fd82b247f2937c3830f5a498e284926c9ccb0c24732526181e604c246dc3bf06dd22d646d88b4a4bb1a8c8f9524b847a19aa922c31702a20bc291ec39106dd48ae112811aa42b0c1495b520d87320b44200520b807609226f3c677086d37966f38de50801364611e8d90a3fb0c5417651fb85e64ada8f4d2b70e42098c3ad82570e6a475e4a1887aa38319cc8e051cfa4ca1d8a8e4c04d04ad38ae0a98537063238aa6f8c039050211346f851c184de097217dc27f05f64ada8d2c039234946e6140844d0d2d46be3388436a35b125c48e51a18ab635fc21c84e9234146a601680410ff9468621c8e6d089616fa075d1c71001039e075800d01cd3b9e0a788089d771e843cd83c7109d3ae6018809a9d6f0d443b943338956111c21b432f86660f941974eb182ba149428a4eaf862a3b9a755c59d0a5e39b274ec6970d260d6c3b945bf8b7216fc32a4e6d8e22145a13bc27704b9399617982ec9cbf117c728d22d0a0538de02284249c6b09cc12e4e3187461e8234dc7730d35365e2d78d969c5f23dc2804e2b809a066212cc319009a0962711d2590331388643883e09c3721c445a4e1980a21092709c8f11231383e2c687729c1b22cc9364e0b839200cc04d4e03865637f61a781b49be304d404c4ded8392026a6f4c04b093246b422d4de1839202526ebc807113a0bb26eac94b1ba714243d64dcf823e03126e5c04f0849371e28c82f30e4136d60168ee09b6314cc29b90069b5b0c241304da988be369e297848f250136962d784370872123c2978d9788be48b44ac4ca9858210c25fac041100d2f8638487b30f412f6e01f811f00561ff441280c49137226c3fc494f8096253a5dac23d24e9259e178889f11d11cc63df873092b316bc8ce494f8932109a4a0c08f029124e62f485c892570ecc92e492582b62ed20b5c7e902d5248e3f491ce923f1b04654491d809e)))) (q (q (ReplayFast.packedGroup 6 0x34bc2848341192e1c5c4638cc10f5d31ae11582370f5234bc637834118471c5c61c42f5846a08dc7149387140628049e2812318220eac5f2822b06ca329c1b3871718720d04936925705e907de0fa8e87270e1d940fb4bbf846a08dc63581db197907de11a82371c5219041f487df02462f9411d82390dee1a34345809d03ee37440388077177d07de11a82371846076c64141f59d0e4e1c7148235046e2ba457393c5024607d46bb8765279107d611a8ca1046e38a4743938715d22b9c9e281230c221f9c65f823b176e08e45fb8c4704560b342728d8b127624f421581f519be1a446b380730b0a04cc0fb892083eb01c41a2813303ea34ba9e4c23b176e08e45fb86f70d1a1a2c66f93c7813a01c46e8cdd11b9a1f046e253c58c820fa43f087df0e7e1a740cf4d798eca3a1a636ce2918da35e2463ce29046a08dc46353c3815a16bc9cb4c6d846a08dc63653c1862a2ae29dfc2350472002c00781b4a77b19f433553bb88ee1172967c69d0dee4b3a9dcc675033d4ede33a8462a76b1c3c2ac8516a76712ec9bd53b187f60fa4157867905694ebe16686f2a75b358c37a51f38d3a47ca9d5c7c10e6d4ea635080b1090e11c29d3c151100d4e961408248a7471d94349539d8eca1a52933c3490b0e499a3fdc1d90ff54b9668983e09c1338243e24dcf8c22373a461cdd50ec5083e10784e5059a230c1f081f708564b941ff82090385083e166820f041634fe1f092e5038532fe5738ae9046a328411b83b90762048c69f864f0c820fa43a1939d1d6d329638b871502f5312e460890d0a812f7611a8237194a07746254911846a08dc4884bd5846a08dc11c8bd503ba2f72636cc6d03b632fa660c1db0bca33025f2c235046e08e45f281db17ad38860c2833b1c420862653c235046e1df43bc88c6989b08d411b87771223313465348e7815a0d9c2d989110f82239a9d0d33d08012f862f48be0a73f184c2b44195846208b429a8194a73b1f7c90f87e29d73051c75c8148a7370b6c0a5539981520554404539782b24a529cac8fb0a094e4e90192fb1bcd4e460288808a71f0c9c986410389360a8c081538d887213a4940538b87420b4414e52518e1a1a7c3d14c03980616c4928538988e2139c23953878d3e1c243d887a0a70b101c385924aa70700fc24d894ca703226447a82ef0a060bcc28c817ea6ff18943ef537d8cbe145a971c4e70e2239643888e6d25c614528f3c03323cd4dee3528472a34f00c48d353798c2a11c26dbc4431b6d477e02d91dea6ef09bc12f491f87ee08d41f4823900c606cc48f81b4a5271f249495375847608d41fd83e9022e044c02e82b0a6e714dc8ee5371836606dc0318566a6df0c1c0bd536d8a6a0c4c8ee536b887a098c34c5369847608d402f84b502254d9e21e8096a6cb376c0715361a6c2028471480a51bbe08ec9908e40a6c700dc07153619cea02b4714535f8eca1c7a9aec1f9042a21a442e4ddb806e376a218c42f08614d6e07582f09bb70fdc1f883fb07d200ec6ed535986a60d2c12f535780720a641264da588862b6a08cc5e70c26369208bc117002a04629aac44d00b210da42fc095013613dc42f535386964ada9a8c09b012a162c27b8400a69f0b3427286f2a69b100c20286d309d613122b8c3490b0e07140d3c1a7026115b62b8863b0ad94d2e2038403080a186c263864b0acd4d262038403268f162c2b3534581de0ed410c534389be176c460534186921d7a99fc625045148be91783bf044e155c30c8516986f055c61b533d8b22162421c533b8c7219142654e5588e212942588e550bda1722148c29705220de2147c28f052a0de299cc3c70c3a4cde3a587e2902b0e7440a5335816612d42375333a5021b9437386a323a94cc63398696a65f19f4923532d8d4a12ec237532b80c20c8c13053298a6a1402993c4f70d2d4c9627b8148a64713b430a84cca64300e4243829901c945be136803500ae19cc8e092b707d645a612f83c3069602128b3c82d119e108a7ebcfd722d2126c24e9166a2d345bc24c9168a63f0f3431282269faf3f647ea84971fad4c26339826f06ae0d4498492b6a63b05740bc52bf87964afa98dc62126330f1c3ef5317886e4a0497dc61325f54c560ad91a0a627187c9524e5f8b5a397a988c6770dc94c3e1268353049109f601a827d256d4bb603292eca61700d4136930aa61b017433c82ab04c14c2e1248399256d4c26005825ea60f019494053058b5a1412981c6210fc120a640c8828a57f188495f52a78cfe4a9a980c6150c36145a6cbc5331b2d4bfe3399274a5fb170c73652d384f24b4a97dc58b106d4be624d845e90570f140d7861f0451040e22f882b02054bde31186250dd54bd616c839306f14bce13786730d314bc621484c6a5df08ec11c8057006a09b404a41bb8cf606ea976c67f086d4bae30f8222a5d30664213884511a94b8e2c492dd8c361002962c6750f921d3a961c5c308e14a2e1df8619044949e61898151100a095a938c7451d6d487e351866d24e948360af855d0e1e144a8fdc3a7066e49b28fcc3430ebd475630e91d4a3cb187c0d783c5044947561e3874b0fbd468611e91f89d7b0b8c0a54ea58b1616640dc4e9383fe00dc0bb41bb80c6159494041b7836e005c0dd4e8d8cba1a52744c70d243d3a0e37b866d1cee39f61e586e09cef) (ReplayFast.packedGroup 6 0x18641114f9d9f3e3e8c24b8f9ca4f30f241145271847208dc0bb526785aa052291fc3cb0fc1486e14d829306f147ee3df8750a3cf1f243a851cf8b5e11728e6c153265146e62598473272611ba8b7c04d1d1138e68ce8e39084d3b9e031844b0a9e10e275ec5e70bde11c2744c0ad1dcd3a0e01b817c9cef163c0be4e578a96144a721c4271c721412710c48f182d37e62e18c4925c611ca6f8c059089a10e26f5c5af015a47126f4c56500c610e26e8c5351b2f0d9c2d891dc890b12142004d8d8b92048a323c3670b62191a6bdd2fb08e535e62c784329aef0b5c1574d73891e4b526b5c8f70a05359e1188e209a7305649c0492b8fce24aa49bc7ed126d068611981a09a0f08c49334cdf809a49e2660c04f25d132fe1168df8997b19c472147f7874e1fda659c0ad1b2d329e33b93329807055c6014ca586fa47ea651c0ab1bd12f5e3368bd68b9f0b342e748c78582231a0cac04f032932861a69352993f056c8f340dd8056037264bc6a31d1132560188d8c991301646f842458fd20912641c66f274531be337939c98db1a8c9494c6b8b0e4d02451c15f11453196058932098b31a7473b4c4d8d3a3a0a624c6a72585311e386921a988b1c349624c3980a20952615c67123710cce33b8332902717944094b8d80c22e32614c0b326d1308e33f9306983b18849a64c178ce24d5260ac3cd26fd30461e6933e8c9b19fc3264c05a5de45ba5fbc58d24e12f9627c8ebc97bb100c11f923e97af1bdc34a4bd5893a0a8c4354bbf87ce0fd41944bb78bb611f22e7c4e5025e10b49d745cd8b9e18e42e64b9f8a7a10925cbc92910f12e3633e832704c12e1e2c1875e93d717ac3de495185a20aba491c03905320922488c2c10de51fde1be83370fed231e36386f28c630b4c1e186308f53071418e8833108d169e30b87e086cb48ec3de42f58c820fa4337866d0fc5083e21781c483ef1c3491d41f58bca1eba091ce8703ee0d942d3812307160e1c1c78d071a7235ec38d86b51ae6104c6b5412383ee08d42d38ca1046e38a4743938715d22b9c17a8123077207d4636823917ee0d242c3823b176e1fac115820f1a0e0b14951420f83ee169c1158e29046a328411d8bb706ca08e45fb81f518da1fac1a482371d0e4e1c5748ae705ea048c1dc8587041e35dc30886b10d66231c6b585e50f5e137c19845a786ca07d40fb8c6d1c522f942c383490b4e248c46345a79c5207dc11581f518da0d941c08be5069208ec11a81db173e08dc7439387146628c417a8123075a169c5df87eb0d5e1ac46598c89017a0b143fb888f0515169e3f581a1859a13940d0436583ea07dc63687eb1d0e4e1c714823b046a08ac11b8239140628046238b8d17ae30442c3834905ea048c308836506fe0e0c1be8c2b18de30e435a871b18b231948e7934286cb0d9411a823703ee30447148e87270e280c50082f50246184462383ab03ea31b411c8bd70692161c11d8b8d0fd608ac48882c5059a169c6158bbf118e1acc3d48c590a12137c2f088be92231fac11592a286cb08d411b8e291d0e4e1c0fb8a0314020bd40918c4718220eac0fa8c6d04722f5c1a485870fd608ac1b28ca72546169e11b823b171a311c71482c5059a30ac3588bbe85eb19041f485a683ef3a1c9c38e290c8208d411b83e903ee077c0f289d713b20bd43be81230b4f1f843ef8707276d0bd671481f703be08d411c823703ca2f4c0fa8c150692161c3f5823b170a3a1c9c3864104560fa417a8c0b09be17543b1895112a6358c4908d8b0c06304c09186f70fc10bd611a8239046e2f4c60a83490b0e1d8c11b823b046a2e144a589510a12358c2d58c170d5e362c60941f783ea38a411d823717aa2f742c3834903ee2e1c17a85a7188a1d8c4a589510a12358c6c58c490d5e24442d5c5d70f4d169e11a82371812181411d8b8717aa0d242c387eb0456137c2ea91cc85eb08d411b81f71812181411d8b871c522f540fa8bdd0692161c3f5822b0b4e0bd462284df23990bd671485a7046a08dc0fb8c090c0a08ec5c38bd503ea2f742c387eb04560bd44a589530a1224842728c490d5e1acc4888c290f5d0bd67148bd503ea2f741a485870ec507de7148bd503ea2f741a485870fd608ec11a822b03ba17645cb81f712220bd42d985ab13d6327c3578937194527ae26f80bd117e23ac23e42f5846a08ec5cb8e87270e38a411b876312a2358c6c58ca30d5e1ac40738c9f191202fc6f541f79c522f540fa8bdd0692161c49141f59d0e4e1c71483f7046a08dc1f883fb07d208e40fa82f517aa27ac0ee85d91432286c9e2812303ee2444626838f0f4e25a49248c0502f60c1472b4c05846a1c6464a834105ed27ae71482f5270e08d411b823913d227ac9e28123194a08d411b8c090772181411d8b8717aa08e44888c4d0bae1e9c4b1896b12e2358c3e187c50e4e1b046c58c490d1a1a2c9e38c1c85eb4e1c714823b046a08dc11c81df03ca2e144eb89d917a64f14091877d0c060eb40fb8c1707061ea44b1896b12e2358c3e187c50e4e1b046c58c130d1a1a2c9e38c0483ef08e411b8ca483eb3a1c9c38e290c8208ec11a823707d207d45f281f7177e1fb46bc87df02460eb46418b8d059a362c17a893d12661424635838306fa308c6374c838fda38a45f2823b046a08ac0ed8381173e0b346c5893d1266)) (q (ReplayFast.packedGroup 6 0x1a3c35f4da9a54e21cc9fc8671002e4fdc05685af0c7e36a4a31945d02c6523aa2ec315001e05340168043100e21f444e945f04ad36a6a2e9491008600b46d45491889a056c778548f82b63b92a42c18324f94a9e33f8017001e45a432483f10c82171c9538122a4fb005c007927ca903171c091546984de0922a20c88504d1504e13792b697eb00b45fa4e55841207c2439c873217619eca3f915490e75204a428873005e00b420c94130d423952a09c14d290a21cc20c84171ca219eca094e518b5e39448e74873a902521433d802500465104335870d0e0e21cc9b4946890e719ec4399480a8831a8433d8873802e21cca06941290e719eca0988731e3651fc77c5413a17251fc8a64e55804619ec012866b0e1a51049b48e5502c63d4c7d482092825395672a8ec4a8d305348b18fcf06ce16c4054935b28d152368b18f6d06ce16c40529410a91711c4091848308014d6e026831326b51aae3558722a82301048d48801272e21548e3941090e716bc0568872831b0bc40c681f0a91316bc6d454878e0e421272ac00f003a121c72a4da9802e0534404939711d236a2439c041002e05349cb91a90a5e238c4395485a0ae19eca3f9084a80719eca0154839212150aa40c15b205e19ec801947f804a008c0cf8707060a36443b286ab0e3d36361f4864907e20dcc6c653838b5a02ac9c1547d8b5e4482a3dc87d04ad51e630e87e0a8670c5ca194d098d46342207ac25901ea38aaa3bc313062e448aa3ac15b2049063e0c781f0a8e70574840545b8152011c104945b100151c68af870922b551be8a88709229951b60ad9032a883005c00e9440916b16d445a836ca8d71df439b5469829a00749fa910325da503c7e74d7b886e35ec94054678b620d9ca07c0a9008e0824a078800a80b50143a7546582b64002a31c15b2029518647988fb233e227c8e4945f8a1647f29efc02f27bd47a632c830523d151760ad902281eb03d4404545b90820662068c025002e008c007801d22d2470413783e907f630a412f82b50966034421d5459a2d247041f483fb056950ae2b2942aa8af14dc8ed924487d74bbc1f5545581563ed2a29c707288d51461b382f0a853009400b8023003a50a40ad843aa89f485c10c80b5816a25f2a26c15b1f0d512e25986a523724a0433583e907f619043278c29055e15ac3a386eaa8931a9c92354478eca1c826bdcc29096a35ec99a443b89661a948dc92810cd624e4320864f0875511618c91d8a887142c176544192724a02a1fc66b0e1243ca9a9c7650e9d4c2e2d9845c82c70a04125816326a506b60d6825ea5b743fc73d916887d74c2c96d826d07d6097c95b82d107864d641bc543d896a305a8b4d1c104de4adc8b48248a8770c6412b54038eaa1d3ca019280a8731e641e087e2994f13041558ca726194d563539354a86f00fc9cc51b98d4a46e2a1ac6a3229550ce7ff831320ed50c61b390c2a85f1a9c6844905809a0c4c482542d87961b7c981542ba63e1d629b7c2390c920fc411b83f70c9e14b49b74275863e09d2a14c15b2059509e0249398a84b0c4c6eb4da7815208241518da70ff1508e09f837891b31d7c46c844489171224245542183fe0de2a0fc0ad22615076056914ca83720141fc5419897e12b420053d9a7b20bc2a0bc5af11f623a4a0ac9590a5e4a0424791b4a827000c000800f029a00749d492d5090e1674247850311e623d4900885501fa07ac08e81f301c54da600b801d262d4d569aa85c10b764da2a08c1f103220bc2a07c85703e15036226863ea6ab11cc9aa8470a8170f0c15752538412494a98bd335096a30a498b52ed98524bb2a04c31323b1501e1b39146a80b1d54a01c3c72605500618b93aaa62f4c5c23952eda66a12d49768d7b1845473e05691cea7ff171c3d153fd877e0892661c49919854fee0ad815d20554fe60ad9028a7ef056c7fc53f582b640ba9f9c89705e1224644882a4a7e331ac97381c4a7df06440f84421884225629f6c04f115e372a8d5d1ab08b54fae4749282a7af08249eb53e98c4608929f3c7c90f453e560518f949c7338e43ac53e5814a20229f1cdcb23da47329f0c02f1ea524f6134888b911624f29efc0a5100d4f760518806a5834b0412b53dba40203f29ecc1f110b222729ebc53d03314f5608e8098a7a7012c05488069c731efc3674e23862638e244bce23112d38e60cc884124b223444798e38a79f012c9e753d1826a03828fad1f50a014f3e0548808a79b235447d8e38a44b14d49128dcaa79714cc21253c9808a4f1e2218422a78b056c80751dd91e6477492c81e103314b3618b92cca75f227c4b04d6b8b5e02b46b553a78c72191426253a3879208926e5c5351b954e762998426a72718e432185688917122c20053818c2a4ac29bfc55b08714da6058848108021294237493988e611bc3098938a6ab12c42405353802e003c226809aa69b0c1c1cd8178a68708dc11d80e0a68314d402791f6a67f013c9d3533387220c1a994c35502f14c861008178a3b7476c280416782ce03a2983c48902820392974c03709160804074408787ce0fd41398086a5c7113c04c448587760de2240c48109094b76258855302c938de2218e36a58b112404b52a786de48cc1de92a6a58711cc9c492dca5470ef4130529380ae097a13ac27504bd3e8e1e486ea9f3f) (q (ReplayFast.packedGroup 6 0x47a488293f9218147a6012802323d147f6a098194a3d319cc93e943ea3bb21040f28198912f013c29a8317293a3dcc0f381e3112e49127b9c04f0a6a47748ce4ea7832a46a401280170046003ca098f730a323a9c01291fd22da43148b58537176a431400790fb063247a2a36c7b1259547f60128023001e43ec18991fc9ee746a40ca8025002e008c0078ea723520654a36814d28fe14dc28088fb29624f94862916b25b63dcaa58c04d221151fe8d48195282645b2a36c025002e008c007946d1d4f093c33992751d4d51b60128023001e491c87d5413804a008c8ed53f7a16e0fac78952cb8e461c74179875b05da4b2c39a51fda2861c2433591fd216e14dc8f45247a3fa4a9c85b51fda28a476e3379246916314cc8ed850111e623ec8cf889f27ee47f2453c8b106d90656453819521114fe618982ed05e24fde17982e5256e098c8f051db8a66476c8f553b98b121d529afc6a121714d060538f64a57b08b41188192a4db3d5496a90c6a2d319bc753d11321ae3a9c8b451cd82b649f2832c02500460f4483a48bd917a41da453c8a7032a05349fb90650d3a1a84841907f0b5a125c9a05065832a41ec29a88a9128a21f40c180250046415c84283d1210e49f418b8737280241a48cd87bf21060a7c96748bda4fa4192454c8d311f2372c20691cc81eb211440580f4914f06548d4907c914312ec62c488f883210449f14311881a4fb2133c305257a3ca20cac19504ce430c8b1946d001e060c182947f256e459493e82630502441c6d28f1e861b234c47c8dcb081e4732133c1952352451a105c6a5277106560ca9475032a52c42d8814d0a6a013c9a0922517a2123c205840d11f639449f2913125aa3d8a0f6c6a121b10656105819503da003ca09949684174fd40cac1ed049e52c40a683670b6214d48ce88fb113e0bbc4799259032a013c9f288f512b621546cb8311061a4dcc10541ed83da52c4133946289231c1c9af42cfa1824d5c7b741eda96216c41b384cf00a252ec1338025004605340f685030832104c6f5948927f20a3635083d083db0d9c47a88fb10aa256c44f93e50f021e0c17782f10fd20e240cd83b306160bdc0f781ed114202a430888690431099e1b385b1029a4dcc29a804f26da46746cb88f311ea23ec186831110aa256c44f93e505de053492c81950a6a16c4105c8bd0f021f9c1c482f71142229c454925712e22044425888f03b249b409081ef03da02a410592172682489414684910d921b0c221812d04ce0b3a9f2c02f27c952eea5883670b62440c9b693f4a96346a4897815b296152e63399168a96346a4a5894b8a8270c14a0954b9a352450c81385b126e6451485b947f8cde51faa5bc7070eca1c7293ec67324f94ef6822940f1fc5436638393bc9b6343646d883171b2d4dce18b9372a96b0c5ca59c53728b552c61b3912ea95f4b547a954ad8502248aa52c5b10b5e45faa2cc5b122fd46a627e91a8a82b1ec435b5369809a529440352db853236428ebc5af236946a633892db01a2009400b8023001e50548d49131226a1a849b48fc5216a44dca2c949b033e43e489d913905460c6429b825923ae4eaa0b3c4870532059c9ab54ab85be0522a39c61d0fb5510e3838765280550560688017003a46a48988e69237146a696d80d120f602b400b863f2352113478851a98b5e005c0a6802d008246a474488e311f6505296dc0d128e94a6e9d7878281d703ac8f5487384c64a6a068c67101a221cc96d90bb29560c5c068947322aa0c140b193571e2e3da40529442a8e70344a3951d1a6ae248c179826323a20bb2a21c00f029a00b45fa8cdf113a510a96dc0d12176034400b800f25b521ce068887322ad52ae06893faa94b14dca5254a9869a0caaa53c3cd0fc5529642188f91c56078c28254a386ce4d6aa50c4871e65527e0168f02a93b14dc18b8801272e21048e3819903ca4912a4cc3170a6e365a068c671293a5264068887321820c5c29b8d972186526c85f549d81a2415a653c6f7194d526e012802329295266068949782b6400aa4ac69f24e9524e14486ba81a319c4068548f87820dbaa42c0490152517640291d8a8731ec4a1c9386a89b467c8ec54298f621c8a6d4d2eb044612c49404da79fa62ed47e74d5b862a47626a4c0a31e8903466d48873004a005c011801d01a2060ca14824f28960c4c012800f029a00746d3853728c24a9c2828419081a1674350936908e612c46a48d9728b63f4c96c8fce9a9314dc0c1824f065e0c4c0129085291e420c96c87c10fb635242148d5a9b4f0c4c0268017029a421ca2e915d0d4200b49b48da71fa150a60688da910e60534a1483170a6e51343509369290a3ed40b1945b292300b4782544d81a2060c439927d20d150a6068818310e649f488240d181a2524418a8da9004a05349fb86a126d250a4a2693f50546012496c887706ce51b2a48c873291103466d480d128c5523e012948ea913056c8184da98ce236a2953c53728c2345a6d4cda9254e21cca44914f0a6e0c4c012907f1b2e454496c914ca9134a9c6d48873004a003c0a694890a6e51844ac85050b5a523e84292d9211151861899460a913013484380ad291200b4a2e52a7a54e43f46d492a710e605348349105062e14dc4ac88f911ea227447182ed239e0bcc23b93571eb551760b18f1c8d7f) (ReplayFast.packedGroup 6 0x46726d4c161080a05646d4802f005a435c7978ef8a1af3b2c7858f011f870c4c8e84da9880a220c6d48f2f847a0a326e3c5b1282536a63378455080a42dc57a935f07a12bd60c18663003247ec6d49316910719bc20284fd228642fc11e944922c64a4c7e786a125c105860c184fd11060584602940d1b62191e8d990d682c306548cd888315ea08f41408035256e0bcc6e3802f0832104420b8647060a060c1978069080a458c3538fc31e5e0c5c0b04fc3a48e444a6e3c2f300d20564a12830522c2450ca088dc695eb220c0c1832f032a2bd40148411082e42dc2268e2b062e2aec0b04af582b242fc4418af5182e351425a831703c252cc7d34af5a28a0784854488388aa1014441823f180a42fc9af90d8910706548cd866f080a220c014841915ea08f414092b728920bcc323828d22c52bd60ca919b1106105c208802f217e19bc20281831f8642dc6f8844d25d61a841e88a1d15ea0824a504fc381da3f0a441c66f0306220c2978df122861c1c3b287550e9e0f1c194834b04fa42da8cdc405014202a40528fc3047a00d4013805900a63f1a7e1d4af216e12d47d448838cde01a42028159110608f41408035256e51241799425051a371e8a1912d25263f0a441d0bf0e0e1d948528159009a50946e38e2e86c716740f5430d9ee600b40ac8313061a21f444e919b23c20bc417682bd06c60cfc135888324ae0bda8e5d1cb288d3dce027853502b20c4c8ee8f7303ce078c9f951dd8626013c29a815910024e5c8ee935aa8af0bcc0df817ca87b3b0c6d794b8a85314dc18b8d9702b2516c8d991cd1fa53a267449416a81b19cc60b8df1089a09e430d86990b1a15aa9b4c06522ca06348a751cd8d424732949c15928cd46ce2028673047e1a9c93a50b38ce609e49494f618806060c7b087090d4e2ed4335801923f636a4a148fa69ec342cc7b0940d1e1d38ae016802f0052065471590c0a33b078429b83171b2e441a0f0c53702b201349b4949d113a49140f081e724b223cc8ce4d4583060cbc88281592366453c6a280ad0a3250949ad82f306ce252c8b251b3862619c42018183236645943539275003247ec6d48fd12853082450b51b382b20c4c2d883671b2e503c2978d1b1fa13fae201935b25fe028405680a91ef6438c7f58039236538ae11e8f1d1ede113402c828107e6092406580989a8b05640268d6b229d07860ac804d1c560784a4e41618806305c226805902c23512a08c1590a6e0c5ca2d86710d4e35ec7e74fc39e3650f47e74f778ce201347bb911c991305642d8836724a630dc9b988fb113e0bc41898fc321623d7c6448f0c9e5f43cc7bf8f2f281b08f405883f2a1b7056487190db21c90fce20183f2a1b70d9ca2b4db1830636c486d4e658eca02b4337815900822fd49e18d6b113a14bc28c87551cca511a8b4c23f049e1c34337923b0026006c8b44ef78cde1c34201923b25b20064a068ef6a4fb4f1485251fd8eca1c343378159278635ac297851924d21d54a2387cd06960ca28c5c4030e1a19bc9e290be9eef00f40268041281a3c2a42dc0411e3d06362d780ad02b20d9ca0b885b113e0634744477fa2c616bc056815906ce4d6ca088f0b089a016431f418f9eee16bc056866f02b2063c383877f0a32511c93e830521b51dfe0ac877f1ad601048fe4f778b5e05648c58029005a3ddc13394138efe146493e426784ce436a7bbc02d005e435c7bb94ad1e49462e0568159222e504a0c7c15923160d9ca088f2504f2015c12f83091b2e0bc444e8859031e201a88bc7070b5e02b40ac94290a32511c1799425222e49f61b3927ca84b0134a12542982b21dfc6b5804d222d504e8c594a322254fd6201870d0cde42ac9e2c23d24754ebe009801b29714c5e00c801f047a39048dc82b3047a42f48528fa904120a8c50951fb8032007c98b4f2d8c361d624adc02d21ca3cb447ac3050f4b0a04125477f8eca1c1c1b385b10cde056461b864711ea23ec179895b113e124417887a5061247ec3bf532f841228ca97fc02f014a4d6a976c0a5031a4f92970c0b3096a24e468d4d7b816612d402f8d7aa4a70d9c2d881590152494a93ec707288e52dc17987a505de4ebc3c0524f847e10149704d1b896a346a8fed0db180a3ca28e6c0b325d946a63d8924e8ec71bdc3494167801e00740b34195832a1d8ca3a50998f621ae245ec1bf036d06560ca869f235222f484c87270ec64734a3151a9917a1d8c0ca80250046519497f93c4917b22f484c85330ec60654007814d062a525c458851927ea1c24a3650998ec60654011802523b65222832c0510a023a9e8f6842490e701448d1919f084621cc61c478f88e61e3c37048bda3521d8c45e494b8e1250a245ec15b204d1d8e3b18ea720f51d8e0a690990a6a4194753818323fa22a445e889d128a0c5c922873505da0d0c1be82f724ae252c3b185830afe4f8a832cea7032a47f434f802500464cbc83251fda1323a9c007814d115221f444e93f920ad42668d48ea721163a9c0c181952352003c0a69413213614dc18b905b21321ec4384927d23f9504e0ca869f282547f6965906d23d314649534ea7832a1a7c7538195111e22a443e889d23fa47a4a3f90b48623223c0278535062238baa3fc195004a008c00791370e1249d418292b70d0e50fe3d8871ea3d3060c0a68897001e))))) (q (q (q (ReplayFast.packedGroup 6 0x37b6031803b089a0a046f64f778dee3dd635d86b7074217c43de4f618cb2195c23885150a2e17bc798c58925853cbe2f385890c261002795c4ed086d3ca632e8f2789d213ac3494f25804600440be4ef7814e4eea2fdc2010bf53b9e27884ef2575073e0e781d11d671a6474ec69305c21d5a744c3c5065539969c4928708e5394611f823d2149369e4ac922d239d316e30e87a291530d9c88348978cba0d4c1ab869890870e7418347f18cba3a72392c23f0fe1146e2d8940e8623028ca2e42cf854644d20ccc82d18b503d6447815302c203d40178fc31e9903d60a9888f01ea22a443e889d033107de0a98310833300ec9fc40f58d42058407a907d111e05840a9819903ee028466f942504c60bcc12541f78a6e12cc33b823d02a6060c27e824f080a11cca25859d001651842824199847a101433b866b290e421a07ac16120fa38ac447831302c2054c0268455080a03d428d91d9054621f443d8877120a210c47c91c71286028c17682f306fa1c940fb8537280206620fbc67103ee0b3a392cfc31ed9146e11e831302a606547e7867107a2369c7e887c10a6e1cdc4a3803b23d21c9207ac23d0626054c0268fcd22b619c41e88bb51f8645748af8f6b0a6e225c07a80a3128e51ac9ad419982a6066428d85009c5719c46bd48b581463d4a0ccc153033214141d58605116937e646a88fb1c85359e1d88d66925718244954df182ae3942661c0ab1985021e3398086926f08cc49b41a18fda0682081c0ab020532fe3f38cbe997b018c65e4de9880a50ba1f5c05707d5372602c92c49b8f1a9c6fc4db180624c1a0cdc7e9033509d602a82749b531a9ca1a48c789ae231a64ac053192935e63388ee69a8b19c46f84d178cf637a2644c031026a014c04c495b880a017c956489782b214dc07a9394911f058482b48838b3235e242dc0a31f9d1dfe22588368e4b0c4c0268845113e065e0cb945705d90c3620191ba84cf1014a2441f7847a067a0f6c7090d3e2f720f3c39306dd07863d88798831f00ec727418d8966480a0b0c15902c2063429a804f061a22a4188888f27862274052889721fa063c8718f091ef5063e027853527860564a0e87070eca42e4979843d27c6489428c81e7239506360b08159031a00bc0168419082e39440c7840303da19c40fb870904ce05840c68029005e056420c84171ca2063c0f08e2b0a6e345c87e9461217107de0f08161031a00bc01681590832105c72881ed0052063c86d895b0b620d9c644937300ca3acca5c41e182c20634017802d02b2106420b8e5103da063c201866f0e0e07840fb93f504cf08fc91d41f782b242e47e18f6683db3de4870892305023caa0f0c26712b5063e8bd8f7525b643420c6c1ed03c208fc339818f03ee100ca4a818309fa503403286730e4a2bd40c6885a8e4b19cc0b091510b620d9c9b9936883ef0784339823f03da05843bf870903ee2bd401e80410e491dfe0c781e102c252946d88c0511062bd40208f270efe3ca2441d4a522fa45fc3bfc36726e5063e0f08673047e07b4383818f080648ec03282670e0e19cc0b091511cca18fc2268f1e831f07b438381e10ce608fc0b0818f03ee2bd4732803d0e4b48ec00993f683ef19cc86892d921a23a6c9d7418f83da099c0b0818f22fd07860f681f70e4a100c338877f0e1235140f0927c8eff05846d4877f047a220a6d4c67115ea00f402680410c7e06342268f0e95eb05646b584131bd5220e0b08883223e5264890488382c205640ca81e11fd60d9c8c9477fa1c607848554725a33607de0f681610cde07dc20187250efe4b6485c477f8e4a1c1c0c191fd1cca013477b472584ce1d94383866f02c2454473290c31e3e0a0421dc44d0d31099e0ac8dc683ef07b40b0818303ee44f48fe804d21f507de0ac9117294a504c8bf41ed82c2060c0ac84fd03da19cc0fb914300ca5034a0e8f1b00823a24a4e918e83ef07b4339823f04ce100c0fb816100ca19cc0ac84fd0b9a10ec1bb8c0502463c6ca5c8039291910ee87a818d21c1099e0f6816122f645a40c741ed82c207b41338f7722c214dc0f093c32239099e88981e1231107b63379143231605840ac877f21c244748c88fc306ce4bfc7bc4161830605640f6888302c21074188888f0152225c8b090c11fa230143924161910608fc202819502c210ec014802f005a10649278af52366099c0328027016250f2133c26724a63b6257acf251e02372403294b88877220c0f6843b23662bd48e694291fa24a4c8b24af5910610ec8d9816103da060c0ac8db10e4a2bd48c694b51fc92bd60c181590b620d9c9b993bc8e4b09bc339805d2382097c1e1832d26b24c2412392f30d2a13d435884530b221c9221dc8830ce608fc0f68405030613f48a18065239a021c85f826f2382097c1e182b5065a10ec1fb800d2971220e0f6815915ea0c344478897220907b620281591b5208fc4418311014a07b485f8f6d1e1309bc4914883880a19bc6d4823f289206540b08883005200b420c924f03da3b7c9298f30910710146d4823f03da220a6d4c40515ea0c348528f2f22052bd60b0818302b206546d4832f15ea00a4017802d0832435c77c8f090ce238ac6448317254e3d82784cec91f863c2257acda9080a43648cd86711a8a46743538af524e9466e8a281e121f543668b091432822) (ReplayFast.packedGroup 6 0x4f1222fd24b013d0bd632083f10c920fa4720409f87f60fc414e8243047608dc95380e3015e0084751869f003e32ac33593b101420fdc8ed868923e60bd4339859d050e1a6c35b86ed0ce2193c3208653098e114c5cc8ba9013e370422f88e110fe1b341518df69b83125c24d8dfe8d371ec434d4689847608dc0718ea30d3e008400f80150472025c04a868f0d121adc3c5925697333a6c70086410ca6131c32783f707f60fa42298dc108862e6415a93b1243e1dcc3b152a787f60fc401b829c86eb0a1c34b42f587f647cc32083f706ea1a7c91d91db0ce60bd4a1c82870f321a6e358869aa52706d493ec50702f13a8e32086490b960dd2720c36f290137ce0a7940e8e770a1c34c451b82a6146a121c3f10ca619241f48e07091a3a8c6f98e4107e20fec70386ad0c92194c246828908ea0fdc11d823507d2090c00e814d032a11cc089873b0b86370c70280d31bc91cee320864902ba1722121c3f107f6381c14e824308cf00ec1829270848737cc23383fb07e2381c14e82431c821924329848d080a1acc356864f07ee49f492586970d2a114c3b9873b250149f623383f107f6381c14e82431c821acc34dc64f07ee194c34d4b8180ee2e02233cdf30c92194c703848d080a0fec1f8829d047a0fa4013846724a92e6611d8235173149661f883e91d47118492a4df39c0e1924329848d07e20fec35686b31c823a8c00b800b080a0a7492c927c813f39846dc809f1be549f632783f70ca649f434dc6710cde114c34d527d8c9e0fdc92586950ee61c3c6484ea387f60fc414e8ea3002e002c92cc24124e1494e343871e9d47002c90a4e419c0e3902725c40524a539061fd83f1053a23d47434e07853239021bac12307e20fa41ba4dc582a25092648c64f046e192411c927102f20c14296409f893a110c04f4ba98ca61904266864f08a608ec11a8ea31b8a381c2218b999922027c5d480f91731027e11d8235013d390672084871c9532ae320864924ae32ac32086490b8d495e1f883e924a93906329864908aa123414c8e40992739c41fb823507e20fec1f482391d0248d46fb8e1709360a8c6518bef030e324a92ac36f0245494e02992aca49300ec12592f50499491e2ce879c9d6f165c75b52078166046a8fec58f0b2a144a8fdc26f04953eee33982609f733eec7df84971f7147a61208722a3bb16242f88400a30b0f140dc8222a2f30894113909d80b606e284bc7e1240e1f7a84ac7891829382602a81b29227244c84a945922f1244e48991850b66425a489c5af0b5a42722dac4570baa22fc48985b4888b107c2224635883e128a316c885126a1bd21eac63507ba0f5431686c31c11476637b866d0d2d47460588026a3970b4c04a51c9806645ea8e0c23f065126fe4de89bf004d466e01a8248a3170e7c14e488b911609aa86cc2db05393f9638587228f57287450f802685ef0bdc3d54a1b9432286c01342f792d2492417b4d89872a0dba604c0d921b12dde27986ba91630ca4196867d04b9214e27c8fe48193214c70a81c91d0a032428c88531c2a056c019817d04570c1471f40c990a638540ad80c883d301248ce947a819338fc742830503d239e444c8e6702b208f48cd8e8b10a6385402a8d89049a396c4588e6f0806009c064889910a638540e4918a8193226474288531c2a0154118822f045608cc064831f0646056c0e48c09012a2ddc13894208193214c70a81c910a6385402a88992336470474280c9078a0cac17e834d256e38fa064c231045e08b44d889b317a6032464f51c1846208cc1168b79012a46ee1e294a8a3373a144298e1506420c948cd4c09827e30241818378a33b01249ee519b845638fc1488d9098133a4ca114899806a38fa429c1e91cf20c2442948598cfe0faa429c1531d0a38fc019830510b107a671f83091cce07a44298e150066054442cd2b704c609b472d804d257a210443d91c890a7057c0f48033039246740be41e982ba0bcc7338407045e08cc11683091c4e05540f4817302da214c2ce885903d60294054919b1bba37d409a898290b3215444c82ec90a7389c733822f045a1454288871123ca0ddc7478367181107a67338e2702aa05741798407046208bc116830910a626bc5e9919b23ca0bb444e885903d207ac1b3859d1cda3a3a429ce671c4e05540ae8407061205d41cd9233237616742f68d6510a60f148f286190a26089468e8667231f02c464f4853846208bc119822d00d226c45bc919b234e03240f58df5231e214c0239259032546ee7138231045a1454288871123ca4954747519d8a4e3a128cdc0a5015237748d38df4a3270d3c96f5191829e389a8c7ce15193e36ea8c5c01d02ee0e7c8bd4485869612128c4c157100d45fe3d8869f270e1e6c30b85e70b8d217e02a80330392217a8bec24d04920bcc13192c0a2f705dc0be85f3040944a62f3861708013956054814f1ca94496875906720be16b482e50eba1d616cc2d890dca2374e84266511980c206ca839d12920e616cc88d5079a0f2449483885b3223141e683c85b10b5a41ba83cd47d20f13cc675e8f30a2d317a423085caa243018c8dc511f8ada15ac2c58436a23b04449f48114a22f0df486b51138bf2081286dc72d202122ae455897ca1b317dc10250d7867e22e27f5c6230216088a7f2c2e3028d3dee1e182d706f1)) (q (ReplayFast.packedGroup 6 0x90c11d8239009e192440487f911aa467c11a83f719560fec21e809d04c609e47298e3b063247821fdc467009e2e7c72943f785ea01ac243864908ce013c9b0817b07ee08ec1f482390cde1a0c00880190cce470404b8095087a1a443aa852f113508d617a86a1080a193c1fb865307f6114c11a86cd0b8a19bc1e887650f2d1716329864f08a605ec320856f1b6e1712366c2351c9d1a0e17a86a1080a1b3211ad3611c520bd403584870c921a84202823d0d0608d4366c66f0cd61c3c36642358ca6193c2298467009e053c3fc919f101223540bd864107ee08ec11a856f0ee6171497984431b72373412c83190a7a247414f945b091e045c6d9468380d6090c6c845c588ce05ec1fb83e9065a1712324c06b048600a4017802d1bb24e946d742f580d61924329848d046e08e401b887f003a05e4743852705e9039e649846680d71a0c014802f005a1b6c0738dd91b5e01ac9d240e7847608dc07346db97421d34341802f17ce3764341802f00520fdc1f883fb07d22f9c5f78c908d07119c1f883fb0d062e6c05b87f51c5208245ca829d119a00ec36d8c90919b1d345d047f59c522e8434184670fea02cc3a68e0502c237ea3facb9b014a119c0a78ba10d061a9c11d823507f60fa411c8c4908de123c4668e051852301c74f804f10122354211843d0886370c029809d0fea0442466c68308ce05844668c291bf523362338161119a14d474a48cd8d062e8435384710b3a11bc2478b9b014a119c0a788cd252a01046174b9b9bbe1a0c0588ddb10fd2e565ca823b046a08dc6a38c0b01762e6a6a3c23b046a08dc06080bf170932b6340871c8d072e8403591a90d06393c11b823900764c7417a468380d62e8432786490a5a101c3888e4f031e1a7c9e28683049132ae01a93a4992701040238db28d071a0c35d4c8b8b6637ca603c0b326592e5611d8235046e322c60380bd172930be5f88dbf25de391a5fdc69d24452fc6233804d009e39825f7c1951bc906660cc87fc97cf08ec11b8bee97433a1c36e823b046e3a8c5d08be71bbd2fbe058936297cf02c49b24ba182ba0fc41f4837117423a8c09193610b3a119c1fb823b046a0fc41fd83e902a23a44714802f06ce37cc9ad8df7246a02cc614805d1ce2044c027933f091e1ff444e885505e24fbc45d446788ce05ec0ae81951c392f7e025880688cf05ec70f84671c212eae3868754975301bc03e487590ea095a5d0c4671c892e66028880518712df60ca8e96923f334467780f9190d21fe11d82372686381c071417b82f639a23a6c3f107d2170c92a417b82f6495c43f874d277e14343398011080e19ac5be8011080e48ea43fd25702f6057c11a823704724a4c92b817b02be08d411b823910fe018400c891f02f60fdc1f4832b0cde1c3c203866b16fb1a84751491f82f6057c20383f7046e0fc411c8711123e05e42939271278a0c1a073c06b01cd247e0bd925702be0fdc11a823707d208e4339866f065621fe93e81b68fff1d6c979474d82f6057c1fb823507d208e400593bf0366157419546e98ffe03fa344c6b30d2d05ee0bd8689004619bc366c6cd0db91a2634486e888bf125c8d5417b82f610743278641046a08e42b381b702b6117a36dc1951cf51a2636e817b083a193c320823504721a2436d845f26e11b6e36e8689046a08e43a681b3064e08e411a86dd0d121d340da852f03660c243b2866f02f61074327865305ea099c008887f08a61b6c72e487f80220fdc11d83fb0472025c3cbc7570d311d3633786dd00321b3613382f48d1305ec20e86cd0e9a19bc344474d8c9e19041fb823507d208e42b3832b036d1b368d986cc8d13008c344445f8c9e19041fb823507d208e42b3832b00c206d20bdc7970e9a056411a823902b621fc031891f036606d4184852f02f6146428088fb113e0bc41b0845f23661b720bdc159046e0fc41f4823902f60bcc176889d11f214142ce925490ff056c3cb84671c8d1e5e0ad86e88e9b3a7c0688eb508ce39323a4c79724e91ba632786490a5a08dc11c817900764dba36ec6411b191b6e11d8239012a025c131843d0dd11a2613386cc88bf19043249480813f1c349e2406b9d460bd4388840700d6117c04f45c5846a08e42e28bf117be06445fd45c58b8a351c0c38c9a8b8b06240c28cac88bf19cc9e2424180ca19fc9bb406f90361fe2035c06f00d63972037c45f0042007400a809f07ee08d41f48239036606d4195855d0e921d349e285c480d701ac70b406d8e1e4eda035c45f003a003493883f707d20ca4734845f013e09041798313001a08e400a823b012a02846e28dbd047608e40368ba100d62f9a036c23b047201bc0368b7c88bf1a2492b801b10fe19043248ea30b8e1a8c388866d08bd1a26344887f047608d41f883e90222044c36e86db24aa19043248ea30b8e101c388845e8d131a243208653098e0fa44a88c5910ff1a2404f864107ee08ec11b83f10ca60fec1f48239098a0ac49ba82991cea3a0491a8e711bee377c6e082a3185e2eac08f80bd1b7a21fc328803526cd21fe1fd83e90562190432984c507ee08ec1f882391cea3a0491a8e711bee370464982a30ca201545f78bab00e636f2366c15f05e91a6e34e924a8b8b19041f8864907d20dc42e281228d1319c41f48403013e19041f8864906de048c2e585c70e22) (q (ReplayFast.packedGroup 6 0x4b923d7c663024a033435e45f5868e03340928663140217a435e44df81de277a1a3c23d1b660044011817906aa0c1c1c880cd0c8a190c31c8667003e198c2ce85150f42522c89240cd9b66008c008823d073a17e40669329060d0bf64fc840913e103363338db3004617ac28a80110bea1ecc2e88125073a17e438b82fd047a05e40668663003e11c489240cd94e62d7c59d8b1514020e2c2bf80c1045e0334430886303b249946b1840916020d1c1b884df15cd0d1e3f583a507ce17ec52c82c3068e0f822fdc0930ead137e1bc82b90bf60d1c52c82df05c20b4c4d08b5b1532137c48a45fb8fd608fc1f0875f074e1c9c1958acc8b5702ec05e8a6a824b16ac3dc81248b570e646d98023002208f492183f506aa4c8414e4125873236cc6db859d024a17ec6dc41258732190c31c823d024a122c14e41259b661ebc6db86b3024a16aa214c65d0d2d049616c82d105b608bc33380230b3a14542e8865d03362d0c5b489a915421fb4272812516a61a5c5b486430c7231bc109856701e610a459845ab8d6617dc6db859d0732190c31c823d0916436414e83e705a216aa6dbcdb71b7a17dc2f48a009b7b0e643338db30e3a198c6dc820113f227c435b868b081227b26dbc6671b661c743318db716c62d0c2f48b1d0d6e1a2c2048b089b73198c11e8dc29b6f066c3d7c3990c721744331823d016e436414e83e705720fd416882dd060e1ee435b85f70bd216ac6db8b5b16c6268454c838f09ca1ebc4b5836f1ac62f8437986c10d8a1f845b24db7873202dc926823d21b20a741f382d105ba0fd418387b90cc61adc2fb85e9090616ac6d98011004605e43338e591b6e091452f8b43154236e456a82511b7904962ff84ff0aea04944604dbd8cce008c72c823f0cc60dbc5f090789b732a844d48019047e007c5df81ab03462d4c0888a3b09fe03bc7d04db78cce008c72c866306de2f846de45ab9402282c4c189df140a36e427285ab12d6358c48a4db38cc608f42f785f11b6e02dc6d983991b871adc16e829c9b6f14ac6db4dc180d207126dec23d21d536de11e81730bce36dc2f985f10bde198c00f8ebd0046006400886bd0732490c1f2833506ae0d2c6de8dc31b82272c4e9812103b225b440987750ef6371e1b889be9b872d7c5b8812103b225b440987750ef60dc45764dc18cce198c2c38dc11b860dbc3d04dc39b7e2d8a6e0c639024221840ec842f12da070c4098183044a37045668185146137063ba8dbf847a44926dec5d11402282c4d78a0913ca36e46de89690f5a0e0c1b789e89b7b161c321863924ca10bc0e18183031227f42b587270ebd36e63ba877b06e227a26dbc6671d6136ce2f785f11b5f198c35e4d8d877e48f26a3c3470ebd32f61668130992719fc611938d019f18541f440cb802a00340e4885f0196025200ec01d001a07240bb80cf073e47225d5c021003e48c23a9c06326fd119e3388d7f0ab6119c6174261864e159433d8c230c9a019413087f30d222eaca1687529923056c0e481b498931c3435193e6985f144c9c0851698530c249d54c0b880e1c4491d4bf180b2100c018823d19560a040b192b917df113402c8098976b0fb41a9917a918b188c08584ed1fd64c7c11392a507c60f941f383c50292051c69988c501624b3c26548c589da052402a814702b6231420191a117692316276814702b605240e4803300aa123c26684c70d4a10145f88c9f234216743a68179118a152c2a88bee976b0724019815b176a08040bb81790a560c1a5f8c83708e203640bc4bef9ca23ea485b90c120ae47c485d4be795862b140134bb5839200cc02a815b0a9e0fcc1f4865d08923cac6e44ba182b205dc0bc82f30a324b1a5cdc6a71af52e5622193e296fb481461c48cd89d213d463648c98022004c33548af87220de2035c06b23b921fe0358f7a906f01ac798480f80d639923fac06b25851e5e0358f608eff01ac894474d80d63cba242c06b09091b7603591208db701ac92446cd80d6446a35fc06b0efd1a0e03593ae891701ac245465580d652e2329c06b2831193e03593548c9301ac6e3448180d61202320c06b23711716035921a851f01ac147429180d60a422dfc06b26a1143603592fa810b01ac042446780d632f220dc06b0b7d1006035883687f701ac40743f780d64a1a1f8c06b0ca90fa6035840086f301ac1bc437381664eca17ac0db2735090e9ab89230532205435f423b8156126411cc04b115e38f211bc533194508d633d874e80df01bc03c418f900e2274922417b802a025a091c98f04a2262a073c587036101ae17a840500d60fc41f482350d4219c4073818f0cd605ec3888373024611842868432831f039c11a867105ea01ac1f883e900320dbc21b8461024505ee07382350ce20bd4035817b0c9e19040c7823d0d0615ac92c8432831f393c11a867104860bd4350840508ce063c72681611c89063e5da86dc81cf10f417a806b090e192423a84670486053c9b082351852113407388091192106c28c86710d42101411b8011031e19ac93a823a846f08dc11c817902ba03445be42439c6601ac1218d911c4908ee38586dc846b01ac12183f724160fdc11e82f500d6121c11a8de31c52098c341826f04763aa21fbc2351c8d08ee233814f17e239849ef831928f508d617a806b090e119c714814f26c2) (ReplayFast.packedGroup 6 0xfd41f485fd1e5a1a2c52d87ed09ae399479781b914ae39142bd9011038a1cbc423842f14c221a446086170c4a11cc52c8a11208e16941d882149e5f296c52889b5148a008c11f8663047a197430e861f14c21b847048a110d86061481d901f062a4042732ca5b14a226d452280230032198c32e8e650c3a187c53086e10366284436181851dd93cb62fe89b5148a0064008809b149239942c2861d0c3e071c5308a111d52211c1d981851d7221a407682189d2f3cac1ad865d06a20d747708e969e57168c1ad801900220d441ae858d0b2e026c7324ee189d23ad627586969d53261c00c8011012a29444da8a450046007c0d98a1102260614748c0f11d9939964da8023003208f40dc8e451dc1168e3b5835b06ba26d42d18e9114a218f43b8835714860d44522876f047e19741fa83e51d460ac43f18a4114c21b247548697149213e47324ea99482294400c823f003e198c27b84ef088e261c08a846f01e63f5c7df83151fe13a8e4da8231148a0fb41f286c10dfa296c3f887ed09ee261c1b782cd269e291c6b187f688f3294431e84d1136a08c452280230032198c11e865d07ca06e452b8e450c0e15ec808872f14c21f8c36086fd0dca296c3f891970fda13dc27780ed130e2934166934f126224ec477842b1242128423c812e8b471dc41ad835d136a0d4452280cd0cce008c00c823f047a19741f48e970ed6168c94081b914ae3914808872f14c2185c28b8e291d3f0c5474dd0350a6640e22d1c7710ed60d6c1ae83511d2e294406683e90bfa26d45228023003208fc331865d07ea0f9430f861d0c2606cc5088a6114b206141d885a314921a2c52d86e10d86413c81d8315203d168e3f38a1114a201a41188019047e007c32e843d0b0a01cc26a8697130e20e4076811b04320ac4437886910e21b04478889512f6373c2d184a09d2f03341f486670cba0fdc79689b5148a03340118019047a0fa41fb86230c3629840d98e4114ae3a5639790109d2313b42748e87930e3a060398a489cf70c5c1898f0c9ceb2bdc27b89969ce301d44e04e69959a2ac41728ae69ccb01cc4c34e6186ce3c7a72ec07100ee264a72cc61d0f31394e0ed8ffa9c9f107c4894e4d948a01dc55d4e478c3e159a722ca450312295a720ce411592061451649c39382270c20489c69c83061c0c48a169c7b27b44fe841f13e938ee1c081db26b938ce11e9125159938a680c90230a664072712c9b504a226da532ca6501ae279270fc23f295102d610a80b50f8522e63f682cb11713876305861116ad385e0de90109c230eec9484d779aee1b826f3c6670046379a703c667004614842894e05869e0f1c1954e01847a43026ffc2d3055d37ee2c687629bef1e1c35b4de78b22162c2894de5819a006432e84391bce186c6f1c4ab07d1377e0118019047e06d494b81bc9bb7199c01185130c2614526ecc6670046006432e85532502185428b4dcd847a40426e4c07300e22aa43488a429b87139c0724dbd80460064008801f15ce077450d4db7804600440ea81789b6719742cc83591d3936be0118019037208f45a08b37138e2b1c0c490da94f70b643ab45bb965e107c58345a9a30a089a066c663019a17bc2f885a90b761af23d7caf30d922a122d4c0cd0a4a16a22ddc663019a17c42f386670f5d16a6331801f019a3af42f885e70cce08f43d085bb15ce16a485a85f986ce415a2ddc6670cc608f43d09124840316ec23840cd819a008c008866302fe080410185f70bf236e435e4861847a0b644304863847a21861c9829c8ff70b6435c47b389ba1bd23d7c39306ee523c3cc477989a6115c25045f5847e0b44158456b87260dbc1f3829c868f502c54c41fb804600440bf412582b20bba066cdb30cce03341a3871d06ae1ebc33181fb17c20e442f4879907820de409287030d710e2e026819283f71fec3d785e90bea199c0668db3068e1c741ab863900460044331865d06ee07ec05b838b0fd20e343bc856b0b5221843bd8a010176268443181db146205e498f83cd021604243f087b30df61b92431c7af0bd20e2c2d488610ef617d41228a0090c31ebc2f483770046199c72c8ae7090636fa2b5ca0f16ca2bcc0ef877b0ad51de61c587af0bd20ddc2d487790eee2b9a2d4c23d218515ae11e9066871717d43d785e906ee033411e8a0b15de2d8c0ef838b16ea1df4833438b819a36cc5a187af0bd22d8c01185f506ee199c72c8aef1416077c84084ff16a61fec0fd80bb135202dc1a3871d0c8a190c31c80190e8247543ef8c150ad60f9c0d981c9029507ee01185f50f5e17a41bb87fb0cce39640668db3068e1c7432186390ba2218c5058b4315de2d8c1c581df03f64204430885d0b5213fc3be886916a62dd43a0856b0fbe30540c183a5042a28ea431c19b0bea1ebc2f483770c8618e44f48a010ef6122c7b848618f5e190c31c848b1ea11fee3d785e90bea03340928a7b0ff603343d785e90cce0d1c3318be10f320e44a4747fb8ff60ddc53347fb94e627743bd88130ff625b22fac0cd024a17dc6d74347819a049433183470bee1af21a3c5f5068e08f46d98011004605e41aa830707220dec1f783e3019a049432186390f5e17a45b18a7315ce122c3f487b3134202ec7b647b3845e191431c85d1047e052c0e4808d0652089452c8acd14620b0c1d3833903b6)))) (q (q (ReplayFast.packedGroup 6 0x2b4416584d704d2221449a86f3118e1b041588a8094b3048c2d180cd0ee20fa43b583710ede008c00c80110cc60d6c1ab835106ba0fb41fa8aa501361a2c7268a59028e05dc60480d70d75393e5478b2d0d8a2cd2719c6171c65393606680230022198c7268e2508361ef40bb8c090d6d3896066802300223892726c0cd0cce008c0088e338a2e3896296817c9b8f008c00c81b30c3e06e2552c023003208fc0a48f071cf63b8c10e81b282470dc43b78019002208fc1ad835d012a3c2c1ae801900220d6c04a85a3019a1dc41f4876b06e2199c011801f0cc619741a883ed07ca048c0898dc70c3e189410e86190d164a041b784730a2e1e8c772846515862aec5648e4f1599119611f8e7b06323c8a091c47906a2465c091835108f2465c6e4835d06b624ac00c8011012a168c066877107d20dc43b78335154a1a2c2328a8101e63b7a232c2c904a22a1c2c28465038d2a966e486630cba1b945528a9d04a22b426e4cac304a22a3a552c23d154a2a043638efe954b008c00c823d04a23bfc3618aa30c3a18940dc8e411d22284a495ce2513750dc62d18479019a0d6c1a8835d0ee20fa41b8892b137627144bf807513821a2c4e78dc7232e38945524dc7803208fc00f86630cba0fd41f2811502260ac431286e0954b08fc331865d232e1b9479586c701e63efa495c5a3019a1dc41f4837108f2008c00c823f0cc619741a8835d00e239744c789970ed61a2c4d2892b0c3a187c52c86e1135a06cc4c291970d8606147958251203d24ae038898f0cce008c00c823f003e08f432e9281037226740c490110e5e26b430b86250a2e044c714919704a23caa1b8c3f50b4601a40a48aa508f2008c00c8011047e007c331865d06b60d441ae833507da0f946e486ed06e226ec4e284d71256046c4d882b1045a1b043708e330f9e371a719c2cb074e0df4908492b8c4a39321b8c3f50b4601a40a48dc90dda296423c82cb154a1dbc06686670046007c331823d06a20fb41f2823106e2189430c810906de11cc28b87a30f7a3cb4719912516562d2454c8b650d8e24aa1b8c6ed14b211e416585fd01da1dbc06686670046006411f801f0cc619741a8833507da0fd41f2811b05621b0437087cf0c2e1ef41b884730a2e3cb471982310fda008c00c8011003e359c5128a1b09ae0e9c9084f2d86fa0e245774dc987ea168c0348149003208fc00f835b06a20d741f683e51b9226ec4e78f2d1c9a3cc408d4e4d8cce008c11f801f0cc6187c30c810906de11cc28b89cb1c4a1e8c83c4dc98ed60fd42d18069029211e41ad835106ba01dc6e4868b1c9a3d440c4818515fa187c50e4f518cba006421b8667004608fc00f8f5102362a1c30f821d0c32094457e85171c513d4611f83f507ca3cc637b82b09e5b006411f801f07ea0f94312811b1ccb1b541584dc98cce008c00c823f047a19745688a59250206e45a6818920221cbc5b686170a2e38a4554c31520092a9603485a308f203341ab835106ba0fd44dc8dc900ee263455481490b2e0fa4552868b15652a962fe8aab13722a940118019047e198c32e83f507ca1bb416584d714b206e455781891cca29fc37282510d8e407a732c0ed047e0ac408486c1142a1bcc1d88b6fa5a2086252cc019047e007c331865d07ea0f9430e861f0dc20ac408d45a388f20d5c1ae85a314b226e46e48077131a13dc55445a386b619745b785a309f21a5a2d1c35d06ae0d6c73285a316de0d445528479047e0fd41f28f2d1e5e0ac25b7c35d06ae0d6c73285a306a22a94268847909ee13d44c68ab305922dbc796c98d1556006411f801f14fe045412880f31da52dbe11f83f507ca465c15880ed0d822dba732c0190022025427b809a94b311e43b78019003e198c32e835b06a20d747328a591e5a465c79884f709de13d408986e10ed63d4411e90cb062a43ca7a8c23f047a3d4417290a69ea33d440388f609ea3198c00f8023003200447a889be9ec3198c4c88f51a12a1ada798ca5906b63cbe32e86fd0d2d3cb67228a589e5726dc038898a94b30d741ad847907ea0f9411f82b106a2399452c863d0ede006400f86630ed61f8c795843d09ee13bc223811508de3cb473a89ad13161b248934f2d847e01c44e28e97136d3cae00c823f003e198c32e8697086e13e42788e5d022a11bc4e289b712fe3a5e0798fb89ccb26ec726807109ee263a52cce2504a201dc0388a8709ee262a2d1c63d08f21dbc11f83e51e1629643b587e31cca09442d14a5994b2192c31e876f0046006400f835106ba0f943b586fd1c8a1fc48cb84f722f2044a52cc23d1d2e168c7958efa8b4708fc1fa83e514b22a8c2d182b09e57008c1ab835d0022192c31e876f06a20fb41f287410fc61bf472287f1232e13dc076836f22f602dc75182e515d6084c4c84ea395a2084c4c74e97847e1dbc785863d08f20f9414f82511cca1d0472287e29ccb0d4452c8ad89c8b198c32e86fd0dc929663b7823d08f208fc1a883f507ca168c1588eff14b22a3c56182511e15296636486c30e022a722d1c6630cba1bf437044798ede033400c8011047e08f41ad835706a20d741fa83e51486168c3b58f2b1d2e294452c863d08f23a8c2df82b10fc6290453086c91dfd29661ad8e9714a21dac3b78f2b0b460d744da823106a2291406680230032007c331823d066a) (q (ReplayFast.packedGroup 6 0x1be03781571c4d01be1158dbb005a20fc70a8195046208cc03780f71ca2396c03084251cde100c33f864d184610f424781010102207441688e3040637d468d8e7323ae389a101c233045a00fc96680fd1bba02843b04101891e19fc0308dbb046208cc11682630fe6097418f8323053e14046bc82031bea00fc03d88290201080e1178233045a043c1538653170a080c1bc4425907e385407b8e5b00de10942998e8b064e19f47428707243903de1158dbb107e38540ca8e851c7e010c0168231046608f401d921504c601e440d87f9014203dc737840300c6468207bc0a1046200b4021823300f22064465881f10fa30e49e380f71bea016c7138027015a1014739406f845620fc70a81950a5e109473780631bda36ec2018043005a08c41198e3f1d0a48548d08263014201ba6f6ce5b1c7e3b74742450189da499a212c22b1b7600b41188233008a110c03d8819084908ae41f8e15032a072401985010a3205f41158e848a0320fc70a80c91a6606540e48e090c3e14bc0198ded1cde015427e850111e6468c71f8281013610f470c8e5b268e19f412f53218a6614026f6ce3f107e37b470a531d8152389a5e9ce670626396a41fce2702c2399a1f9d0b31cb50006202800100060014014802d005e38fc6dd8ddd047a02c48c78e15262e392c3928e5b07e639e407a8e6687e708f405883f31cde37d48c78e15046608b41c5883f105a03f4247849d17a639fa1c5c231045a0e2c1898e6697a71a940588231045e08cc116937b08de3e7c2de848103aa2de406c8bd2a62f06540ae8e788e7b1cf45eb53078d4631b437582d7281520861188233008a00b403d8821278d4bfe2ce8cc29be3105c20c8df0a5eb4bd497dc02d1df14be630985caa3f70bfc1bc4edd860a47ea767cedd1d9a3b5c0b08ece8e430c14293870b0e4239c40be52f5805a00bc7628299005251a2979c83916ee0522977c69d25aa121c14c8c65097620e435d52e584f60922970c31517a94976388840724b9497e325925ea5bf186496885c90b9a02cc08785e908dd4b6605592f8a5a3186495252cd814600fc08f93db0ff14b1e103852f03794b16007800b258719ec2ac8ca58a2e22ce2899281271a18542f3933d07d10dae1be82e5194a22cc1b5438585860e141f052c1867606240e152bd83ba07e20b4c1690f59477604791dc8c9f02c432744858722121295cc61509ce0fa2956c5970ee5065e0a88841238e065a953c0b10c914a5e2c993b8a52b19bc9a9529387c60fbc15752878cea46aa93ecc4920f1463e202918ea4e31c3c28a85130b6e15241f4526f8a42395a601c0a9041214d46015267821a499a92cc2d3050e0f941575257893611dc94c525586960cac1f18306a417482c12a47f38cfe1fca90ac03b242949264868976a2334cac19183c92231382e02a8e0aa46b113c04b5231a69a05f2911c3ef07ea0c1a90dd2b502f120de41b8514884b232c212520b81e601f2904c13b02254816940938d07ed47c638585270a25478648e853d11a2250ca0051dd85aa4c92726c3cd1c993c2e3048f0a9953182465451c985c20d341bc51b9a78a0a728d5c7c90d461b8a100c6a7040146163f483ab24dd0c7619c8251063945ee2718efe8c6b135431a47958462177c3ca493d9b1e01d449e51298c2203e4364944e96df0d6414348ab918e03e41da8b6e8947135c36388c72412128a18dc7c311560c6a890c3b10c1e086288dc073067616140e250958c2a132a833c3cb0fbd2eae35b938b0d750f7e18a8dd687b719dc201866b1756006432043d9a69e10b444541c780360094311861b0369069e1ec83db07be069c0e34ff1906a2044217891907b607127f5c65b0d2e1a4c169835b06f13e8638585271ae107d61c781f49f2b1f9c36284dd24f53dee11785e50662204a7b0c3a318113d463b483e89e630f8c3db87e09e471db41f4416582ca114a25fc3ab042d059625f81649e171ca43e14f078e2a1dca442c3ed11093bfe0778ef1857e04c2770c1850676071276fc57f23f13b0e11684d901e23a42757c4ff0bfe312a748c60f100539ee1f486530ac20592738c35d0b36075a72ec1a31c9b18941124e338bde13bc1f44e2589e60bd265ec59b06ba1dca654c72f0f852a9626e86f28c6b181c31a4a658462161c4904a598fda32a24f5c7411c1d24d6305819126b9222e2728cbc8fdf138c1a087ee8f171c3c2aa851686cb0d943c589ea910b0fbc1ce83a1050e00ec126484b85463f4a3b8c391077a0de2132c6f704c91dbe0528f948dd300b40178ec28dbb1e5c9c4855b00c61b7425a84b10a223af4366462da59a49121b8c49d05461ba2091c3710c761dbc09186670c36008c30a851706ba0d5c71245a38b2e13a41f444799d6a0fa21b8c123019a19741ad87711dc20fa2134ce5d1ce225fa091c3710b4611e40668023003200441ad835706a20d7419a83f50ee21dac1f481231b8e09a4316868b0136052c23289bb157616140bb81c703e62134532884b058609aa232c4651d5e3bc2316c5a306ba0d441ab876f08f20dc43b88269019a0fa433380230022198c32e833507ea0f9431686e10c3a38ca316c23f056237244428251153a0b2c26b862d04d522165688a810596222c463426986e211e43b78019002208fc1ad835106ba0cd41fa83e514b22b0c785809b0d16) (ReplayFast.packedGroup 6 0xc6e72a820910aa285c5168a3f142234e419c872f06352c2e7cb8fb702c23e1257dc019003e046c11f809b1d7229c449589c512363ee2538ce41103e09a4772491b92362dfc5bc80f916f51bee0528f448c6746a434f87b10d7213c4384871d129618cc2f48afa8c671a7c3d886b906ae18ca0ecc1d907d1048634f87b10d721c2438e894b06ae1bec384869f14e219ac0668019024214bca4d851323521ec44a58b0b0f360e441b78a6924660efc9408759037a38048158b258a7a44fa585c7090d3e46a43d886b909e21c7457dc6171e4529c634f87b10d721c246564a698bd2185492d473fa08a412424c8f928e2f1cbc38b87248df70784319d38707820b161c88afa82431a7c3d886b90e121c744a58357060604840f0938707822bea0ecc0cd0cd5048637d857312960c0c8d4869f0f621ae427887090e3a17a41f4861302422cdc536412189e215cc2f483e90b82184c30c92b90c6618bc3ba857d0b021cfc3d3896b12da20440ec848d016e0484534816d18122fb45f18bff170603c4162812e94d31a2c628473f8d16361237dc94b060629c48d4869f0f621ae427887090e3a1bec2f48f228df7252c181869f0f621ae4384871d06ae1dd40f0938707820de437d87e30e821cfc534866a94e31a7c3d886b90e121c744a5835714e207843e98afb8e060de2538c69f0f621ae4384871d0eea184c5348a6d8d0219aa534cb3716a637ec537438d94d22bfc5388b5516720e342ee857d02d129a6534857714da107c89f4a6d96662c946fd8a6c94d32bec5858a690aea37ee1c685dd02d109ce34f87b10e1209cc30b879b072248ca139c35703c24e1c1e387cb090a0cac38182730d2d37d663585871bdb4b9c0e144338cf615642194de380c64e326eed29b248936ee3a193189b53156425884a50cf60fa42d185930872005c9384cd38e1e145a041c0b1007208f449181670106319217dc0450886125c94e40139b52101c80e84032032101480d86650026405c0ac8cd3204240049ab824d0f4a0bec7a182911dc6029c23b80450886226c22f852f1c52407c3eb92949b5336a48104cd3805a00bc7718cd31e8536a618290009ae70c148e94cd3a95a4002664c053015e04d488e4c8d847e100c03280d1004d096e16983c304b60ac2644c31504ad30e629e831917a905ee0e4817a97f3044c9d1811480db101c0364bd38a6647da5dec977121a150a5cfc227036d1c963978724970b138c45f4b81883e03c47f14981987a318c3978c6882f700340bd48998806101408584c6911327bc0cd8b0a9083006c32d83bb254520fe03a8077130120be11989208be31c542f8852c897b0e7425e4829956e2aac50a8a7f10430ed4894481f837e3a1c754481d857a01c493047f38c0e182467847c799920ecc1d78cd28f3f1e7c5c08bbc8f3f01d40388bf88ec30a8c7c3472587661f1a38bd2490a8119363f383ad191a445a2fbc7e70c121cbc93d44bd86ae1c5c183446b87721f0a22dc46f0b82168a212c58b1bf5108e31e864b0ad10fce30e81e0871713c41f4436380923b52191c6150c32046a18fc00f00160c9c44441e18e121a7c0f0422b8cda09920f5c04f173d064e059864881fb13a427b8112818712a423740078c46043c93c40019c4e08c40008007018636ec0018233088601ec40c88cb014a02b46ee8e7325aa123c9e340c381fa37d444c80c281fb4c7400040c3a62e0004050806f1cf2101c02981eb004d00060c98dbb01920fcc11680c31bba064c6dd806f1cf2101c18f8e3f047a4c5c8d38df5084a08cc0008e73093203f44178841000a0324115838b0a5e34cc70a431f884a00047398233045a0c8c18f83631bea03f490088e10816116a1b1c1931b760c8c21e80c31bba32241408e3e8647109419191a308460c7e0c98dbb0192000473980c31bba01bc73c848f0932125c6fa8e7f261a46fc72d829f063e05340af8e15120a399a18fc06f1cf2101c18f4323884a0004739832306c6125c73f4425832636ec0618ddd00de39e420380510096013c7288df51c2a057c8d34323832636ec064832306c601440258e5b261a37d21b1c1931b76030c6ee806f1cf2101c3fc814d06c60c7c6fa4363846608b48b380fc8647064c6dd80c9000239cc0618ddd00de39e420384991bea4c3472d80510ff2053418fd1a703d708f471f4193800239cc1188233005a110c022807b1032232c9e484971cfe1a740378e791c7e3a14336938480030c7c6dd80c903d638540278001046208b48c888011082064c8598bd2863f07ac70a804f000208c4119844300f6206c8c887f883d7030c6ee81eb1b76110c6b9882083d701bc73c80c31bba057c9538e8f0162000420380310e4a399c72d8051063e389a061c0c300a2011472d8dbb019242ca061c02f045e08cc11683231bea0d8c2978e27084a200400488bb10ae208c24781eb0186167423a84771ce602cc2364425884a389a213c1c91c110d8e733802f00de39e4117822d1c4e055418f88011d1e4c5c42b83631cd910960aa8e668647399c017822f046608b47138155063e20043fc80091d1e215c900882303d603f4061859d091e126424e84751ce636a4235431f845e08b40aa83670f3d08ae0288233045a03f491484268407018432a41ad897a378a080c0630cfe06b432640f78bde0fa2040c5f707d1))) (q (ReplayFast.packedGroup 6 0x24f43f488bf0e5e306c66a884119ad22fe45f8cf893b333ac67f8ce319e633f467d83d50c1a26ae2be84da858b476434b865d0c660b143d8869f0d6e52dc244870912961c741ab9331126a19c43b681210eea0fa42fe86170f3634d404287c71112123405b80db022e26ac6758c81199e33ec7eb8493115526ae49e819b184e1cbc60d493d9a0a1cbc66d42c5a3b21ec434f86b7296e1224384894b0e3a0d5c09081e1270e50e41e0863d0589122634f8709091118ce3d8869f0d6e09cc38481810f360784319929f251524d675d891787760caa042c3bd0109232605b848c915f0f3408d483398761cbc62b4493862e0544965431d8aea17444b1897110d220cc48487c3119222bc11681910432136c2a1831d0926349a457c7e91832331c4578cb491931fa46a88c43115e3582092c2cd024904be2e8819b12d6317c6198b8b181e314440880f9057a138c09748ad87320d5c1bc83a5115a232465b8d9b1b32354c631822d0fd207d41658339071e498a456c917067224d43e18c691a5636846cf838f063a22b41178a58926b25d44bb8509115a0c7461888131a51245e6ac8c9d1a1e20846a648c987320d5c1bc83a5060a0a7405b80db119230f40cd8d569193064419c8b9d181a32ec65c82cd122d22264648cf319ae31fc0c88888919322fc3e1897512f6142443885d119fa336c643891f19de064489048bf99fe34146788d03184e15d43f488af89ae3dea444ccf918fe33344108ce890ab15d426d48418afa3dea41fc2070a5e39040c889ba8c73283c4ef882113e917462ee87a689b71fa42ee8854866317a42e3863d091909ce38487b112961c741ab8121080e100c1cc8775296e1db413986b305ba1a3434583790c720a7419883c1077e121442083bd03c2136c2e886130acd136e41f801b004a14bc0de84da907f28ac5118409143d136e26d8a8914962c3c55e872f04a2064481144db89b62d142048b1e89b715dc305822d016e066c26d8a8d13e6293c560816d01ae20fc1288191013a3b8a26dc7e909b6178442ac8bf0a121e9a2e8cb131672102457f4331929604841cc827305ba1c243d8871d06ae18e414e80b706f20e9434587010dee1acc3b694b7080e100c34f87750f421e6c75d8617183a20eca538f230ba217b444483311626102459c4331911215dc42a89d9045a0cc242ac19b15e22b5c51e838103b624d231cc305129511761198577170909ce38487b112961c741ab8121080a196c34f86b704e647a414889230d2e13bc24685e917c20f040f042738f621a7c35b87090e3a1db4a5b84050cb604844a5835710aa22bc1398697089e11742e2848d091318e42f4943888bb1c243d8871d0d3e1adc203840312960d5c090876d115e196c1398697089e117469a839907ce0a7405b80db091617f418d87d30c2a18643cd8485077a23240cd8b4516d62d544d58575127909ce09087b10d3e1adc69a87090e3a1db420384030cb6252c1ab869107e20b6492680b70912036c245845d0bfa0c6c3e9861504e618643cd83bd111223240cd8b4516d626ac2be893d8bbe24da464c9d9140e27844fb89ff13ce22c60c888aa915f1a7c35b865b115e1a5c1f882d9249a0a1c24588410fa61e6a457c40324fd21563d8869f0d6e21542e282930916313430a831a90ab1ec434f86b70cb60e6414e924d07ce0b4434b86e318b213a41fb81e717c11c0e1e58084858b171424641258672094449e41218e121ec434f91a90242101420381250c66189416287a117c2171a198c9fb141a27fc4f789f70fd217743d3860709aa0cc2162c1252352048420284070c660f3434f87b10d721c2438e894b06ae0b12319c1e10bd248e2092c7090f621c748d4869f0d7213c40908403080e117400d80250cb6252c1ab8633024a1c0c3cd83c70e860cb2381c391077621fc8e488b08c671a7c3d88709037a18cc3cd8703090918ce1e387430d1609cc267c6f70fc511762c6838d03c21d0441d438d8bd2184c1f4412592961c243d8871d06ae46a434f86b9024211741c6812488bb101c34f87b10e121174267879b14d2006c010811b02260b543b844cf880a17a420386170b8d117600d802103c24e1c60e83910782046c08982d506f10e3620384030ada16349cf874103c104968d4869f0f621ae427887090e3a0494a5b86f70eda50e42f483e8824b0484203801b0806101432d91a908ea1a7c3d886b90e121c744a583570eea52dc37b868d0d161c0c15b825f0636167430b879b06c20e340928013161621546f98209143e103c51541258c2e1e6c1b0859d080610140928f87009a11747eb8fdd1faa47bc7cd445da6e64db47f141258c2e1e6c3b883610b3a100c202812508ba4dcc189936d150613248c3445d880a100c15b8fd7059e2a4218dc1e1270e1f4c457412585e6167430b879b06c2133c055845d11ca471c0929024824346a434f87b10d7213c423a87090e3a252c1ab8775024218cc3cd81e106c20e442ce85e9296e1bdc3b6868d0d161a04381923b25720fa4139949b11921dc41bc801f003210dc2fe86190c2617041d2811b037a2bec0b6831b16f62ccc7c34b7b9c022de629b831915912cce26780ab1665133e8219049099e40da599ce0108ba08dc4718d3920690c6e00c81bd047e13f45858855063638a46d3901a90ab41bc836823720ed) (q (ReplayFast.packedGroup 6 0x9cc4a5812107321c243d8871d06ae1a7c3ba86b7296e1db424483dd07e20b140fa866b017247cc3398685126a045c3d0879b0f2a0604381884f07d2087c1d284d105ea20ec2b784fd030634d4092812f0bbe05a423d81a70a3a23f448188691ac621946628d5f224203c45e741a78c5215f46588d87115634820b4c5df045e069c1c78813067205a44b186290afa21a45d88c9b268a343217ac7090f621a7c38e94b704e61adc244876d022e1e541f4847f05ea1e820d3c7e9071e204c4b5896f1ac634bc43282bd05922eb20cec6191ab904be37a881312c625ac4348d6310ca0c6a092c31d08ba31545c88c73186a0494620411784e61c240fa91f30f6252dc34f812f022e078430e9438822f04bc38487b10e3a252c1ab812107321a7c35b876d04e652dc24483dd010a087c0fa866b0ce647cc49a868501720fc41628775071a184c3c98d3509a2159c2b784fd0a1e060c0d3863308f61bd42ef8117034a067428e890712064aa46b18865179e34c440e8c00833b16042be8bfc822f045c0ce46f59b0636746ab8bcb024a34a20cec22f0bbe1bd416584db1276067428e857d1a4221045e146f5998a361c5e78d311b560ed4078857d0fce3a42319c1830bca204c4b1896912d621a44808d630ba2219418d851d0c5215f45e08d1f268a32ba18dcd931972355418d8bc88ba30efc0f341a7830618cc0d283bf245e0de407682b90ba231846398c7518a62e3c6338bd90c1a15f403a85dd034d174637a8931127624cc4b8842b0a121e7c2e887a708f51e7e5c4879f02611e9e63b8c410766183436187c48c67045c18e845d08f62e446398841186911763d385d10c4e319c62e8c311156303218ec96312d621a46b1886518c230fc6098b8f063703c4890412f8f621a7c35b870904e652dc24481f523e604bc23f863d28720bd66b885c6825f1c243d8871d12960d5c09083990d3e1adc3b68273296e12241ee8085043e0c6c0fa866b0ce647cc49a868507e20b143ba83e90bfa0bd431986170b8234d424680b70b8a0a4c1d2845d115a0c74097445d83361fa44c085d10bba04bc4b585091066358c6c7845d171d18ce3d8869f0d6e1c2438e876d04e652dc24483e903c21f4c0f3812085eb1c248f981810c32078210fc4f305b60bd406d814707d20de4246821f00a6481a18dc94b0e121ec438e83570242021434f94b704e607d4335867323e624d434286b70eda12241ee83f1058a11ec31983e90bfa0c6a319c7b10d3e1adc384871d0eda09cca5b848907ba252c09083f1058a07d4335868506ae19cc8f98935010a11ec05c84d10c7a11fca1c86330f26045c3e38da31a62357c6628dab03221cbc41047c785961fcc37a893b116e1f1c420c6c701e60c147d6447b9b02353c6928bc7024a365218dc7090f621c74139869f03ea19ac34286b70eda52dc24483dd129604841f882c50636361c5e78da31b3a34c42be84d500ea0b24079844508f604c218dc7090f62252c34f871d06ae52dc13981f50cd619cc8f989350d0a02e435b876d09120f7409083f1058a0c6c3f9cbc3179a2ecc5d7841f04a21b1c888431b8596136c49d88b7126223bc26b831b0f8f34a46968d210aea01d4222431b89ae1b1c07984a10b9e115446441f58f621a7c35b87090e3a1db413994b709120f744a5812107e20b141cc83570cba007c11f801906361a5c27783e90bfa1e540428c590f8e045449a81f516622da44d48ad5154203cc12886c71f7d1f1e11e80db21b11e563d086170f3507d63ba81f512d6358c3ca89971b162cb23cac77503ea25ac6b18d350f2a0b2c26d4795940a2d344d28b3f045e136442a44db89ae1bd20fac5d103ea34d44fc43f18eda1ec434f86b706ae1c2434383f10cd6493405b80db0916037c3e9879b010a1e540cd89df130627d426d8a048f2b2cc45b489a91542136e079821289131c2406691f309110f7627392b907ee0782162c7090f621c743b694b70d3e1adc139894b02420e641ab8775058a0c6c33580b923e619cc34289350912136c3cd81e1010a34d41c6861309a213cc2b7818307ba06941df837905721f1c3f98cf71a0a339c66d8c2517d61f9c2be833b19de18343ca47f38ba207d461047c792d225ac2178d630dea33945f48ba72236336226dc77503021c0c30e83e90ade134427981831a6a0f761ee862709b624cc28487a719de183c64344db89b6183c5d28d8b19d9136e642891518f10f761ee8c1f19c22e946768ce919de17942be893687bb136c1ee8d0119a222ac64344db98fe33344558cf487bb1fcc2e884db12c615f44348c7b19964d145d1431b8f621a7c35b865d019a1a5c277850d07e60fa2162c2730e121ec438e869f0eea0b14342866b14a2295c52f8a5514b6135c30388550ba20f749d6896a858b1c243d8871d0eda52dc34f86b70242252c1ab91d909120b1423f83e90b820c6c9c383e703cd0b1638487b112961a7c38e8357296e4cc48ec89350d2e197435b81210eea18cc16284d109e61f1c38187f3108233ac6408ce319e633f430789aa90832104303860b18f92106420885519de34046738cd1123e128e20f84a29083335c63f8ccd19d222c467a47f3845a08cc5c947c7858a13448ec86970cba18cc38487b112961a7c38e8357296e4cc449a86b702421dd43cd80851a6a1f1c4ec87f31112) (ReplayFast.packedGroup 6 0xc6e58c891515150b8e5868b2108122d1a0fcce1d045a291c5308a571482292452a8a5b149a0eac2bb85db1f2904860008019003e07e432e92690586048408882630246199c3ac80cd05c648cc92886150b461a5a171c4ed05c61da41bc83e90776185492842c38cba1bdc8d541f98002197493486670eb2033400c86630872168c30a81f882431974934819b0002048413180cd003e198c15b82c308e2116c34b42c38002197433387590cc611840fcd2330f45048600c865d09d61a2c21c86af0241000632e819b0cce1d643318001016b1e8c1cb92328003197400c9281047a49a40cd84bd0cce1d6439380230022007c33187750f1a02d41d283e307ce0c941e186eb023607e450d8a2d147e289450a8a130c121f0c36489791ac60b0c50882bd0c9a000475042c38d1a231c51a41f98cc6197437581231c3a07e43ab80690d221a3410882c308d625dc4bc88d71ac60c6c5478af7165a1384488431b843e2a54543857709aa1112161ce1d16ae2cd45518b0d16da03e425141f99c3a08b4331865d0dd608f425e81f916ae2bcc59a8ab714c22a8c1be833f057a03e4161911707c221a421584bf0432076c0c38a0f13aa3594738816f016e01a45a3812b135a023c7b08b0d08122c82161c23d1bdd07e6116823d0fce11ac4b881f9058603e43648fac858729fc520831d05960b0c54e86b114c5087e07c86c91f9907e65708aab14a22a3c15e9116816b066c3c6823d0cba49a425e81230cce1d64393823f0eea47040c180b503f208b470e821f06361f9c1dc846b12f625c4438821901da4c1c159863910520e8c1bc82b9063a2084570911714a10c76542911714810c6e00c801f047a2bcc59a8ab7141e29841d5837d07460cfc18d887f1546046c07c8fa886372cd4116823f18da2db445c8869043203b407c82b31545087e0fc819b0cba49a409186670eb2006400f8775043e2cd450783a306f247241698c6d04222a8c08d82c581f23f3210fce1d0cba199c3ac81232382060c39383b908d625e44bd8d6310e2086407686310c720e8c1bc91c905720b7c10886f1134a03c459641f9847a1974934819b097a048c33387590e4e008c00c8011003e1dd450d8a2d147e275c5128a15075a18241d187c306f225c40fc8a1123920b4c16f8c6d02360844509898501e63f320fcc2b90fce0eb488b823307aa26141718a34816b0064011865d0cce1d649348123238206d40c1819b0f1a08f425e87270022007c3ba81f3045e087c16287e70636182405a831d14360eb43e1897103f205fa18ec727047e19743ba83b908d6076c4bd8ae110e2208410c8a8501da4c1c15941f982e61a443458a15142228d41659116816b1dd439381830636182410f8019004619749408011003e02d450d8381075a1f0c4ba9213192207e42f185df144235bc51442c58e4e066c3c6865d0cce1d6493481232382060c3ba821f147e0b1459a42f58c5e4d72162c78d15e6076c1d5865d0cce1d6493481232382060c5ab860b042a21bc6b1865d24d2048c3db837905721a2c26d8b6c843f087c5ab8a3f15e62cd4586860b0756076c20f8577042a150c486886c843f087c18d82c515ba0bd450e431b945a2b9417ac1db01690b1601180190022007c2bb82c5143628941d6841f177a1f0a162c577016a11ac0ed897715c2243420f85428337197493481230cce1d6439380cd0046006433187750f361e641dd91c1030606d42cd819b25720b146c482f5043e0c7418d8b0916a628ec5988577083e2ef4235431d93ae27f410f8e3d13da11ac2bb8bbc843f189c10f431b858a197400c80cd0cc6199c3cc926900461d64091879b077647040da859b03364ae439387750bca0bd418d821f8c561824306821f15f90c6e32e92690cc6199c3cd87990eb20eec00c8023024647040da859b0336033495c82f50bca0e3c11782c50fce060c393877505fa11ac6e9897485fb28b4512827314390bd60f386630d161ae2162c65d0032033433186670f3249a4011875902461e6c1dd91c1036a166c0cd92b903061c9c5ab8a3f16ea2cd4305822d0fd20dbc1f7837b07220e5455b8a0f0bca09cc58684ef0bf6106c530833f05ee2d1c94a852c84e715dc20f84d52906225205ace1d077202d2108ce4f04221b243638b6c843f2c9c5128b350aee32fa0faca2116422a2c4108b108337198c32e92690246199c3cd87590776066c35e41d9847a4cca0d3c4af07d1066e1c985c51b7106066de81df03b628c2097c7ed0fd62d9a090c01f0cc613349bc82b6822f1c243d8894b0d3e1c741ab8121073209cc08b82dd06f206041e081e1025e185427586810cd60334791412f822e1c243d8871d0d02045c4a5812105ba1c243d8871d06ae09cc1cc8379030212141df81a7025e1a7c359866b237202dc06b819b05fa27b20cdc19b16862c242048b1c834f1c243d8871d0d16045a097c12f129604841cc87090f621c741ab811705ba0de413981810782078435986810d1a1d245268a55081229220c0c69f0f621c243ca876d0d021c040ec416987960ef43cd412f8e121ec438e894b02420e6408b86b3025e197400f80110032008c6dc843701c605b40d981690b1a06042b78ddb0ad906063d894b682d3006401181b304c6004404c8a71138504be08b87090f621c74139869f14d904965858fbc822f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9e11f832f15922b945168b4902420794145cff7062a3ffa0eeca2d019e2b941d5822d000219741f283f5066a048c5a881dd13920a2c557834b06a6390452b831d05ce0dfc1c18a6f16a61ac434a431d847e0af41658a951cca2d32173c5870fd634fa145c1dd1392048c5a887eb07ea0f9451680cf15ca0eac000823f06fa0a2c197834d0e4e1f2452b82b1152a0af4683428b85e607744e48123019e2b9400086670cba2b24720875505ca04843c381fd8e3e40f20eec123019e2b940008667047e19741a7835515921d5455782e502421e1c38f903d0337443418c917482432b94516823f169207948488ffb063241aa067c121145a00041e087931692033c3c48b530bae08fc3ba819b16a207745648bbf0652121419a834f155e27241c485871185077672886670cba0c2418983190eaa44e20cdce5102464704564831320f50486516800107821e4c5a48ff9019f07741b7839513f902d611e90048003048405a8b570772066c1d68e1d045a00043338023003208fc331823d0eea394418a8ac9065e060c6ef81b5152a0d3c18e832b0f361e8c57283e70b3a0d5c0678aaf05ce0df41b690b703b601444fe8c9102de0a1c2898a5721760af432686c917a5033e11f834f063a2b941978183047a49540b6871b13fa2cdc2ef8e3a816b066c09080010cce008c00c823f0cc61dd4067832f1bbe06d41a7831d06561e6c3d183a507c60f9c0fe80b50032008c0da83570306394470e823f0cc608f425f848902da11ec1be8d65192202dc143850f0b0211ac15d828b111a25c44348219268a03b415192f31b9e26b22c0c6b11d19143e5518729153d0db610a8e1b06d9122625f848903b6283c3948a08897f2bcc3948aec891341f4299908083fb008c8f88001047e033c1978ddf033607f43948aa30032008c0da834f063a2bcc3f586670a26198c3cd91fd1e0e0cac1f383a5024208b411e877524aa122423d828702de0df453084bf141d07f600080230cce144c0678019047e0cbc0da834f0cc60c743cd91fd1e0e0cac1f383a51bbe066c090822d047a1dd45768b73153e1f9c0fe9255091211ec143816f06fa297450484bf857a445c0ed88a683fb008c8f840cf875a066c72883150242000433380230032198c0de846108ba048c25f85930ee63c1c3cc80cf09b647c40fe44db8a6614dc81344bf8cce008c2898ac703fa14cc29b84ff204e033c56641fda05614f441f81fd227d128e29b8b2489130064648447b956e1ca455a446b94fa1ca453c44618e521cb456c445d96e61cbc569445b847e40d418c9108819f006432e84390b2e033a19bc7150e3205bc5a98aaf13fa0cdc1c488a510250fc60118019039606d21eac59d23610eb611e90b4873313e43704357803219741ab4393862639421abc4390b32033a0cdc0011c0104860008a3f0242066c516823f065e285c397823d1b9a0c6e18990b0833728b411f832f142e1cbc89c40cf819a006432e938d019e4a02090c121145228fc51686090002199c01180190cc61dd40c18ddf037a06d45098309069e16541db831d0f361e8c783859d146e1ca42bc8f0b12ee499448685412272056428188fb113e47e41764121947e28b400086670046006411f86630a32144c0cd81210f4628c427f831b065e37f418e431b945a008c00c823f037a285c397917122460c4c825419b947e28b400086670046006433187750f36066c091831d037a285c1d9872f195225d44bb8509085e0c7450b8a3b0aea1464333831b0e46204c4eb816d258226c218ec23f122d066e28c8a2d0cce008c00c823f0e3a28dc394819b063638440de431ba2ea08fc895832f20a20c4c50b419b8046006411f81b513620cbc72090508243008c5168575147e000400c8011047e007c3ba878d14360eb40908a370e523c2c4bb9265085e3b7c50a819b036a26c41978e410692070a0cdc39d047a0d543d88306824328fc0118019145a000411f819b0e5e048450b419b847a12f450a8023003e0064008878d1436199c28c8513145a00040cd81bd142e0b9481f91711c8214d44d8916d03fb3514738419b80460064000823f02430cbc0da80b58f6232f2000c66700460064008801f0cba1dd4393875924d2066c0008121145a28fc30487e703fa28a42ba80b50f1a286c1d687c312f61da430a80cd25720fa451084d109da176c4178984816b199c33180b483fb048451f8a2d0c1200040cd865d24d2199c3ac87270cc607f405a42e382de06d20fec5930fce08f425e8a15019a008c00c8011003e1dd43c686152572286c1f48a21075a0df427584ed0f8628d44c2897512fa0b3411992131a5e07f41a089d702de26c2090c0010cba49a409186670eb20334011801902420f0c8e081b50b360b8c30a85a307d213ac00c81230cba1a5c64882d30ead0b8e32e86670eb2066c09083c30cc61e8c161c39706dd07e611f84a709520aca090c0010cba49a40cd81230cce1d640668023003208fc331812107c60e5c8e087a3036a18542cd85a307d213ac34b81c91109048632e86670eb248cc090865d24d2066c00082c31c3a048c39380cd0cce008c00c801f0cc608f43ba87a30c2a168c21c876907d24ae426884eb09da044415b845525fa17c40fc86bb05b20a7453d80b700d20b8c235897512f223ac4088d6306362edc5498eff1335) (ReplayFast.packedGroup 6 0xd3c19587430f92060c150820f016a13f497e920d042a08bc17189d7141608b43058a090fd613442a08909112a178477389f085c7006401182e2845f15e40b78a08842b060c32e8019271a134419b8381045e182c0ed83ab042a21b448682f50a8108be11784d1146e28ec3f585790bca312c3038a2509ce13ac27682b7144228d44c280ed017a084a19bc22f14322bb4577860b0fd615e42f28c4a854300040118019047e1c9c15081bd1c0a06d2150c7270cba0064107938d09a202d40008667004608fc19782a109fa39b428987870f260cdc1b4853d0a7614c40b784db08b6422c50b8ab903b6279226dc775062e2b543f48f7b13c90cde393823f047a0cdc800823d155111ee33184e709d61ada19bc23f065e006400f8a1715720cdc56192bf09da2a044c7811107e303bc7c34337942e0eac11f83f11f0e03e419b43f1942e182c00c801f01da03f410c8abb10da15dc20f890d0a7d0a86393823f065e197400c820f271a02d41b682a109b640aa19bc0f11502263c1e582d585aa0aba150c65d0032083c9c680b5047a2de429e90d2841f083c19b82a1024319742cd81d502410db671483f1222a14d489142a18032197419b843900460a840de80b500020334333823f07d21f2c30b851706da38a470083f18a6e14f4887436d819a00041f487cb1c02008c3338001019a0fa430b851707ee006432e833708720a840de80b507e2285c1b68ac287e30c5418c8e9a86db007c066800107ee00641f487d30f9e122408d86630c2e203c01186670a2e197419b8439054206f405a8fd7062a2aec540850f083e03e45bc8fde866f083c0118019054206f405a8001019a08fc00f86630cba16641b6920507d20fdc3e586170fa61f3c407848902360cdc50b8ac3150203e47dc850f1c022de429e8fde866f08fc19b8191144a3f5c189831728ee14d488a4337847e38a474f8dcc841f000406680190cba083c21c844b2409083e00082a107e202d41b48023003206f410785db041e000415083f1016a0da40118019037a0cdc23d865d0b021a4c00082a107e202d41b48023003206f481f90351d3616ec97e86d324e5176e3969030841f008c1078e6d1c0e106a107c2a1137611ec5698349016a15ec50b860b0b022aec32e86990d260b8400083f106d2008c00c81bd047e08f4714850f0c76176c56192bf0da62a043f184cd076a0f94076926b043201a4107886c8bb708f420f90068a1f03341f483f70a1d160623d800105420fc405a8369004600640de80cd0eea0db42c087870f26185c1f485730b22176c4dd8ad3158e2b5455c83490706177446145db8cce1c7411f8e29207a0c548284581816a0a841b4823f00020fc40118019037a0db4714847b019a007c331823d0bb6203c2c885810bbe36bc27f90db16bd160611e85811599176e11f8e29019a006400f823d0cba373474d8315159a176c1fb92bf0c4249cc36984c70b22114434a81111e4a0d4c16f926a8bbf412c18a90388bb708fc71480cd047a143c1f485910b032b1c27f900a8a1f2b0c50b8019003e1f4c3e784891502046c07c87611f1d122600c823f003e143a23dc00105420fc405a8369004600640de80cd0cce08fc00f865d08f648141f483f70bfa185c3e987cf0a2e38a47008e9b062a285c561848915761a2c56888ab1502143e15882b305aa044a244c41f204d11ee0918023002208f4235c5930eda48c21f8c0cd0cce19743e58f510ea90db60118e6d1bce106a1b4c83f1c8226c2150c001019a008c00c823f0542048c1a6834b069e06d419787cb07d2008c008865d0d320d562c8817c861f284c0c389b6854300041e380cd0046006411f865d06520cac0da87cb0e860fa42cc81ce824336cc34c40b5800203340118019047e02d40de81b5078e0d3c19587cb02420fc41f441218002008c00c80b5037a08fc1e381b5069e0cac3a1812105ce0a843ab42e78cba1a6427a8e8c85430fbc33191c905b2077677386ba83370b9c72841438032007c15041218032324405a40cf847e066c15840b5945a000406686670cba1dd40678ae503ba02d43e587cd0f9247045648755024206144e4859b1ce20fa41c981431ca10a8609d8110828728b41d5822d0032007c18782a10286066c0888a9505cf0b3c7e242a1a26a39ac11f923705620dec54a8369054238320cdc1430032004411f801f05660b4c07e8098824308f4802865d0cce02d40ee80010f9a47043aa8ac9019e2b94516823d0eea0b9455784bd16a63fe40ed8e5113fa0c2c116839b06f205d415c8b370bba461205ac0cf000208fc3ba832f1592066c5a881210f0e0b9c05a83379ca20c5481840b58eea033c0cd8b51000204843c380b505cf2b945a98383047e0cbc5648a2d0cce06144e48cbd05ce0cdc59b87230bba05b43d689fd12da076c68942e7847e0cbc0fec3931591048611f832f15922b945168b4902420d54173419b847e0cbc56481dd019e2b94516800103fa066c3c38b4902420d560f2943283371d6c11f832f15922b943338355155e1c7c172819a86ab28b411f832f159206144e4875b15ca199c0b9831d0e3a27f40ed9433211d07f63ad81dd019e2b94516800105ce1e1c1aa81fd063a394c4fe41fd8eb6199c0fe4355847e0cbc5648ae5145a0b94557831d13fa076c145431d8cce08f41cd92af060d)) (q (ReplayFast.packedGroup 6 0x1b0426886630cba0a2416386bb0de6139c27789310dca265c4c988ef232e03b431a42a189f20a821b5c7b105fa048c333871f06a60b9a17ec63d0002529c1e68023047e198c19586fd0126393498f9179016a0de43da86b70cba08fc11e84ef0d2e072414340938dfa192c331865d0ee61fc4094809309d20b4c37242f58cc61aea150c6630cba13b415081090dc90b8e1d3836a854308fc331865d09da0b5437242158ef21754709420f80d20f620b5c4af0032007c331865d022a13e437240b5895e006400f82a9027a0452049c6fd047e08f432e81290d26113c1434001803208fc32e8001016a083c325938d054205ac10a812301260cbc3b98dcd06d239c403480cf089e1a5c046828305c60f2c95f814285c7198c11782f50fa239141bc84e70f6a1ada0a1c019047e007c11e82d3050e48241574093842a048c0b5865d0032083c9c680b5000208fc3e687c90e86024c0a182e305fa0e041f8c2d305610e06273801f0cc608bc15b8df727110bf6244822f05fa28945478b2d0fda0b041c083f1132d0e065618a8f075e08b400c823d023a0b7c73a926b06f215dc034808d06f62714770833b08610bf6244822f09a2006411e82fd01e613dc16f926b06f201a4046837b070203e45408a87136e15dc22284691dc10e0650b8a13146a26c41d782c10d8e08c419d921081e70e0450980f313090bf611f801f0cc63e2c7c28f8f083e125c3b08f8d150e13bc23742e3841e197400c938d02d6085400087cd0f921d0c049814300220b8c17e92e2870303e4078898a85fb05ac10a820f0cba00649c680010f921d0c04987cd02864c9a171c65d1ce24c9c00c823f003e198c21480fd09d213bc159846f05fa0e041fe82e300e23cac4cb86c713490b8e11f8ee31dd20b8c77543fd847e24ac48d8f84870308f480642fd847e0acc508898714b6294452086c701e23e3a0a1c23f003e198c27584f109f213d4244846f019e39c4346814304d23b8c7748eeb1dda0b8e24b8dc88287207c4da40cf89f20064008880c8127000410a87430f921f340b5865d0032083c9c680b506d239c403480cf02860b8c049808d0d1a0bd617a8a13143a261451a857705fa2894363841f01e63f8217ec7ed057e08cc26880230032004411f801f0cc61dd427382b714424e243c387931476286c2f083830f5a25ac4b688111ac624840988aa50a72132217ac4d1003e198c116860b03222a045688abb131e1fb42bb80ef22f620c440888ef12320bd456184e7056e2afc9c485e10f0e2b5217ac6c70c690b8e0a1806909a2006400882fd05c60bd40c88a8115a20e0404c8abb09da15dc561844519ba231a1c0c4f709d2263c56180ef0d8e0f6217ac23f003e198c50b8a1304a210a427b84e909de2614512846f1d2d0b8e00c801109f213d404c421582d6197410780010cce085417182f502d60a8432e8019041e4e3432580b5047e0cbc1b482e706b2075c0348093011a0e040c88abb131e4aec2758b8115850e061c0865d142e28dc50e833d0d2613442758a250713107c46c42e382d6197400c820f0c7a000400f82e285fb29140c88a1085c703f411783cb05c61b5434942f582d60a84818816b041e0004333865d042b1f3410a42e38cce08fc32e87e305622efc3aa422f8032007c08884ed023508563aa91c1069a0b9a0b5c2a10cba0064107938d09a202d40008667004608fc3318775030606f40da83c7069e0cac3e48743042a145c17187a1045e48f43f482f514622d7c558822d0c1615e48fc834312a605ac4908a010bba05bc59d42f589a2006411f801f0bfe175c17a83890af215d41c082fd01fa13dc42e82b3134e21a49a28a9e871308b42eb85ff0fd218dc4608eaf10ce499417e91f9155a05bc4f1838f25790bf62eb8b41156a0e240b792bd14110bd651b8a150af20e246ea91f885c70f1c32e87750f123c9c773801f0cc64e2426880190022122408d82f509f213d435880e505c628c45958b0113422c54539841f01e202fc79d42e3803e006408d82e305fa28dc5108a1d144a26143f585d5046609ca17ec38105fa1fac57685bb03ca38b217ac2e3003e198c9c484d107fa13dc17a857916be28dc5768a9f165e2c6c5b381e508ae1b1c84f42f5825e0bd400f801902360bf45108a25146a261450984570d8e03cc7f443fd825e007c00c811b05c60e0417a82fd144228745128a351426175422b86c71d5a09ca17ec22d05fa2b8458881e5075617541fe42fd845a0bf45428a8b03ca16d21c0c5790aee2c1a17ec22d076a03e44018f9d0b4a16847f342f594622cac5ad88ab153108be32584d10cce198c3d08b6316e248f42ff87eb0af21c7c11784e709e2122422d422f947608b40668b1d0baa3abc2968b42842b00040118019037a08fc1e381b5069e0cac3a187c903060a8410780b50f0e0854117838105ea192c31e84d10802139c27884f309120b8c097845b09b628a44c285dd04660bf226dc22d0a62136c59f850f165914c657c8a8715ee264c2ee83b51d85136e11684db15262a3c287c5dd04e5136e11683b511562c8c4cb85dd01de200a22dca3b16622da44558aa08703197431e80cd003e198c2e38f2708dd0cde274869285eb15e42ba8b4085c7182c3038a24845f192c066866702e61c7c296421580021e4c3c38023003206f411f83c7036a) (q (ReplayFast.packedGroup 6 0x21344778811038211840858a9f134e138c0398ef083832c1c59785bb09aa181c24f417586820d1455a8a5d02ea160403481c0863b008c008836f072a0e440bb41378046004411e8137108605da09bc0cd074605d41bc8205156a0ae409b80b70fde269a139c001079a197433381d1054202fc06683e90586073c01185710eaa397439381830ae6004411e92310e3a1e1c18e8b5f1682174c5a885ff09fe09ca18ec3491bda31aa064c001079a197433381d1054202fc06683e90586073c01185710eaa397439381830ae6004411e89c90192164491889c70e3a1e1c4e585ff09fe174c139c5410a3a23fc48540c9879a39744e887eb13924c7c06683e90ae6006400889c10802160404b80c905060e2446283790686271479889b90c0e0c744e982730bca26ba1c4c9c10032004403480970216271426a83888b03197474e4571879a166c3a1917888fb00040e882a1017e03341f482c3039e197423e41cf8046006432e8355039d0b0e00080bf019a0a841f493fd0cc6199c726879b044a0f141618001054208943338e4d0cba0f143ac8e00858739340118011047a0b0c1b58593097a05f229fcac315021b2456c453b846608c44bf45398fda1bc41098d63131a1fdc4c845378032007c16d82d102291426294811683830704218884916e2282428485e50f5914c61518e508a1f174c757447d8ed249a2060c0230181073e0dc8ea50b36073a1aac23f1d110b0e393859b08ba0daa150c0010cce198c30c862505421e641df82c283a30d541f683e5017e000406688db05420fa40e8822484d309a44c38e8113690d56091800107ca008c1f688db054245e41a6865d0d3200041f2802307da236c1509179069602fc06683e900220d52200c65d0d310bd60858eb88543199c33186190c4a1e8a060c01102f102fe380865d003218f40008023047e08f41508123017e13dc34b838105be0a1c09d85a8817f000405f82a102461974325866700460044331823d018211fc17a84010d7212f43d887730eb20f148e081a302ed100633386630d6a17443cd42f589de139c05f863d0002033433486670046006400f866305ea045411385a9077e10043d142f5800202fc19b865d07e21a5a060c0bf0542048c32586670cba0bd43ac84c90ee502ee05d80c114d50bd6150812300020064008865d078a47040d182f508fa13a404b84db94f61a5a264c663282911f600080bf066e0f1417a85f5003218f400f8115044d118611f84c8866f197411f86630dc61b8425783c909d20abc1698696854302fc32e866305420cdc37042a1817e000432e86670e9e0a8422e836b08fa136c230821089b713a495d44c9821e0aca23ec23d21dd11861f88e8c88bb08fc1e2929086d7118422e8b50854319741b5865d0cce02fc3a78001004600640088e8d088a06e491a863d047e198c11e865d0d2613a437083f1054208a41f283e7050d11862308b570e562b22222c3c51c3d0fc611f83c907e110c61a48df48543006400f865d066e045205fc2a1017e1d0c380865d0cc63b9c1738693089e0d3453d86ba87fb01c42b840c1817603044ee436b89ee1a4a05fc02306d61e1c21886670a2e08f432e82a10eaa12f4008844502fd02ee05f80bb07f902fe4c180bf13e110c60008431263d11a64c782e51321116e15b8b2d15a22bac55982e51fad111632585f088630a84000836b0cba199c3aa8123079a0e8c1bc9113052604f400f864b0c7a004424580e4880305bc68e43fd932a03062d580c113110e9e16c842886d71c04331836b09de1ada1b5c47b0e02198c1b584f30d6d0e0611f823d05be0234143436b8002007c00c83cd05421f243808381022a304431e8b9f03920daa099c133059a0afc54e43818cc617d435c436b8cba199c150875502461c0400083cd0cc60dac1bc87fb08510dae091865d07de1d5c34b42fd847e0b5c15842a1800218f4a5386fd00020f3431e94a705fa048c1fa865d047e198c15080ed074d0a8617e812306d62d9c15083ed07ea18f400094a70d8219a4333865d070229e48dc80b70b9d0e0617e812306d62d9c15080010c7a529c36083811dce2c6a1c0c0bf0b9d0dae17e82a106d624ec2158381080203b4222863d0002529c0b584af08ea08cc091812f07da0fd436084d10862116c05b83ff165a0ff4303821488b711d4331823d175511161f683f5047a2d341ff80b7017e0a745374431847a15e42c3857f169a272459b83ff016e02f405f816f053a2772200c001079a18f4a5382fd02460fd432e823f0cc60e9e15783370dc90e0615082fd000218f4a5383ed07ea1b0433486670cba0e041d38a6b163246e405b85cf01da4c7a1d3c1231dcd0e0617e81231dce0e9a1b5c2a1000218f4a5386c106d64d3c5a6436b8542000431e94a705fa15e41b586c1269e048c7738b1886d70a8417e8123025e000431e94a706d60fb41fa86c1070211d49a783fd8cc637dc5ad43a78cc6524a1c0c4750466134433380230cc616742ff85d50a2e246447694930baa192c26880cd0cd2199c32e934f14ee46e405b847d08ae14b45968b3f09d2102458242a185fa00041e6863d294e0a841f683f50d82192c26886690cce198c32e899d134a0e044c491b909161adc4ca8787134217fc2ea83a712761bba1d3c123134e04bc2688a6512fe0d641734381934a) (ReplayFast.packedGroup 6 0x9ce05a80010eea28d450a87ed04e60b8c8c98a16863b0e24119831d146a284c50a87ed0a620ea41c5c33f06fa483a1c4c98503b6260a18ec1db09bd067650c899101de2a120a2c23d1f5102f650889871482293452d8a43148e276c077837d03b6178c05e8c4e827b006400892e2819314c454740b5863a02d400080c9033a04f4331801f00220064066861f028a13cc237802325d604640d2921a833b0c74064813d033a02d4000861f019a199c011801f0cc608f41c483e909ee13cc27c846f25d64c7c08c81a50f364aec25e8e82871300042c5858d063a032409e819d0c3e0334333801f0cc61974975931f0a961e6c2e3846f0d5e1a4a18ec8c5016905161f4858f02890b560918692828b051c0a282df0b7d073e11f82d482eb16240bc413d8192000430f86670cc6089c98f83bf0f4504861c1817c819f08f41d090d88193033c00c80110002187c064858f019a16fc2c48023047a0a1408b9230819f02d400080c90b16163c2c6858900464aec5f283831d05032605a80010c3e03341f484f709f204f409d8340817f06bc34940b5817e000430f80cd016a163c1f481a50242006400f865d0d260b9c27586fd07e204540ba40bf8002187c06680b50b1e0fa40d281210192199c01180190022007c331823d1ce2033c05f81cf097a4bac11293fd01da2fe41f183c90f46139c25484af023205fc88980b71d460c741c489a508d226b44c581d10d8a3a6429c438984262c1459f840916310c764c68213156502fe30f83cd017e08a63a0856e839f000430f86670cc639349fe879a816b000430f80cd0cce198c11e81cf063a0e6c11481230b1a12f41f48d8d0f360f340d7931f016a0de2114c1210032004404b8383063902fe30f80cd07d2379405f94a70aca08a21c1c65d112e3aca1afc23f1e6a3ce418a8f40863b073c1af83a30002033433380230cc60c748898e8307060f343d187b106850e0e000861f06be008c0e783a322263a0c0358589063a048406686670cc6089411383890686122c1c187a309f614b4257855d294d0e263d8835f8032048400880970002187c0668667047e198c11e8f250b120fa41af871f02460c743cd83cd263e06bc05a82871e5d0c761df831c86bf000406686670cc60d0c3cc87a1079a0c721a1c58906bd073e0908011003e073c07180e10d660e9c1a143458246136a0e7c001019a199c01180110cc609cc6c68345243616240e787a106bf141c29641cf802208f413981210032025c0e7865d06bd0e0e00c801f09d61be417e8114868b09cc09080190022025c0e7823d0cba0d141afc4bd0d310d16000861f04e6363409080190022025c0e78667003e198c3cd87a1079a4c7c21483450e3a1d3408c84eb09e211ba1a2c0cd0b1a06bc1f486d502d50d0e00c8011012e0d0611f823d0cba4aec0918374858713ac1f4858d0d310a8600c8011012e197475942938002033433187b1022e46a435c85890715073e0668023002208fc11e83530b020a1c911871924350706189831527e104860908011038200040d2802302ee0a4c0e781c1000204840d280cd0cce198c7928205256638c2149c1cf0382000409081a50cc6007c06683fb0c3e162c1f484ef08de008c008827302324ad2139c023002205da0e7c1c1000204840d28663003e03341fd861f0b160fa4277846f0cce008c00880e301ca0e7c0e788db1d0604643d141cf8022007c000861f019a162c1f484ef01ca0a4c27a86630d6e038c1cf80b7039e04bc0e08121034a14ec26883fb019200641e6878706f20d7c11380ed022a0fc436082730586173c5b389cf165a0a8458c42c38a76269c4bf8997132a0a862c38601042909ce4d085cf16b5074616082cd1315073e0908663003e033400083fb0c3e162c1f484ef08de13d400881cf01ca048c000861f019a199c33184c90b8a383c4f583bf0aba4ffa0e7c0010cc6007c06683fb0c3e162c1f484ef09ea19a43338019047a197435b86bb17561edc8dc811507ce089a0e0c0010c3e03342c583e909de070427a8663047a12f435b41c18002187c066858b07d213bc27a866309921aec69b82e68243000430f80cd0b160fa427784f507f6198c09083e7045214dc35d41af8e821f8a090c0010c3e03342c583e90242111c2b74175a5d60002090c0010c3e03342c583e907f6006400f88cd024204541114121847e0f2415840c98002187c0668019047e007c0d7882b078a2efc19780c907f6162c1f488cd09ee0ac408a40c9800206bc11f832f078a0ca41a68745080102fe00c865d095a10da000c0cd047e000405f81d105420fa4064859b02ea0f143b4832a8193032405f80cd05420fa40e88001188a0d540e7812102eb05d406482a10002033433380230032198c2d481b90381073e0ba80c9017e033415083e90002199c01180190cc6166475285a9038339349fe81c109764ffa0e0c6630cba39347d1822482eb02fc06682a1026f381c1f440c9817e033415083e91c0e00040e882a1017e03341f482c3039e1c9c0c185730cce008c32e847d079a4c7c2b887551cba032413985910a5205d42188137160d05d6000847d079a1974333877503a20a8405f80cd07d20b0c0e780230ae21d5472e831d019209cc2c8931f0e4e060c2b986630f42171c22a843101da2d445838aed16e20e0c0ba81c3108e)))) (q (q (ReplayFast.packedGroup 6 0x1a4a05fc65d019a00040478091016a03cc05d86670cc60f8c067839d017e1e6a067c3ed019a00040478091016a03cc05d86670cc64aec4f5879b0f460d0c1d181fa8177162c27b83e88123000433386630c26316a047c0b5011a000433180cf011e1aec00f80190236004404880e910a603cc05d8f3e812303340118011003e0e541b7820507ca03940ec84f907d2162473b408f819e023c048801f016a006408d808d0002033432e863b0c3a0b8c108853f072e0dbc1f280db0d161dcc21b87270ac61554090852d1ca2007c00c811b06261d840fa8a9308122a1a06dc211003e14fc00c811b019a199c008865d0ea2036c10280e51072007c00c811b182e04847288119862a380206dc01f0032046c00880e910a603cc05d835e819f023c00080cf0c3a0b8c3578210819f023c0488001019a008c008823d019e0fa42c4858f091a036c1b783e52461036e01183911d25033e2788211078206bc7734091816a000433380230032007c331865d0c9211bc23985c10f2602f410884f10719023e00f80b50032000433380230cc6197404780910c9211cc2e08793017a11fc1c640bd8b1a163c3a881b3223d02460478475012202d4000852f003e006408d865d086e3fbc11e90d51946437a047c0190122007c05a811b011a00040088663017a033c3c686bb01b603a4429808e81b7198c06686bb06de0f940ec83e7003e11bc32e8019086e004408d8121004608fc10280e525e613e408c85890a5a01ac2ab878b01b504663338023002208f428a817d03920e1a067c01f0122198c23780bd06de0f940ec83c107ce00440468001019a199c01182e30f3204640fd820502fa03942c783e909f205041a040bd811a198c1cb86bc8123023405a809107de0e5c1ca813d01790246000858b003e02d400c811b019a008c1b783e507ce0f040ec80cf027204f42868e330d5e14b43c58dd91c1e35bc7468fef012203ca09cc01f016a006408d808d019a199c0118011047e198c32e846f017a08140b780e5036613dc0a486bb0d1611343a8812101b7380409c8fee819f007c05a8019023602340668023002205fc0be8205019e039427b8940819f007c05a8019023608f406c81e6817b007c00c811b002203a440b808f81e602ec79e408d816a0004066866700460064008801f0cc608f405e80cf05b6036c06b808d07f6162c27b83e90c26187417187a30d620e841b784c907ca0ef4921811b0292023c0bb413981820c5418b901e8183285c56180f91501023605e80cf0182050400880d700020334011823d0cba04e434b8693011a16341f482e3097a05da09cc0bd019e03040a080d70002033435882e302670fa42c48db682433f5c0cd8a8e81831974060813314f604841f281230ec60bf2099c0bd019e0304280813302720004066865d0d2e1a64358858d05c60fa2099c23f02660aca060c0cf03a202f406780b50002033400c801f045e046c30d83e90b12163c06041758b1e05d2060c0d70181074632e883904e5048632e82d514f5033e00080230032004406785890b1a163c2c58097024104ce333823f0cc619744a881690fa21ac437040cf816a000429780cd003208fc00f865d019e1ac409981a704260a7c4a88c4d091e0fec6f2869704c60742109c001019a198c32e86e50dc646ac1fd83f70fe2139c2644133816a006400f823d071204cc14f853102223ea2099c001019e1ac432e80cd04260fec3498697024629ec034861b07d2139c2688263091e02f405b852f047e04cc159865303a307441c58e5083a308f485b4133953a262c54581d10f6610b4099438b80a22df21c4c23d21790e1e830900d02c2439a109c0b5047e007c00c8113056603cc06786b104260b7610882d9847a3eb2109c0cf0d620004066861d07d2084c35a84fa8427007c06686630002033c3c387f50c3a0fa43c480b5047e006408982b301e61ac405e80b7089e13bc16c83e5266e084a16cc00114f63a3426489ea8427111c227843d047e048c1738c2d08b6084c4c68e7508d23f5a0d3c1130986069a067c0cd05c60fa438082e3017a198c24586b6817b02d40668667003208fc00f86630cba02f435986b505c60b6416e80cf07d211ec08986e502d2254216ec0cf05b904f6000858b02790d1627384cd063b15341f442e38002199c33186131cb10b6606780bd0d6a04f416c865d0d110b6611e80bd0d6a1acc00086670cc6197443082d90f2a1e6c14e83e3017d0b7605e86b5019a199c33182db09e6218c3ca83e884e70d1495d413d80020334333866309de143472c83e8819f02f4359813d000102f611e8001019a199c33180bd0d620b746dc886323160f8c3ca87a10f3609cc06784f917ca0fa43a68db684e71b542fa40cf8cc6199c3cd87a10f2a02d400080cd0032007c08880cf08de11ec36983e9099a15343f140cf800203342e384cf019a152438083e8817b08f405a80010032007c331865d0d6e2eac0678111017a186c30e86e50422079e7d680f381e628944cb80ef151d02f600080cd017a0fa409ec58d0b164aea05ec23d0992199c334865d0cc61adc1d091b924460b6415c83e7016a00645d5801f019e044406684d10c96079c102813d017a05140ce831d04e626144c589a5131a08b41d585310fda0e2a139c23304e60eac07789df14fe2a741c3833f0341) (q (ReplayFast.packedGroup 6 0x4bac1118623250111e601f8ee288d3011c0208ed288cf20f4922445b861238e2218c5b707d110b63b282bb0eaa0f1c2d344258c4616a206dc0db04fe09ec1bc44238b221dfa1f9cf4d1ec60d9c7b843eb8c364bc20b2c1dd1ade017c0b243e1864e31c216dc5e7267a0b6a1edc7650cde31bc34c84f508a50efe902875882cb18f40b243ab80be39ea1d3c2311fe10e762ba850e86cb17ac1b2439b82be1b721ccc04310e90e5e8bf8116872b0cec3d44391809e4f5a1c3c15112090c46024831085170e1c145438f8c121c5a1c2c33f07090bde1c782f6871700ac966437180a20dc21c4c69d1eed074632c81d082831a7c0a04387830650ca1c1c14f28b50dfe0a993ec86bf054c912434382ae37aa1a0c1571ad50c06056930a85c7176495e42e18d4e0f6a16ec15f08cd0b6e0328c928417101410542d980ba329a081c049020504ce1dc81328107101404142d58c462262161c04d28750aee3839294854305749374293878a3972143c5931e0d09ce01a885884cb0ecc654421380aa3242102c66d0ec507ee30a916883eb00d41f541e78e1e4b120eec5911c65076633992d280df01bc73c41d18d4a1e3a0d7c15527b1066e0a88fc282ef05449ad41418e1250e2074c7550c3a1d4206dc3010f761242067c7590ea24e4c211861f0b1a0fa205ac017001e1952049c3c9078606ca048c0190022197404b812f0dae1a4a03bc06900e601dc2808581130d023604b838280d7186c30e86ea800301ac000808d0c260fca046c08d052601ae04980db00d602d400086630cba033c04880e90dee05b2067c00100d61974212409381b601ac05a8001019a008c008861d0fa21f2404983f506b20d4c0a04093800201ac3e4861d0046004411e80930b12033a049c0cd01260fa20a0c17707d216240be40e9819a006400f86630cba0fa40bf8141047e03a20bfc4af0732069a074c3bd1bfd024604880cd01d20fa20bbc64b1c3e03340118019047e007c331809306b206cc0bb8de50add05de1fd858b01760fa42b7811309ea0abc98840db80d60004066865d01b60fec0bb861d04c905de066800101b6162c1f48663003e0fec27a80190cba01ac46680b501fa1b948cb809282db186c30e86e082831b8c09cc4eb0dd503a6035808d0cc6197437c86e109ce1aea06dd1d900d5023e11f8de50a9a153c197406b80d60f94047834d01b60fb40008bf7019a197434c858b07d20dbc04840db80d6023c1a6800117ee0b9a035c001011e4ce45fb808d019a08fc03583e7177e0cac2b1855107d2198c38281dc80d7023c0468001019a199c01180190022198c11e865d01d20de41dd80910f361e8c03580db028205b421b84e7027105b628684f50d75036e32580db011a000406680230022007c11e8507246205fc1028db1232505063258423064a159a035c3e900d6033a099c611043103a6047800117ee0334333823f003e198c1f191c10656158c0d585510aba0fa409983970f46171c0a080e8826708fc04783e3065600048e08563019a15441f4855d03562fdc33386630f32171c099814189e613bc1504133847e023c19580012382158c066855107d206ac5fb801f0cc603a623783fb09da0a8206dc0010cce08fc331823d24460d2c92a8485060e1d2c1ce879a811f023400080cd00460064008801f047a023c1fd861b01d2036c07284ed07d216242c781331d0648c491183531d7104ce06d80cd0002023c1fd861b0022023400f80e901ca13b41f4858f192a16341c1808f0022023400f80e901b6039401180010c36033427683e90b1e1624741412f847e043415940db81b60334000808f01d2186c046812f0266198c09c412f8002023c097861b019a0fec32e82c3019a0fec214412f81b6008c008823f047a04bc5b79241050d04be074808d0cc60b8435d40db81d20334000808f07f60234331812f01b605042c0868d0d75050606683ed040904f611f823d05a60a1c1f282b081b704bc074808f011a000406680230022198c11e80db027313ac35d40db8c360fa42c4858f01b504be000808f0c3603341fd865d025e163423c412f819a000404783fb0801048630d83e90a9a1312074c001011e186c06683fb0046004411e84e707d216242c79231112e05f2047c08d016a0004066866700460064008823f003e198c11e808f0566122408983e5077a0f2c04887a3017e0fa43a680cf8b1e48c205fc4f916ed023e00f80b50032046c00080cd0046004411e865d011e024405f80cf01e613e441c80bb07d216242c6858f0d32036e1429230819f007c05a801902363f3a05fc08f003e02d400c811b011a02fc06782dd025e04847f780db01d22a3c56182e51ca22aac128835314a104be00f80b50032046c04686631fb2066c7cd80db1426079454c87870d71048604780bf019e007c05a80190236023411e82d901b603a45128ac305ca3e6455581db060e0e6c4fa40e9825e03a451a8b6714ee2b4454e822d0c1e0ec419e837f05760f84728887106260862074c6c714c6284c54f8a8106fe0b1c116860f07620cf417283e11ace29fc43889b7042e05b40ed89de81b72bac54286c715c1033e00f80b50032046c000812313d608447f740bf811e024405a8001019a197407980bb017e033c09189eb079e1a5c16f8378819f19740668001011e024405a80f30176) (ReplayFast.packedGroup 6 0x8fc331865d05664a4c8cb887f0dc10626000837715c2198c32e8a850dd61ebc16240c1811a00041bb80cd00460064008801f031213f423d80c1137e2b8450d848715ce172c34a861715ca2bcc0c3857b071e2a1407c8f86871f08fc159821f0d820e3c55c44878046007c000837708f6004400c8a1b15c2121c54280f91fa63e642d98fc8890f008c00f800106ee11ec00880191436087c55c8185019300048148ff90b6640ca060c18908f602341d68001004603242ce81cf0182087c72883131586285c0f2907f1f32422424c877d0bb62b646ec93b520cd087e11f84868183073c01186670b3a145c23d83ad0002198c32e8e510626087c1b3877d1f3203048ea86eb154614c4841421f839e0eb472883130b3a11ec0008023047e45447e99089018207941978a25276a12642ed41cf875a00047fc8367206503260c4847b011a087c7c380c90d2a2cac51880f11342073c07c8a98839f08fc331865d05661ac473e81ce8d63465c11f9293075a00041bb823d10fe39a43ce83068d2b000406692f881933e1c0c484fd011a000406686670046006411f86630cba145c94085cb0bb6185c06482b32526465c36086e110fe1a5424c90288d2b008c00c8011003e2c9c5f38b35138a15ec1c740c98cc61974375902d093a032210fc18908f602341d68001019a08fc331865d043e172c30b86131ca216045df940b0dd60c3c342884b05461a261b38f988d0b0eb4000908306ce457a187c30f1529121e5df940a843f062423d80010cce008c11f86630cba145c59589cb146206145668bbf23aa502c5b286eb043e2a6223dc66700463e7c97585168313023400080190cba173472880f308f64bac98f8221078a0f2413489cb159a2d240c4848681e700042e6837701e60d1a340c00106ee17341a3cae704d300046df40f3800217341d680f306ce45448ac90331fa616bc1048a3081e7394400085cd075a08fc84090891ff241fc7cc85ad06262cac5188acd01f22efc1a3408d9ca209a40798001003e198c04689390046006423980cd0b9218640da83ad0b021a02134c001003e198c04689390046006423980cd0b9218640da865d0c2e18ec3338011047e08f41978bbf0e9e502c09186eb23820f8c21682688d03006432e8001003e198c49c928108e603342e486170cce08fc11e848705664a4c8cb86e110fe1a2c3ac836b2021121e00083770cc61974375902d0ec22a3c54285db093a3e1a134c52d060e05f2079c01f0cc611bc00c801101e6025c23980cd000202342e4863d04d20b7c24381468b033904189836917e504961d6823f024a3fb407a8f9281e709a4000801f0cc602340118473019a172430c865d0c2e18f4008823f047a496437594ab01e63f34108868d0b024b545da42698032004432e809b04d220e434b42698022006404d8001003e198c0468939004611cc06685c90c3206d432e82690d2e000400f866308e603342e48619047e1bdc15980f31d9d0236331801f08e611bc2de84830cc6007c23780cd004600640088de71c0e05d4290921b1d0616340ff8c09011904de27981368647006400f83228cd330240ba464d96ae107c586412f8032004432e86930d321b5c09e812f012d15de00f866309d215da31cca8f152a107c54346338b261d9c2cd92308c63199c011801f0cc620dc28b462f819a0064225462b8002033430a85ca8c53199c011801923fa152c313c5a9036916fe33c823f0b7d1806025939c889311241f445ffa176400c45190b68bc719ec387874f0846178a1d1c3a3222517ee2b281bc85df0d9c17745f789d20fda264c4a9099117d67e482a321f917c687f82a31f9517a60af91fe8bcb000492e45e38cf61c3c669874f002e48122eec5dd2669052e2f485ef0a21022e16f84f301aa022c0a545e182124a922eec6571a35176e897940720f9176633d870f1b5250122e9c44708db02cc218846d0902174a2ebc039099d157e059805f17f202ec21b431d8abe0c722e9cbf902964a241f3922a8ba3000433892748b9f120c35084ad08de12942184523800219c460544938a461ee424940c38166030a2dfc70b08c5155e2a783e888371c441f4841b0aae145a2ddc8a30ab6196494745b582b23462225c671271a112c21c42db8cfa4ed42ac82db0a2516ae017802d1d8112ce017802d1d7d10c62de84308907120c23f83e885c30c641c141d1807e25520b6c4b30d4a19c462c822b0dee05b42d5906705c21e140e886b7002a11fc24191af0897112c1f445ab896608ac20285ab0c82063400f874717f516ae33884b304561bdc0b686a5080a005400c937b08de2fec35f8739040905b625986a502da185c0c6801526f50dc6051811f06e107161a481c48a1f02cc6038373097617a4287821d0b91169e299894e8b43431c82e90dd02c240222bbcebd0b220fa216dc06505b515d605588068adf05642aac5331bf1153629792fe824f0a8ca049221024d14fe0008c968a7300c426745378c3e0694112438d8b1e0e3228ec5770bed143e02d811a8a03100c93b44fb86a61dc226fc58b0ad1136e34e8e48899f10148e844ada71212b423844c989720fa225ec19502ba42ea256c48307d111e697b8222824f02a4023812688d311e4026846888f311e47c280431d9911e6024804708f1121602680491f1911f62c78c9488f7))) (q (ReplayFast.packedGroup 6 0x176a064c23f011e0acc04686d7019a197406483fb0c364aac1f440c99ca20004046808f285a01bc1d683770cce008c00c865d0192188c0da821f0b021d640e793c11c0103267288001011a023ca16806f075a03340118019047e197426381e50b5210e46ef832f0b4616041b58dcc811f01bc04680cd004600640778e51011e03240c3c4250369032630d8557098d023e077808d0c560eb406680c90626061c1fd861b098e0fa42658547011e075a0c3c001011a01bc077819d01920eb4189862b0cce008c11f8c2f04d2272c5668b49065e061c0f28623146108a6572818714350796066866700321974263831d046a168c21c40c9811a18ac0008377039e0324573419d81de0234315806f019a199c01180190cba0fdc359925f267a14540ce81cf0d010676333808d0c56008c00c80cd01de0fdc32e925f267a145472883ad00020c4c0ce91d503af09a4566419d811a188431740ef811a01bc1d68001019a18f432584ed09d2075c0ce86b301de06b40f28dbb042208a42c08e5084230064008809700020ddc011801f039e3b944df8add00e626420f2cf29011903be0ce863d011a18ac0008023056e03bc9da87da833b023432e866309d61b8c15b862b01de199c45181d709da00041bb819d024e07f20cec65d0cc61b8c542819d15e62bac3628fcc824f3944046848f075a00041b38685039e049c7e940ef83ae0064037808d09da004427480970c560eb4000837704d203bc57389cb160226840398e6083af0064037808d09da0044274809709d618f411f823d0cba089c1f283e706e903be046862b1f3209a45188a9901de2682037c06f03f905be05b8baa81e7102457140c182de2b8a037c08d00de18ac079406f875a000411e9431011a03040a181891ca200041bb80cd047e2b9c03783e9096e0acc54281d70b62212c8af41d7847e17c48a9406f818201bc72883ad02aa00041bb80190cba163c2ca85990b3610e45728ae315ba2bb427f87eb1f9644fc20780a927a610fc0bb889d23d60e720c4c6150311050e00080cd003e198c31e85c927110306046800106ee0334333802323fa03041f484e909ce050c0a2cadd08162b7a0a1c3ad000208f4a1840f3875a00041bb823d2862430c85c85b315cd0306333802326010236000808d028605140eb80f303fa03042e686bf1bb628940ed816f13e903ce0a1800101e6176c0a283ad03ca3e6424c907e83cb00041b3915109323f4a079c1d7028a006432e8dd92502187c2b080f283af05140a1808d075a000406680190cba075c0fe836722a23f4c24c849b280e1a1444181e483fb08f482b41e586660fa20ebc0cd000205142e5823d165644940668001028a172c0608b2b02860eb433380230a2a145c844800100460064008801f0efa1dec59a8b3123aa20545f382e5155503065958145028602340f28269018228920a2c08d003e198c2378473058a0514331801f08e6050c1d68001003219742de86170c32184c94085db03fa0e3c3758a8f0d0a14c40a3c6891fa50516331801f08e611bc0a1808d0002006432e8145071a0624940863b0b7a185c30c85db03fa0e3c37586850422051c0eb821308a5075e32686c90c71051e32e8663069e007c239846f071a199c00c8011047e2efc0eb832f0e9e4b540a3880c83fb0eb43338023003219743ac81bd039e07f429a853d22ad0516331801f08fe11ba0a1c08d003e198c0a1846f08e60514162c47f03110516000837715c2050c00f866308e6051454280190cba008c00886170c321bac3d782c51435062600080cd0cce008c2e491fd07d10516331801f028611cc237808d047e197415981890dc20514278838c8313008c00080cd0cce185c2e491fd09050516000837715ca008c00f80110032198c0a1847325a2286c11e86670cba2bcc1c78ab90eb206f40c88e94828700041bb8ae1011a033433380230032004400f865d08f6286c0a185cb0d2a0d5c30b8ae515e605141c78ab90eb206f40c8872f0e7d05160008023003e0ddc008801908f6286c5708a8501f205120a1c023003e00041bb8011003211ec50d8ae1011a033457384870b1e062430e83e902862a1407c82e30fb61d0417384571dce2b7a173c23f0bea3fa2171c0cd0b1e39141f441438c3a00048cb906707961d040a182e683130234000837715ce2b84011801f0022006423d8a1b0c1e0334333823f0cc61974579818907720acc9499197071e1b043708ab9050e25d44bd921310e21ac407985150f3a05cc0b787bd154e27a479682e2850f00041bb8ae7075a199c011823f0f8a485c3bb8727062a1cac577907915da0a1c28a46b18306465c0008377026603c44c891dd10720e04705448780020ddc01186670a2e0d1a23dc00106ee1afc573808d04d20306333802308f6069428b408d80020ddc01180190022007c331865d011a030435886b30d6a1bac2438ae114361ebc35f8ae722be452c2d990828d7f000406686190b951ad60118019047e198c32e82b3012635da243c0c10d660234331865d090e1bac34246b38002008c00c931f036a47540d94487875a000472886b306ce45447e9884b090d1ac6060808d075a000401180190cc6197410381b503661a548ea838f0dd6062434286b106ce1ace83f8f990a62121a358ce510002422442581e51531121e24d8a8e871f) (q (ReplayFast.packedGroup 6 0x187c24483c315720e4c728800106ee023430e8af300de03b4011801f0022006430f8a1b026621c44bd886f11e221b4932861b00ee2a142448ae1011e1b0c57583c315721f9c1dc822d0c262b9c2fe83ad062a0c2c3e1877715de1abc56f875d09a6115c2ea8aed093e3a44345844115b9023e000837700ee2a14046861b0c3e12241e18ab907ca18745798023003e004400c8a1b0772184c573863b0cc603343fa85fd00de03b41d6823f050e41cc4bd831310e204ca046c00106ee01dc542806f019a197404683e9011e13e427b813b027a1a5a047c00106ee023c5708077150a48fc579806f01da008c00c8011003e2fe4089899104360fc40d282fd148e26fc060caeb00e21b0c1ec408f819a02341f484d100020ddc03b8a85247e2bcc3f3806f01da008c00c8011003e13241fd84ed09d6139c23085cb15ba26445758adf14362b9c11982cd0baa0ee4308808f137a030c96b83ff106221a410b818113d215f406040c38cc608f40b7408f8466161403986372552222a046c00106ee01dc542858f0b1a162c097801900020ddc008801f0046163c4df8077150a48fc579808d15720ecc04986670b1a19743a8858900de03343318bf9223e178428a84890b960f8c334846e811b00041bb8077150a0f0c8f2808f091101de03780ed00020ddc0118019002208fc00f829f00ee47548f28af3143602442b9858f0b1a26fc5768349011a0cbc0c1813310da10bc0e1408d80ee01bc00c829f003e479408d8091011e0f8c00080110046163c2c4861b022208bc066808c811f163406683fb047e023c0ce8328811f163406683fb0cba154470f8698811b198c2a481210b9211c4604817880ef0a7c037800106ee033404689bd0b1e01dc048861f0a6e0fa41e6808e8123033400c801f023608bc30d83e880ef00041bb808d137a2ae414f806f075a006400f831304a201dc52381a506b20e04088408d80020ddc55c83af053e01bc1d680cd0046006411e81bf012206cc6e3821b28f22bcc04983e9011a023c2e5831515ce38042ae91248127060c1d6800106ee033411f85730a9e15442a5858d0b1617245768add15ce1cac04980c3213646342d8918281870cec22181c081270e542219114812300041bb8ab9075a0e4c03b408f80020ddc579829f00de033411f808d0b962b9c83987af0d8a2b842758aea811b006400f8663018612a4279811480ef08f4801406f80020ddc0118019002208fc00f806f0126032497580ef137e286c0798ab9030a01dc159812880ef01bc00c800106ee004400f802301de26fc04980c925d6286c0798ab9030a023406683fb15ba186c0478667047e197425383e90b1a049c5429197285a024403b875108ca3b8a093c00106ee03bc06480cd011a186c04784a707d21624571858d07f6004400c801f0c8201bc01189bf012603cc56e81270ada18c40fd840915bd049e57686c10cce197439387510da62bac16081d681e701bc00c800106ee004400f802301de26fc04680cd01920fec56e858501264bac50d823f23aa087c197874515e62a143938aed076e18441a480f30d82485c4bb92650ebd03ce077800106ee024c11f832f011a033406483fb15ba186c047801f0cc60d142388adf0b92141c07940ef847a415c0778093039e0eb4728831302a20324297808f011a123c0008019003e049c1b382090c8233048a340ef875a00040a340c98126023c04680ef0c4612dc0a180c9024e3e620a1c23f011a023c07784b70566188c049806f00020ddc0928129950a3e1c298902c81df023c046800106ee199c01180ef0c62144c0fd8577028a023c04680230cce03bc28985770022000431881fb003201bc2d4801f0252288420587aa8253000404981cf075a07f41b382091fa5049601180190022007c11489be81df024c046806f01de0334047814307d204940c384cd0cce08fc32e818d0e9e1b4c3eb8329069a04a20ebc4e117b506360118011047a048c2c987672461061e333865d0ed21d52092c0cd000217240778019004601bc2d48093075a0ddc11f832f024a073c5738ab915ca0a2c1b685df062a16c482a41259c820da44e440ef8032008c03785a90126023c046800106ee03343338011047e007c32e818d094a10e436685a30a26500c3ed832f06d6049406489bf1c8240c2064c23f0566024c03781cf0d0a14c4187409380de02340118019030e0234066809307f6197475a8093011a186c00c806f004603bc0d9822707ce0f9406683fb07d20bd42c680c88127023430d801900de008c07781b3044e0f9c1f280cd07f6024c008823d24d6231404b40ef811a03341fd808f00de006400880ef09da13ac0a180970aba10a41a6875707ce387a077c08d0c3603341fd83e90c5215442c680ef033b0d3420040ef811e198c00f808d0c36033400085c908e20fa42c683fb0022008c11f832b07c60f9c33480c980de0064008823f047a197404b873a8127023c037808d019a008c00c823f0566465c0fc8093096e089c1f481b503661544195408f80de02340118019011e032431e92a501de06740da40ef811a01bc06484e909da023c728863d254a0eb410f821101de14bc2c0419da32e008c00c823f012606cc19587451e5103be046823f011e0acc06484ab09d213b414f806f091e0eb40008377043e08441898ab910d6) (ReplayFast.packedGroup 6 0x12bc0bf833715c213d420f8adc811f048c0388023002208f4319408d8f7e01c439380730d8201bc0008377019a198c32e829f076e05ac37584bb098618ac1f48ae70c06485c4bb92650ed200041bb807300de033426183e900e21c9c33380230032004400f865d15da1d3c2c7808998d626fa038c07300de00041bb86670046198c11e865d00e2305404486eb097618ac573808d157247946179124811b00041bb8071182a2bcc039865d0cc60224375806f097618ac5738603150a033497b816b07d215cc1db86e30d820eb472883150616094490b8a4712ee1a34932875f15d90226038807300de0eb400083770cce008c11f83c90112060c19782251572187c30c831315ca348c28b836c811300041bb807100de043c57081091322136407680230032004400f808908ba0d5422289bf0246291c57682c907f90226000837700e201bc0878ae10212305457980730d8203b406680230032007c55c808917f202341f48ea515ba023c5728725259218d2047c00106ee01c460a8af30766008c00c8011003e069404989be811b00041bb8071182a2bcc1d9806f021e2b84084899109b208cc30680730cc6197437087e70d8203b400f84f509e22b742378adf0d7e2b9c2ea82150a3a161457281a513790226000837700e23054579861f01e62b92038c3ad00020ddc06686670046006411f865d00e22bcc0449067079618ec30e8617240a2b940778ddf0a2e2ae408c836c811300041bb807115e6008c00f80110032286c039806f075a0334542811b022208bc25d84c30da60fdc31593190fbe2bac2b98ae715720f941f382c10c0a0e4c03bc00106ee2ae454283b500e61b0403780ed075a008c00c8011003e08f410c886d10de10bc44982a506160944523838124d637044df40718046007c0008377003201cc03780cd047e1efc03b808d15720cbc038811b045e130c1f4808915ca06d42cd84be81130334039806f09860fa40008377097618ac573823d0a964492038c023003e00041bb80110032286c03780ed047e01dc0468ab9065e060c099886d085e21c41dc87e7045a01cc11e83c31bbe0aa41958e1f03560fb4091834b148e26fc5768aa70b0e07141c2808900e2299c4f4899101ae0a72046c023003e00041bb80110032286c1dc86110f7e01cc360806f01da0eb406686630cba0c5c397872b02662b9457688710b1a048c4bd8091034e05fc08683e90c264dec14340778046007c00083770022006450d83b90c2201cc360806f01da0eb411f823d242e25ec438813303060cbc18d8ab880e701bc00083770046006411e807715ca023403980c102421f6c5798127011e2ae40de8e94824f00041bb80c102421f6c579807715ca049c25f872f02460d5455c41278182000409087db00e60ddc570806f047a049c10d90ef15e61ebc36182fd15d5049e060800102421f6c1bb807315c20234827822507921eba090c0c100e60234000837700ee2b9403783ad0cce008c11f81211572049c579872f0252186410e851715ce0a2c82a85b1209504a6000837700ee2b940398121157201bc060812715e61cbc00c808d004608f470b41278002006400f86250fba0f2c08d40c180e601dc03786670032007c32e80c102421d6431287d90912046a090c06f011e087406140c18e4e00041bb807315c201dc03780ed0cce008c00c8011003e19740908af30eb21d3c04783c50186068c4df81270bc2096c17e89910182291a093c00106ee01bc039812115e601dc5728ae10c0e03b40668019003e2a1408a87af076e485c4bc88f10c6a2b7427b859707d104860008019003e1f8491f88ae80e701dc0378001019a199c32e807302421d64a16862126060f34117818707d10486000837700ee2b940398ab901922bcc079c72f1c01032631087da80e700041bb807715ca01bc0118019002208fc00f823d0192042c1e280c313224c0c0d189bf00e60cac70f8123148e025425f80711e0501ce000837700ee2b9400c8011003e008c06480c3034626fc2bd806f021e2a141e2930315e60edc304810b13220afc311808d01da0334333865d0e4e50142d18add09c601cc0988831074e25c448487c30a8213f42cf85c915cd0326000837700ee01bc06686670046006432e80c901de501409191c1036a166c264862b185e0d1a077c023003208fc701832e819300041bb807715ca008c00f80110032286c305808d00de03b4333823f0cba0e941f183e5078e0f0c10c8a85045e0444434887112f6032419781b503120e0428b8ae701de16642cd869881df01bc06684c904d1032657987e715ca182c1168001019a199c11e865d0e4e501490b86c515d61a3415d8a47060e1ef415e8aa71e5a435a046c00106ee01dc03783ad0cce008c11e81831ca20c4c55c808d0186023c3158c2f224a2b9a061c23f065e199c32e8e4d078a1d3c0918328811f006400f80c3023502360008377075a39441898ab900de033400f8663011a023c23985c90c320c8c061c3c30911023e0c1823f00020ddc1d68e5106262ae4197807700de0334333865d09925014091859b23820f14092408d830608fc0008377075a39441898ab9065e01dc03780cd0cce008c32e8513011a13242c99404811b008c33385170b7a01bc0668019003e198c237813717f101de1d6800106ee01dc542808d0c36))))) (q (q (q (ReplayFast.packedGroup 6 0x156421693b483f300dc0c840018002175a0f2c0011a11075e0008972839f00045fd41c58002133a0e1c00123bd01b6000806c8383000423141a78002463a0d2c00106c9067e000820a833b00047254197800246920c8c00106190636000895a831300048ed4187800237a20c2c00104cd060600091a682ff00048f9416f8002327a0b5c001033d051e000921e828b000491d41438002249209ec00107a1009e0008026826f000433540c3927e030a099c001181504c662c931b259d04be8e18ef682530a7c13192cf17ae1efc3ad87328127156c049412791ba21e2061d2850185004602f801108710496031855b1146057c45941238a6a013c0ca8443172a372c28c819711a104860d993130371046e1318bd682330004a4a410d84f211348ec410b8a6638da084d1d91d6e2f5a082c02b101103de18a8dd7100e0bcc43e80f7256d03f601a8281182e2fc46158bef020a214a07bc263191102e600080b881af000433e870f080e057c906832719a6035c3ac40f380020baa077c03b0405035e30b92b10f2219aa066c6190425030e02891a3233e38649b582568183098c90a40bb80925172049c70b02be018c45982528023004421b40918e1e0b6a047c2f904f9023600084050519022619390b280ef0814115875b0e6101ce000853880e3139c07b406f827e015c13880948047156c0af8510803f0c5418990488023151c329400180220eb4000823d003350c482b401180de00041bb80cd0cce008c00c801f00e601c4044808d0faa1f5c047816b07d2004457586d3023639342a88571212d0046000837700e219743338089019a01cc04687d500de023c0b583e9252e2b8c2b98ab9150a0ebc39380ed075a008c00c8011003e198c37682c10dca12ec3158ae71ca20c4c1288a470122264408582df1436181410c807710da048c1a9926515da3b7c553409180020ddc0448ab9075a01cc037865d011e198c37686e50976199c03880cd011a1f540b583e9252e18ac728831315ce1fb457187d70e4e006400f811d0466139488e839d0aa22b92047c00106ee0224039806f055201c404687d70faa199c047909702461b5457580910212264407686c10126291c06680230ae20fa4331823d269e0f6449d807508562b741ff84ef02dd024e1078756812300041bb8073011a1b7c570808f15ca181c03887d50cce02243eb909715721b0403780ed019a008c00c8011003e286c1d88191043221bc478863515ba165c07e83e8811f00041bb8073011a1b7c57086d515d6135c3f680710faa022455c87270d8201bc07680cd00460064008801f0e822bb419e808f1436044c116860f076202ec56e8b870b0625244a988ef10d22484250821708aa16942e58ae6811f00041bb8071011a1d0457680730dbe2b8436a8aeb09ae1f5c39386c100460064008801f012614dc5ed89be811b00041bb8089157201c439380730d8201bc33380230032004400f86630cba2bcc3ac87510fce02341d98123150a0aa4156837906f6023c0848537021e26444df8ae10dc248643468a470a760cec4be82c91a5d023e000837715e6023454280890cce01c432e87510eb2163455c83b30e4e01cc360806f01da0eb406680230032004400f8a1b034e1844086921715c225ec4388e5106264482044c0710e4e01cc360806f01da00041bb80230032004411f801f01220f4c0478aed018247548f28af3143602343088a85242e0ab4044408f80e200041bb8743011e2bca060c09100e201cc00083770cce19743ad874f018250b43698a8505822baa060c07100e61974333875b0e9e1f5c048806f00020ddc00c823f003e0304061832902360d3436a8a4705962baa060c00106ee2b8403880730cba199c3ad874f0faa2b942bc80910e4e1b0403780ed019a008c00c801f030603bc56e80c1012606d407e859907d10306331865d150a1b9415e868f148d024e039806f00020ddc36a810915d60b344c8409180e21c9c03986c100020ddc01180190022007c0488af323aa1d0c5728aed01260a4c4df80c11c9a060c2bc807100e61f5439386c100de03b40008377019a05ac1f480d715c203bc56e8de70b92143c1a340ef8c0e107c31a8bc50a85035e1188e4d03061fac038872700e61b04037800106ee12ec369810b0c562bac4c88ae709ca075c1ce8add0b222b8a049c00106ee01c40488af30e862bb48ea8ae50af201bc03987d70046006400f8093238206d406b811b02221b4c1c08e8c81af01c439380730d8201bc00083770032007c36f86d515c2044c575838109ae291c5dc8d468127008c00f800106ee004400c8a1b00e20244579874315da4754572872700e61b0403780ed066a0d3c4df812501260ed454280c18dbe1b545708aeb09ae2f6a049c60b043221b421787e4812301c439380730d8201bc076800106ee199c0118019002208fc00f865d0f7e023454282ad011e2bb43a791e5143618441dc9217011325dc4bd926510e204cc0c18329069e0222047c07300de00041bb808d150a0ab403887270d8203b401180190022007c091874523822b940c18609011e087450d83b9289d023e3df807300de000406686670046007c331865d011e145c28985cb0b261324237843109e21b82047c06f00e6348c000837715ca1efc0668019003e198c32e85c915ce0dcc489808f07d2) (ReplayFast.packedGroup 6 0xe840d2802280cf0c6412c81290585005e38785590806005c09b9203271a06d200bc70f080604dc2ac8d45002e4ed428985e7077e019c0d686d10ed21a4a1dfd3b50e1e156428985e708664a8422384230bc61d643458bbf28161b9a1dcc6430c76151c22543b7814e02ac79b4383a3f609321b2c5990c4d0d4618b8382836b188436c84ca8197032c8cd41638a46058a0b9c03b0e41058e22a822d065a058c0a6867106a20d941db855b1bc604943a980631afe024c32f84cb267642543118023036a00ec0b992b70d1e4d5c2468f74876f405c0aa8ff686cb08b41968163029a19c41b2855b024a35fc6bc80930cbe06b40a586f707121adc2f5802286cb08b4196816306a21a7410b902086a30cb40a8814f20d5058e87c822d02c60cb603282b580761952043c065048219c4137825d0786021c196835117ae0ad20b1c5230ce208b407e945502c611a40498365007e3f021b2c0fd1e09058e40488e906ca19c4883901520d235fc247892681fb058c07e4365a20e3ed41b29068876b11dc18040fd8806016401a80fd004d08b6291822c876305b42ec43ad8cde10b21d3c67b077d0e962c188d883f719bc0fd420b881a082a16dc04905b50e6e1cd85ba8723053c1c8439d8d4212b20b2c59102c90e5e38792c284b702b412d406f806201ba1c9c4070b7d079620381e483af101c0eb438f82b6109a1c6c4e907d50e1604192ee87030b4c27d42d589da0b5205ec63b01790dee024920a85f700b417d4211994a151c108437586ce259c493436b815a16cc4a6436982aa415a0e0c70b038108b61169056843319c410c422d815a19c41b4855b251e351424790b521863ea477c81550b6608b21b4d0b52862430c7d48c8b20050d961b38c8a867702b40ab833a86c719b409b42118ce2154c1084359814e3d12035c06b0a010a862ce81e084fb02bc013413b843e1c4420382a1027609f20bdc17f1e3104ee0b7813b089e05ea1abc0a51ecd09c6057827086ab010c78d43538e120e5c2b5909886971c2405c43478cde05121a2c69f0f620aec0f08c830a1a1ada19ec69f022e1ec469d86b68677202447491d6866f126c94c4335892e089a199c155029e3e22187c80505850c1e3ce854d1f4104e635187c90cea04e494342f59ab640c2175c52f04250b9e2ad8212843f1c4410f42e380b21134338863e839f100c0e742c9880619c408c4075859201d425e92a680eb0b2403a84bd032501d682b93e1097a01d402890b502aa0c74403887d059219247d4800d002a0c3c1714075a7c212f403a90b685cb00bc7aa407585921c442e180750a2e4ed47d485ff0a5e0b8486042e38bca42f2164c0752175061e3388186851b03d4801426b8a664192100d07d02da420a07fd08b02da423206ac15920b101d682b84fd00ea0bac07f80d504d608040b08db4840310140ca8180828f02cc202827081ab13f403a80ff040218ec17586a704d603540a38f732005035605984fd096a017c99a8bf901aa03440c8426b880a13f403a80b304e203fe07f805109fa01d4059830681ff13f407f4265816610140e1414782c2401a07fc0750d4e38ac85b4075851a0bac132807504d61a9c07f814684d700a40ca8161005a07147c180551da1051e05881550d4e0b941739011032a00b41458f0281ff02c40288155062a0b8c4228fa90722065401682f480eb1a9c058826b080a03fc35380b104d601443ba9427279a051c0aa80a917be21f4a42830b00e909ae02882e3284e3ea2132d3e10665051e353840503121014877814721e503fe0c48fb080eb01443fe882d272224bc1fc849d054608e407f8075059209ac440897104ca1b3a199c28d00a20c748c4887d05d605542028fa9060e003400a830f217a051c85f430f80a21ff4416939111aa0fe424e82a304c608e49e480ff087a4f5477c428d851a0bac0b090b7200635e4327428da7c20bac0b08195061e0054191815505190c3e1878323a16e05b485e430f85d605840ca8405061e0c6c013431d814a02a4799431ba16e018c801430f85d605840ca815500160a367d490b71ea6400c1888309062a4304386867b05190c3647c88d30a66390a183c1570d4e10147a993e5060d0bd6801828b1df10bae175805105ea02dc3538455080a432493693a9091e06242ce91ef21990c1e171818921810bf628c8117217d0bd617586a7080a432402881571eaa4f9447d8189219a4c8428c811721950bae86286a7080a1744865420181621a9c100846f08e617042404201816212e42648481040106de10381b685cf1a9c202818885cb014429a82091c450b8e29993cc85bf19ec0c242db8152506a165c04306c50b1605280a91e6d0b060218ed8857b00dc0e242a780a600cc01342a582ba064a14ec31506210a4e02c8072851b50ac2fd428b80aa01ca143c2f3287d09f60af841a84e300dc0e142698a662f52133c2a3110d08fe3ce823f1f4107f623b80a703f9096e0538f4c84a7149c08b423f8a5e0f5211ec6f70d7108ce2d6894c841f02bc107423180ba0a9c71a422f88864a72116c03f129908a6297859d19a5089e45d8eab1299035e2ae80d6843f16e47584077891e10f403b421984f210ea10bc70b0171085618b80471bad08461f484470021083e01b802683f7156438781fb002e510a105c419047507f69c893ea83f7)) (q (ReplayFast.packedGroup 6 0x12c49be847281ff000c2a3855301fe00542e740ff83be000c0b6947303064bac297841d001e0b7419782b300020b8410a909320d603fc18c82cf0f82344210ac1830006003c000816d03be0b74197852f25d60b841618f4d005e0ddca3982b3079e154c2a38215001a173a10ac151042a0bcc95b824d04fe0a42170c20905ce00bc1a882e121f10b9e1bb83f31eba326216ec183010e003a161c0a31e99077e0c3800282e3028c7ad400382e2000c7e441c1865a003a0b8c1710ce2000c20181c1229905c600181710ce240a4049914c82e3000c00780fd02e2452c78a9131005a0544189831103363d9a0b8c003001e0cb487e4143a112457c0a7948481d7053c1874091809203aa007c00f02da077a007c1df05ba003c0a18fac801f050c04881e7001e0034014800321be43bc161900d05f219640b887968587000c86f8649058643c20b8c5bd001e002c2ad862702e2144a0a1cfa90122079c007800d06ca050c32482e706460e2418d901087130a8c007800b001a0c546ad887910f624a44a188872756123c29784352502195c32c879708de144c2de81dc85cf0b9c18d900082870d94005800d00064024338814286cb077c0f390c10052003c0068649064609cc82b4323829a43d218dc67105f1050e2ad84031bc635fc265909502850b9e33f82e705f3003c005800d0ab604946f187531afe197c258839b06ca10c20a1c0230c46050a048c09105ba077a17ac6a1026d0b76865814d8d42085a048c09103be148c20e814d06450b0e1399060829b3ea400190c3214a0b740a6815f05860b9e3508217201d0b0e151804905850b7615182dd20ae01240aa836710ee0c541738063072e4302173c41d20220c6c1cb42dd85460124001815105870c4c9af887706ce085c831427382a202a41b3818e848702a41b381768123077c04886a117ba1c2c8654091812219fc801822d812642fa048c1df01221a845ee870b1f5d02460ef85232186057403284030122071401380a120ae05441b393e12182063e023818e83f702a47e441df800642e2086c02d1df9005e0ae83968007148c00185591a8a043422a80030e1e15640ae8d71276a14942908c2f256210cc31e85e30d22248c00180170ab2077a086c017000615640168fa11e01000e08680fd00050306139855b05ce03046994003802e000c2ad8fa1005a3c6a0efcfa1035b00b40178eca821b043400181298ab63512086d2fb002d027e0168efa8007043407e8003013e005c0168ecc821b000c7c1809f813e03f404f8003002e0cb40868129005a3b5a094c19b096504360168ed2813f000c00b800520ae027c7d38fab1f663ec41b391eb082e22748db8300813f027c00190571f563ecc7d883670b6637743e0810d1f59027e0018017005a3b42001c09f01fa000c00b802d1dc9000e04f80fd013e000c094815d02e63c820d2c02d005e3b1a001c09f01fa000c04f819b002e058e0168067805e3b12001c09f000603f400b802d25ea3c3a001c09f01fa005c001812925ea3c32001c01700060c5c0338129002e4bd47794129805a005a04fc09f2005049e4739056813f027c85a406784120d9c033409f802e000c86190c1062e415c104943100cf16cc0d74017825219ec1168403013e04a4387867b024a049c0338163049e115400b8f908253148c094870b08aa0b7403381271f0d04a603381271f22019c09486711fb63fd47f98fef1f4a05ee6bf848f11cd04a603381270cee07940e7870b0d3a04a47c8414b853245f2093c18300ce049c0a883331f35049e0b18067045a3f14093819b009a20243fe8cdf02ee3714474882504c60bcc12382891e6e11dc77b80c703be3e62093c19b076d040e33d8403013d019e29180668177156c7d0406782c6093c22a80bb002e019c05d867b0e1e049481740bb88aa049c0a58163017605ec093917722e6040c2d9908e82070a8c02492d902062384103919f10a217a20bdc12708aa052c3388163017606940aa817b11c24284851919f1ab506960b180ab00922024474867102f7049c2ad80bb045a11546f187531afe123c84a9299004611d423b82431f023df47a788e71efd052e38582dc824f02ec0338163045a049c81f90412076126c1518887125a24bc8db880b07f2098c49192571e8d049e05d8067045a058c09386710e16075c6c883050a4e1aaa093d04d20a6049c82840dd85ea40b205dc6770806070405d40c199423a2205dc0670d3a19dc094902e80cf03740338163049e11540608017017605349da859d029645ca05dc0490aea24b4055870f0ab219ec16791730936116c05d40dd8182058c11681e70156337c13192b705e63712060c067045a058c06e817b226a012415181a5018209520d2c87d236e491c96c417b82c6019c06e817b029e423a0bdc0490aea21f48ba944522e503760b1822d034a1c2c02480ab02a21ff44128dc505e60c4c05d840326ae337c8ae8f6b04c603dc23b8247006a0a2406e817a834b058c0a880ab062602ec8ad40678806019c387822d0cee1a6a033c22d080619dc033869b0e1644da0c5c2f90495019e33b822d08061a6c0b1870b22c201240a88575128a21f403340178cf6024c2ac81fb002e0aea093c49b0546049c6ad414ba5b2040c470818b289904a66bf8d7902be156c20186f7035a052c26d83890d6e) (q (ReplayFast.packedGroup 6 0x51c24b800b214a014482b8df10675002e0a384970016415c6598089218107a620b8236828f002c85c90b520ae051c0f3c1772181051e1458f5327c2051a0d0c04b093a22ea0a3c0a502b210140a3804b1f5202cc0b74177811a42fa0b5c6a102d5051e40488d50a664f2c2068e2e8127024c1a0400ba17a42ec77c8045005a051c80181771df242e485a8443005a0dfc050800b06be123c091c59d03cd002e07a90a50886372c4688943119e24a485f81a10016023409183172181079e3508472828f3be401680452176051c0bbc4970676415a0a3cef9088600b402290bb2172415c0ab81771f52079c0a38f5283cf055c85c84051df2110c0168045014a226c29990c1217e4d7c09e41a18ce646cc04690c32182221c6d681a081ab055c06a41e38aba334a0efc309258d06660158198838316bc82b41ad91ee30da0d0c5332755061e24e826682f747b49904177893a02a494e41738d4202cc264848308dd05960569056829f356c9138336825f00bc097406f80de03f482b41299a8a42cc3a2821881d701240f4850b1bad01be03780fd217102ee0248df115e9024e20983428123227c405945f191101be07e82e30047000c85d401782c2400a007d11900de0de2001c00f02be156c001805f002e008c25a8d1b0bba10d432c81650a25008e01180932299008e0118093226d008e0499085001e000c2ad8091002e024c02f815f017619c46bf848f1bc635e41d58403032e06b40aa80ad0a4a008c2ce8355129902ee04985230006017c007815f072e156c69190ed21e643d4338817a8123024c04885230006017c007815f072e156c691912d221a44ac89386711afe123c473907481230244007867f0459024e05d800e80cf055417740178252003e001805f002e003a026c0a71eb500461fa82b0801f003c0089138801f004481280110382003ca0f907a801f004400785232276024c03381c12262013483d85b301d645bc85a826311d2248c77b8f62812703f485a400f8022003c87c40118006004469185530982148c043cc5920ce08aa008c0112062004404381c1229e148c8b290870b660d9c07f8f6f03364302008c011010e0c54001805f0ce2003c197902d0a46049481987c12066061c7fc401982ba05ca008c0870382003c19783150ce2000c02f8523024a0ddc008914b22a241fc3e0814e8023148c1bb8151002200648ad908522c6024c78d401981fa42fa008c2170022019c00c80ad04b6066c82b4019809a054418a8dc502ee00241c38cdf05e60df441183a904c60cfc00c819b048e0fcc14486a90d5a11dc06281a11a95004638586711a8a0044297849280cf000c0168066810f003c882800f010e40520e0c00300be0ee433884b51a3646bc60b85530ba5021e007832f010d061e1bb814f86ce350a092d47301924a02043d1010a46441c3e0831702a241a41bb83670126350c78294731a89019e0a78066801f000c16c800f226a003c816800f22b60494007808722b9053e0ae81f8810f05448a59083015a07b48af8367248a22748db8bf5124e388478c400f801e000c0439056829b1a846bd40118aa6151c00184490021003e0928523001e40a4812903120660d9c3e088e70b66123c3c18c2312ae14bc801893f18520902092c67f0006017c25a8d1b0a8e154c2af8645182e11b207fc14f1dee23944748857238e4bb2007c00f0123000c043c05f0569003e0ae90c1216a003c33f800300be42fc3858ca50a5e50c406090c2801f1c4433f800300be057410f82108007003c00180630ab619c46bc8de325ba10c41f485250045003e0018215001e02447cc400f81223f14048800f000605b47e6400f81220ccc043832f01fe3e1c00780fd01221dd41bb8ed51fa2024e1b387750f8249140498ddd113a078c5fa40ff8122000c0c38fd281831f043164093862e1f0464c8c151a85021e00781e7010d024604880ff1ff2156c7d090848123070407f81df06ee024433d870f024a409433d870f024a1564100800302da0acc27e81550cf61c9c0b6841d202a40b4819804905460d9c43b8d15191e0c2410687590a8a1efc4878d630126509c16d892f0d9e1b2c24a8864812700b401793fb1dca0a4c7a240918122000c0a691368123088c04880bb22c102460aa822300c6000c007815f0002077c05481c102da09640498091005200b40608066812719c4049910284b305541b383f3220e457c017829c8447077c1bb800302da070407f832f204a0acc80a9031205a40cc18a82a306ce342a10ac70f0cf6100c17a40ff81fe19ec2ac870f0006077c0ae93b5072e144c2db85bd002a0ec495085ce84034c7c11083c50eb1079e0f3800f0287019432a40ff81fe421c0ae81df05ba03fc89c814f0152011c001816d0286201c43e9105048650248ca41438412060c1978377000600b4017814306263dbc0018293042a39849758c9882873c341498f5e81ff057420e800f00060b7407f814320f641a4100838703360b0a100c2a30401050e016802f1e9a0a4c77a40ff85ba011c0ef800302da02a40a780ff100e21f40a190f9059e09620a1c31704e6050c88340ff841203fc00781df05ba00b4017822301fa3c42111c183065e0ddc18b821505ce0fcc60a8223044234f46a1863b07ca1ca47d087731a81085600180b10526398464c82231f3e) (ReplayFast.packedGroup 6 0x15c6da813b293d04269f0808982ba0af200ac0650016003c00a80738e1e08c200ac08b00e6018400a905680e7019400586a5001e0794831808b001e0194005867902aa02a49e99431113a0bc41848fbb04be42cc131801502be04840df81d11df10056a1880a902aa0054809818f21ed005686082732005003e85d8073001e0052039c073002b022c0328015024a0da485d81290212022413c90b8825342e405581f6824b0054032836904fa42ea084d0090212404a00ac12500ca022c85d8177032a012c0ec801501422f7c4048801113a23ec42b90c304ee04a482b41d980161a94025905703b24302084c04b0465022e032800b011642ec032810903e2003e01492f5005e42cc184806520ae058414381590096003c24c85af05372f4c860400f832a002c33c85a121c63d640e4800f0a6607fc5d041f183e2415a13ec04b217202ac40490c111aa169a13cc04b0156126494e84431df107c60ac80650212012c0058161273223ec13c870d0f9209f40f882878112400a13ec76505764664297832712b240220f8c0a903e109e6025939911aa42e42d390c0821304248d990e882130424039c07325e904268d98405001619e4084818520ae012c9cc90f311aa042c7804073819201cc9f04277a18642ec82b900306ce300a09dc467027509d6859830906ea415a133c8e9060103fe1b385b301fd04260bf827921661cf4084426182ba0cd212ed14d28a6453a123c8d5128e091a03bc93f00ed096637b8344848b09143c041a181460682123c04b0a66180403b93ca8483028c7b3413d827a455a119c0ab093208ca0f8c04b229a07c478d4231880a19e43528136845f058477241f1893208ba0b2c499124d019685b80652169027600190c9032a0af2032c09d00ca415c85c92fb03e101960328003016200dc6464065813a000c032812582aa056482f40659f52049411881651df200fc03280030dd2202440088fb2176415c0648857238e50c428d8129200508c609290c2813b027403741f18046019433f94171f5250dc77c41ab90ae471c0d541df8a920f6a0d6c0a9035906ae8f1812982b20d9c2d88bd103be0bc2080c03f0461027600181291a8a09e4859844d281a04040d5809d26620a2c42941df83be07c211bc15b057908c60518230821309e408490b28463047c5d440d180060342092c125216d08b60518f68828f0c0c749400f839209d400740d7828e085c06b4215801604c403680168263005c0998131002e000c11f41e5880e1c2c10a408b8cf2079200bc017024a42ec0ca808a844f002c862408ba16e022c005805d0cf20aac13b80170d46089c96786f70fa20de43db86b905360d4c85f408ba49e022c00b800b0c8d005e85d8195217608b416c823100ba430c85e8017216908c68e6822c82630aac098930c845b42dc120823f261a0c2482b90c30462415c1168247113a46dc11b84170601091e0ab945121690906927808b047f002c85b4239815a0d5a116c22d21a108de05691b711f2462421089268463002c86190b5261a4e3c1848dd1200508b686390e521c614cc6cb4229826a00c404a416b880a05aa113c6730461022e33c80b309760aac603805d022a022c12e422385221aea0f6d22d1ded01ce02b807283c7057c0f1412583da42fa00bd057224a17341bb801720ae0d9c33f8261024a35f43e090c0824f00fc09341e79ea60c4418a81e6843f11dc10cc0a708bd085e203815f0421082e45d82291299074622181d083b34f3c2b741998096056405581878476202420593ea82e7082c72f4165863a1dbc7a5414f9966415a09dc3170721049e05181988017002c0ae800b0193065485d40718a7a0302005d0bd001601c43888407068e002c03890b5019242e424b90c1024e3ea409990a505460c540a7840b12c9049e85a90c1001601c406490b9092e1c4409990a500a20c54093900302a214f48d68bbb11a21d6c8e382ed050e42fa093c00b00e2016c09d800b00e242d406490b90266429402884070432415c05682168193064c95392fd0c923ea49f0852f0142415c0aa81a080e301c40059003009e430c85a81271f52059485c80ab0191059624e91e103cd049e85a900302a2013c2038127217205940c08f5327c2029c23b880927d5059685c90b502a23be40b282fa824f05dc80190c10a7a17e40604123873a16dc0b9407180e2002c091870f0aba078c1d690be824742e424b90b52186049c86040c9847e42fa038d0c3216a01c47d480c9214a079c6ad8b97030d03260388fa90096430c85a849d0016415c054815503f243043e080c9051607647a9829f27be24b436740c9a5ea3be4221823880e3430c85a80c9214a014482b837706ce05540bb80708193002c20382110166430c85a905706ee0d9c0aa814700e201141538ef880e3002c20382110052430c20e90c10f82048c06484a9097201c40528f5305163be42218d69217e114c385851f1cad01c6247929d081a102c85f8d751ada147c03841238f82101c10880290166048c05294ae824720244b081230f050866014827d0dd1085e82b8497042e055411342179df6011411f90ca842b19cc09b41338ce604ca108c0b300b6009a106c1c900aa15740f182130b7a16a20fcc55d171a078c96883e0828f157418f920c801742f485d800b216a223c801400ba176)))) (q (q (ReplayFast.packedGroup 6 0x7e00f810302ba064c95386a70006101c01d81890292052e897907d02aa079a0a4c01f02ba040c97e86a70b86101c0c485e50a5e1e740c9913722b645849708fce828b05742938d728207007c2f2801f0006094c8a1801f04a600ec081414185e60f7a081c4070d3e062489b915b22c20c5408481552109007e081801f2265040e081801f059244da081c01f225e040c00f8051005241ea081c01f020504368ec92ad17ad040e8988405226e1c2490a83050f62494c08c40b981fa248c96a8c6504f612940a44049852601ba00fc0490592007c8aa407b845a3da407581552101007e024801f00f6034401d819101160564165810305320b24058c1d122f901ee024801f01161a7c0b1834b1eda3c6c842847702c9007e024807b003e1a9c1a580f5205d007e05880fd007603440c88103003e043483f401f803e12140ac8f15005a201c6eb887d05e6092c1318c8920fe058482440b18ce202c45cd82df01fa093c234816d02b203d42d580b901bb35247c340b9900e21f406e8f86816341fc0b0902880f7012405c815b007606442018063004e02c403781ad02b201ec0a0914f062a052a0a0cd7900c6100c38681bb1a2e15940c4853f2676111c0da83a7046a0c94348828f049102e6024867101720504353834b1ed9050620181191ef102e60ad803b0eea050435382df031a05b41a580b9005e05648b09471053a3f3a0a0c67108061dd4a378144820b010c0824139805e3d92098c38525aa319499193a8822b0564281404980f601243848d91242a0c1414081310d3e1ec408b82910e3e14a429581690d0e1a3408c813b0042006c71283dd022904c602492151b220c14384807b0d3e1ec408b829905221c7c248852b02d21a1c346811902761014246818f0c7a0cc40a040858272131a024c04903ca04c4024866d010a06141c2913f007605640f3cfc7228a3d9418a80a301d502160989181009201ec01d824f031e0a7c04281e7189a0f241e1925f03e2497c0ac8c49188e1674297838d273e14148ec838f11e6098c0a791bc83e31dcc5eb8205050213a422941e999560a040d3885e83cf0a4497282ae83cb01ec01d81e50fa20a44124824d04f647ea098c049026245520c7c6f70d464b3c0c78c590fa2131c2738222826304c4028803b03ce458418a85330122251c39b87bf03c9079e3e481e583324b3a098c1590cda1a8c01d8131030a3f3c8b0831503b202840588f6d01d700bc075413182b2014401d914d1f9e126405586f7026245840488246826301443369287053e02140988873189223843fc859d082a1162098c7c90cda0a7c0428c490dee08ac2ce848f0a0621cc479408580f600ec1de813107020214124419980f600ec15682a905220e0a024d143033201220ecc15900a202442aa41998076066434f915500a206548ad81d9016603d40949031012215ba0ecc1590212074618a916083334554337818500a245340149084821301448be82991eda453401781fc809300ec0cc84050d4e06240e88fc7227e45048a2804902b20c548be829902123d920e8c6a7080a06247e7916122aa456c18a82688333450c8a682b703a23f3c8b0915522b607a40cc41d18d3e06247e7824f0566126454882a322b50706208807c836f413410c8f48835b01240218eda831f316431092ce829f01240a7417b8142070c0bd418b8472096c83f417b876e09047e44173805603aa0b2c0430685053e02882c0824f1c1c1d64065824e0192080c02b020104ee34f9414826f013487e413180f61b6a029c053045104a62028210824f02a4161410d815a07ea064c0172159027e10a8004813b04c4002408b88aa01ba03dc27f0315005e00b800480f31c2c04540299be2024a011cfa90052022403d802321a50166353834a805300a400290a4805301ec85b8029024e42fc03a806f217a4bec03a90b9054601d403c804909360354403894d125a167436787bf03c100a609480c90052043404f8059013a03d4a4b81c527c1027604e82e4813f027c37480f51b6a018c11b410d80de0432064c1270252022406a90b9217a42d406480f52006018c15e81e68253049c22a806f25f603540558049101223a486185ad25b242f2093c16d217205b4094905700de049a094d0570092024a093c0bb013d0496975820081f7055c0d6407b811201ec85d407d8ca2105c11d407b80f601f407d8499029e433207dc1590156126402581c1129a105c208865080fb01ec03e800b217e1f2415087c9198614bc15d407d81f6035403e90ce81f70564861807d815612640b9407b80f642d485c8159009601f49d492d50b3a123c14d407d82b2012c00588b527c2202412390c080f742fc85c819f001501e605590b8801314bc184804b001220643fe882d023e01e420f807d00f609440df81b701f501e618480a30056002440c811f024e0e2c1288207117a01e2090c4070d4a1c3c33a81368113000c04490b6821300bc1884073880e1c44039408b880e0d8a044c0890e1642fa044c057001501ce0bf800a80cb0b147cc4057880e05fa00ac17b2795001685a80051f51003e0af81f8800b0054032808b001e4bd400290c32172126413a40158116003c032905700964e6485c88e902ca430a007c0650016003c045801500ae01cc0844057a5ea00bc02b80891e950426a18810900c2) (q (ReplayFast.packedGroup 6 0x841e183c5022103d632d80f48203125c1b540a7814e04ba07fc36722a103de0ca90fe80eb000403a406382420dcc2de8062810f21f404340f583ea005a03bcbd726120432028c017214900a6000800b00ee4304014806d217500a600080510052415a061cea7260901de000800b217e1a7433681d72176056418a80730002430c00585ad0a6619b428280c311e501ce07a80730002002c07b90c121760bf403b40f78f92096485f4073800201cc07ac0eb0002100c34f85d1217d01de0ac800100ee002a079c001004503ae00090b681bb03740aa815920e10376835815722150346834816120290336055804723860cda037c1df00dd01de0288533264209ac8fa807711e5032e0009056818f02cc09140c183c20f049c340bf839e1a74389823c8177101c0af80af80b6065a041c0af27a100e60418038814b3d94052907c807300e40b3810318ca248c14c86a1032202fca5540b9880a1a8492540a386920e92048c85b1ed9023e1ac9028810f10140bf84bb06e62284115829f0c2e419c39c811b04a9019e44e806680f31a9403c407d8b5a07b4946406f8e16049c28b40638976021a00fc1ab100100260a2806325b60e8a000c009295a000405c9137003e4b6c037807d003d01be004800102ba101c00f8181007b05bc14080ca803f007c00080030172450a00fc06f003e000405c803d205e45348b18f6d01fe4212037c001080e00ec01e817b00a2002400f80b900de3db484291610f4a00bc0aa814080df078c906855d019a4ac201ec0010006040c0008003007a00ec004815d033a3f1c7b280a300de031c813406f80760024000815d033a000c106814a807b000400181030079018e29383051fc900f600080b900c60024047803b000205740ce806f007a0a04086406f8d4201ec0004063800200ec004815d00c500260008009003201ba004c001080e002413880b900df44dc0008407001201bc138801900fb066c817406f8002000c05c9143000202e40488051017601bc03d807c81770024000801f0d4201ec8b0902f210a458c05d853d06ce03048ad40b99b221e740a282971ac90246004803b0002085c00f818b210a3c6c8b18f6d229a055423b810504cd01f6817816302a23c6c7b6914d22c2110c053853d113501be03e8eef088601ba03ec03b02a20c4c34e810922b501be7a490470d3a11dc0db400980123f140008003225e44dc6c8879d028a0c1c1cf8d6500de44c2004c00102ba007c01d80090a4e0c146c8879d1f42051400c817d073e184c6b285ed035207142e540098012000400191431f9e42140aa807d08863c6a004c00900de4532004c001000600248a1407b880e1c3c079400982c601940008003029e007c01d90851eda458c7e78f1b02aa090c221817311360024817403d9f9e456c8b08c39205d00060009133007a00ec048800101a206347e59155011a01bc8ab831500f5024605c88f50121031e0a8831301d502e60009133000200f4202803b227e3c5c22180b91f9602cc0e1902b22aa4854350826315b604f205cc001227e00f40818443005a000401e8f69023e024490a826306e20e648a98315033e455a048c00122a90076017802d1d9100060ca8001242a098c6c88289007a00ec048801d204a054c1408299011a3c447b19139017236947e2818d225d00760ca921504c636441448305007604a400e8fc51e220a647b180b902ae41ea05cc0d308160402048d2151b2200f401d815901ea02e414086a10532023477281632062010c07b80910142037437d856f1c5641f205cc305007a4d5c0ca803b02523644182801d059605640b180b9011a3f4403280f681733644182801d02c6065401d81290596056490a82630172019406380f7100e05b4338887d02d60fe48ae40c7811a079a05cc159018e03dc404880717321fe446a887d0546206c05c844306f64f22063c6a10142028c0ec808d1edd02e678c819f1e390076202801d02dd01be05c810280c706740f44001a26e01bc01e80f5205e06540008063020502ee0cc88a080df00f407a819502b2007c01d91631eda40bc037802f025207a444e895f05963f3c05180eb1012200418588fb10ae42141b385b103de019c61b82f70f0101be7b6902f005e46740948fce807b01bc6c88299017600f47b48477005e029c899810700de48541318d9105120c143d28f170086045477b88e111be2394474919f104625740828257018e05541748244822b00f405d81070b664202083c03d003e4562049c477104e3bda01ec06f060a1e9405d803d1ec60694788847700860d0c83d403d817601bc18287a5020e096c18287a502c600f47628f4d0086024a01ec19502b216b477b88e511d22024082803d1dea06ac1174107803e3dc489d8f1f08ee029c0ac810511d2473c84440bba29244c47b3802f003e4544037830500761e9478a804302b23d9c0c5907f020a03dc2d888fb04ba146408a40b180a200a2037d15500de453489b819b205e056401d8299261e248c0ca8131003e32ac13d8f1b06f2010c8be80b10612041c7e780bb210904c601d82ff052a0932083c0af04e2016c10d92e90cc206cc0de87bd0396158c24586bc80df44dc098801f2286041c03783548263014400f8107a2c645548a68f6d02b211dc05385ad005e4712081c13102ce000496a810718c9) (ReplayFast.packedGroup 6 0x101c07a806901da198400386eb0dc20b5ca058759004a006c15783c9017a0ef40588403080a004c9cf90571892082483c8a328043001c330865b0022398c00380530faa1f5c03480ed080e03d400d802100620abc16982d1010604fc04c80e101ca1664277808080d3014c00880070162101c07a801b00423ed409a91bf022601ac03480070022008409a801b0226198432d80310dc202540d18084812b196c330800700221b8409a801b00a61994018880d0ea101ae2029057080e19843e4837725be0302034c007002246fc1568021026a006c0898053080e03d433284030cb603a419480ce80a7004400386c10162101c07a8403016e01a402980ed026a46fc03580130ada0cbc1b68b291596267c26c812d106225c404a8b590daa0f645a740958766486418b90a680d7047c029c06b00a6004400386610cb6072404186e50dfe02541e683c7071d02560e484070036100c01880950136114441d931f0425025620380f5004a100c0188285021a0de441d81ff02e9021604b868f0129020e20380f5003600c41e582af027e472a035c0530162101c07a8fb50022100c2b6836d18222ca451780f901e22a5c4cf83cb027e0aba029c0b1080e03d47da8011000e100c330865b0dd61b8416b940b055e0f241c79057002615b41b68209145d004603580110392028a008c06b0022001c058840701ea006c33280210cc2196c04181350222086c06486e3010a14dc8f280530d1a1d42064c40520ae101c3e485cd06ee030683c8ae91152429a042c01b026a1994330865b00621b8c406874e810701ac32d8011000e1984041808525ee084a042c01b004a072431340838036100c20280310ac60e3426384ed0392025a035c085080a196c82b8011000e02c420380f508061984009808302123ed492f8209019201ac06040c98cca196c0928407080619842028329078e0eec37184eb098e185493e8a328183101c33284050cb6311c3ac85cd20f21f5c08a4083a0ae004400386c10162101c07a8403016e01a42b6832f06da2a5c06080ed026a020a060c403080e0db42b680130cc2196c7da820908f228ba042d0570022001c058840701ea100c1f283ed06de03040098cc91f6a088410480850ada03fa042c407080610140648615010a1732064c407080a49f408a40c187ca0fb41b78011000e02c420380f5080a01a40c181cd01461c9c190876b020e173483c8b6115362ba456789cd0b0e0ea41ca40a3838e006c01281032696189a041c407080615b41b6899f15960afc09583af112220c2008c48f080e03d401880110162415c041840701ea101487e4083880e03d487f80ad080e03d42d790f901a20bac2da40118806008420283c905aa043c31189511b86131a003c0b1080e03d400d86650806008433084050cb600440e481d303aa008c09a80a3000e123c08983c905620ca41f782251c9a14dc1b786190f461d6483c811a800f02c420380f5080a020c00390aa810702c400881c903aa101c07a8023014604d407681d30036008405b8069022626641e482b106520ae41698ac50256294c19c94411069001e2038403080a4e9c00386150b8d001e2028403274e00440e480b103aa101c07a80230146001c0e986650cc2037482b80ad018246d451988e510ae020c0f981ff03de0d8406487a3079617dc60e8fea819322a487c40838062020c50181db0b8a0ef457440c18b5e0322051c135080e03d400d8665080600843308405237e04449d386230ad2042472693fd0b8e0db43d190791695004600881350045004600880a30062006c04b80950d1e0364058840701ea00843308405016e01a434880df01c603942f985c50d6e14b43d885cd0181037e00d8031012a025c34882830022028c34780d90162101c01280b703ba17bc296814706f2101c07a801b0cca0084330840500d203042e686190f6205a408880228183101c20280c120f22d745b089cd13460b34272834901cd036600d8031012a025c058840701ea00943328405016e01a40bc92310d221c7408280df0f62173483c8b5d16c2273459e8a7513460b1c27280d8820b101c20280b70276173483c8b1716ba2d844e68b3d1346137416680d9869215fc0d840a3803600c40518451012d028e2288405080e03d409a80b100220414201864b0c761314018806901b216247da84070036009420190570b52189c0098209136628bc5138a39143e128c20f84d50145036631d8643080e009420281792462171c06c850920f22c5c59e840916050416012803108d5004620380f50022008c1f2801b004a100c0108405026a46fc0828c950222188c9d383fb22f1046e1b68b4a822b3ed40098221265d041e332865b06421dac8f340ff86da28ba058c0b1216900461f28010816301cc20384050b9a415c1bb8115016203fc0834115880e42ea081c135080e03d400d802500a6325408d934903720454081832a8237006c010821d0235047e09a840701ea006c20180210392014c64a810d0b16391c2b3811b838e044a08ac01b004a07341a681b8821b34cc8dd821281d3101c33284030cb60434082875501d215a426f847c821b0d6c1ae80528213101c00d86650806008432d81351992044408180cf9c9a033a083d0eb15d102c61bb8405080e173420185af15d202c42ed4105869e0d3402941038036))) (q (ReplayFast.packedGroup 6 0x3c00080088027003404d805f001e000400986551eb5004e006805f001e000432a8008801f000c006800b00a2008c04c809b2172032c0078f5308ee0d0c021808b1df10036001803b00a200dc7a980331df2010c009801900ea008c006800b02ee1a848608e2b000e08fc18680868033000c028800b2172029c85a85ad00e6430a009c03b01aa002e0019155000642ec0008edd21fd0026001801b21fd001e85b91430006001c89e913f000243ec0048519022e451c90a83051b224b6c04085ad04da0a249a08f65003a07cc0494009800644fc00090fb225e0564003913d0ce609bc34181191246451c03e8f64800f41f48978405000243ec010800121f63f1c00180a908aa001c789803f227e4bd40b09143204e46cc0308013228d001e003800b21f5001e079800b000e002487e400b8006002a003c0070002434200bc281242a440a007c00127c1002e60280168013000c058803500d1001e05984050169001697a94908007000c06c80888007002c0018007013a003c00290c4800f0024003800b000645aa005c0250032002a007c0d7001d002e0128407004e007c011800122061c2c0bf800a804f0364067401f800a007c0138372804b009485a90f9226e1c2c1c98c0504de19cc05c91351e22248c8988443008a087c7b14027854a018c014859d015a009c0018226804f0a940318029003e016c20380c1054a000c2ed854b00b602940e580c907ae0c2410381af20b5007e055800b8032440400580d1003e3c14022802d0886009c035802b1f6a127494e803902e100ae0358005080e016c0599314804f001406882fb009a02eca2a401f800a101c01a8cab05021e9414482f3003e43f4013802f1eb602ec01e4027880e00d40028055004e0284068802b1f6a02bc7ad84772506237c41180c5023a3782015c04b030d007e00280d1003e069c05890691eb63ed49e98067011d00a601d8264803300140308028800f03bc002c007000a027c7848019000e0014070809e80530ad404f4019800e001404f802b01a200c402780290ff2468c00c8c0504de04cc02b8047008201b41c980768083000c02c8041229d01663fe88e308ee4a0c1da9082808f3c7c8a8807105f61a748af402b8052011c3878007000a00ac04f4047800e001404f804701bd015e99f8945013e14f418b81eb0e6a10f43ff404781a20014018804f0ff2468c99f889d000e027c32c870b0e2207d484291610a7a491471b8e60805302840038005013e101c0148064808301bc8a6402980ba021200cc007000a027c60280191ed9008602e80b3010900160018007000a00a47848f64800b00a40038003080e001401080c11ead00a60148133000d00a600180d1006200a40208fc7016e000c89e813908ee03348a080572285010600190b70076000c003805d00b100a600190b7000e00c403c804700823f1c0148f1280f3000c05b80a5000602dc09c80d1100e227485b80070062176c92291450e1e00ae33e80b8805300d404b4007805600a4015800700ea00040118063001501c603d9164805701c4015910080e3028c03c8f5b000e00c4068802f011e1a84038408f88aa023c8838fb5012a14bc0d040718eea01ec8828071115241a2056c5bd018d00ae015800680f3001c0518039220601e400540a3800643ea003c007000643ec014c00301d5001e068803100a6028c0148f05000e02b40038fb5038243f2056d0fd1f6a1264a2a804f1012235448e80bd2209028e02990fd0062013c0688f5b026e028c883802f101223a41da90688147014c7ad802f00a604dc87e8031009e034413085e5220100a601880a301a6015c014804f01a2440401680ad20d1034e0698053215d028e03590e100ae002a018c0312052028c079901501ba027c817870b01bf19cc05c40a381ba028c04f803b012d028e05191030002403a055c0010015028e03c80dd0012002a047d0fd054a441a018c0df00623014047902d00ae40ba047c03101be03740688455080e3b9417d80ab011e3e1c02e80a281c3301497a40318062037e06e800b00ae403a06ec003204d03461b4800102a205540688ff704de48547fe40d186d2034406cc00901a7000488140d181de0da202bc70b00ad033e00190a500a642da056c0ad02020984883402b80f2440a00fc02b003d004e015801280df00ac03740af805602ba064c02b213901260158048818300ac10740bd8056082a05ac02b054d02c6015819c814700ac0cb409b8056064204cc02b0319025e015924e800f00ac003409580564bf2042c02b2341020e015817c810300ac8e940278056009a008c707002101ae00090fc80d3005c854402b832a00aa02cc655216d00ae0ae802b21fe000485d4053800242e401490b48063000480a402b816a005a012c0012169008602e8004803f00b40178f0505163d6a00dc4fd00a219c407e801b1e0a00ac00f814d1f6a00fc8818059220e104c07d9068803f007c0ab9068803f19c40a68fb501fa3c1406982891b22440a00dc671016e000c87f90fd026e429407e8f052206364490a828901ee11dc87c815901a63ed402f906901a2473c31f88e50d1e06ac19e91068027055c00f40118eca19bc3aa83c70575001e0c094ad080e03d4330865b000e004403480ed00421bac37082d7055e502c1e4838f00221994010865b00a6) (q (ReplayFast.packedGroup 3 0x6fc03f881928a6232c08591048023005c001800100320c1490a800b002605640048007001e3c140228443002a441406d8491011a00443d890fd0a5e030c883401980063b7400bc005000600040078009000e00340058f1b2206110c32a820328d20a6402e902f01220dfa002c0030002003c00240038006008c0288009000e003400590b500a60994146400f80060024003800d001e014401180b100a5004e00090f8801f00046028016801300340078143001e0004881800f000200247ad80491e0a00b400590f902b2004c7da8403003243f414c93570ce202fc08c91012706441a00cc00f0002002401c8f5a8013) (ReplayFast.packedGroup 1 0x5800d0012001c00780030002001400b80191e0a110c0229215060a098c00885190106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39357 : (runProg 6 (evenMask 217) (s39357,get4 s39357 0) p39357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h34 h50 h74 h77 h85 h89 h98 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s39357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R Z7307 u18 18),(R u1 Z3 1)⟩,⟨(R u74 Z715 74),Z4170,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1658 96),Z5052,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z6138,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z167,Z3508,(R (R (R Z7427 u21 21) u77 77) u85 85),Z167⟩,⟨(R u116 Z1031 116),Z4374,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1954,Z5202,Z1954,Z1954⟩,⟨(R u116 Z2659 116),(R (R Z6478 u21 21) u85 85),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z325,Z3710,(R (R Z7574 u21 21) u85 85),Z325⟩,⟨Z1351,Z4570,Z1351,Z1351⟩,⟨(R (R Z2107 u33 33) u57 57),Z5413,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z6803 u18 18) u58 58),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R u74 Z511 74),Z3976,(R Z7779 u58 58),(R u74 Z511 74)⟩,⟨(R u32 Z1522 32),Z4744,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z5766,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7035 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7329 u58 58),(R u65 Z30 65)⟩,⟨(R Z771 u77 77),Z4218,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1783,Z5081,Z1783,Z1783⟩,⟨(R u112 Z2435 112),(R Z6284 u58 58),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z194,Z3563,(R (R Z7483 u58 58) u77 77),Z194⟩,⟨Z1155,Z4414,Z1155,Z1155⟩,⟨Z2001,Z5263,Z2001,Z2001⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6585,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z356,Z3762,Z7611,Z356⟩,⟨Z1396,Z4618,Z1396,Z1396⟩,⟨(R u74 Z2166 74),Z5549,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2996 u114 114),(R (R Z6836 u58 58) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z543,Z4030,Z543,Z543⟩,⟨(R u96 Z1560 96),Z4787,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2302,Z5852,Z2302,Z2302⟩,⟨Z3156,(R Z7075 u77 77),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,(R Z7352 u89 89),(R u1 Z90 1)⟩,⟨Z920,Z4258,Z920,Z920⟩,⟨(R u34 Z1820 34),Z5136,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2476 112),(R (R (R Z6354 u18 18) u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z267,Z3618,(R (R (R Z7510 u18 18) u21 21) u85 85),Z267⟩,⟨(R u32 Z1210 32),Z4480,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,Z5305,Z2022,Z2022⟩,⟨Z2787,Z6715,Z2787,Z2787⟩⟩,⟨⟨Z392,Z3854,(R (R Z7656 u21 21) u85 85),Z392⟩,⟨(R u32 Z1425 32),Z4662,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,Z5660,Z2212,Z2212⟩,⟨Z3031,Z6899,Z3031,Z3031⟩⟩,⟨⟨(R Z587 u10 10),Z4082,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1602 96),Z4864,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,Z5998,Z2335,Z2335⟩,⟨Z3222,(R Z7104 u58 58),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,(R (R Z7407 u18 18) u77 77),(R u65 Z128 65)⟩,⟨Z988,Z4310,Z988,Z988⟩,⟨Z1899,Z5168,Z1899,Z1899⟩,⟨(R u113 Z2516 113),Z6414,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z294,Z3663,(R (R Z7543 u18 18) u58 58),Z294⟩,⟨(R u96 Z1245 96),Z4522,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5374,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2834,(R Z6765 u18 18),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z486 74),Z3872,(R (R (R Z7685 u21 21) u58 58) u85 85),(R u74 Z486 74)⟩,⟨Z1466,Z4700,Z1466,Z1466⟩,⟨Z2233,Z5704,Z2233,Z2233⟩,⟨(R Z3077 u52 52),Z6970,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z632,Z4136,Z632,Z632⟩,⟨(R u32 Z1642 32),Z4929,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,Z7141,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3327,(R Z7312 u18 18),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z735,Z4178,Z735,Z735⟩,⟨(R u34 Z1723 34),Z5062,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2407 48),Z6156,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z177,Z3514,(R (R (R Z7433 u21 21) u77 77) u85 85),Z177⟩,⟨Z1095,Z4384,Z1095,Z1095⟩,⟨(R u118 Z1966 118),Z5211,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 Z2664 116),(R (R (R Z6484 u21 21) u58 58) u85 85),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z334,Z3716,(R Z7579 u89 89),Z334⟩,⟨Z1360,Z4582,Z1360,Z1360⟩,⟨Z2112,Z5505,Z2112,Z2112⟩,⟨(R u113 Z2924 113),Z6809,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z522,Z3990,(R Z7794 u58 58),Z522⟩,⟨(R u32 Z1532 32),Z4761,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z5785,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3135,(R Z7057 u89 89),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R (R Z7335 u21 21) u85 85),Z35⟩,⟨Z775,Z4226,Z775,Z775⟩,⟨Z1796,Z5091,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u1 Z205 1),Z3569,(R Z7492 u18 18),(R u1 Z205 1)⟩,⟨Z1184,Z4430,Z1184,Z1184⟩,⟨Z2007,Z5267,Z2007,Z2007⟩,⟨(R u118 Z2764 118),Z6594,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z372,Z3821,Z7629,Z372⟩,⟨(R Z1407 u89 89),Z4628,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u74 Z2178 74),Z5570,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3005,Z6855,Z3005,Z3005⟩⟩,⟨⟨Z547,Z4042,Z547,Z547⟩,⟨(R u32 Z1574 32),Z4816,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2307,Z5870,Z2307,Z2307⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R (R Z7083 u18 18) u21 21) u85 85),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z7375,(R u1 Z100 1)⟩,⟨(R Z932 u114 114),Z4274,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1851,Z5144,Z1851,Z1851⟩,⟨(R u112 Z2480 112),(R Z6368 u18 18),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z275,Z3641,(R (R Z7515 u18 18) u89 89),Z275⟩,⟨(R u32 Z1218 32),Z4490,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,Z5328,Z2026,Z2026⟩,⟨Z2807,Z6722,Z2807,Z2807⟩⟩,⟨⟨Z404,Z3858,(R (R Z7660 u21 21) u85 85),Z404⟩,⟨(R u32 Z1432 32),Z4674,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,Z5671,Z2218,Z2218⟩,⟨Z3041,(R Z6929 u58 58),Z3041,Z3041⟩⟩,⟨⟨(R u74 Z593 74),Z4098,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1606 96),Z4885,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2344 u77 77),(R Z6018 u58 58),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3248,(R (R Z7110 u21 21) u85 85),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z141,Z3460,(R (R (R Z7411 u21 21) u77 77) u85 85),Z141⟩,⟨(R Z1014 u52 52),Z4332,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1907,Z5177,Z1907,Z1907⟩,⟨(R u113 Z2520 113),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z298,Z3670,(R (R Z7549 u18 18) u58 58),Z298⟩,⟨Z1266,Z4536,Z1266,Z1266⟩,⟨(R u112 Z2061 112),Z5390,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2838,Z6770,Z2838,Z2838⟩⟩,⟨⟨(R u74 Z492 74),Z3876,(R Z7701 u89 89),(R u74 Z492 74)⟩,⟨(R Z1488 u21 21),Z4714,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2237,Z5716,Z2237,Z2237⟩,⟨(R u116 Z3086 116),(R (R Z6975 u21 21) u85 85),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z639,Z4146,Z639,Z639⟩,⟨(R u96 Z1646 96),Z4948,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R Z6092 u58 58),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7148,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R Z7318 u18 18),(R u65 Z22 65)⟩,⟨Z741,Z4190,Z741,Z741⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5068,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u48 Z2411 48),(R Z6238 u18 18),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z186,Z3536,(R (R Z7442 u77 77) u89 89),Z186⟩,⟨(R u118 Z1134 118),Z4392,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1983,Z5225,Z1983,Z1983⟩,⟨(R u116 Z2674 116),(R (R Z6490 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z347,Z3733,Z7601,Z347⟩,⟨Z1372,Z4590,Z1372,Z1372⟩,⟨Z2131,Z5531,Z2131,Z2131⟩,⟨(R u113 Z2936 113),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z531,Z4006,(R Z7816 u58 58),Z531⟩,⟨(R u96 Z1546 96),Z4766,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z5816,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,(R Z7065 u58 58),Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,(R (R Z7341 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4234,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1809,Z5108,Z1809,Z1809⟩,⟨(R u48 Z2462 48),(R Z6324 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,(R Z7499 u18 18),(R u65 Z227 65)⟩,⟨(R Z1196 u85 85),Z4450,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2014,Z5275,Z2014,Z2014⟩,⟨(R u118 Z2775 118),(R Z6620 u58 58),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z378,Z3826,(R (R (R Z7635 u21 21) u85 85) u89 89),Z378⟩,⟨Z1411,Z4642,Z1411,Z1411⟩,⟨Z2199,Z5582,Z2199,Z2199⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6882 u58 58),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z558,Z4054,Z558,Z558⟩,⟨(R u32 Z1578 32),Z4839,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,Z5956,Z2314,Z2314⟩,⟨(R u118 Z3189 118),(R Z7093 u18 18),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,(R Z7395 u58 58),(R u1 Z104 1)⟩,⟨Z941,Z4282,Z941,Z941⟩,⟨(R u116 Z1864 116),Z5151,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2484 112),(R (R Z6392 u18 18) u58 58),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z282,Z3647,(R Z7531 u18 18),Z282⟩,⟨(R u96 Z1229 96),Z4498,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z5338,Z2030,Z2030⟩,⟨Z2816,(R Z6734 u18 18),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z420 1),Z3862,(R (R Z7666 u21 21) u85 85),(R u1 Z420 1)⟩,⟨(R u96 Z1446 96),Z4682,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2225,Z5686,Z2225,Z2225⟩,⟨Z3047,(R Z6945 u77 77),Z3047,Z3047⟩⟩,⟨⟨Z601,Z4110,Z601,Z601⟩,⟨(R u32 Z1628 32),Z4900,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,Z6026,Z2348,Z2348⟩,⟨Z3252,(R (R Z7116 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3465,(R Z7416 u77 77),Z158⟩,⟨Z1021,Z4348,Z1021,Z1021⟩,⟨Z1922,Z5186,Z1922,Z1922⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6458 u21 21) u85 85),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z309,Z3684,(R Z7563 u18 18),Z309⟩,⟨(R (R Z1280 u17 17) u57 57),Z4548,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5396,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2862 u52 52) u54 54),Z6777,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R u74 Z500 74),Z3880,(R Z7716 u89 89),(R u74 Z500 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4722,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2241,Z5731,Z2241,Z2241⟩,⟨(R u116 Z3098 116),(R (R Z6981 u21 21) u85 85),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z644,Z4154,Z644,Z644⟩,⟨(R u96 Z1650 96),Z4992,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R Z6116 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7168,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z7323,(R u65 Z26 65)⟩,⟨Z749,Z4210,Z749,Z749⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5072,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2431 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z190,Z3557,(R (R Z7458 u58 58) u77 77),Z190⟩,⟨(R u118 Z1140 118),Z4402,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1990,Z5247,Z1990,Z1990⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6517 u89 89),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z351,Z3758,Z7605,Z351⟩,⟨Z1380,Z4606,Z1380,Z1380⟩,⟨Z2136,Z5539,Z2136,Z2136⟩,⟨Z2988,(R (R Z6825 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z538,Z4020,Z538,Z538⟩,⟨(R u96 Z1556 96),Z4774,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z5839,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3152,(R (R (R Z7070 u21 21) u77 77) u85 85),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R Z7346 u89 89),(R u65 Z67 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4244,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1815,Z5122,Z1815,Z1815⟩,⟨(R u112 Z2472 112),(R Z6348 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z258,Z3614,(R (R (R Z7504 u18 18) u21 21) u85 85),Z258⟩,⟨Z1201,Z4470,Z1201,Z1201⟩,⟨Z2018,Z5294,Z2018,Z2018⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6696,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z383,Z3830,(R (R (R Z7641 u21 21) u85 85) u89 89),Z383⟩,⟨(R u32 Z1418 32),Z4652,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2207,Z5603,Z2207,Z2207⟩,⟨Z3026,(R Z6890 u89 89),Z3026,Z3026⟩⟩,⟨⟨Z562,Z4070,Z562,Z562⟩,⟨(R u32 Z1582 32),Z4858,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2327,Z5978,Z2327,Z2327⟩,⟨(R u118 Z3201 118),Z7098,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3447,(R (R (R Z7400 u18 18) u77 77) u89 89),(R u65 Z118 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4294,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1893 u33 33),Z5160,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2512 113),(R Z6400 u18 18),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z288,Z3656,(R Z7537 u18 18),Z288⟩,⟨(R u96 Z1238 96),Z4510,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z5359,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2827,Z6739,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R (R Z7672 u21 21) u85 85),(R u1 Z426 1)⟩,⟨(R u96 Z1456 96),Z4692,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,Z5692,Z2229,Z2229⟩,⟨Z3051,(R Z6951 u18 18),Z3051,Z3051⟩⟩,⟨⟨Z620,Z4124,Z620,Z620⟩,⟨(R u32 Z1636 32),Z4917,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),(R Z6046 u18 18),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3256,(R Z7124 u89 89),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z162,Z3501,(R Z7422 u77 77),Z162⟩,⟨(R u116 Z1025 116),Z4358,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1933,Z5194,Z1933,Z1933⟩,⟨(R u113 Z2614 113),(R (R Z6465 u21 21) u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3704,(R (R (R Z7567 u21 21) u85 85) u89 89),Z320⟩,⟨(R u74 Z1347 74),Z4562,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2076 112),Z5402,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2869 118),(R (R (R Z6794 u18 18) u21 21) u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u74 Z507 74),Z3884,Z7769,(R u74 Z507 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4734,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z5744,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,(R Z7013 u58 58),Z3109,Z3109⟩⟩,⟨⟨(R Z694 u10 10),Z4162,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1654 96),Z5014,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3319,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R (R (R Z7308 u18 18) u21 21) u85 85),(R u1 Z4 1)⟩,⟨(R u74 Z716 74),Z4172,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5053,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),Z6140,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z173,Z3509,(R (R (R Z7430 u21 21) u77 77) u85 85),Z173⟩,⟨(R u116 Z1034 116),Z4376,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u118 Z1958 118),Z5203,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 Z2661 116),(R (R Z6480 u21 21) u85 85),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z326,Z3712,(R (R (R Z7575 u21 21) u58 58) u85 85),Z326⟩,⟨(R u74 Z1352 74),Z4572,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5414,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6804 u18 18),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z512,Z3978,Z7780,Z512⟩,⟨(R u32 Z1523 32),Z4745,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z5772,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7054 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7330,(R u65 Z31 65)⟩,⟨(R Z772 u77 77),Z4220,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5083,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6288,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,(R (R Z7486 u58 58) u77 77),(R u1 Z195 1)⟩,⟨Z1167,Z4418,Z1167,Z1167⟩,⟨Z2002,Z5264,Z2002,Z2002⟩,⟨(R u113 Z2718 113),Z6586,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,Z3763,Z7616,Z357⟩,⟨Z1403,Z4622,Z1403,Z1403⟩,⟨Z2168,Z5558,Z2168,Z2168⟩,⟨(R Z2997 u114 114),(R Z6837 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z544,Z4032,Z544,Z544⟩,⟨(R u96 Z1561 96),Z4789,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2303,Z5858,Z2303,Z2303⟩,⟨Z3157,(R Z7078 u77 77),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3428,Z7362,(R u1 Z91 1)⟩,⟨Z921,Z4262,Z921,Z921⟩,⟨(R u34 Z1822 34),Z5137,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2477 112),(R (R (R Z6356 u18 18) u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z269,Z3619,(R (R (R Z7511 u18 18) u21 21) u85 85),Z269⟩,⟨(R u32 Z1212 32),Z4482,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,Z5306,Z2023,Z2023⟩,⟨Z2795,(R Z6717 u18 18),Z2795,Z2795⟩⟩,⟨⟨Z398,Z3855,(R (R (R Z7657 u21 21) u58 58) u85 85),Z398⟩,⟨(R u32 Z1426 32),Z4666,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z5662,Z2214,Z2214⟩,⟨Z3032,Z6919,Z3032,Z3032⟩⟩,⟨⟨(R Z588 u10 10),Z4086,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),Z4866,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,Z6002,Z2338,Z2338⟩,⟨Z3234,Z7105,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,(R (R (R Z7408 u18 18) u58 58) u77 77),(R u65 Z129 65)⟩,⟨Z989,Z4314,Z989,Z989⟩,⟨Z1901,Z5172,Z1901,Z1901⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z295,Z3665,(R Z7544 u18 18),Z295⟩,⟨(R u96 Z1247 96),Z4526,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5376,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2835,Z6766,Z2835,Z2835⟩⟩,⟨⟨(R u74 Z488 74),Z3873,(R (R (R Z7686 u21 21) u58 58) u85 85),(R u74 Z488 74)⟩,⟨Z1472,Z4702,Z1472,Z1472⟩,⟨Z2234,Z5706,Z2234,Z2234⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,⟨(R u96 Z1643 96),Z4931,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z6066,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3262,Z7143,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z7313 u18 18),(R u65 Z19 65)⟩,⟨Z737,Z4182,Z737,Z737⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5064,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2408 48),(R Z6160 u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z179,Z3515,(R (R Z7435 u77 77) u89 89),Z179⟩,⟨(R (R Z1119 u21 21) u54 54),Z4386,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1970 118),Z5213,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 Z2671 116),(R (R Z6485 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z335,Z3718,(R Z7581 u89 89),Z335⟩,⟨Z1362,Z4584,Z1362,Z1362⟩,⟨Z2116,Z5521,Z2116,Z2116⟩,⟨(R u113 Z2927 113),(R Z6815 u58 58),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z524,Z3994,(R Z7795 u58 58),Z524⟩,⟨(R u32 Z1533 32),Z4762,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z5795,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3137,Z7059,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,(R (R Z7336 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z777,Z4228,Z777,Z777⟩,⟨Z1798,Z5097,Z1798,Z1798⟩,⟨(R u48 Z2458 48),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3572,(R Z7493 u18 18),(R u1 Z207 1)⟩,⟨Z1193,Z4438,Z1193,Z1193⟩,⟨Z2009,Z5269,Z2009,Z2009⟩,⟨(R u118 Z2769 118),Z6604,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z374,Z3823,(R Z7630 u58 58),Z374⟩,⟨(R Z1408 u89 89),Z4630,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2181 74),Z5571,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3006,(R Z6860 u58 58),Z3006,Z3006⟩⟩,⟨⟨Z548,Z4044,Z548,Z548⟩,⟨(R u32 Z1575 32),Z4818,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,Z5871,Z2311,Z2311⟩,⟨(R Z3181 u58 58),(R (R Z7084 u18 18) u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z7381,(R u1 Z101 1)⟩,⟨(R Z933 u114 114),Z4276,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u116 Z1852 116),Z5145,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2481 112),(R Z6370 u18 18),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z276,Z3642,(R (R (R Z7519 u18 18) u58 58) u89 89),Z276⟩,⟨(R u32 Z1219 32),Z4492,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,Z5330,Z2027,Z2027⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6728 u58 58),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z3859,(R (R Z7663 u21 21) u85 85),Z405⟩,⟨(R u96 Z1440 96),Z4676,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2219,Z5676,Z2219,Z2219⟩,⟨Z3044,(R (R Z6932 u18 18) u77 77),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z595 74),Z4102,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1607 96),Z4887,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2345 u77 77),(R Z6020 u58 58),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3249,(R (R Z7111 u21 21) u85 85),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z152,Z3462,(R (R Z7412 u77 77) u89 89),Z152⟩,⟨(R (R Z1015 u18 18) u52 52),Z4334,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1918,Z5183,Z1918,Z1918⟩,⟨(R (R u113 Z2521 113) u114 114),(R (R (R Z6451 u21 21) u85 85) u89 89),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩⟩,⟨⟨Z299,Z3672,(R Z7551 u18 18),Z299⟩,⟨(R Z1275 u17 17),Z4538,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u112 Z2064 112),Z5391,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2839,Z6771,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z495 74),Z3877,(R (R Z7702 u58 58) u89 89),(R u74 Z495 74)⟩,⟨Z1489,Z4716,Z1489,Z1489⟩,⟨Z2238,Z5720,Z2238,Z2238⟩,⟨(R u116 Z3087 116),(R (R Z6978 u21 21) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z640,Z4148,Z640,Z640⟩,⟨(R u96 Z1647 96),Z4950,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6098,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7150,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R Z7319 u18 18),(R u65 Z23 65)⟩,⟨Z744,Z4198,Z744,Z744⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5069,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2428 112),(R Z6240 u18 18),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z187,Z3540,(R (R Z7443 u77 77) u89 89),Z187⟩,⟨(R u118 Z1137 118),Z4394,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1984,Z5227,Z1984,Z1984⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R Z6492 u21 21) u85 85),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z348,Z3735,(R Z7602 u58 58),Z348⟩,⟨Z1374,Z4600,Z1374,Z1374⟩,⟨Z2133,Z5534,Z2133,Z2133⟩,⟨Z2979,(R (R Z6820 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z533,Z4010,Z7817,Z533⟩,⟨(R u96 Z1547 96),Z4768,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z5819,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,Z7066,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3393,(R (R Z7342 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4236,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1812,Z5109,Z1812,Z1812⟩,⟨(R u48 Z2465 48),(R (R Z6338 u58 58) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R Z7500 u18 18),(R u65 Z233 65)⟩,⟨(R Z1197 u85 85),Z4454,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2015,Z5280,Z2015,Z2015⟩,⟨(R u118 Z2776 118),Z6622,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z379,Z3827,(R (R (R Z7636 u21 21) u85 85) u89 89),Z379⟩,⟨(R Z1412 u89 89),Z4644,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2203,Z5583,Z2203,Z2203⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6887 u18 18),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z559,Z4056,Z559,Z559⟩,⟨(R u32 Z1579 32),Z4847,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,Z5958,Z2315,Z2315⟩,⟨Z3190,(R Z7094 u18 18),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3443,(R Z7396 u58 58),(R u65 Z115 65)⟩,⟨Z953,Z4284,Z953,Z953⟩,⟨(R Z1866 u98 98),Z5153,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2485 112),(R Z6394 u18 18),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z283,Z3649,(R Z7532 u18 18),Z283⟩,⟨(R u96 Z1232 96),Z4502,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5339,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2821,Z6735,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z421 1),Z3863,(R (R Z7669 u21 21) u85 85),(R u1 Z421 1)⟩,⟨(R u96 Z1450 96),Z4686,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z5687,Z2226,Z2226⟩,⟨Z3048,(R (R (R Z6947 u18 18) u21 21) u85 85),Z3048,Z3048⟩⟩,⟨⟨(R u74 Z605 74),Z4114,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1629 32),Z4904,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),Z6032,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3253,(R (R Z7117 u21 21) u85 85),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z159,Z3467,(R Z7419 u77 77),Z159⟩,⟨(R u116 Z1022 116),Z4350,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1923,Z5188,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z6461 u21 21) u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z310,Z3699,(R (R Z7564 u18 18) u58 58),Z310⟩,⟨Z1307,Z4550,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5397,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2865 u52 52),(R Z6780 u77 77),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z501 74),Z3881,(R (R Z7727 u58 58) u89 89),(R u74 Z501 74)⟩,⟨(R (R Z1515 u77 77) u89 89),Z4726,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨Z3101,(R Z6983 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨(R u96 Z1651 96),Z4996,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6118,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7170 u58 58),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z7324,(R u65 Z27 65)⟩,⟨Z767,Z4212,Z767,Z767⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5076,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2432 112),Z6264,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z191,Z3559,(R Z7459 u77 77),Z191⟩,⟨(R u118 Z1141 118),Z4404,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1993,Z5248,Z1993,Z1993⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6570,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z352,Z3759,Z7608,Z352⟩,⟨Z1382,Z4610,Z1382,Z1382⟩,⟨(R u34 Z2141 34),Z5541,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2991,(R (R (R Z6826 u21 21) u58 58) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z539,Z4022,Z539,Z539⟩,⟨(R u96 Z1557 96),Z4775,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z5841,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3153,(R (R Z7071 u77 77) u89 89),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3399,(R Z7349 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4246,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1817,Z5128,Z1817,Z1817⟩,⟨(R u112 Z2473 112),(R Z6350 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z261,Z3615,(R (R (R Z7505 u18 18) u21 21) u85 85),Z261⟩,⟨(R u32 Z1203 32),Z4474,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,Z5296,Z2019,Z2019⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6704 u58 58),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z386,Z3831,(R (R (R Z7642 u21 21) u85 85) u89 89),Z386⟩,⟨(R u32 Z1419 32),Z4654,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,Z5649,Z2208,Z2208⟩,⟨Z3028,Z6892,Z3028,Z3028⟩⟩,⟨⟨Z563,Z4074,Z563,Z563⟩,⟨(R u96 Z1599 96),Z4860,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,(R (R Z5981 u21 21) u85 85),Z2329,Z2329⟩,⟨(R u118 Z3202 118),Z7099,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3449,(R (R Z7402 u18 18) u77 77),(R u65 Z125 65)⟩,⟨Z967,Z4298,Z967,Z967⟩,⟨(R (R Z1894 u33 33) u53 53),Z5164,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2513 113),(R (R Z6401 u21 21) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3658,(R Z7538 u18 18),Z289⟩,⟨(R u96 Z1241 96),Z4512,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z5361,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2829,Z6740,Z2829,Z2829⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3869,(R (R (R Z7682 u21 21) u58 58) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1457 96),Z4694,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2230,Z5697,Z2230,Z2230⟩,⟨Z3052,(R (R Z6959 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z621,Z4126,Z621,Z621⟩,⟨(R u32 Z1638 32),Z4923,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),(R Z6048 u18 18),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3258,(R (R Z7125 u58 58) u89 89),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z163,Z3503,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z163⟩,⟨(R u116 Z1028 116),Z4362,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u34 Z1937 34),Z5198,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2615 113),(R (R Z6466 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z321,Z3706,(R (R Z7569 u21 21) u85 85),Z321⟩,⟨Z1348,Z4564,Z1348,Z1348⟩,⟨Z2079,Z5404,Z2079,Z2079⟩,⟨(R u118 Z2870 118),(R (R Z6795 u18 18) u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u74 Z508 74),Z3885,(R Z7773 u58 58),(R u74 Z508 74)⟩,⟨Z1519,Z4737,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z5745,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z7014,Z3115,Z3115⟩⟩,⟨⟨Z695,Z4164,Z695,Z695⟩,⟨(R u96 Z1655 96),Z5015,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2399,(R Z6126 u89 89),Z2399,Z2399⟩,⟨Z3320,(R (R Z7296 u77 77) u89 89),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z7309 u18 18) u89 89),(R u1 Z5 1)⟩,⟨(R Z721 u77 77),Z4174,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5057,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),Z6142,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z175,Z3510,(R (R (R (R Z7431 u21 21) u58 58) u77 77) u85 85),Z175⟩,⟨(R u116 Z1035 116),Z4378,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1959,Z5204,Z1959,Z1959⟩,⟨(R u116 Z2662 116),(R (R (R Z6481 u21 21) u58 58) u85 85),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z330,Z3713,(R (R Z7576 u21 21) u85 85),Z330⟩,⟨(R u74 Z1353 74),Z4574,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5417,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u118 Z2882 118),(R (R Z6806 u21 21) u85 85),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z518,Z3982,Z7781,Z518⟩,⟨(R u32 Z1530 32),Z4751,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z5777,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,Z7055,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R (R Z7332 u21 21) u85 85) u89 89),(R u65 Z32 65)⟩,⟨(R Z773 u77 77),Z4222,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5086,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z6294 u18 18) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3566,(R (R (R Z7489 u18 18) u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1173,Z4422,Z1173,Z1173⟩,⟨Z2004,Z5265,Z2004,Z2004⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3764,Z7617,Z359⟩,⟨Z1405,Z4624,Z1405,Z1405⟩,⟨(R u74 Z2169 74),Z5564,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2998 u114 114),(R Z6853 u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z545,Z4034,Z545,Z545⟩,⟨Z1572,Z4791,Z1572,Z1572⟩,⟨Z2304,Z5859,Z2304,Z2304⟩,⟨Z3158,(R (R Z7079 u58 58) u77 77),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,Z7368,(R u1 Z92 1)⟩,⟨Z926,Z4266,Z926,Z926⟩,⟨(R Z1843 u52 52),Z5139,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2478 112),(R (R Z6358 u18 18) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z270,Z3620,(R (R Z7513 u18 18) u89 89),Z270⟩,⟨(R u32 Z1215 32),Z4484,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z5308,Z2024,Z2024⟩,⟨Z2796,(R (R Z6719 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z401,Z3856,(R (R Z7658 u21 21) u85 85),Z401⟩,⟨(R u32 Z1430 32),Z4668,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2215,Z5663,Z2215,Z2215⟩,⟨Z3035,(R (R Z6920 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z590,Z4090,Z590,Z590⟩,⟨(R u96 Z1604 96),Z4875,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z6014,Z2342,Z2342⟩,⟨Z3235,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R (R Z7409 u18 18) u77 77),(R u65 Z130 65)⟩,⟨(R Z1010 u18 18),Z4322,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1905,Z5173,Z1905,Z1905⟩,⟨(R u113 Z2518 113),(R Z6440 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z296,Z3666,(R Z7545 u18 18),Z296⟩,⟨Z1255,Z4530,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z5378,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2836,(R (R Z6767 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u74 Z489 74),Z3874,(R (R Z7687 u21 21) u85 85),(R u74 Z489 74)⟩,⟨Z1476,Z4706,Z1476,Z1476⟩,⟨Z2235,Z5707,Z2235,Z2235⟩,⟨(R u116 Z3080 116),(R (R Z6973 u21 21) u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z634,Z4142,Z634,Z634⟩,⟨(R u96 Z1644 96),Z4932,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6074,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,Z7144,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R Z7316 u18 18),(R u65 Z20 65)⟩,⟨Z739,Z4184,Z739,Z739⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5066,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2409 48),Z6168,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z184,Z3527,(R (R Z7440 u77 77) u89 89),Z184⟩,⟨(R (R (R Z1120 u18 18) u21 21) u54 54),Z4388,(R (R (R Z1120 u18 18) u21 21) u54 54),(R (R (R Z1120 u18 18) u21 21) u54 54)⟩,⟨(R Z1972 u98 98),Z5217,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u116 Z2672 116),(R (R Z6488 u21 21) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z336,Z3719,(R (R Z7585 u58 58) u89 89),Z336⟩,⟨Z1363,Z4586,Z1363,Z1363⟩,⟨Z2121,Z5522,Z2121,Z2121⟩,⟨(R u113 Z2930 113),Z6816,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z529,Z3998,Z7796,Z529⟩,⟨(R u32 Z1534 32),Z4763,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z5810,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3141,Z7060,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3385,(R (R Z7339 u21 21) u85 85),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4230,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1799,Z5100,Z1799,Z1799⟩,⟨(R u48 Z2460 48),(R Z6315 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3575,(R Z7494 u18 18),(R u1 Z212 1)⟩,⟨Z1194,Z4442,Z1194,Z1194⟩,⟨Z2010,Z5271,Z2010,Z2010⟩,⟨(R u118 Z2770 118),Z6613,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z375,Z3824,(R Z7631 u58 58),Z375⟩,⟨(R Z1409 u89 89),Z4634,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2183 u98 98),Z5575,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3009,Z6862,Z3009,Z3009⟩⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,⟨(R u32 Z1576 32),Z4822,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,(R Z5942 u58 58),Z2312,Z2312⟩,⟨(R Z3182 u54 54),(R Z7091 u18 18),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3436,(R Z7392 u58 58),(R u1 Z102 1)⟩,⟨(R Z934 u114 114),Z4278,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u116 Z1854 116),Z5146,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2482 112),(R Z6374 u18 18),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z277,Z3644,(R (R Z7520 u18 18) u89 89),Z277⟩,⟨(R u32 Z1221 32),Z4494,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,Z5333,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),Z6732,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z406,Z3860,(R (R (R Z7664 u21 21) u58 58) u85 85),Z406⟩,⟨(R u96 Z1444 96),Z4678,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,Z5680,Z2223,Z2223⟩,⟨Z3045,(R (R (R Z6934 u21 21) u77 77) u85 85),Z3045,Z3045⟩⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,⟨(R u96 Z1608 96),Z4892,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2346 u77 77),Z6022,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3250,(R (R Z7114 u21 21) u85 85),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z153,Z3463,(R Z7414 u77 77),Z153⟩,⟨Z1018,Z4340,Z1018,Z1018⟩,⟨Z1919,Z5184,Z1919,Z1919⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z300,Z3675,(R (R Z7561 u18 18) u58 58),Z300⟩,⟨(R (R Z1278 u17 17) u57 57),Z4542,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5393,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z6775,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z497 74),Z3878,(R Z7703 u89 89),(R u74 Z497 74)⟩,⟨(R Z1490 u21 21),Z4718,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2239,Z5724,Z2239,Z2239⟩,⟨(R u116 Z3092 116),(R (R (R Z6979 u21 21) u58 58) u85 85),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z641,Z4150,Z641,Z641⟩,⟨(R u96 Z1648 96),Z4960,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R Z6112 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7156,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7320 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z747,Z4202,Z747,Z747⟩,⟨(R u34 Z1730 34),Z5070,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2429 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z188,Z3546,(R Z7453 u77 77),Z188⟩,⟨Z1138,Z4398,Z1138,Z1138⟩,⟨Z1987,Z5236,Z1987,Z1987⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6498 u89 89),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z349,Z3739,Z7603,Z349⟩,⟨Z1375,Z4602,Z1375,Z1375⟩,⟨Z2134,Z5536,Z2134,Z2134⟩,⟨Z2984,(R (R Z6821 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z534,Z4014,Z7851,Z534⟩,⟨(R u96 Z1548 96),Z4769,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z5833,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,(R (R Z7068 u18 18) u77 77),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3394,(R Z7344 u89 89),(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4238,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1813,Z5113,Z1813,Z1813⟩,⟨(R u48 Z2469 48),(R (R Z6340 u58 58) u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3595,(R (R (R (R Z7501 u18 18) u21 21) u85 85) u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z1198 u85 85),Z4458,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,Z5291,Z2016,Z2016⟩,⟨(R u118 Z2780 118),(R Z6642 u58 58),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z380,Z3828,(R (R (R Z7639 u21 21) u85 85) u89 89),Z380⟩,⟨Z1413,Z4646,Z1413,Z1413⟩,⟨Z2204,Z5586,Z2204,Z2204⟩,⟨(R (R Z3023 u51 51) u57 57),Z6888,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z560,Z4058,Z560,Z560⟩,⟨(R u32 Z1580 32),Z4848,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2319,Z5960,Z2319,Z2319⟩,⟨Z3191,(R (R Z7095 u21 21) u85 85),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3445,Z7397,(R u65 Z116 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4286,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1871,Z5155,Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z6396 u18 18),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z286,Z3651,(R Z7535 u18 18),Z286⟩,⟨(R u96 Z1235 96),Z4506,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5353,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2822,(R (R Z6736 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R (R (R Z7670 u21 21) u58 58) u85 85),(R u1 Z423 1)⟩,⟨(R u96 Z1451 96),Z4688,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2227,Z5689,Z2227,Z2227⟩,⟨Z3049,(R (R Z6948 u18 18) u89 89),Z3049,Z3049⟩⟩,⟨⟨(R u74 Z606 74),Z4118,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1630 32),Z4910,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2350 48),Z6040,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3254,(R Z7119 u89 89),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z160,Z3498,(R (R Z7420 u58 58) u77 77),Z160⟩,⟨Z1023,Z4352,Z1023,Z1023⟩,⟨Z1924,Z5189,Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R (R Z6462 u21 21) u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3701,(R (R Z7565 u18 18) u58 58),Z314⟩,⟨(R (R Z1330 u10 10) u58 58),Z4554,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u112 Z2073 112),Z5399,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z6781 u21 21) u77 77) u85 85),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u74 Z504 74),Z3882,(R (R Z7730 u58 58) u89 89),(R u74 Z504 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4730,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2243 48),Z5737,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,Z7001,Z3105,Z3105⟩⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,⟨(R u96 Z1652 96),Z5001,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7171 u58 58),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,Z7325,(R u65 Z28 65)⟩,⟨Z768,Z4214,Z768,Z768⟩,⟨Z1765,Z5077,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6266,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z192,Z3560,(R Z7460 u77 77),Z192⟩,⟨(R Z1142 u85 85),Z4406,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1996,Z5251,Z1996,Z1996⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6572,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z353,Z3760,(R Z7609 u58 58),Z353⟩,⟨Z1385,Z4614,Z1385,Z1385⟩,⟨(R (R Z2159 u10 10) u58 58),Z5543,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R Z2993 u114 114),(R (R Z6827 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z541,Z4026,Z541,Z541⟩,⟨(R u96 Z1558 96),Z4777,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨Z3154,(R Z7073 u77 77),Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z88,Z3424,(R (R Z7350 u58 58) u89 89),Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z4248,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5131,Z1818,Z1818⟩,⟨(R u112 Z2474 112),(R Z6352 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z262,Z3616,(R (R (R Z7508 u18 18) u21 21) u85 85),Z262⟩,⟨(R u32 Z1206 32),Z4476,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,Z5303,Z2020,Z2020⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6708 u58 58),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z389,Z3832,(R (R Z7652 u21 21) u85 85),Z389⟩,⟨(R u32 Z1420 32),Z4656,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z5657,Z2209,Z2209⟩,⟨Z3029,Z6897,Z3029,Z3029⟩⟩,⟨⟨Z564,Z4078,Z564,Z564⟩,⟨(R u96 Z1600 96),Z4861,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,(R (R Z5982 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3207,Z7100,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,(R (R Z7403 u18 18) u77 77),(R u65 Z126 65)⟩,⟨Z985,Z4302,Z985,Z985⟩,⟨(R (R Z1896 u33 33) u53 53),Z5165,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2514 113),(R (R Z6402 u21 21) u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3660,(R Z7539 u18 18),Z292⟩,⟨(R u96 Z1242 96),Z4514,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z5362,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2832,Z6741,Z2832,Z2832⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3870,(R (R Z7683 u21 21) u85 85),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1458 96),Z4696,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2231,Z5701,Z2231,Z2231⟩,⟨(R (R Z3074 u52 52) u58 58),(R Z6960 u89 89),(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,⟨(R u32 Z1639 32),Z4926,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3259,(R Z7126 u89 89),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z164,Z3505,(R (R (R Z7425 u21 21) u77 77) u85 85),Z164⟩,⟨Z1029,Z4366,Z1029,Z1029⟩,⟨(R Z1948 u54 54),Z5200,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2616 113),(R (R Z6468 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z322,Z3707,(R (R Z7570 u21 21) u85 85),Z322⟩,⟨(R u74 Z1349 74),Z4566,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2083,Z5406,Z2083,Z2083⟩,⟨(R u116 Z2872 116),(R Z6798 u18 18),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u74 Z509 74),Z3886,Z7774,(R u74 Z509 74)⟩,⟨(R u32 Z1520 32),Z4739,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z5746,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R Z7031 u58 58),Z3121,Z3121⟩⟩,⟨⟨(R Z697 u10 10),Z4166,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1656 96),Z5019,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6128 u89 89),Z2401,Z2401⟩,⟨Z3321,(R (R Z7304 u58 58) u77 77),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R Z7311 u18 18),(R u1 Z8 1)⟩,⟨Z724,Z4176,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5058,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),Z6154,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z176,Z3512,(R (R (R Z7432 u21 21) u77 77) u85 85),Z176⟩,⟨Z1036,Z4382,Z1036,Z1036⟩,⟨(R u118 Z1960 118),Z5206,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 Z2663 116),(R (R (R Z6482 u21 21) u58 58) u85 85),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z333,Z3715,(R (R Z7577 u21 21) u85 85),Z333⟩,⟨(R Z1355 u89 89),Z4578,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2110,Z5459,Z2110,Z2110⟩,⟨(R u113 Z2921 113),(R Z6807 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z3986,Z7792,Z519⟩,⟨(R u32 Z1531 32),Z4757,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z5784,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3134,(R (R Z7056 u21 21) u85 85),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,(R (R Z7334 u21 21) u85 85),(R u65 Z34 65)⟩,⟨(R Z774 u77 77),Z4224,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5087,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R (R (R Z6301 u21 21) u77 77) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3568,(R (R Z7490 u18 18) u89 89),(R u1 Z201 1)⟩,⟨Z1180,Z4426,Z1180,Z1180⟩,⟨Z2006,Z5266,Z2006,Z2006⟩,⟨(R u113 Z2724 113),(R Z6590 u58 58),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z360,Z3820,(R Z7627 u58 58),Z360⟩,⟨Z1406,Z4626,Z1406,Z1406⟩,⟨(R u74 Z2172 74),Z5565,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2999,Z6854,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4038,Z546,Z546⟩,⟨(R u32 Z1573 32),Z4795,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,Z5865,Z2305,Z2305⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7082 u18 18),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,(R Z7374 u58 58),(R u1 Z99 1)⟩,⟨(R Z931 u114 114),Z4270,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u116 Z1850 116),Z5143,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2479 112),(R Z6366 u18 18),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z272,Z3633,(R (R Z7514 u18 18) u89 89),Z272⟩,⟨(R u32 Z1216 32),Z4486,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z5309,Z2025,Z2025⟩,⟨Z2797,(R Z6720 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z403,Z3857,(R (R Z7659 u21 21) u85 85),Z403⟩,⟨(R u32 Z1431 32),Z4670,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z5666,Z2217,Z2217⟩,⟨Z3037,(R Z6921 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z591 u10 10),Z4094,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),Z4881,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2343 u77 77),Z6016,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3236,(R (R Z7109 u21 21) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z139,Z3458,(R (R Z7410 u18 18) u77 77),Z139⟩,⟨(R (R Z1013 u18 18) u52 52),Z4326,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1906,Z5174,Z1906,Z1906⟩,⟨(R u113 Z2519 113),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z297,Z3668,(R Z7548 u18 18),Z297⟩,⟨Z1260,Z4534,Z1260,Z1260⟩,⟨(R u112 Z2058 112),Z5380,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2837,(R Z6768 u89 89),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z491 74),Z3875,(R Z7697 u89 89),(R u74 Z491 74)⟩,⟨Z1485,Z4710,Z1485,Z1485⟩,⟨Z2236,Z5712,Z2236,Z2236⟩,⟨Z3081,(R (R Z6974 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z638,Z4144,Z638,Z638⟩,⟨(R u96 Z1645 96),Z4940,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z6076,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7145,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R (R Z7317 u18 18) u58 58),(R u65 Z21 65)⟩,⟨Z740,Z4186,Z740,Z740⟩,⟨(R u34 Z1727 34),Z5067,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2410 48),(R Z6236 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z185,Z3531,(R (R (R Z7441 u58 58) u77 77) u89 89),Z185⟩,⟨Z1133,Z4390,Z1133,Z1133⟩,⟨Z1977,Z5224,Z1977,Z1977⟩,⟨(R u116 Z2673 116),(R (R Z6489 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z346,Z3721,Z7598,Z346⟩,⟨Z1368,Z4588,Z1368,Z1368⟩,⟨Z2122,Z5525,Z2122,Z2122⟩,⟨(R u113 Z2933 113),Z6817,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,Z4002,(R Z7815 u58 58),Z530⟩,⟨(R u32 Z1535 32),Z4764,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z5813,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3143,Z7064,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3386,(R (R (R Z7340 u21 21) u58 58) u85 85),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4232,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1800,Z5107,Z1800,Z1800⟩,⟨(R u48 Z2461 48),(R Z6320 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R (R Z7498 u18 18) u58 58),(R u65 Z221 65)⟩,⟨(R Z1195 u85 85),Z4446,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2013,Z5273,Z2013,Z2013⟩,⟨(R u118 Z2774 118),Z6616,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z377,Z3825,(R (R (R Z7634 u21 21) u85 85) u89 89),Z377⟩,⟨(R Z1410 u89 89),Z4638,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨Z3018,(R Z6881 u58 58),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4050,Z557,Z557⟩,⟨(R u32 Z1577 32),Z4824,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,Z5954,Z2313,Z2313⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R Z7092 u18 18) u58 58),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,Z7393,(R u1 Z103 1)⟩,⟨Z936,Z4280,Z936,Z936⟩,⟨(R u116 Z1863 116),Z5147,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2483 112),(R (R Z6390 u18 18) u58 58),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z281,Z3645,(R (R Z7521 u18 18) u89 89),Z281⟩,⟨Z1224,Z4496,Z1224,Z1224⟩,⟨Z2029,Z5334,Z2029,Z2029⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6733 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R (R Z7665 u21 21) u85 85),(R u1 Z417 1)⟩,⟨(R u96 Z1445 96),Z4680,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2224,Z5685,Z2224,Z2224⟩,⟨Z3046,(R (R Z6943 u58 58) u77 77),Z3046,Z3046⟩⟩,⟨⟨Z600,Z4106,Z600,Z600⟩,⟨Z1624,Z4899,Z1624,Z1624⟩,⟨(R Z2347 u77 77),Z6024,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3251,(R (R (R Z7115 u21 21) u58 58) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z155,Z3464,(R Z7415 u77 77),Z155⟩,⟨(R u116 Z1019 116),Z4346,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1920,Z5185,Z1920,Z1920⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6457 u21 21) u85 85),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z308,Z3680,(R Z7562 u18 18),Z308⟩,⟨(R (R Z1279 u17 17) u57 57),Z4546,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5395,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z6776 u58 58),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R u74 Z498 74),Z3879,(R Z7708 u89 89),(R u74 Z498 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4720,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2240,Z5728,Z2240,Z2240⟩,⟨(R u116 Z3093 116),(R (R Z6980 u21 21) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z643,Z4152,Z643,Z643⟩,⟨(R u96 Z1649 96),Z4971,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R Z6115 u18 18),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7167 u58 58),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R Z7321 u89 89),(R u65 Z25 65)⟩,⟨Z748,Z4206,Z748,Z748⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5071,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2430 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z189,Z3555,(R Z7454 u77 77),Z189⟩,⟨(R u118 Z1139 118),Z4400,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1989,Z5242,Z1989,Z1989⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6506 u89 89),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z350,Z3756,Z7604,Z350⟩,⟨Z1376,Z4604,Z1376,Z1376⟩,⟨Z2135,Z5538,Z2135,Z2135⟩,⟨Z2985,(R (R Z6822 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z536,Z4018,Z536,Z536⟩,⟨(R u96 Z1549 96),Z4773,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z5834,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,(R Z7069 u77 77),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3395,(R Z7345 u89 89),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4242,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1814,Z5114,Z1814,Z1814⟩,⟨(R u48 Z2471 48),(R Z6344 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z247,Z3613,(R (R (R Z7503 u18 18) u21 21) u85 85),Z247⟩,⟨(R Z1200 u85 85),Z4466,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2017,Z5292,Z2017,Z2017⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6692 u58 58),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z382,Z3829,(R (R (R (R Z7640 u21 21) u58 58) u85 85) u89 89),Z382⟩,⟨(R u32 Z1414 32),Z4650,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z5597,Z2205,Z2205⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6889 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z561,Z4066,Z561,Z561⟩,⟨(R u32 Z1581 32),Z4854,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2326,(R Z5974 u18 18),Z2326,Z2326⟩,⟨(R u118 Z3193 118),(R Z7096 u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3446,(R (R (R (R Z7399 u18 18) u21 21) u77 77) u85 85),(R u65 Z117 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z4290,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1873,Z5156,Z1873,Z1873⟩,⟨(R u113 Z2511 113),(R Z6398 u18 18),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,Z3654,(R (R Z7536 u18 18) u58 58),Z287⟩,⟨(R u96 Z1236 96),Z4508,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5356,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,(R Z6737 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R u1 Z424 1),Z3867,(R (R Z7671 u21 21) u85 85),(R u1 Z424 1)⟩,⟨(R u96 Z1452 96),Z4690,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z5691,Z2228,Z2228⟩,⟨Z3050,(R Z6950 u18 18),Z3050,Z3050⟩⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,⟨(R u32 Z1633 32),Z4916,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R Z6044 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3255,(R Z7120 u89 89),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z161,Z3500,(R Z7421 u77 77),Z161⟩,⟨(R u116 Z1024 116),Z4354,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u34 Z1931 34),Z5192,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2613 113),(R (R Z6464 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z316,Z3703,(R Z7566 u18 18),Z316⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z4558,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨(R u112 Z2074 112),Z5401,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6793 u18 18),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R u74 Z506 74),Z3883,(R (R Z7731 u58 58) u89 89),(R u74 Z506 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4733,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z5743,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3108,(R Z7006 u58 58),Z3108,Z3108⟩⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,⟨(R u96 Z1653 96),Z5007,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3317,(R Z7294 u77 77),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,Z7328,(R u65 Z29 65)⟩,⟨Z770,Z4216,Z770,Z770⟩,⟨Z1770,Z5080,Z1770,Z1770⟩,⟨(R u112 Z2434 112),(R Z6282 u58 58),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z193,Z3561,(R Z7464 u77 77),Z193⟩,⟨Z1148,Z4410,Z1148,Z1148⟩,⟨Z1999,Z5259,Z1999,Z1999⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6574,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z354,Z3761,Z7610,Z354⟩,⟨Z1394,Z4616,Z1394,Z1394⟩,⟨Z2165,Z5547,Z2165,Z2165⟩,⟨(R Z2994 u114 114),(R (R Z6828 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z542,Z4028,Z542,Z542⟩,⟨(R u96 Z1559 96),Z4779,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2301,Z5849,Z2301,Z2301⟩,⟨Z3155,(R Z7074 u77 77),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3425,(R Z7351 u89 89),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4250,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u34 Z1819 34),Z5134,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2475 112),(R (R (R Z6353 u18 18) u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z263,Z3617,(R (R (R (R Z7509 u18 18) u21 21) u58 58) u85 85),Z263⟩,⟨(R u32 Z1209 32),Z4478,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z5304,Z2021,Z2021⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6713,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z391,Z3852,(R (R Z7653 u21 21) u85 85),Z391⟩,⟨(R u32 Z1424 32),Z4658,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2211,Z5658,Z2211,Z2211⟩,⟨Z3030,(R Z6898 u58 58),Z3030,Z3030⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨(R u96 Z1601 96),Z4863,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,Z5994,Z2333,Z2333⟩,⟨Z3211,Z7103,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,(R (R Z7404 u18 18) u77 77),(R u65 Z127 65)⟩,⟨Z986,Z4306,Z986,Z986⟩,⟨(R (R Z1897 u33 33) u53 53),Z5166,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2515 113),(R (R Z6404 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3661,(R Z7542 u18 18),Z293⟩,⟨(R u96 Z1244 96),Z4518,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z5368,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,(R Z6745 u58 58),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z447 65),Z3871,(R (R Z7684 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1463,Z4698,Z1463,Z1463⟩,⟨Z2232,Z5703,Z2232,Z2232⟩,⟨(R Z3075 u58 58),Z6969,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,⟨(R u32 Z1640 32),Z4927,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3260,Z7138,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z165,Z3506,(R (R (R Z7426 u21 21) u77 77) u85 85),Z165⟩,⟨(R u116 Z1030 116),Z4370,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 Z1953 118),Z5201,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2617 113),(R (R Z6477 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z323,Z3708,(R (R Z7571 u21 21) u85 85),Z323⟩,⟨(R u74 Z1350 74),Z4568,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2084,Z5407,Z2084,Z2084⟩,⟨(R u116 Z2873 116),(R Z6802 u18 18),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3974,Z7775,(R u74 Z510 74)⟩,⟨(R u32 Z1521 32),Z4743,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z5749,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3128 u57 57),(R Z7034 u58 58),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4168,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1657 96),Z5030,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z6134,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,(R Z7305 u77 77),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39357 ok39357)
