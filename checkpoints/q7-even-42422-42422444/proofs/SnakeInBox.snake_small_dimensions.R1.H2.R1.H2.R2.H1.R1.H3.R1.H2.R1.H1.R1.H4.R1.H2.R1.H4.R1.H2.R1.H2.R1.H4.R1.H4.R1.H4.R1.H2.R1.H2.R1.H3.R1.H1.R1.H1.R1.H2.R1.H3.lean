import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27306 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 8855364992568851546158) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107357) (lf 1098993766457311314) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 134148203560980) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 1126034055449444402) (lf 3490065) (lf 3490065))) (node (node (lf 119859250954395) (lf 9298239987019668127816) (lf 119859250954395) (lf 119859250954395)) (node (lf 57729796874311) (lf 1125990074983677960) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 1107970178647638042) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 1342104577880981547) (lf 17247322126) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130855844045002) (lf 909804095509250060) (lf 130855844045002) (lf 130855844045002)) (node (lf 68727329415221) (lf 1044925280483098660) (lf 68727329415221) (lf 68727329415221)) (lf 3277175)) (node (node (lf 64324987412517) (lf 17247551526) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907539) (lf 107756837699598) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204713140459) (lf 127550328553514) (lf 140204713140459) (lf 140204713140459)) (lf 7600959370658021179432))) (node (node (node (lf 112160656195725) (lf 9150503893848021368884) (lf 112160656195725) (lf 112160656195725)) (node (lf 8523341855) (lf 76968632614920) (lf 8523341855) (lf 8523341855)) (node (lf 729121) (lf 1071964470836232212) (lf 729121) (lf 729121)) (node (lf 3195173) (lf 9224317903835385970762) (lf 3195173) (lf 3195173))) (node (node (lf 122608365592731) (lf 9372062994310682837068) (lf 122608365592731) (lf 122608365592731)) (node (lf 1486246157188956235) (lf 111055640870920) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8389484621) (lf 1044919782925025306) (lf 8389484621) (lf 8389484621)) (lf 3424597)) (node (node (lf 96768634421388) (lf 88521021014036) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432137) (lf 111055640625166) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 8781532974780047196196) (lf 2023543) (lf 2023543)) (lf 3539325)) (node (node (lf 31339772796967) (lf 141300800765994) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1071972167417741326) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975676) (lf 945866977925742634) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9372026945722454507560))) (node (node (node (lf 221205) (lf 9150512902146787754038) (lf 221205) (lf 221205)) (node (lf 1548449) (lf 130849265795080) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 1126010965704917012) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 99517413531813) (lf 9298239994716249522262) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 1108019656671526920) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856700463) (lf 1107970178647900186) (lf 62129856700463) (lf 62129856700463)) (lf 3162467)) (node (node (lf 130854635831471) (lf 88521021210650) (lf 130854635831471) (lf 130854635831471)) (node (lf 119861130461395) (lf 882795691481792526) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050110474928310) (lf 9224480012531250675748) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 9372026936926361485336)) (node (node (lf 94300641405253634983526424) (lf 127550328553505) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003676356819) (lf 1098962979258581012) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 945863679390810162) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7600977387255553949740))) (node (node (node (lf 117659959279768) (lf 9150566947541339553850) (lf 117659959279768) (lf 117659959279768)) (node (lf 125908377247941) (lf 84665214124040) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 7231862351899992031258) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 26940786663433) (lf 141300800765960) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989720716) (lf 6051225687487578062860) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1153054011731804336) (lf 9076897047244492931098) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3244399)) (node (node (lf 16174686381) (lf 90164651393057) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400518164) (lf 111055640805390) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056315) (lf 137447141163046) (lf 2056315) (lf 2056315)) (lf 6862972514117985091624)) (node (node (lf 94905178124558541550665754) (lf 141300800766022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 107756703236116) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1098989367538040882) (lf 3449251) (lf 3449251)) (lf 7896026214343152943150)))) (node (node (node (node (lf 1188989886728896521) (lf 9150548926545760272430) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16980091061) (lf 1157562557281550418) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 4698030100) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 1107993268392083524) (lf 3424537) (lf 3424537))) (node (node (lf 33537051025421) (lf 9372081006510169096264) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107132035269) (lf 3355787272) (lf 128107132035269) (lf 128107132035269)) (node (lf 876587) (lf 84667093303322) (lf 876587) (lf 876587)) (lf 3162443)) (node (node (lf 1342130966965370923) (lf 17247551502) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 5436465229) (lf 1125976880844259340) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 882795691481907236) (lf 68727329169461) (lf 68727329169461)) (lf 3473785)) (node (node (lf 64324987297813) (lf 130849265991713) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384979) (lf 1071964470836232206) (lf 14564384979) (lf 14564384979)) (node (lf 140204578660539) (lf 137447141163050) (lf 140204578660539) (lf 140204578660539)) (lf 9371846801737359360040))) (node (node (node (lf 1215997190170869775) (lf 8855419039062914973748) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 17114325175) (lf 1098955282677071880) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 111055641034772) (lf 1827025) (lf 1827025)) (node (lf 3326245) (lf 9224416987425234813010) (lf 3326245) (lf 3326245))) (node (node (lf 270361) (lf 9150548944137946316878) (lf 270361) (lf 270361)) (node (lf 129207314784459) (lf 134148203626504) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389533741) (lf 1125984577425653786) (lf 8389533741) (lf 8389533741)) (lf 3424599)) (node (node (lf 1433647) (lf 10804936724) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 134148203380750) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 945846087204782116) (lf 66528440148023) (lf 66528440148023)) (lf 3441023)) (node (node (lf 65425170161703) (lf 141303619682346) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368585) (lf 1126034055449444366) (lf 14564368585) (lf 14564368585)) (node (lf 69827243729007) (lf 1126010965704917034) (lf 69827243729007) (lf 69827243729007)) (lf 7600842279266732589100))) (node (node (node (lf 679963) (lf 9372062982216054931510) (lf 679963) (lf 679963)) (node (lf 2105521) (lf 2818736136) (lf 2105521) (lf 2105521)) (node (lf 15638241477) (lf 1108000964973576212) (lf 15638241477) (lf 15638241477)) (lf 3326259)) (node (node (lf 125355869667493) (lf 9372063002007264231514) (lf 125355869667493) (lf 125355869667493)) (node (lf 5167947789) (lf 945832893064790028) (lf 5167947789) (lf 5167947789)) (node (lf 13503584176538449985582) (lf 8560235090792355086362) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3309923)) (node (node (lf 15973466287) (lf 141297579507738) (lf 15973466287) (lf 15973466287)) (node (lf 1744981) (lf 1071946878649925646) (lf 1744981) (lf 1744981)) (node (lf 66528306077785) (lf 111055640805414) (lf 66528306077785) (lf 66528306077785)) (lf 9150422815860589019164)) (node (node (lf 12416622761) (lf 141303619682354) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855819) (lf 90162772344852) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 1107993268392067122) (lf 1056889) (lf 1056889)) (lf 8855364991469339918380))) (node (node (node (lf 1269787) (lf 9372062984415078187066) (lf 1269787) (lf 1269787)) (node (lf 125358554316997) (lf 945840589646282760) (lf 125358554316997) (lf 125358554316997)) (node (lf 1621361844068098088) (lf 8781388854094412939290) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506497)) (node (node (lf 57727112224777) (lf 141303619682312) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232104534087) (lf 7748326142271943819276) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255348851) (lf 882795691481808932) (lf 8255348851) (lf 8255348851)) (lf 3375473)) (node (node (lf 3691421747) (lf 1157540563961659428) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206611) (lf 134148203560974) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979451) (lf 1107993268392067110) (lf 69827377979451) (lf 69827377979451)) (lf 6862999535715749363752)) (node (node (lf 137451571470490) (lf 141303619682374) (lf 137451571470490) (lf 137451571470490)) (node (lf 14832853197) (lf 127550328455188) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 1071972167417741362) (lf 3178761) (lf 3178761)) (lf 8043618181331607306286)))) (node (node (node (node (lf 42333143965709) (lf 9298239972726016966702) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341815) (lf 1157562558757945448) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 130849266090004) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 9224317900536851087428) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 8855392030659290234956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127557309112516) (lf 115454224187400) (lf 127557309112516) (lf 127557309112516)) (node (lf 8255266891) (lf 1071941381091835930) (lf 8255266891) (lf 8255266891)) (lf 3293515)) (node (node (lf 3020251173) (lf 115454224113678) (lf 3020251173) (lf 3020251173)) (node (lf 5436448841) (lf 9076743917160580661260) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781667380) (lf 1044925280483164196) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3244411)) (node (node (lf 134702591025317) (lf 141304022384678) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 130849266253838) (lf 16577650899) (lf 16577650899)) (node (lf 1135045110511911098) (lf 1071964470836232234) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 9371864816135868874792))) (node (node (node (lf 9346855575561) (lf 7600896327959819272246) (lf 9346855575561) (lf 9346855575561)) (node (lf 96718788214909369626001440) (lf 2550251528) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 134148203790356) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 9224480049914646020200) (lf 3260711) (lf 3260711))) (node (node (lf 1319065) (lf 9298239990318203011150) (lf 1319065) (lf 1319065)) (node (lf 128656686547147) (lf 111055641034760) (lf 128656686547147) (lf 128656686547147)) (node (lf 1639378441600843820) (lf 8781532969282489057306) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3318163)) (node (node (lf 25841409253391) (lf 141301337702420) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026200147) (lf 84664945688590) (lf 63228026200147) (lf 63228026200147)) (node (lf 69826975031351) (lf 9076707901557701165092) (lf 69826975031351) (lf 69826975031351)) (lf 9150485859658302554128)) (node (node (lf 135252682408119) (lf 107756703334433) (lf 135252682408119) (lf 135252682408119)) (node (lf 51133398278219) (lf 84665214124052) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138711704186634616894) (lf 1099005860212703274) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9371765739143089799212))) (node (node (node (lf 3557007381) (lf 9150485882748046737466) (lf 3557007381) (lf 3557007381)) (node (lf 46734412161093) (lf 111055640625160) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1108013059601661972) (lf 15369543845) (lf 15369543845)) (lf 3522871)) (node (node (lf 1324087980348211239) (lf 9372081032898448162936) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 112713566560397) (lf 76969169551372) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762365821102) (lf 9224317877447106904090) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309929)) (node (node (lf 7583703087) (lf 1071941381091762202) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 3355754510) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 107756703334438) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8855401011470265925660)) (node (node (lf 1531963) (lf 1157536168062566468) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 909817289648668692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 127550328717362) (lf 2105593) (lf 2105593)) (lf 9298113870836938735660))) (node (node (node (lf 6107160603) (lf 8855365006862502707272) (lf 6107160603) (lf 6107160603)) (node (lf 179225630408775) (lf 1107970178647539720) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803301) (lf 84665214222362) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)) (node (node (lf 128105521160357) (lf 738678858970333196) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556239) (lf 76969169698828) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986896979) (lf 1044925280483065892) (lf 7986896979) (lf 7986896979)) (lf 3482023)) (node (node (lf 7717953587) (lf 1157560355171254308) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406084) (lf 4698030094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243696219) (lf 1099009158747635750) (lf 69827243696219) (lf 69827243696219)) (lf 9371765736944066543656)) (node (node (lf 4094124077) (lf 1157552661139882058) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 137447141064724) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 1071984262045827122) (lf 3293453) (lf 3293453)) (lf 9371783754641110941742)))) (node (node (node (node (lf 95118293082253) (lf 9371765743541136310324) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228309039) (lf 1157560360539963508) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 107756837699604) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 9224480030123436720196) (lf 3408159) (lf 3408159))) (node (node (lf 52228882915343) (lf 9150666036628746534988) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663051) (lf 135247849406472) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 882790193923768346) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 3020201997) (lf 141303216979982) (lf 3020201997) (lf 3020201997)) (node (lf 7583965201) (lf 2818736142) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982748852) (lf 1125990074983792676) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3416479)) (node (node (lf 134152768102564) (lf 17247387690) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120901719) (lf 1044946171204288526) (lf 8120901719) (lf 8120901719)) (node (lf 8389615709) (lf 115454224416810) (lf 8389615709) (lf 8389615709)) (lf 9150548923247225389096))) (node (node (node (lf 82209907429036952849055752) (lf 9150485880549023481910) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564833) (lf 4697735176) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 1044946171204288532) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162411)) (node (node (lf 160531650773029) (lf 9298239993616737894484) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535388921925) (lf 137447141326856) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 945840589646643226) (lf 69826572574827) (lf 69826572574827)) (lf 3473761)) (node (node (lf 34637770711055) (lf 141304022384660) (lf 34637770711055) (lf 34637770711055)) (node (lf 7718232147) (lf 1071941381091704846) (lf 7718232147) (lf 7718232147)) (node (lf 1144050661371723990) (lf 9076843009546522525732) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 6862891440528599253016)) (node (node (lf 8120639543) (lf 111059332055090) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 909811792090447892) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889919) (lf 1126034055449444394) (lf 140204578889919) (lf 140204578889919)) (lf 8855337969871575646252))) (node (node (node (lf 46731190542357) (lf 9371873833230728282170) (lf 46731190542357) (lf 46731190542357)) (node (lf 178126521466949) (lf 134148203380744) (lf 178126521466949) (lf 178126521466949)) (node (lf 16577847527) (lf 1126035154961088532) (lf 16577847527) (lf 16577847527)) (lf 3440955)) (node (node (lf 1384489) (lf 17247092744) (lf 1384489) (lf 1384489)) (node (lf 990906280989769924) (lf 945832893064839180) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584211049) (lf 9224416956638909235226) (lf 7584211049) (lf 7584211049)) (lf 3244397)) (node (node (lf 7583703057) (lf 141298250367012) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045637) (lf 127550328455182) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 127550328553510) (lf 136905641238745) (lf 136905641238745)) (lf 9371765731446508404766)) (node (node (lf 32439015923739) (lf 1157555959272161348) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 1107975676205760532) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 137447141326898) (lf 3252619) (lf 3252619)) (lf 9298276000423524368428))) (node (node (node (lf 120409073885339) (lf 9150548940839411433544) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120453701) (lf 90163309215752) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855486620552901755048) (lf 945840589646381082) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661)) (node (node (lf 127555698237604) (lf 1157555955514064908) (lf 127555698237604) (lf 127555698237604)) (node (lf 131405666967755) (lf 945832893065019404) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 1125990074983694372) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 7718002739) (lf 17247322150) (lf 7718002739) (lf 7718002739)) (node (lf 1761367) (lf 130849266089998) (lf 1761367) (lf 1761367)) (node (lf 114248139091603013227069530) (lf 107756703334442) (lf 114248139091603013227069530) (lf 114248139091603013227069530)) (lf 9150422822457658785832)) (node (node (lf 8389107757) (lf 1157562556744679498) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 111055640805396) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1099009158747635762) (lf 3293455) (lf 3293455)) (lf 9371846805035894243374))))) (node (node (node (node (node (lf 40133852274697) (lf 9150512897748741242926) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091067) (lf 1157559258746617938) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 135247849406484) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 1126035154961088562) (lf 3522833) (lf 3522833))) (node (node (lf 119859250970779) (lf 9372026963314640552008) (lf 119859250970779) (lf 119859250970779)) (node (lf 57729259986953) (lf 2818883592) (lf 57729259986953) (lf 57729259986953)) (node (lf 909419) (lf 1125984577425555482) (lf 909419) (lf 909419)) (lf 3342663)) (node (node (lf 10994736881380318609451) (lf 3355713550) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1071978771065200842) (lf 945832893065084940) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 68727597867093) (lf 1098968476816850980) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)) (node (node (lf 64324987412501) (lf 141300800765990) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 909834881834975246) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140443) (lf 130849266090026) (lf 140204713140443) (lf 140204713140443)) (lf 7896107275837910876200))) (node (node (node (lf 112161729937549) (lf 9371864822732938641460) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819325111) (lf 76969169485832) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 1098986069003108372) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227941) (lf 9076897073632771997770) (lf 3227941) (lf 3227941))) (node (node (lf 999903581619609754) (lf 9372081008709192351820) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1486246157188972619) (lf 115454224252936) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389484589) (lf 1071941381091901466) (lf 8389484589) (lf 8389484589)) (lf 3473749)) (node (node (lf 103365905588364) (lf 141297579147284) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432081) (lf 115454224007182) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511283) (lf 9076680879959936892964) (lf 69827109511283) (lf 69827109511283)) (lf 3359103)) (node (node (lf 65424767508519) (lf 141301337702442) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 1098993765584617486) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 1044946171204288554) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9298275998224501112872))) (node (node (node (lf 417813) (lf 9371900852629469298742) (lf 417813) (lf 417813)) (node (lf 2105533) (lf 134148203331592) (lf 2105533) (lf 2105533)) (node (lf 1925351) (lf 1044950569250865172) (lf 1925351) (lf 1925351)) (lf 3326251)) (node (node (lf 125905692598437) (lf 9150666044325327929434) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241755211) (lf 76967156236300) (lf 6241755211) (lf 6241755211)) (node (lf 69826438094895) (lf 1125984577425817626) (lf 69826438094895) (lf 69826438094895)) (lf 3195235)) (node (node (lf 15973351599) (lf 84671052791834) (lf 15973351599) (lf 15973351599)) (node (lf 14363033811) (lf 90164651393038) (lf 14363033811) (lf 14363033811)) (node (lf 2039929) (lf 3355787302) (lf 2039929) (lf 2039929)) (lf 6862900449926877265948)) (node (node (lf 12416639157) (lf 127552006717490) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 1107970178647539732) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 1044942872669356082) (lf 2105473) (lf 2105473)) (lf 9150503889449974857772))) (node (node (node (lf 10330573028833030774804) (lf 9150666026733141884986) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 116561924391109) (lf 84665750994952) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 738675005982015514) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 31338833174537) (lf 141301337702408) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 693631310979350540) (lf 1695823) (lf 1695823)) (node (lf 1153054011731607728) (lf 9224470999834437779482) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3285391)) (node (node (lf 11879653521) (lf 90168611094564) (lf 11879653521) (lf 11879653521)) (node (lf 119311307530437) (lf 115454224187406) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979507) (lf 107756837699622) (lf 69827377979507) (lf 69827377979507)) (lf 7379481348182792060968)) (node (node (lf 104466222637210) (lf 141301337702470) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369933) (lf 4697931796) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1107996566926999602) (lf 3482023) (lf 3482023)) (lf 9150404811357684154414)))) (node (node (node (node (lf 1188989886728962057) (lf 9371909855430677545006) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12684992669) (lf 1157555961688080488) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 111055640870932) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 1126007667170000964) (lf 3490073) (lf 3490073))) (node (node (lf 85835946946058649289785356) (lf 8855365009061525962828) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128107668906181) (lf 107756703268872) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255299691) (lf 909811792090578970) (lf 8255299691) (lf 8255299691)) (lf 3195211)) (node (node (lf 1417261) (lf 111055640731662) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 7748515293456293724172) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681428) (lf 90164651507748) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3506553)) (node (node (lf 93089501971846011145191444) (lf 130850541649958) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577667287) (lf 1107993268392067086) (lf 16577667287) (lf 16577667287)) (node (lf 1144052860663447770) (lf 107756837699626) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 8855355982071061905448))) (node (node (node (lf 1216014783430656015) (lf 9150666023434607001652) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 17114325167) (lf 1342291976) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 115454224416788) (lf 2105567) (lf 2105567)) (node (lf 3162407) (lf 9076897078030818508882) (lf 3162407) (lf 3162407))) (node (node (lf 270353) (lf 9298122896727891165262) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 135247849472008) (lf 129207314800843) (lf 129207314800843)) (node (lf 7583932461) (lf 882790194058133530) (lf 7583932461) (lf 7583932461)) (lf 3539287)) (node (node (lf 26941189349415) (lf 17247387668) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 135247849226254) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975260759) (lf 1071946878650204196) (lf 69826975260759) (lf 69826975260759)) (lf 3506559)) (node (node (lf 11437512784544570728498) (lf 135248588226602) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16711885013) (lf 1126035154961088526) (lf 16711885013) (lf 16711885013)) (node (lf 69827243728991) (lf 1071972167417741354) (lf 69827243728991) (lf 69827243728991)) (lf 8855220876281263800364))) (node (node (node (lf 679987) (lf 9372080996614564446262) (lf 679987) (lf 679987)) (node (lf 2105505) (lf 3355607048) (lf 2105505) (lf 2105505)) (node (lf 15638241445) (lf 1126015363751493652) (lf 15638241445) (lf 15638241445)) (lf 3391797)) (node (node (lf 125356406538405) (lf 9298276037806919712880) (lf 125356406538405) (lf 125356406538405)) (node (lf 114912724082885) (lf 693631310173995020) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 8781596019677272358938) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342691)) (node (node (lf 3288719405) (lf 1157536165243994138) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 1098968476816801806) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943320) (lf 115454224187430) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 9297996768450533867548)) (node (node (lf 12416622745) (lf 141303753916466) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 90163309215764) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 1126007667169984562) (lf 1056881) (lf 1056881)) (lf 9298086849239174463532))) (node (node (node (lf 3959660571) (lf 8855355999663247949896) (lf 3959660571) (lf 3959660571)) (node (lf 47834058006599) (lf 1044919782924828680) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445551554600) (lf 9002749782979330211866) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522881)) (node (node (lf 89464347790445215167578120) (lf 141303753916424) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 61028197556295) (lf 9224065668171392303116) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 90164651409444) (lf 7852679251) (lf 7852679251)) (lf 3408241)) (node (node (lf 63225610018867) (lf 1157552658589745188) (lf 63225610018867) (lf 63225610018867)) (node (lf 134704470319301) (lf 135247849406478) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732068443) (lf 127550328717350) (lf 68727732068443) (lf 68727732068443)) (lf 7379517376979811090472)) (node (node (lf 137451705688218) (lf 141303753916486) (lf 137451705688218) (lf 137451705688218)) (node (lf 16980353243) (lf 130849265991700) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 1098993765584617522) (lf 3293449) (lf 3293449)) (lf 8855274920576303972398)))) (node (node (node (node (lf 1206988891270283277) (lf 9372026949020989390894) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 4228341807) (lf 1157559260625666158) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 134148203626516) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 8781695121958818873412) (lf 3490077) (lf 3490077))) (node (node (lf 990895282853224602) (lf 8855401037858544992332) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127557845983428) (lf 127550328487944) (lf 127557845983428) (lf 127557845983428)) (node (lf 8255266859) (lf 1098962979258712090) (lf 8255266859) (lf 8255266859)) (lf 3342667)) (node (node (lf 33538124898317) (lf 115457378631694) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436448785) (lf 84664140333070) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 1071946878650040356) (lf 136905641074869) (lf 136905641074869)) (lf 3277179)) (node (node (lf 134702859460773) (lf 3355787297) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101266) (lf 135247849635854) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144052309766652090) (lf 1098986069003108394) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 8855364989270316662824))) (node (node (node (lf 26939175837705) (lf 8855274924974350483510) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564861) (lf 2818686984) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 135247849635860) (lf 1777873) (lf 1777873)) (node (lf 3309863) (lf 9224480053213180903534) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 9372026966613175435342) (lf 1319057) (lf 1319057)) (node (lf 128657491853515) (lf 115454224416776) (lf 128657491853515) (lf 128657491853515)) (node (lf 1639371844128178220) (lf 9076680874462378754074) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3375457)) (node (node (lf 61026049810471) (lf 141302814277652) (lf 61026049810471) (lf 61026049810471)) (node (lf 6107603027) (lf 84665750994958) (lf 6107603027) (lf 6107603027)) (node (lf 13798732086666477846614) (lf 9224281854147646013476) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 9371864802941729341456)) (node (node (lf 3825655861) (lf 141300398063666) (lf 3825655861) (lf 3825655861)) (node (lf 52232909905995) (lf 84665750994964) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711704186097745982) (lf 1108013059601661994) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7600896322462261133356))) (node (node (node (lf 5704491029) (lf 9150503897146556252218) (lf 5704491029) (lf 5704491029)) (node (lf 1459212463857270853) (lf 115454224007176) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1099005867796758692) (lf 1099009158747635732) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3309881)) (node (node (lf 161631296618535) (lf 141300398063649) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793849485) (lf 882782497342128140) (lf 121509793849485) (lf 121509793849485)) (node (lf 9372026984762097385646) (lf 8781695098869074690074) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342697)) (node (node (lf 3288703017) (lf 1071941382367461402) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158293) (lf 107756703236110) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 4698030118) (lf 136905775554793) (lf 136905775554793)) (lf 8855419025868775440412)) (node (node (lf 33539064422427) (lf 1157540566109143108) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 945846087204503572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 130849266253874) (lf 2105585) (lf 2105585)) (lf 9150666019036560490540))) (node (node (node (lf 6107389979) (lf 9150512912042392404040) (lf 6107389979) (lf 6107389979)) (node (lf 179226167279687) (lf 1125984577425457160) (lf 179226167279687) (lf 179226167279687)) (node (lf 128108474212521) (lf 84665751093274) (lf 128108474212521) (lf 128108474212521)) (lf 3227973)) (node (node (lf 101166882300068) (lf 1157515273583230988) (lf 101166882300068) (lf 101166882300068)) (node (lf 61029271330887) (lf 1044912086343532556) (lf 61029271330887) (lf 61029271330887)) (node (lf 7986896947) (lf 1071946878649942052) (lf 7986896947) (lf 7986896947)) (lf 3506545)) (node (node (lf 3959873587) (lf 1125990077601628196) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 111055640870926) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243696187) (lf 1108019656671526950) (lf 69827243696187) (lf 69827243696187)) (lf 7379535391378320605224)) (node (node (lf 4094124061) (lf 1157555959674814538) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 3355787284) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 1099005860212703282) (lf 3326221) (lf 3326221)) (lf 7600959373956556062766)))) (node (node (node (node (lf 112711552868493) (lf 7527172400960118521908) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309023) (lf 1157562559563251828) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 909834881834975252) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 1098993765584617542) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613844549658) (lf 9298239989218691383372) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 50033081294923) (lf 137447141097480) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 84667093368858) (lf 16846250187) (lf 16846250187)) (lf 3293523)) (node (node (lf 97318390243469) (lf 141303619682318) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 3355607054) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 882795691616272420) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3441021)) (node (node (lf 134153036538020) (lf 141300398063658) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973385289) (lf 1098989367538040846) (lf 5973385289) (lf 5973385289)) (node (lf 8389615677) (lf 130849266253866) (lf 8389615677) (lf 8389615677)) (lf 9298140890235679752232))) (node (node (node (lf 96767761850508) (lf 9371846809433940754486) (lf 96767761850508) (lf 96767761850508)) (node (lf 2105535) (lf 111055640576008) (lf 2105535) (lf 2105535)) (node (lf 942187) (lf 1071967769371164692) (lf 942187) (lf 942187)) (lf 3195179)) (node (node (lf 160532187643941) (lf 9372026969911710318676) (lf 160532187643941) (lf 160532187643941)) (node (lf 5436448843) (lf 1098989367538040840) (lf 5436448843) (lf 5436448843)) (node (lf 62129856929871) (lf 1044919782925189146) (lf 62129856929871) (lf 62129856929871)) (lf 3490145)) (node (node (lf 61026049777679) (lf 141297579245594) (lf 61026049777679) (lf 61026049777679)) (node (lf 7718264915) (lf 1107970178647539726) (lf 7718264915) (lf 7718264915)) (node (lf 1144050661371723958) (lf 9224416962136467374116) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 7600842268271616311320)) (node (node (lf 3825639465) (lf 141300800766002) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139091) (lf 945840589646282772) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204310388927) (lf 1126035154961088554) (lf 140204310388927) (lf 140204310388927)) (lf 9150485875051465343020))) (node (node (node (lf 46732801155093) (lf 8855392020763685584954) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747322053) (lf 135247849226248) (lf 117111747322053) (lf 117111747322053)) (node (lf 135255904026855) (lf 738675003834531866) (lf 135255904026855) (lf 135255904026855)) (lf 3506491)) (node (node (lf 31338833174565) (lf 17247141896) (lf 31338833174565) (lf 31338833174565)) (node (lf 936861435992506508) (lf 1044912086343385100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161873) (lf 9003083049351756234778) (lf 7584161873) (lf 7584161873)) (lf 3309933)) (node (node (lf 16174686383) (lf 90163309215777) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 3355787278) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812229816) (lf 130849266090022) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371864810638310735902)) (node (node (lf 67623924949035) (lf 1157559257807093828) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 1125990074983677972) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 945866977925742642) (lf 3318163) (lf 3318163)) (lf 7600869301964008489006))) (node (node (node (lf 120409073901723) (lf 9298140907827865796680) (lf 120409073901723) (lf 120409073901723)) (node (lf 48933166964805) (lf 882795691481792520) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150634525732254580904) (lf 1044919782924927002) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162439)) (node (node (lf 127555698294953) (lf 1157559254048997388) (lf 127555698294953) (lf 127555698294953)) (node (lf 131406606491851) (lf 1125976880844193804) (lf 131406606491851) (lf 131406606491851)) (node (lf 2007157) (lf 90163309264932) (lf 2007157) (lf 2007157)) (lf 3342709)) (node (node (lf 11289920815357227335731) (lf 3355754529) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 48934106587207) (lf 134148203626510) (lf 48934106587207) (lf 48934106587207)) (node (lf 114248139091603013227069498) (lf 4698030122) (lf 114248139091603013227069498) (lf 114248139091603013227069498)) (lf 9297996775047603634216)) (node (node (lf 8389107741) (lf 1157552661676752978) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 115454224187412) (lf 6376087631) (lf 6376087631)) (node (lf 3326223) (lf 1108016358136594482) (lf 3326223) (lf 3326223)) (lf 9298077843139431333934))))) (node (node (node (node (node (lf 40134926016521) (lf 9298086850338686091310) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685058221) (lf 1108000965712068690) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 137447141097492) (lf 6376054815) (lf 6376054815)) (node (lf 3358995) (lf 1044942872669372484) (lf 3358995) (lf 3358995))) (node (node (lf 1286173) (lf 9298276015816687157320) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 3355754504) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007723) (lf 84665751126042) (lf 1007723) (lf 1007723)) (lf 3457353)) (node (node (lf 1342130966160048171) (lf 8657453070) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 130856783577295) (lf 1098955282677383180) (lf 130856783577295) (lf 130856783577295)) (node (lf 68727597867061) (lf 1107975676205809700) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)) (node (node (lf 64325255864357) (lf 141301337702438) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856315822162) (lf 945863679390810126) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139105067163867) (lf 134148203626538) (lf 139105067163867) (lf 139105067163867)) (lf 8855337967672552390696))) (node (node (node (lf 112161730035853) (lf 8855364995867386429492) (lf 112161730035853) (lf 112161730035853)) (node (lf 17114325179) (lf 76970511663112) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 1107993268392067092) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 9224471026222716846154) (lf 3260709) (lf 3260709))) (node (node (lf 270367) (lf 8855392031758801862734) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 127550328553480) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181279277) (lf 1098962979258777626) (lf 7181279277) (lf 7181279277)) (lf 3490133)) (node (node (lf 103365704188044) (lf 2818842644) (lf 103365704188044) (lf 103365704188044)) (node (lf 16174948553) (lf 127550328307726) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 9224254832549881741348) (lf 69827109511255) (lf 69827109511255)) (lf 3383707)) (node (node (lf 34638307680295) (lf 141302814277674) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384969) (lf 1108000964973576206) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 1098989367538040874) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9372062974519473537064))) (node (node (node (lf 679957) (lf 9150666024534118629430) (lf 679957) (lf 679957)) (node (lf 1515697) (lf 84664140333064) (lf 1515697) (lf 1515697)) (node (lf 15705358564) (lf 1071972167417741332) (lf 15705358564) (lf 15705358564)) (lf 3359023)) (node (node (lf 125906229469349) (lf 9298239996915272777818) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996941) (lf 693631310173945868) (lf 5167996941) (lf 5167996941)) (node (lf 13503584177088541573166) (lf 9076707896060143026202) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3228003)) (node (node (lf 130854635831471) (lf 141297579343898) (lf 130854635831471) (lf 130854635831471)) (node (lf 14631469267) (lf 945846087204503566) (lf 14631469267) (lf 14631469267)) (node (lf 66528440393833) (lf 107756703268902) (lf 66528440393833) (lf 66528440393833)) (lf 7600842270470639566876)) (node (node (lf 12416639145) (lf 141302814277682) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 1125984577425457172) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 1071964470836232242) (lf 1056895) (lf 1056895)) (lf 9371864818334892130348))) (node (node (node (lf 10330573028833030774792) (lf 9298239979323086733370) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358017413317) (lf 882790193923571720) (lf 125358017413317) (lf 125358017413317)) (node (lf 66527500509225) (lf 7748371185964799000602) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 57727112241161) (lf 141302814277640) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 693631311247785996) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011328954544) (lf 9224480007033692536858) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3309935)) (node (node (lf 16174686377) (lf 141298250596388) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771155) (lf 127550328487950) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979499) (lf 1044942872669356070) (lf 69827377979499) (lf 69827377979499)) (lf 8855220874082240544808)) (node (node (lf 137451705696443) (lf 141302814277702) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369885) (lf 111055640772628) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1126010965704917042) (lf 3514795) (lf 3514795)) (lf 7527109347266800336942)))) (node (node (node (node (lf 1155085) (lf 9371927869829187059758) (lf 1155085) (lf 1155085)) (node (lf 16980091053) (lf 1157559260223012968) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 115454224252948) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 9002956971651933814852) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280084) (lf 9150512914241415659596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044953874766045380) (lf 4697964552) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7449960523) (lf 945840589646413850) (lf 7449960523) (lf 7449960523)) (lf 3244363)) (node (node (lf 3288703019) (lf 111059332055054) (lf 3288703019) (lf 3288703019)) (node (lf 7583965263) (lf 9224281840953506480140) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681396) (lf 909817289648783396) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3187075)) (node (node (lf 93091568025198314593337380) (lf 141303216980006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068499) (lf 111055641034766) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663447738) (lf 909834881834975274) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 9150503887250951602216))) (node (node (node (lf 1216014783430770703) (lf 9298239976024551850036) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325151) (lf 84664140283912) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 127550328717332) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 9224471030620763357266) (lf 3211559) (lf 3211559))) (node (node (lf 1319071) (lf 9371909873022863589454) (lf 1319071) (lf 1319071)) (node (lf 1053962173398221003) (lf 137447141163016) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8389238829) (lf 7748515301152875118618) (lf 8389238829) (lf 8389238829)) (lf 3359067)) (node (node (lf 26941189316623) (lf 141300800765972) (lf 26941189316623) (lf 26941189316623)) (node (lf 63227757764691) (lf 137447140917262) (lf 63227757764691) (lf 63227757764691)) (node (lf 69826975260727) (lf 1107975676206039076) (lf 69826975260727) (lf 69826975260727)) (lf 7600842263873569800208)) (node (node (lf 11437512784544503578662) (lf 141303753916458) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368537) (lf 738675003700232212) (lf 14564368537) (lf 14564368537)) (node (lf 69826975227967) (lf 1098993765584617514) (lf 69826975227967) (lf 69826975227967)) (lf 9297942734051098345516))) (node (node (node (lf 1234031381231910932) (lf 8043681238323460374586) (lf 1234031381231910932) (lf 1234031381231910932)) (node (lf 9445588753034933305504) (lf 107756703088648) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547845) (lf 1071984262045827092) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 125356406571173) (lf 9372063014101892137072) (lf 125356406571173) (lf 125356406571173)) (node (lf 114912724082829) (lf 76968364245004) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 9002956948562189631514) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178857)) (node (node (lf 3288719401) (lf 1157540563290570778) (lf 3288719401) (lf 3288719401)) (node (lf 51132995625029) (lf 1107975676205760526) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 127550328487974) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9150485866255372320796)) (node (node (lf 16711622837) (lf 141304022384690) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 882795691481792532) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 111055641034802) (lf 2105599) (lf 2105599)) (lf 9371873825534146887724))) (node (node (node (lf 6107144219) (lf 9150503904843137646664) (lf 6107144219) (lf 6107144219)) (node (lf 1468220762757857351) (lf 1071941381091704840) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361843598065704) (lf 9076536759274302636058) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3547567)) (node (node (lf 89464347826477860678565896) (lf 141304022384648) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 43435743043599) (lf 738667308058443788) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 909817289648685092) (lf 7852679219) (lf 7852679219)) (lf 3441009)) (node (node (lf 3959857203) (lf 1157555957124677668) (lf 3959857203) (lf 3959857203)) (node (lf 134704738771141) (lf 137447141097486) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727732068411) (lf 135247849635878) (lf 68727732068411) (lf 68727732068411)) (lf 8855256902879259574312)) (node (node (lf 1548349) (lf 141304022384710) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 134148203528212) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 1108000964973576242) (lf 3326217) (lf 3326217)) (lf 9150422825756193669166)))) (node (node (node (node (lf 1207006484530069517) (lf 9372062977818008420398) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4228341791) (lf 1157560360137310318) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 135247849472020) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 9003056050843736145988) (lf 3522845) (lf 3522845))) (node (node (lf 990895282853224588) (lf 8855419052257054507084) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127557846040777) (lf 130849266024456) (lf 127557846040777) (lf 127557846040777)) (node (lf 7181262891) (lf 1107970178647670810) (lf 7181262891) (lf 7181262891)) (lf 3359055)) (node (node (lf 4094009387) (lf 141301337702414) (lf 4094009387) (lf 4094009387)) (node (lf 7583965257) (lf 90162369560590) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 1098968476816916516) (lf 139104664461525) (lf 139104664461525)) (lf 3375485)) (node (node (lf 103366442524836) (lf 10804936746) (lf 103366442524836) (lf 103366442524836)) (node (lf 1777753) (lf 137447141326862) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1107993268392067114) (lf 2072701) (lf 2072701)) (lf 9150512894450206359592))) (node (node (node (lf 82209907429036952849072140) (lf 9150422830154240180278) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564857) (lf 3355557896) (lf 1564857) (lf 1564857)) (node (lf 2105561) (lf 137447141326868) (lf 2105561) (lf 2105561)) (node (lf 3326247) (lf 9224480056511715786868) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 9372062995410194464846) (lf 1351717) (lf 1351717)) (node (lf 128657491869899) (lf 134148203790344) (lf 128657491869899) (lf 128657491869899)) (node (lf 1639378441197944876) (lf 9224254827052323602458) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3408225)) (node (node (lf 61027123585067) (lf 141303216979988) (lf 61027123585067) (lf 61027123585067)) (node (lf 7718215763) (lf 84667093172238) (lf 7718215763) (lf 7718215763)) (node (lf 13798705064518622036022) (lf 8560235096289913225252) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 9372026932528314974224)) (node (node (lf 3825655849) (lf 17247551538) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 882790193923571732) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711701987074490430) (lf 1126027458379579434) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 8855274919476792344620))) (node (node (node (lf 5704687637) (lf 9371864826031473524794) (lf 5704687637) (lf 5704687637)) (node (lf 178125984563269) (lf 127550328307720) (lf 178125984563269) (lf 178125984563269)) (node (lf 16040927463) (lf 1108019656671526932) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 161631833489447) (lf 141300800765985) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912724033677) (lf 76970511728652) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372022478413690945710) (lf 9003056027753991962650) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178861)) (node (node (lf 3288670225) (lf 1157555956453589018) (lf 3288670225) (lf 3288670225)) (node (lf 64327403610181) (lf 4697931790) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554745) (lf 111055640870950) (lf 136905775554745) (lf 136905775554745)) (lf 9150666010240467468316)) (node (node (lf 67624193450035) (lf 1044942872669356065) (lf 67624193450035) (lf 67624193450035)) (node (lf 9224362949183415074970) (lf 1071946878649925652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 134148203790386) (lf 3187075) (lf 3187075)) (lf 9298239971626505338924))) (node (node (node (lf 102815008792731) (lf 9371873840927309676616) (lf 102815008792731) (lf 102815008792731)) (node (lf 179226167328839) (lf 90162503909384) (lf 179226167328839) (lf 179226167328839)) (node (lf 9150666052579048063176) (lf 882790193923670042) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)) (node (node (lf 1044936280432255140) (lf 141296639754252) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 61028197523471) (lf 76969169731596) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332435) (lf 1098968476816818212) (lf 8255332435) (lf 8255332435)) (lf 3539313)) (node (node (lf 63225878470707) (lf 1157562554194542628) (lf 63225878470707) (lf 63225878470707)) (node (lf 1098999269854716114) (lf 115454224252942) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 1126034055449444390) (lf 69827243499579) (lf 69827243499579)) (lf 8043618178033072422952)) (node (node (lf 8389107771) (lf 1157559258209747018) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 107756703268884) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 1108013059601662002) (lf 3211535) (lf 3211535)) (lf 8855337970971087274030)))) (node (node (node (node (lf 112711552966797) (lf 8855337974269622157364) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341879) (lf 1157562559697469558) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 945863679390810132) (lf 17114587295) (lf 17114587295)) (node (lf 3522847) (lf 1126015363751493702) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613844549646) (lf 9372026965513663807564) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 58829174317131) (lf 107756703334408) (lf 58829174317131) (lf 58829174317131)) (node (lf 137454927306954) (lf 909811792090644506) (lf 137454927306954) (lf 137454927306954)) (lf 3375445)) (node (node (lf 103915460010125) (lf 141303753916430) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 107756703088654) (lf 14027448521) (lf 14027448521)) (node (lf 1117027413064843444) (lf 7748515306650433257508) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 3473789)) (node (node (lf 1098981675520925860) (lf 17247551530) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901717) (lf 1107996566926999566) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 135247849635882) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9371927866530652176424))) (node (node (node (lf 114361021759633) (lf 9371864823832450269238) (lf 114361021759633) (lf 114361021759633)) (node (lf 1548473) (lf 115454223958024) (lf 1548473) (lf 1548473)) (node (lf 23757471850) (lf 1098989367538040852) (lf 23757471850) (lf 23757471850)) (lf 3244331)) (node (node (lf 160532187676709) (lf 8855419057754612645974) (lf 160532187676709) (lf 160532187676709)) (node (lf 51132458688581) (lf 1126010965704917000) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826572574799) (lf 1071941381092065306) (lf 69826572574799) (lf 69826572574799)) (lf 3514795)) (node (node (lf 91277957943850287122137102) (lf 141297579278362) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512453668972429395) (lf 90162503909390) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1144050661371592886) (lf 9076897052742051069988) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9371765728147973521432)) (node (node (lf 8120639541) (lf 115459526115378) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139083) (lf 1044919782924828692) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 107756837699634) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9298059827641410191404))) (node (node (node (lf 1761439) (lf 8855401027962940342330) (lf 1761439) (lf 1761439)) (node (lf 125907840344261) (lf 137447140917256) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 738675004102967322) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 22542605918217) (lf 141300398063624) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769868) (lf 1107962482066096140) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584161841) (lf 9076870025646728658970) (lf 7584161841) (lf 7584161841)) (lf 3342701)) (node (node (lf 11879686313) (lf 90168610930724) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 107756703268878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302006923448) (lf 134148203626534) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8855419026968287068190)) (node (node (lf 67623924949019) (lf 1157560357318737988) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 2818883604) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 1044946171204288562) (lf 3350935) (lf 3350935)) (lf 6863008546213539004462))) (node (node (node (lf 102265185861787) (lf 9371927884122838220872) (lf 102265185861787) (lf 102265185861787)) (node (lf 57729259987013) (lf 90164651393032) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579047833768) (lf 1071941381091803162) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211591)) (node (node (lf 1044936280432255140) (lf 90170758299662) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1071978771065200842) (lf 882782497342373900) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 68727597867123) (lf 882795691481841700) (lf 68727597867123) (lf 68727597867123)) (lf 3211639)) (node (node (lf 1482805) (lf 8657453094) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 135247849472014) (lf 65426915254355) (lf 65426915254355)) (node (lf 114248065300118170422165562) (lf 111055640870954) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 9371783751342576058408)) (node (node (lf 12685107381) (lf 1157555960211685458) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 127550328487956) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 1126030756914511922) (lf 3440913) (lf 3440913)) (lf 9371864819434403758126))))) (node (node (node (node (node (lf 40134926082057) (lf 9371873826633658515502) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058205) (lf 1157560358258262098) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 107756703334420) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 1098986069003124804) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 9372062992111659581512) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135754527527676485861384) (lf 4697931784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 876619) (lf 882790193923702810) (lf 876619) (lf 876619)) (lf 3539273)) (node (node (lf 1342130966965354539) (lf 17247387662) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130856783569098) (lf 1107962482066341900) (lf 130856783569098) (lf 130856783569098)) (node (lf 66528305913909) (lf 1125990074983727140) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)) (node (node (lf 64325524299813) (lf 141302814277670) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 1044942872669356046) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578791643) (lf 135247849472042) (lf 140204578791643) (lf 140204578791643)) (lf 9298059825442386935848))) (node (node (node (lf 43433863553039) (lf 8855392017465150701620) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 1044912086343319560) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 1126007667169984532) (lf 1827033) (lf 1827033)) (node (lf 3309861) (lf 9224480033421971603530) (lf 3309861) (lf 3309861))) (node (node (lf 270365) (lf 8855401038958056620110) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 130849266089992) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389533773) (lf 1107970178647736346) (lf 8389533773) (lf 8389533773)) (lf 3539285)) (node (node (lf 846773498580074636) (lf 17247322132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399313) (lf 130849265844238) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 909817289648947236) (lf 69827109511223) (lf 69827109511223)) (lf 3408255)) (node (node (lf 65424633258023) (lf 141303216980010) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 1126015363751493646) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 1107996566926999594) (lf 2089087) (lf 2089087)) (lf 9372080988917983051816))) (node (node (node (lf 417819) (lf 9372026953419035902006) (lf 417819) (lf 417819)) (node (lf 2105529) (lf 2550300680) (lf 2105529) (lf 2105529)) (node (lf 16443580645) (lf 1098993765584617492) (lf 16443580645) (lf 16443580645)) (lf 3277107)) (node (node (lf 125906229502117) (lf 9298276025712291807322) (lf 125906229502117) (lf 125906229502117)) (node (lf 6241755205) (lf 76969169502220) (lf 6241755205) (lf 6241755205)) (node (lf 13503521126143666798638) (lf 9224281848650087874586) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3260771)) (node (node (lf 130854635831471) (lf 1157532866709061658) (lf 130854635831471) (lf 130854635831471)) (node (lf 14631485651) (lf 1044925280483049486) (lf 14631485651) (lf 14631485651)) (node (lf 66528440295481) (lf 4697964582) (lf 66528440295481) (lf 66528440295481)) (lf 9371765730346996776988)) (node (node (lf 16711622839) (lf 141303216980018) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 90162503909396) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 1098986069003108402) (lf 1056893) (lf 1056893)) (lf 7896134299634698403884))) (node (node (node (lf 118759605141657) (lf 9298276008120105762874) (lf 118759605141657) (lf 118759605141657)) (node (lf 125358554284229) (lf 84667093172232) (lf 125358554284229) (lf 125358554284229)) (node (lf 1621361844068098120) (lf 8560027925209495666714) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3473729)) (node (node (lf 57727649128485) (lf 141303216979976) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523139599) (lf 693631311784656908) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986913395) (lf 90163309232164) (lf 7986913395) (lf 7986913395)) (lf 3342703)) (node (node (lf 32439284441139) (lf 1157536165915082788) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785989) (lf 130849266024462) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 1071964470836232230) (lf 69827377979483) (lf 69827377979483)) (lf 9150368779262130241576)) (node (node (lf 1126004373065261210) (lf 141303216980038) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853205) (lf 115454224154644) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1044950569250865202) (lf 3547567) (lf 3547567)) (lf 7600896323561772761134)))) (node (node (node (node (lf 24740957921293) (lf 9150666020136072118318) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091037) (lf 1157560359734657128) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 127550328553492) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 9076743947946906239044) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 9298086866831360507980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118761216090308) (lf 111055640805384) (lf 118761216090308) (lf 118761216090308)) (node (lf 7449960491) (lf 1044919782924959770) (lf 7449960491) (lf 7449960491)) (lf 3260747)) (node (node (lf 24741897609229) (lf 141300800765966) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 8560235083095773691916) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272185396) (lf 945846087204618276) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3219847)) (node (node (lf 93091568025198314593222676) (lf 141303753916454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967038163) (lf 115454224416782) (lf 14967038163) (lf 14967038163)) (node (lf 1144052860663316666) (lf 945863679390810154) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9298077839840896450600))) (node (node (node (lf 1187857) (lf 9372026952319524274228) (lf 1187857) (lf 1187857)) (node (lf 516153) (lf 90162369511432) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 130849266253844) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 9224480037820018114642) (lf 3227943) (lf 3227943))) (node (node (lf 1319069) (lf 9150666037728258162766) (lf 1319069) (lf 1319069)) (node (lf 119860593524939) (lf 1098986069003108360) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639378441600843852) (lf 8560172040397571784730) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3539291)) (node (node (lf 34637770743847) (lf 115459526115348) (lf 34637770743847) (lf 34637770743847)) (node (lf 5839167571) (lf 738675003700232206) (lf 5839167571) (lf 5839167571)) (node (lf 65428660084791) (lf 1125990074983956516) (lf 65428660084791) (lf 65428660084791)) (lf 9371765723749927010320)) (node (node (lf 16577454263) (lf 141304022384682) (lf 16577454263) (lf 16577454263)) (node (lf 1794139) (lf 84664945688596) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 1126015363751493674) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 9371729710346070769708))) (node (node (node (lf 1946361877) (lf 8855337977568157040698) (lf 1946361877) (lf 1946361877)) (node (lf 1613893) (lf 4697784328) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1099005860212703252) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 30239724216359) (lf 9372081028500401651824) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793849541) (lf 76968632680460) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 9076743924857162055706) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 3288719377) (lf 1157552657918656538) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 1125990074983677966) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 130849266024486) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371864809538799108124)) (node (node (lf 16711622825) (lf 141300398080068) (lf 16711622825) (lf 16711622825)) (node (lf 138003407790235) (lf 90164651393044) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105597) (lf 115454224416818) (lf 2105597) (lf 2105597)) (lf 8855392013067104190508))) (node (node (node (lf 3959676955) (lf 9298077857433082495048) (lf 3959676955) (lf 3959676955)) (node (lf 1468220762757857351) (lf 1098962979258581000) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 128108608430249) (lf 9224110711864247484442) (lf 128108608430249) (lf 128108608430249)) (lf 3178821)) (node (node (lf 128104984289445) (lf 141296639574028) (lf 128104984289445) (lf 128104984289445)) (node (lf 52232104534031) (lf 7748371178268217606156) (lf 52232104534031) (lf 52232104534031)) (node (lf 8255365235) (lf 945846087204519972) (lf 8255365235) (lf 8255365235)) (lf 3457393)) (node (node (lf 63225878454323) (lf 1157559255659610148) (lf 63225878454323) (lf 63225878454323)) (node (lf 134705007206597) (lf 107756703334414) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727731871803) (lf 1108013059601661990) (lf 68727731871803) (lf 68727731871803)) (lf 9150404808059149271080)) (node (node (lf 4094124085) (lf 1157540566511796298) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 135247849373716) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 1126015363751493682) (lf 3244301) (lf 3244301)) (lf 9297996778346138517550)))) (node (node (node (node (lf 1207006484530167821) (lf 9372080992216517935150) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8523341883) (lf 1157562559160598638) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 137447141163028) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9224471022924181962820) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 9371927886321861476428) (lf 1302559) (lf 1302559)) (node (lf 1044953874766045380) (lf 134148203560968) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16846282987) (lf 1125984577425588250) (lf 16846282987) (lf 16846282987)) (lf 3539279)) (node (node (lf 3020251149) (lf 141302814277646) (lf 3020251149) (lf 3020251149)) (node (lf 5436416017) (lf 2550300686) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982748884) (lf 1107975676205875236) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3391869)) (node (node (lf 134153036562613) (lf 8657453098) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401685) (lf 945866977925742606) (lf 5973401685) (lf 5973401685)) (node (lf 8389615733) (lf 1126007667169984554) (lf 8389615733) (lf 8389615733)) (lf 8855401018067335692328))) (node (node (node (lf 82209907429036952849072136) (lf 8855337975369133785142) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564849) (lf 107756703039496) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 945866977925742612) (lf 2105553) (lf 2105553)) (lf 3522857)) (node (node (lf 29140078370853) (lf 9372081009808703979598) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 135247849635848) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 909811792090808346) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 61026049810447) (lf 141303753916436) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026216531) (lf 945840589646282766) (lf 63228026216531) (lf 63228026216531)) (node (lf 13798732086116386258998) (lf 8781596025174830497828) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 9372080975723843518480)) (node (node (lf 3825655833) (lf 111055640870945) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 84667093172244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889967) (lf 1126030756914511914) (lf 140204578889967) (lf 140204578889967)) (lf 7527172396562072010796))) (node (node (node (lf 29139004497941) (lf 8855364999165921312826) (lf 29139004497941) (lf 29139004497941)) (node (lf 178126521434181) (lf 130849265844232) (lf 178126521434181) (lf 178126521434181)) (node (lf 16577798375) (lf 1126034055449444372) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 161631833538599) (lf 141296639508488) (lf 161631833538599) (lf 161631833538599)) (node (lf 121509793800333) (lf 909804095509004300) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 9076843004048964386842) (lf 1974385) (lf 1974385)) (lf 3195245)) (node (node (lf 7583703081) (lf 1157562553523453978) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 115454224154638) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456473) (lf 115454224252966) (lf 136905775456473) (lf 136905775456473)) (lf 9372026939125384740892)) (node (node (lf 67624193450027) (lf 1157552660737228868) (lf 67624193450027) (lf 67624193450027)) (node (lf 9224371956382669815962) (lf 1098968476816801812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 135247849635890) (lf 3219847) (lf 3219847)) (lf 9372026947921477763116))) (node (node (node (lf 120407194837147) (lf 8855401035659521736776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1646665) (lf 90162772344840) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 84667093270554) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293509)) (node (node (lf 127555161366692) (lf 1157552656979132428) (lf 127555161366692) (lf 127555161366692)) (node (lf 100949364644900102929465358) (lf 909804095509184524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 1107975676205776932) (lf 8255332403) (lf 8255332403)) (lf 3178869)) (node (node (lf 7717969971) (lf 10804871206) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269854716100) (lf 127550328553486) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 67627683373115) (lf 1126035154961088550) (lf 67627683373115) (lf 67627683373115)) (lf 8855274917277769089064)) (node (node (lf 8389107765) (lf 1157560357721391178) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 4697964564) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1126027458379579442) (lf 3244303) (lf 3244303)) (lf 9150485876150976970798)))) (node (node (node (node (lf 94568470151309) (lf 8855355988668131672116) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228243487) (lf 76967156219912) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 1044942872669356052) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178789) (lf 1126035154961088582) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 9298276018015710412876) (lf 14966579355) (lf 14966579355)) (node (lf 1486246156383649867) (lf 4698030088) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8389533803) (lf 945840589646479386) (lf 8389533803) (lf 8389533803)) (lf 3391829)) (node (node (lf 103365905588388) (lf 141304022384654) (lf 103365905588388) (lf 103365905588388)) (node (lf 16174948559) (lf 4697784334) (lf 16174948559) (lf 16174948559)) (node (lf 1135041811574325428) (lf 8560172045895129923620) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 3506557)) (node (node (lf 1499191) (lf 111059332055082) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1044950569250865166) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245789) (lf 137447141326890) (lf 139105067245789) (lf 139105067245789)) (lf 9298239969427482083368))) (node (node (node (lf 936845490254913676) (lf 7896134305132256542774) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1548465) (lf 127550328258568) (lf 1548465) (lf 1548465)) (node (lf 1892581) (lf 1107996566926999572) (lf 1892581) (lf 1892581)) (lf 3260715)) (node (node (lf 1315079681447624741) (lf 9150666042126304673878) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5167996997) (lf 1099009158747635720) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574767) (lf 1098962979258941466) (lf 69826572574767) (lf 69826572574767)) (lf 3539297)) (node (node (lf 12752126127) (lf 84665751052314) (lf 12752126127) (lf 12752126127)) (node (lf 120410953392339) (lf 90163309215758) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117028512710705334) (lf 9224471005331995918372) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9371864807339775852568)) (node (node (lf 8120639513) (lf 141301337702450) (lf 8120639513) (lf 8120639513)) (node (lf 122610245066955) (lf 1071941381091704852) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 909834881834975282) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 9371846803936382615596))) (node (node (node (lf 1761463) (lf 8855419042361449857082) (lf 1761463) (lf 1761463)) (node (lf 125908377215173) (lf 84664945688584) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 738675004639838234) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 57727112241189) (lf 17247551496) (lf 57727112241189) (lf 57727112241189)) (node (lf 990904631520952460) (lf 1125976880844013580) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 111225898279995991730552880) (lf 9224443978236673507354) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211631)) (node (node (lf 11879686289) (lf 141298250432548) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 4697964558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854496202495295672) (lf 135247849472038) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9150666011339979096094)) (node (node (lf 67623924883483) (lf 1157562556342026308) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369941) (lf 3355754516) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 1071967769371164722) (lf 3416479) (lf 3416479)) (lf 7600878309163263246382))) (node (node (node (lf 119857371906203) (lf 9150666034429723279432) (lf 119857371906203) (lf 119857371906203)) (node (lf 40136939708425) (lf 945846087204503560) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052578913616040) (lf 1098962979258679322) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227975)) (node (node (lf 32438747504683) (lf 17247289358) (lf 32438747504683) (lf 32438747504683)) (node (lf 122059751022794) (lf 76970511974412) (lf 122059751022794) (lf 122059751022794)) (node (lf 66528306159669) (lf 909817289648717860) (lf 66528306159669) (lf 66528306159669)) (lf 3252619)) (node (node (lf 29140480991253) (lf 17247387686) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470535) (lf 137447141163022) (lf 52232641470535) (lf 52232641470535)) (node (lf 114248139087094465260372026) (lf 115454224252970) (lf 114248139087094465260372026) (lf 114248139087094465260372026)) (lf 7527172394363048755240)) (node (node (lf 12685107373) (lf 1098993765584617505) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 130849266024468) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 1108019656671526962) (lf 3457297) (lf 3457297)) (lf 7896134300734210031662))))))
set_option maxRecDepth 524288 in
private def p27306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c2ef8f288f63092412181230eb11dc6124824701f51d662e685d3113a173c451874789521f1239fc1b1034e006239ec9fb0e5f012c4e24709938a010c49946ef809627ea343c43d1d1e0a7a342c2551e2a02e223fc5e30ddd11f6033873e850f0924121811e82af11fc21f847c81db237c46e827d11c900662e985cf0b9a212c42387b10b9a174c42385cf10963cb42e685d110923c3439e81bf01521d6441d839f0ba6211c3a3801900361cbc0ac8f371e5500663a385cd0ba221242e7884b0032141440c8f0d0e7a06fc2e988470eb220ec22f839f062a10dc218824904860b84093824f016a030414387710d0e055c07686378bce18da00cc5cd0ba22124786873d037e174c42387591076117c1cf83150b9e212c2e18437086215442538709107a178c3428747050e006412782e08e8f1734786873d0eb220ec0018f1f0e5d028e060811e803300342e685d3108e174442487591076117c1cf83150b8606fc2a887050bc2028c05485fd0e8e006439781590071028e00685cd0ba6211c2e888490eb220ec22f839f0b9e212c05184a70e5e006c41e47b189521ec2790c26711e6113450647598b9a174c42385cf10961d6479648438ba2173c22685168eb310dc21a8843051d028e2e785cd109607ec1f285d3108e0c640ac80ab0ba221242e1824b0aa21c0c38285df0bc218442fe86b7011e00d421180690132028c3ac48438b9a174c42385cf109612a43d88f210ba221242e184350862092c1238243049e096c4218503073a0f7c79c845d0aa21c0c2ef869f06c2019c39e80591e4d3ce621b843505293cde2fe85e11e6b18240324f218b9a174442484350496091c0df8f209e57003400d872f01563caa799c2731e63095c797ce730cf53cb6253883c9e570c6401c4f298c0e018a793c747003a0252792c7190e2d3c8e72481069e43019c39e4f1f886e092c124801b007d3c7612c8f1b8cf23c6631480bc9e2f3b1406a4f158c4e19de35886768e371c1c38d460d8bce1832789ca1b1352076c4e44f1184aa3c3e21e866f09a71c3436044d189a6110c2684f0d886a092c12380669e1727b41758a169e1311642654f078ba2173422c85389d0b0b047424f0581a6002431585e98e1a17a2781c5cf0b9a162c75ac3cd124518d631a8eb504e53c061248eff847604fa77ec18901793bee49a804513f93bc621585cd1de1028e11d842b01453bb677684229df3108c2da87230d650dd61d483749de70c742078ef71de610e415283a904d113962e984e49def0f9c1f482688cc7198c1184e47887a391c0824ef589b2131a779c31d05fd3bc617f830509321332777c49d08891afe2f386be9dcb1784382408b9dca022a776c6b51dd71c6434f46bb8bca1aec2114ee9884e0bfa391c7250e4525d60ee8d7891e7112413348f191e623c4126497392e625d4126464d8e0e1932773c45105b13b9630982310bca19a24cac999132a09324bbc97712f20932740c29f1d02041a74ec43d1d3a034a771c02d0bee19fa770ce3f0d153b7e22c84449dbb00b431785f78dfe17da76dc5b708b2150232ac7250ca93b6624b84448b6b17142da46f18e321842333c5cb09be08c437786f10ccd3b5e2e385cb09613b5637f87108d5b108c35687250d653b4e22784448d2b1ba439286949da318e436ac70d0da93b3e74082a08bab175436a84ae9d63174c2e785cd116e12fc45847fb8b9e1eb43fd4779826604ec480477789d210f23b9c5d30ba21de43b9845f0eed395e75882708d031ac434045d98d8a176472b4ecd82520422765c13102113b2623282729d8f034c05d8ec59d2a18aa45fc4870545190e2e985d1117d17762ee86429d87190c12a85dd0cf13b0624a8ebf85463a040844ebd9cf609c275dc0d71d73177431a4eb78c6a09d475ac5dd0d0517d638785f49d4b0bb47524eb38ba6174423a847704ee036413880d31d631a04358863291d70a0c47548458ba617442318465108922fe2318465117d3a962438e879d0e10f2346c6ff0d1925364a6804b1d493abe241843c8c5317743144ead85a209a24a6c94d008224c2755c1111d5302f4753ce950c7138ee2478e3a9d4b01244a2469b8d621a6a751c43d0d8e1a6637186989d4304cc0824e9f887a3a76316870f0d853a6e06f80ba9d3304ec06b4e6b942a0bac4f5492b8ba21734735492392462514020892a9d2f0dac28b4e958e1a187a733ce6712a93a4e2438e918bb60a82747ce450d19191e37186469d1b115c50a4e8b8a622052744c52911693a1e3648e6d8d220a8a3d6c5d30b9e39b43d64e8585423a0e73a82549d031904348c6b10d21176e348843d0bb61b2273fc2eb054639f613a8e7b9cb21a2a73cc2bf1cef0a8412c8e758d1239ce386866e9ce303640694e6f833e035a736c5d30b9e12ac25688109cd70e4429c4e6989e626ea3d6c7ad094e1eaa733c0411269175e31d85d70c5a034a732c087002d398e15f82589cc3044405e4e5f89ce10f272ec43d04ea396e3618e598e1e19f272bc63d020d395621e8e470211394e37f863c9ca3390c0844e4f8bb23936362843c9c97175c31680d69c7738ec724c43d1c8f18f4722c6ff0d89390e06b8e418c7638fe387862c9c7b38f427c84eb139138f650184ed137d38ee09981089247010c02389229c730c540ab846309bd38de21b84350519) (q (ReplayFast.packedGroup 6 0x1a7e3d584bd0f5118d62e687cd086e0a6421882dd0ba61f043e487a9097e18d2337c43708561804181465184fa095231ac2c511f1187676781088c273b3c08344c389861304000461192aa077c50b460b80b2268c02289268c1310f472d82708c0f00bc2e985cf111612f43e084a9111d180621b842b05fe17f22ffc7f310ea12fc43845fd8ba61734124823b027e134228ac5150889179634886e48bbf1f8c74588088527069c0ed80d71c82040a148c29108660a4a107c20f0b450c8619083e9087115462e584de812b02bc04a446f874a105418e8438873b026c1db86af0c390c3e0df83a108461824031424b941604cc4c341dd8c6a03520dec3cb0725024600085cf0b9a174446881bd1112117c21b842b03ba245c4f2809113e20bfc17688b683bb17342e784370492092c01e8737037a10ac11d81dd060a051c2e785cd116e000440b84c1073902462e685cf086e0924125803d0e6e00042e888d1037a222422f891711ca0244076803108a2099416888f683bb174c2e8830f02ad06f62e98437086a06f40ee829508aa3c0477841bd8b9a173c0aa8737116e06f4780839d8b9e173445b85d3102e13440138918852f1bcc35e8600837b173c2e680011e0206f20eec43708560c120dec4c1102d06764b581111349049e22380fd88ae1112048c0010b9e173421b84350492091c07e82950f4e182c4444065822225aa02cc44d08dd015e38f803f8d7a184a01cc039007e07740ef8998807f26bc0ec89cc807324f44ab81db1289004600085d10b9a21a4230877c801f11342224007930e283c0d389c48003174c2e684310496090c01c8001012a1d5a001c66f04b1000600080390ba617341248247048608ec09387d7000623c408888f4800717342e980390486092400081270fae045c08c89588003174c2e680010bbe016445d8611000601942e685d30496091c21a80670e82015c4178437049200e401f87351106001c0de80c1001e1f5a001c5cd0ba610dc124824b007200fc39a85cf119e0f940538431012200443d882e104b6220c2e685d3086e09241258039007e1cd421a824700ce236c001874080b317342e984370492092c01c803f0e6a1a7c30885cf119e0f9405385d1119a10c4281839d00b202441b08011049e0b843d840598ba6173421a824b048e01640ce41bd8b9a174c21b8249049600e401f8735086a091c46b8003033b019c3a040658b9a174c21b8249049600e401f87350002177c30885cf119e07ec1f280a700ca096c0178011011e01a44914065886e10d414740018b9e17342e988cf014e00e42e888cd0b8610dc21a8431049609243038703037a20bc7868741074206fc032806300b200fc45d87350002000c3d08883033a03043eb85e5052e15441bb45e584b612b4017419d8b8609241238243033a03f42a8c4fb08ba15420dec5cd0ba2174c4668607037a3c343a041bd837a029c1d0805700c5178e1238243032d17862e885cd0a7511be2e885cf1d2d0f8e1b9851a807300e40aac4370496092401e414f8ba6173421b8ef109a100e601c85cd0ba61cd478687410492091c0a788830006055407d830f8ba61744124824708aa11d422580f282ab236446f85d30b9a10dc215830511ce0bd4459414f8ba600e421a8437051e1dc4237824904760c3c0a7813f1de1053e2e685d30e6a17444668f0d0e820e84054800d0b9e233c2e188b31e02204c2688027029e2464484803505e60bac2ff890f0bc60b4435c802f07c6108a01cc5cd0ba61cd47868741015200343d0800102aa17942f085fd061e00e22f2c0010b9a17442e988cd037e0e840548f348bb302a438585e50bb10c4e2f286a4861f17342e984370492092c01e8735086a10ac1878317062622cc441802f05fe0b4414745e78bce194238bc1371319193e392864e8c17118c305460393ca27c41758a0a812307ec04840ed8c0603b44e7828313ad192e2e985cd0c96117c38b464b8ba6173432588828c13182438386b68e37178c2ff46af8bce1aba30bc7250c2d1a8638d86a08dfb1c3c37e4733889e1462301c0ed050a180a38bc4650f411c2622780ca8ccb277415f89f68c9711843c4460b800a2392301c27f13c9001e2e985d102ae173446687410f42220c232800711c91766305806288fb092412380f2831f096478a80ba80ef179c301402f805e0a1c3ac402f8b9a173c45185d3113a1d1c03b85cd005e1e442e888a10b9e228c2e9889d0492091c11d80c7031e055c23b827708aa115c0a081b10ffa0064067849f131a263c4bf8981098213cc294826d043f396c21e418f8ba2173445085d3113a00bc3c884610e11063621e81d10bb101de2e885cd1142174c44e802f0f2211842e788a31046032c282844f08962832017c7b10b9a174445085cf114610dc1258249005e141441180c1007a008a017c5cd086e092c124802f007a1cca017c7b1005e01dc060802280ef173421a824b048e208c23e85d10b9a22840de85cf114607dc2e9889d02b202ac05a85c30862092c12183a1031e015c3a780931032177c3258717031a01dc11886650bc21c143e240778b9a173c45185c3043e1d6c03a807710aa225c0ea83dd0b39087e2e6821f1e021ff240cc5d10b9a22840de85c30e061f162a8845d0ee1063e2e885cd11420e840de85cf114607dc05580b5031e) (ReplayFast.packedGroup 6 0x76c152405d8a4211740a3845b0c02078c38987650072092c1e5805d01051d960de845d0a42116c300871303c608ec12381b1049204fc2e880111e720c343b587730ffe149c3b2846310a11ffe4d7813113211fa626c89e68fbf11843c347a78a8a14d21bdc5d306f61e9c232846110e11e9e2e985d1115e118c439467d837a20cc0a384431e0617442e6845b13ca282c50889f10972159c151868b0e1e19f431682751d320de40cf853c8f071154746478181ca035239ec1b10e791d9e1e582b48e7b1f7c2e885cd100e149c4014729808624d2389c14708861c162e785cd0792162a380c6e30e011abe37187128c87012c4e545fd879e248a2d8c9e505ea282a1bfc7a7115906963578a14828f069411d824908b2051c22b8f390ee216c40d284570ee23ce40de845906fe04ec77d45b18e7a0c362e8830c86ff08ec1248147085610dc18285d30ba226344c3883b0bfe192c1bd84bf0fd10dee2e985d10f0106960de85d10b9a170c21b843508560924123823b072606c42fe845b060a051c22e87170bbe27ac4c789cb140e285417a87ff0fbe201c401837b06fe06840d287670a9e158438285b10e0e1ca22fec23b048e06c421a842b072606f422185cf0b9a092409f86010bfa078c2c686430f2221243c181310bbe0a940ed89ca8f071e0c4d641e38886173c2e68243047607940f18855879e162a427c0d91d391e464f6879114392126424898e8c871154321484b809625fa321cf390ee2190a3e3c5d30b9e229c45584a90f8d190e21a842b0726190c39e483b93020bd44c64833907620cc4f347678b9e06f44d68131100a1734403848f143a13d42b484df9c923b2a186c30d09be1d9c22f87628d4b174c2e786a48e2f1c5c098813b134d1c5e38b8978909326041c189848f07268c1c1899c8c8717443218782908f26940988986908b09d472c863a907f0444083483d8b2e024241dc2f105ea278241cc59713d120de15f8e92906b0bb43d0479187062822357c9e7070627f2321c5d10d5e190c3c8483385da27ca3c1c6af10f211843c14831817a134e21e84d30c3d1e762e885cd00022324230879c905f174c2e78001118a15a442f482389061b1a40cc2bf13ad205e13a84c71027202433f480d89d2122c2cb8eaf0afa3b54362471f8e1e1c7a2ffc5d30b9a17fa405c7d70cfd202637f86e08fcb122c27785a90fc91ff671f86708fef3c3c12c47f384ee03640ab47e988ca22ba3f2c57f0e23393c38847778d8a1dda3f1c9b50096278a186c5d30ba20c3205fc0df017d1f8633f87dd891616a43ebc6ff0dc213223d8c8b5100612fc45747a7907e149c45446af8ba61aba3d2c48f1ca91e5e4f886031d811de602589c68edb0b8c09484d0837b110c0de8f03122a012c48341bd837a24023b2c64b0ba617443a785690ee6218c232884e8e9f174c2e885cf0e9d1bbe34082748d5f1e5c32188768c9717442e680010c961e94231888689bf118423187f6861b203c3b284650fe9092e1e58346837b1de43b6830d048608ec0f282490282246448f81bd08ae092c2e985cd086e10ac26f86af0fe21fac25e83050fcd1abe2e985cf0f6215a426c881089bf1db43b089188497173c2e689c50496076c3f887ef0ace1fa41e586ee837b1de43b6830d048608ec0f282490282247c48c824703621d840de89cb03b60a9426f41bd886a10ac2d485df037a1aba3b0c13311fd16ae27a8a06861b1db418682490476050422e824303ce174c2e88247007216ac3f687eb08c203ec3b045ab8eda16aa3cfc4c30ba6173442b84bf10b10c36121823b03ce1db42e985d10b9a09240a0830d08ae2844505894f0496261c4f2849303be04243eb87f10fd618ec0cf84bd0e1e14f433e87568edf1b0c72f430d849208ec3b681410486079c3bc829900721dbc18682a50b5716ac3cf469580020244253802e854b174c2e785cd0fe21fbc3f585670fd20a9425387e48b5704cc733430d8476091c0d885cd09be1e9c186898d0b52130c42c44df8ba617442e687e70fe21fb43f587dd0a4e12f450a430d8476091c0d885d30b861e9c099812b138e069c00c8833106216ac18684df0d2a0bda3b6c76d12011b1e363843c8ed7174c2e8876b108a20dc23088388faf28444a7849303be39423e2c9cd009628223cfc93b008e25fa3b7c957008e27323b6c45908aa245c3cf89088ed7174c2e8876d0ede117c3b5479f91fe247448f85d30ba2091c121823b03ca241c0d881a703b620cc41a801908c2117c29281dc8f2b3a7c06a479389b2269239fc9ad049208ec123824312ee1cfc4ca4779921e180421b842b0f3e115c17e87788f031e4c3ca845f0f011e962e885cd0c961e923bcc249047605042e98919122e23fc484877905d61364400479f8c021e7a2efc5d10b9a177c3e285270a4a1f823e2c5cd0ba2177c00c852910151b7e38786de8f8316a43d8c4d900011eae17182a28f4f2854099898e8f433adc06b479f849208ec48f866f123224740a285a90f3e1de447f479f8b9a201c3ccc2eb12111e4622f87988efb2864503805913b91d6e74f80d68d971b2c21e47598d8610f23abc37904e91d3e465879f08ca22023a3c4ef09ee272a3a0c5750ade024239bc5730ada024239ac2bf128d1c7e33e82708e07125474046af8b9a0244406856f0fe11a9640084a91009))) (q (q (ReplayFast.packedGroup 6 0x35a4aac2c30576253c06b80d5025e038c316494f8352068c31649498096251e0228ad0928b033c29b493d843e09ca0dcc455092e044449d87591c9a200c72c86fd1ca61ae474a8049020e041476b8129127a0b8c0dc84d4927b24cc13a8d629277115424b8906926b0d241344933857e1a1a493cf0f10e506e62d385370a6606e41098561017a02e40f78167029a07844bd892692571124479826507460fb421c49278cae198a491cea702092476058859d1e4a1baa48ac04b1aa1243e0c080bc920f112422248f99cea0a7a47bc3290ac2036c07348f581ca3a72478ce4d0262394c08248e584fa09ca46fc0451759237615f88db84b20ccc150463d8c7a23661d782a091af04c408246f98df216ca468c28304e518f608384b503a218f2467c045182123360228bbe9177036406448b78a8a143a45ac2ed1cfa0a7a459c2e30d0d22b622880cc86470c8c01e48ab808a2ef2454c2d704d1228e018801491430444392489d808a2f5244bc27f04e5221e17185370b4e1352403c04b0f5701145e5472581d202e2195c2bf04b20cac15047198be21902267c105053e12cc09484ce8e1f3a9c05c470d857e3a0c14f46cd8ce61ae425a45358a8a1d6437e853481cf1b340734707808a2eba0ffc1ff02451bfe26e810d09651be635d872a8def165426b84ae8d9b1b6421e86910096354c36686f7053d1b366a9843d0d221d6472c82bf1aa2114436686f785da2d42371c45104d11b661c1804b1aa5039e073861e8d9f0bb41398e7b053d1b3613686c9853e09dc362c2b704c91af6162829e81cf012c2b081110d7a39344018e530d723a5408281071dae01246ac897b106208640d981ef03c2195444480e701711af6088804b0eb2200c72c86fd1d2a356435e853501723b246a946c389aa0ebc3d546bd8706354a211c2ed04e90e7623f8422814b02941ce408b814e022a187c0a9061d1ac625b88068cdb001c778465f800e3aca2a7c5c90a9d152e2e4854a811f029c047408d814e02322d9c5c50b6516be2e285ae8a9b17242a64035815600d2031c0a900c516762e3859c8cbb19b432e46158cda185230dc6bd0c35192632f86488be7197c2f945ed8cbe17b22f8c6b10be117ae35885ea8d531c1c35446578e32195a026c72500991b0637186f88d731bfc36c45ef8dfe17ba35bc70f0d9d1ad638686f68d671c34366443d8d9210f2211c6b9084519a635b84228ca71ad421146058d66108a118c6690461070632981c0809b181402646bf8ba6001c2e684ca8cd716a424584c88137029404d4037815600da04ec0a50139083e2e7820e829f001c0a740b389863ac201dc0b3007500f6059803c812702bc04944e38ba6138a270c5d309c1172e24a82a08163172c71c40678162019a2d2c5cf0b49157e2e8855e8b8317342e0455d8ba215722adc5d10ab516fe2e685be8b7b17342de45a38b9e168a2d0c5cf0b41178600385e08c7b16542c844cf89ae0b8c267462d8462108c35f866a8c3f012c67340db910e036c6f38d0f01be044442040db81b6187c0888e468c3f256c4ae843d0d8a1bfc31e81050212043408a875b0352068c44e40db912e044421e86c30d8a1b0438786ff0e1a18b431e861f020e036c067c0cf0171036e088812f025621d406a89c11386036c05e81ef113b0124330c23103c21954330489782622cfa444c6610461221e0d38883087a1b0c387862d0096035c0988b449107044421e86c50d821bfc386863d0c3e21de083816d017921d606f80d48dc30c1c3708e0309f238ba370c4f509ee37b2183c4f109e613bc6f74301887a39143704149860e10a41804143828608dc0a44873857e095242fc48d053d00662158437060a285448c8833003120e6223883890b3006426185de8c8b1ba4392864490af09c442ace590c41214615f89ce8b5713bc2d5484793ee0e0c4f7484189a602e2401c6c10879176e2ed82a3075e200c1a3437f891a3a1a00cc0190ba217341bf480790660bac487480386f239723ffc5db05461fbe1d783468fdb3cbc13947839cf60a8a3b9c4fd0a0220aa3b5c4f50ecb13dc4df40038cf61c34001473d9e6209c2389cf2f04a919f64f7804b137518462cb8a0c8c03001c49545fb8b9e173442a45f984fa094a2d8c0070ba2173429d8539061b067c1bc87a0854b197c2fd425f9dba035a0f1c6b10bf1051e13e867b1ce6094a02ec437086a097c1464007828e001c22e805c837b26744d2827d133501763b8805c803317442e681bd1d1200620dec5250a62210202ec05d000e051e0a384431e05001e0de80070e2e10ac21b8305049208ec09f81470886174c2e785cd048e090c0f281e30ece20cc403880510021f9c186856908ae1cf450e41e3848608ec0f281bd000e1c5c2158437060a092409f85d30ba2173401c87e70fd61fb43f885b1054a12f42938782800f092411d81bd027e174c2e6824708aa116426881e3130e211c4f2800703620b8c3d083790bbd0c3633e8986854b06f438b883b01ae18b4387863b054a27b417a8a16854b0c34121823b03ce0a9430881df05ea2522186c99d05ea269a152c717049208ec09f85d30b9e17343f787eb0fe2159425e8109134d0176124823b037a04fc02e81e30e2e0c3422e8f3883c7092411d81bd027e174c2e6845909a218044d6898f1396078c3898131143a) (ReplayFast.packedGroup 6 0x114604416182c2138a4a7c17d01951c06726843d0d1a1a0413546318e0218c2356cb6f04fe28d21dbc6ad076d2516176829e923b0e0c1394883850a21ca3f7c68d05411c0e0e480fa81e303c40c8870883530d6c731418b822e0052058c7ef035202c4726843d0eb2394c34688090d0238fc4418703123a04140c58914923b04dc5a1488399de04cc44180d6826b04d43494915853e12ac26346e78bba1b9a47ec2770369220e0d38d0e8fdf06a405881111c9a10f4729868d0d020414099813716ae2d54381c2eb05461b261d7834706f218f22d2c3490689080e2c9858b04061692135c2ed04d51916581839d80862b62135c6c904e106a60d48e4d0d1a09ac15f82a1075e10f433b839c835309ac0d480b11a521fbc499426b887a1a040d4826b0e06346c3228b408e071c0c21e86810352220c69586451691220e3ac86b71c7e10f434084971e06247421f84551106191447e891506d60d0c1a2826704d20e241c78320923b125c3ac86b71c7e10f4340800f120e220c3228915968e2454517828301ca11b248acb470a8a2d2a441c8831685236e689889d80862f52443c38f068d220e098895a90ef342c0218bce84d71c0c3ac843d0d02393434681a9016234dc68e8d2910ee29fc1418d3508aa09aa43bc2710fdf0bb45a2426b84ee125c71f844904ca343c15b81a7053e035c1358129110d1c0e0d4864c8cb70afc726843d0d1a19dc32cc2a1075e0e72326cce7099f010c5e3442186f209ca1cec34506920962052c3ff014906e61e683448353158408881a9057e393421e88030d1a1ae433b8e95054212d4259825504b202f405c83d903ee142448e41a98222148421081a9073a39344018e530d1a1ae474a8105026206e44018e950c990e76269842103520e746b1843d0d0219145a941a9899e06a2326c8f7146d133e7268e5310063a543ac8e3f0222041409888f7147e21d40d38a348353200c74a843d0d02133c0d4864585da3a9430dc1cf04e910860588420839f0de43f741b9822223dc224893b0c360adc15084b303720ebc26b8443068a096c1b1836b08f211d40e7855a8c371124134836b14ae3bf455f45b3892e14de22a8444873b0444224893b073a39343468345075e172c15b8268898b1b54401442190063a54088842111ee220c55144218222355c7268e5310ed0f065218efd14550e761b5839c87770eec1e08438876716442d282330b810e766b88efd17d50e061b3834486fb3a5447b436186d60d0a1a6ce4d087a1a3433b88da86970bac343431f863e138a195c68104e50bbe24b800e836b1364235410d808a301a070c4470889036e0f18640819f012c64d40b18162038406781b5113902c60588561019e036c070889d057e043415f83831a35039e13b825281c302c40888759087a393440186fd0d22394c35c8e95020a041c0e880e1054212d41d785950b1e169c4a280b1087a1a4472681111ca60414098867701b60cac30d40e1822202c47268e53020a04cc09880db019e0afc5c440b181b6033c0588cf319d20afc21e86910c8902c606d80cf022202c421e8e4d0d22394c35c810505de0afc48a40b18222262c07389891ace117415f834b01620414070880281630afc32086390cee1a4474a86d504b20954058829e86970afc08881070e06190431c86770d223a5436a825904aa02c615080b909660d2c1a6830b01620ecc1ce43138be619e2070c2131d2a39cc36a80bd0172095425981ef0376053418a866681b7033c2b082e701b614dc0708313036b10f4348829f05d606d2189c24f021903861c180e1036b10f4348829f03170bc45a1411589b21d6421e8e4d0dbe1a4472986b9098a0a8408484af0b4e0ebc0e885950b1d03861c1896312c20e041be813314fa1d647268e9d1c7e394c0708105022a255209ac5dd020904360998e4d1ca6041408a810d021210f434d804910061ad43ac86df1c7e0b0c25584ad098e04d4262829b0b8a0cf402580451d3a035c0f081b50a4e196c32c865506261934444818b084214341b04537913a036e194856102221d647268e590dfa394c35c8105020e04c4099812f0256253c06d804908ba2e44139827504ee0c2c174895d096612d42a881f50dd21c8c32a85b303c2069c29b495d88921b124a7c1111c9a394c082813302620e0c5c848f781ba02e206dc56101b51c9e10f863c8db304dc0824645853e0bc459e4135826a16b4262413d8c8a04f231ec2eb04e9133e6b588a1150d1306175826c85df0a7c26084b285cf012c0228bde8373044431e41a996b2228451840cf8ac212dc47b845505de06e40678759087a133c71f810d022a0b9c3ac8e5903522d0c5a08897145d06a67268e53026206a476542e78d220e0c1be83811a36258c4b082bf12662d0c15082e702620ec44a780d6899f033c24b843d1c9a1a4472986b9020a133c09882bf1681033e24b81110eb210f472688030d22394c35c8e95020a133c0948131057e186c5c080cf110d186e1c18b8085df24ec47b41b991ee187c36c81b8835301243ac86fd1c7e17d44ae80d705de069c0d481a303c2196c32b861b0e4e026c2d980290a6602ac2e486628463186c1184979875e0a8a443ce590dfa221c13a495d8eb210f42fa8e3f0d2200b406b82a30436069c1d981e10136186c32d495b9a16069c06b49578262)) (q (ReplayFast.packedGroup 6 0x65c414407984ee11741328d1c80eb09dc2e885cf0ac21dec00084850baa15a42b385630b32166c2cb807500f201ec0478e910a2e27d2047c5d3086e10c416c88031ce6225400080070ba217341a48ea70a72224c292825913b901ee133808f00f61b1c34c8349049e01641108379067a3a444f742218002001c2e985d10b9a22f429285390c861df2047c561086210ac1e8805900f73a444fa40798002174c2e88437086210ac461886311320f4c03c807b05ba01a43aa875f001a0884205808f10c2183a03ac5d50ef600042b485610ba6174403a885310c501d62ea877b0002159c2b084310856090c11d807500d20f4c0f3882e80eb09dc3bd82b70baa0994242800100ea101c1178001102a2742117c45d04ee0adc132860480eb09dc15b85d504ca153430b839f062216642e1865300ea1bc4117461791a60afc46a454d8e6a252a117c56104ee1dec00085d50ace16642cd822f0b2e11742a68605857e34722a6c001000e174c2e885cf0b9a27444ed82c50a2e023c75385390ea21494332422f856e174c3a98265011e0b2416289d080eb17542cc839f0b860c4430286170d76165c3bd822f0baa1dec00085670ba6153403a80790eba088404d454d856e17542cb877b0002159c2b4856104ee174c2e885cf105e0994332852510ba3a9c28b885b04a2276a117c70b0e5600042b080070a42153411785b5096e3bba430c617013517563bd845d10c2121413b80ed049e099471782b70baa200a430c5cf0ba6158413b80070ba2173429c885310ca1d044628ea704ce03b2429c243047607923bdc77b10ce117c26c84a90b2e129c43488c90ad2159c4638561048608ec0f285610ba210dc218842b10a6218416c805907a123262b08437086210ac121823b005e0b64463805903ca0f4446448c7935238e450948698ac217442e6824304761cdc2b181e510d1219e3bd849108be158413b85d10b9e10dc218842b1d7a3bc426c84ab113e0b64133886707a2231c2b583b50d9639344fe85dd0d1a3b344d14867869210dc21885cf0ba2227c16c824f092201644338e2f0d96200c72686b50bba1a342858a1313523b3624885d30b9a0a7c2e582e30e823b3426848678ac2001c2e885cf0b9a090c11d88670a713bc62e885cf0922158400385cd086e10c426c8ef1113e12d416c86b9049e099c726856b1c5e231c75385389de30adc15f82650b9e17443ec824904862764778811f133638e406084e90a36276a71cc4910d9639342ee868d1c721db62e985cd020a1db41514ef189220d2477889db09d2142c786c6b510053bc62e785d10fb2092412180a30a311dee22e877b1a39219e75388c70e820794433477b9de21dec242845f04ee1b1c36082670692142c33e477b89ea13a43bd4ef18b2e19f64fa80590cf93b760d387a09d9f076c0844ec5892a173c2e68ec49d93037c0694ec58b1616341d781d11d7d3af613b85d10b9e1d3c231845f0f453ace0c480ba9d63043c77e4eaf89ce10f2753c43108560cfc1e84e499e1e094a09ac495026933ce06f80b90f3b3b1406946d39d721b4a3cdce4d1ca633ca09ac135053d1dee4f7805913e900463bd80110e821e723bdc5d30ba2173c3cd87410ace219443384610ef51e6e2e7882f10c211843cd85690ee921862e885cf118e15a44304e2f89d23a9a464c5d10b9a23243a0886890fb3924081487b9c5e269a426c5cf0b9a213443e856910f53a9e27784f50ef9211e42389e09d2f282c13e89e69d1f001c2e885cd084214e271ec4fb1c7917f62e785cd0bf93a360de8f109d1709f430445338a8a14ca487c90f137d3a2624781049d073c6c12a4e818d0209c231fc6af0c7d17f62fe858a9cfb012c4e447a789ce1e9a738c43508620cfc1b84e5f8276034a72ec4eb069e0cf272dc4ed1005394609980d28e1f1c3c0834e4f9e1e095a722c04b1345203e73686408f63203c2e985d10b9a1ec2408c4bd102138e63a0810692631a6c25c47f193f60d3c50647eb869e0d6c49847e78fce174c2e687eb0fe1281e50385a9141138be4d785a913591fae25e87ea9ae324e42d48936897312e421e473f935a16a439f4d6b9e2e02e269ac8331a69359e175848d1a6f3af414f479985e21e6269ac7170cbd1d8609b87608d3f174c2e6869e9a5704cc72348158ac6159c743480f8986174c2e885cd101e12f440a4d1d93e2278413e89d09a37394c27e8e4c99e704240e8858c942327b44ef827d142115ae2b5857101212f5627689c68f5f12542e785cd04aa19cc33b868d087a172c27483af0b16285a34fc7f90d3e1eba3fcc4c30ba617343e484bf0f991fd613e86848bff174c2e685ff09861fd425e87f88e2709f43894b819e5e09c2389c71304e12d661f383d296af082c0914b5589b22d4e26284b288d31514234447984ee11e253fce4d1ca61a344048a7e96970e0c13a4b49870618f25a3c2eb053d2d0e7928662950f20243468e5305e204dc53fc91502092576098895c94fb045c7914a43834e035251fc379146f0d241a14a3180862efa4e1c37906920d024e0c37913330f341a348bb821622ea4c5c98b1aa1264611f8245032d262e0238c749313010c5f14659857e19624c3c0431885213e085884f019126161a78510930315142864963820a042c4b0ce710191257642780c90216391a4adc04b12ab) (ReplayFast.packedGroup 6 0x28c1718d368147001c2e985cd09a2132c094849714361cdc2b5861c80bf001c2e985cd1c9a1a1c729868d05c60bac5098ecd0996125c50d403580f2006c03a845d0ba6174421b843508620b64146803506f2017c4ed82bf10d600bc43684d90a4a284c7838a1880bf10dc21882d9086a117414680070ba2173402f82bf0146266c07684e70a721992076c4870b9e1734726822f1ca60ebc08381d10e82163c110403580ea10dc21882d9086a1174146801b00f200d402f82bf139e266c05181f901d9028e2e985cf014507e627689b281db121c3ac822f1cb20a6c136405f8ba617442e78249048621ac437886d011e141423087b703f2206a01ac48713d2276c15f86cf1235006e03c807508ba174c2e885cf086e10d421882490486006c01a860b05b2266c14682bf10d621b43db8461023e1dfc0608518806b006c22e8437086a00d4305828c806b006c03c848700ea001c2e885cd00be01644d180ed01b20f4423586b70eb213c44d680350a710f4626c89a705bb3c040a740ed821617442e780c901da12a43ef888481db25642e9824704861e1405b81951039017e21b843105b2266c15f808e803701d422e85d30b9e10dc21a84310036017c02c82d9051a023c051c4ab095a2202047c5d30b9e21ac254886e80bf174400385cd00be03b42f0405f80ea01e400d85d10b9e145c22e85d30b9e10dc21a842b00be0bf477d84d9011e22c443884ad051a096c445408f85d61f8a02fc4870ba61734218842b048608ec02f82e309a21afc094849707a21b840f28e4d1ca61a3408487c50e823b34255882e80bf001c2e985cd00be125c76281290999017e21584350726121c2e985cf048608ec37081e51c9a1a1c34684ab095a0a8c46088650e821e4200dc07900ea001c00d808f00b2111424384370856393421e8e530d1a19dc082812901460bf402f865913b1028e24385d30b9a125c71c84d1044222ca047c01b0b9e01e424385d30b9a028c7268e391ca61a3408281070eda04a40e883af09a2163c1718687011e0882051c01b00f2121c03a843708560bf477d805f88ba10dc21a8e4d1ca6041409482950bfd006e22e8437086a0a5403a85d30ba2173c00d805f110a028c440405f800e17342e880750b9e14641ee840b13d614e403c856305ba136405184a700be21b216ec5d3086e10c401a82d9139e0afc435401b80ea17442e7851907ba102c27d80790ba610dc215801b014622042b182dd096e0bac17e887085bb174c003844500be21ac13282dd057e125c4ec40a380ea17442e7851907ba092412184d908c2100c3de80a30f0d100e20585d10b9e146412482430ac6129c02f87b703f3028c3bf405f8ba2001c2e6843708620b6422280350a7207e450e403580b210d42158393003b017c2f0401b890e174c2e885cf0492090c43f87bb110a136c26c84dd0246158c253800d10da007400d874d0e620f940fd859d0e2a1c74391871b0b5e00d420186ce8817174c2e885cf086e10d4218842b0a4214ac291887910fe22141c984a700b20b6443643dd8b9a0924121864b01461efa03cc3dd13ee39a403c43fd88c21eea03cc075134212244f0807905c60f744fb85d10b9e092412187590d8e396435b86c10a4e27cc35f849713f20ff44fa85970a8a1434236817d01b2032c08f896702221f621fec07513c20f744fb89a109121d6472c86b700f20b8c29389f30ba61734268840b0d7e125c4fc8129087a19dc7268e530ba2173c218842b0a2e0d241fe8091094e12a4129802f0206274412d81d10e8201641e8884c87fb04a44fb89e107fa268424489e10ba2173c21b843104e6042408288470ad212ac02c82d9113d149e03a84d90817000423383fd8a4a09ca1eec07905c6278403a8e8f1342001c2e985d10b9a1a0c75c853b033e260c06b8129026613444f9407980ea11742e98437086a10ac03c82fd13e6136414a887080f326844f0848900f227e41388e590eb213dc4dd4079892e3c0c13889ef1cb226ec27c875880eb001c2e985cd086e10ac03a8079092e0bfc26543119d8a267203cc079086e10ac124823b05fa0c440a087b08623279c14188e685bb0adc13282208503121c24189f283f3125c50a41bd8e2e246203dc249048e090c11d8973022226ba03cc0070ba2173403d807881db017c29c407580ea0b7203cc07508ba01e45088a1d0a8a286c047c0590f8901e62e78079075e17342c781d108be00042e8858b09020c442a285270a46023c4f4851902fa1b2c324817b1369023e22f8001092e0c442928545086e10ac17e848108ba174c21a808f037a26844d389a905d601641c988a6811f0a0422f80010a4614942a38079073e09dc22e8759100610f472c86d50d22023c00083fd0b860adc07688d513e612bc37f84b30b5a0f740fc862c81db108c14f82eb123101e622f800100f2148c076831191d627aa16ec9ed050623b2076c0070b9a174403dc53900be14ea03cc45f04ee117403d807910061b5425782b7011f0994076407980f609dc22e8079056e12b4132808f1a3a08be365843d057e177434889cf05461db417589d8844327e415f89de811f268415f899a80f7121c24489a080f33a4422f8277086e10c403c82d904ce19f41a480070ba2173427d85450a0a27dc29c837900f627bc751833c80f7174c1238243067e)))) (q (q (q (ReplayFast.packedGroup 6 0x55c50585d30ba20924121837108a21134509854503ce0a1c25684a7023e1f4a143c37100be27cc0ab8221090e282c228896d10061ad42268a130a8a17442e787a3130202dc14387d883cf055c505805f13e6121c11083711c9a1a342268a130a8a17442e781e704ba0f7450b85971d7a22121eec05f13e6121c22085cf0b9a23642c541e782ae282c1b8844d1426151422885d30ba2173c1248243113e079c44c437182ae282c110805f13e6121c2e985d10b9e10dc21889d905b20afc1b8844f1426151444f878d1132200c25484631ce61f0c12980c70a1220821b8c05f13e6276415f843708620b640ab82211416121c2e985d10b9e25b422988031d2a39cc731825506923af428d817d106202ec25484651131088602f89f3086e10c45ea8a13089a113c4ec82d9057e276421b84350492090c1468e97023e023e04787b682af017c4f984410ba61744224844702ae27645098277057e1ebc4d341e78952047c3e140ff898a12d202fc05f01fe110400385d30b9a3c04266877880bf03fc02f8441000e174c2e689fd099613344f182e30252079c11089a309120924121810b023e041422580c30c7627ec75e871e8443079c02f844101fe27f44f185cd000e174c26589a30912133409482e3044238f4723811112d2114422589d31d1627ea110c9a313c6173c21b843507ba280c22e844d089e0a344e9896904fa04443de41e780be268c4f185d1086e10d4124824304420f74501845d089a113c08f828d13a625a40f3827d0222129c1fe86848443017c22080ff13fa268c24485d30b9a001c26681290b9e165c71e879b1411079e4d189e30ba610dc21a83dd14061174226844f051a274c4b4827d02221ee207fc05f03ce088407f83710b2e102c501437181fe088402f837109b227ec22583e286e303fc02f84db140608842e985cf086a10c44d1811112d211441b889d30fd622e226dc05f01fe0884205c44f07c725a408889a281ff08840f38483088209241238243047613d41f184d90816393435c88091daa12bc15b804b05660ac417183af098e15f407f89948817079c1f18221095a165c22e84f50906012c4e4844d089e26cc4af81111d190f8e397844b0442092412382430476012c4ca811112bd09b604885d30b9e2044402422183ce017c110800101220f4426c859707ba13d413681e700be088400084d90122165c1ee84471cf90f764fd84471405088602f81e704420f8c1ee8483081627ec26c84b10b2e280c227896910063a5439288e28817017c0f3822107c60f7424184470896280c4b488031d2a243a1eec48309d2158c50184b1088e0f721f1c1e700be1d9435c84831c990f7626c89fa844308840f383dd09ea174400385cd0a76067c241884b07c62d4a201c6b909650f8e25f875a87bb110415b81e700be0acc1d784f5000e17342e882210a720de4124824307ba047c228844f0896031c0618e3707c6100c26c89d7141a24c472e4403886210d41b885d30ba2173c46588b9105a1d3c3f885071c290f8e2cb8e7c87bb079c2b085d3048608ec1ee84a70ad207943da43dd8ba6173c3ea84bf1e021eb2110c1e700be158411083d1140e16a42d584830b9e10d4218824904860f7450c859707c6112422589dd06e20d3c08f87d087c7120c50784d9098a12c21eec5d10b9e10d4218844d089e25c4418817d07c50f4600084a7012108862d584830ba6174411085a90122165c1368449088e112c4ed896f10063a5473980b90fe60952188c27702ad09b600084d9090617442e7826d089a113c4eb896b10063a5473980bd04b205f41a4851a844316ac110426d8002024426c86108443120c4018b550daa283c25a84470b2e28620f3c05f129a017c0f387c483f33a7c74c41e7888217ea001c00304e904561e582b281db036c01640a3934e21ec0518001088e1e4a051c9af10f620f44d4405f88821c1412482430476017c35f876703ce00e40a28e670f3e1f9a03cc2d10561017e2e984371e0219b202ec4d9090612dc21b843108560a6417e805f00ba0bac26180751dce1144428811480eb26742e985d10b9e0924121811f12ca04443ea80a30fa5017625b829900be10dc21582fd09b2117424184fb0ba617442e78249048622c4457850309fa14144528e4d104a0174404837b1dea0314094811f08a61a7c13084ad111500d615b89a712321c5c09a401b80ea117421b843500f200d400d805f03f219bc11085cd000e174c265849709a204a4243822f120203b448f422f85da34da0fcc03508ba10dc21a81f904430adc14a826483f3267402f801b00f2121c00385d30b9a07e4265849713da13a47268e530d1a3b320fcc05f003601e424382e3053e1a340fc877713d907e600385d30b9a125c2668129062103b62748e4d1d22394c3a081088147346c082405f886e10ac17e801b006a01e403a845d0ba610d414a8265056e028c076845d086e10d414a848704ca0adc02f82ed1231028e24385d30ba2173c4ce87e913ce220443f80a310e1045624385d30ba2173c4ce87e913ce226444d888b0147165c27e84c3022a3c2a02fc0070ba21734343829f09ce1a2c50a8e590a720de4136401b88ba10dc21a8295003600d403c848700ea07e436289a913d2028c02f41f993d2174c21b842b05fa284c076c4d905d621c2051c9a913d2) (ReplayFast.packedGroup 6 0x76c33b89cb0f8216a44e283d101ce11d209fc103005e1f9472689cb1daa15fc0218d70823f00bc50c8f130fc9040e01787470c021daa07ac7590d6e06d2063c3cd00fd03161da8e9080f7039406940758692210c47d835311dd01960ef8108803709dc13840198492091c121823b0032006c4bb403586f2067c0ee401b80322674008801b1e0224040a78d3480370064008801b1349006600c810b00ea125400880070ba6174421b842b049208ec09f82ff029e0314082863b0c82396471f8691006a11dc06c807b04da1e6409a84a7100100d6008801b00ea279448b860304d6206414f4019806a004403280110192092411d813f006a10dc215824705fe053c06280fb0032242441986a4803300641bc80070ba2173429c8011049208ec09f814f018a00641bc80f510920694358865e8033004406380c901b20062063c0350022019600d8064818b1d840de4019849208ec09f814f086e10ac17f80110192001c2e885cd048e03ec06381030a7200442e980070ba211d413b8249047604fc0a78075092a00640cf80d503ba18bc4848a8713cd0066124823b027e053c03a801902660312081c8ff10761f1a07ac249047604fc0a78011000e11141a38eb50939031e21b84350022174c00385d10192092412380fb08ea0a3c066842b003a0e4c02c85e280cb004400385d30ba20924123806501e611da062c0110ba617342ef898f13d6197c17184d11cd501ee069898c806b0b7421b842b05fe01d4124823b00f6051448c883302aa18d401a80228147076c72a408f89de10f203ac9bb008624b2017c93900862732008c2490882174c2e6800700223bfc2664011802200bc239877080bf044415f8684805f00441248243005e030c08f402f80be00bc14089f3002203640478451089e112c06289f513e2136403a88030d663474235408f80be00bc4d089f312ce044403dc4370856092411d830300f500be008802f089611f203dc1410d3d00be017844f00f5017647c8e62805f01ec228805d005e282a02ec01100f6031421b805f08623b9c0618451014601744ec82bf018e03d422f808e81eb17442e7889f09521f0a02ec05d0145031e2e985d10b9e226c44c8505103d028e21b805f086201ec77384510146284a03ac5d30ba2173c03a882d09fe232a051c5d313b623a426c82bf050a21aa03dc0110492091c07a40758ba617443b94011818e017c00884830882174c2e785cd086e10d41248243023e01ec2c5858d075e07440ce84c303ce088408880a30206190431c8e530d223a5403a8e4d04ba02f4280818d13e909762e685cf088201ec2c681d100220674261805f0906088406381e70222040c729858b075e190434880751c9a090c124811f0146174c2e88449089a180c4fa84d909fa1f4a03ac2430492047c02f81e70442044405184c309060bac2e582bf094e273c226807513d108864d082eb1339079e4b382eb12c9067606382430492047c02f843708560bf400885d30b9e10c40f387cb11621364255888f05b211240ce41e7818e090c124811f00be10dc21582fd002210c40f384ad0c0e0b6412e844906f606720f3c5cd0b9e110403d858d03a2162c1d780c70486092408f805f086e10ac17e80110ba610c43fc87c909b2129c30382d908921e5c4d2407b818e090c124811f00be10dc21582fd0b9e173411d807b12ce26844fc811103ce1f2c3e6856903ca1eca0f3c05f00f626840638967022227e41218249023e00442e98437086a028c2cb89f5089a0636223828d0c06347426c87b88147174c2e7818c80f7031c1218249023e004424185d30b9e01ec26182eb1e1626744b28111020a394c051818d812212f43ea40a380be004424188390c06393426c8563000101ee06382430492047c02f843708560bf4008843101461fe4059807b095a165c30382d904ba09841bd8f208147031c1218249023e017c21b842b05fa174c2e780a300f626bc3e587c9094e04d2051c0110906028c1248247048608ec2b584f70e6e3afc4ca40a38022120c00385d30ba2173453f8e4d0eb2028c4ce88091cb214e477a8379134a0c4426041578cd613bc18040c7886e017c2188ee70896113c22880110906174c2e8815713a227d44f884d9031a088425681e709fa14043e980c7105508864f88437086a0a343a741e780be11444e88483086e10c4773844f13ea112c4f884d9031a11042e785cd095a165c4fc858b03ce200c3598467050a23820f3c05f089627c422789f508a2001c2e985d10b9a1514282850313ee14e47388827018e1f3a0c6c5d30ba2063444c878b09fa140c2328e4882af112c228801102ae00be4eb82bf086e017c2188ee7005e112c2278a0d0906174c2e885cf08560bf4301888f053e2234445869109fa12e20abc44f08a2055c15f805d13b5055e26c843700be10c4773844b08a2174c2e8843511321e2c232828d10d5004602f8441000e17442e785cd086e10c44f9848702ae282c0f38a150a720044228844f1dce276450982bf031a165c50b858b0b1a0ebc73881d10442269c25486128443174c2e888990a0622420c6c5d30ba2173c44d878f08c2227a008c96d134e04440ab896d06e2285c1108a0b00be27cc24389a7031a00441d789e71d4a24621b8c5cd0442017c4f984870882173c2c681d1134e0a1e0888f2283cf)) (q (ReplayFast.packedGroup 6 0x9fc493463589060afc1a541bd856a10d40de4631884a109c1bb462d885e10cc1bb461d8b6e162a30bc4850959183e1a1860f068d184e0218b208c23120c21e45d18ba22ca40bf8b7a8c1f0f9c1bb46078c0e2cfa305c3910a7d181e0218b148c0b2dcc24a8b5a8a9b16dc2a6460382663b22300c27f04ad17fe2a1850e8bfb0f9c1f682b28547125415145fb89122d822f1c6310f4d1786590849516310ac617c82cd0561177e33d82728bab0e241a145d384fe3cca2e8c18103122c6a2e7c3c9036217360f382b48b93150c0d945c380862c922d8c7fd04ad16be243865889430604003c4ad000e10de12c86790cea18a436084370179001e25284a1000d12b636386cb0fee1b043148511095a02f22d6c4870cb516ae33b8e62869b0afc1a6433386663a42292c4a5094202f4292859b8d8218922ccc487057e1fda2c7c27d1c9d16363f786728aff076c2b3456b83b6041a2b4c4210685159e0888ea9087111c6220843f099611c429d45638a8614fa2aec04516351536220854d0565153e16980908a9b0b4c20a4547892a2572054c48712290276054809c87bb120c1ee40f5890603d2294c48714fd149e24389328527124c149415583de0552140c2810561149627589848a47139c4c044e589ce22da058c48701610c3e2e4830e894f125c76f41a5890e069223bc3a109c90bfe22b84a6848b115c23b40f987ca0bfa07bc0f9048a03da1ddc4970775103e145840e8363126c0d8451b822e053a289c495053d119e1d5846687ef1144132420f87ee083a283c27d033b06742364505850a095a106c20d07de168a1ebc2f502761e821eac3d7084a0f52281c13b1d32120c2648501901218ba27fc245047e065227ec4110b7d13960df854e89bb200c35a851089b7123c69544d188aa241a266c65d0e41055e2458156898b38fc0b980d689870e441a344c18dce132225ec043124112a61b58344894f111c2a9847488ef111c2a984768947037c3fa4301890a0c0223ec3831db911ce444864f035506de33486a9070902760db8231013902ae27984ed1a79029e13e893c8027029c05580128397072c1d6806688df16f40c685c088cf0734289855e88c30db41b780908873122441f44378946144221ac2b306360ad2218c48f087910ae16882ae882b126c10141e78636047c1a381e70689103e1b188f28817120c40143fd87120d021f4c49905690f8e22b890687bb39344048ef487a3122c74e43bb8b6e3c221bdc27701b211ea00dc68100350dc62cb84e906b60624288432181ba1e7447b431184fe037434243038aa61462180c59709d203fa17fc1fb0b390bf622381258aa611ea02dce731d2a095c02d80ba8243048411f812485bf12345a342dd82b20c642a8411d8236047403a42db88a2032a146c28d05b30b6417882f51b990b666ef82ed1ba50a9e1f585a2851b2de45b882eb16e5056e26a815b09c90a0622886e3056609941d4840f07ce0c7404840e7881a039a136c2c104a90176160805c84c30fd404a425d87e202520e4c0cd03920322126c28504a909266e8827f1b85091e16f842f05b5090e13f825483d307a4236423d87920d1a073c3a501cd08ee17882a284670d6c12b407d83ca01f2110c37d0c55082e13e846b03d709c40f4c6810da1079e1d181bd882a02420d9c4590b6e14e20d8c3c90565069615f829e833b38fc72c82730a5203520cdc20b012506661d3855c831b125c22a80e082bf0e441a14155842206cc331414f891204120a2c0e508da1b4c06a4141822e062c38c8104827f0f241a2411f87d20fb41a24021804a00840af803c80030004495410380020eea073c00106410346000846e816700047794091800210e203ac001049901660f4823303d500e60cd823d0331006629884c880030064000849b0bf900be15b801d85c60ac2008c3010991001e2888f190df500060088007088a000400c8499138e000400c84990e5100060088007088a00bc00e8741090a040c00c8243047600e42cb856700021a5426c84a9054e01640f2879f10f9016600880070ba617442e78435086226a44d2851708ea096c39f860106e500e6017801d0e82174c2e782430476024402c84b7012201d443d82490476050401c82e30492091c121823b12ee16c44ce4075805e00743a084b7090a040c00c8249047601d40a08039054e1fec085887c80eb00bc048801d0e82174c2e782430476016625f81e510c900e6059826c803b12dc01780070ba217341248247048608ec0f2801d0b2e024402c887b132a14ec4068039005e121408180190d963ae403a882f0796391203ac19f0122004400385d30ba2092412382430476136425f89a508ee0364068897680b300bc00e8597012216a4121823b03ca121400385d10b9a20340ed8039139614e429d837900b2136425f89c50022174c00385d108ee036401781db033e040c3658eb901a225fa02cc02f0b2e12140818019002220bc1e58e4d087a26fc35c869b1cba12c419e89b3022e0d247568074803b00bc00385d10b9a007429c80591396010c49b4059800e17342e88539096e00640088249048e08ec2d486950362050442c82a70889007601780110ba2173c00e811f0a2e0d2439f802f090a039c02c81db027d016621a842b136601641c940e7805e12140818011000e174c2e8813f087a) (ReplayFast.packedGroup 6 0x36f2433c1110269219605d81710eb11d063a080d490c71eac687486180862f1202bc057011921760228d7e90b71de46c7835317e91ca63948d9290b321640bf81891be521666278181181d214e08b8c5c90a3011c6c4484d909a2c240ec8aea909b077c0ed8ae6909704640888ae4806f056401b4849821e02f2423c34906f20da20f2c07f040207920fcc48b03f1164e24b859290870a2413247c986d601f2000c44904ca0b5400047a38f9213d43d1483f891220f624284871b5101f603e8342877b3adc06940e785620ef4048407d80fa039a408c07d102106f603e81bc8abf01f42af45cd80fa17322e7c07d0b9d153e03e854e88c301f4230411d80fa04720f3c07d03cd0a0603e8280800301f4000410380fa040a068c07d01a102ce03e80b2812301f4048407580fa01d23afc43f090a165c27486c70d821abc285875f0af1017621d805c8e9f1d3c451483b88a2032241cc485087920ce274857c853f121c14f482f8d220b7a416c6410db6041c25a856d086120ae31388f68fcb120c3f246bd890e1af2414ce951d65207615b83f6897b037405d40ad815a3b2a03ec81d00fa12f44de8045125112f625e807d105103d607280f49053012c021892e904f0dac0af4241858a045c1804239826e055a0a2c4950209031e2a28144815f235c056ce4112ad01f605680af048208e4063807c8db3123c36c480f901e0412412c13119e5208617a8274903f04c4069481d903a12f602384bc903b24a40208940903704cc49188f6903304cc17581348b43057407d436984fa3cca153c5a1054e0da42d1481583be076c62f481187460fbc04844cd899a0782406c15d16ad20264c98043124912ae1c88998812b081c04a425d840e09721b4c3690689082e06f87130956082a402c48902111e1e3c381048bfb037476341bd8bfa06f2400c1cb00c11fee165862c8bd31b7c335405b8bd2037402d800a8abf0d0c22680e6838f06cc2538edb038e11242af45cd8886173415941bd874606f230ec4970c39039e07382668fe31fc46a147f985820a82073c26901ce0d123facd430fe7010c5ee47f18096352a3f7c2d104c91de61a787788fd704c409d8d828fd304cc75d864a8f9b113c2258db0863f115c18f409d843602720a0c48902811ee614c87cc8f231ee43c845cf8936173a299c4e70a650c0e22383028fbf111c3ef471b89f21c6a032c49300c90ac624c82b08fa3037c6b54161864a058223cc7d108f11f9e0d389568fcb3bd4409827088f3396471f827108f2034a3b9c49b0ee51c6624d87188b8f150c23d44e38b8a171c2bd416588f6059427147e389323b7a3efc5530a2d15f6242857c8f9b1f342488cde824b036409247d982c600f23eac495091a360a23cc0d908f11f4e0988ba08fa3135c26347cf834e3a623e6c48d0916331a3e5c13702111f2667284f10f45149629280b88f8f077c76547c5830215fa32cc17d0cb10c7e2a982ff08f6059418f47c38aa614723e0c13312c51efe2a985388f7b154c066820d8a3a083428c47bb9b5e13dc6bf459f8a3a14642cf83728f7313cc27b8e328f6b13bc6fb45c19b0e13bc6c4451f96fe13a45bd43f3844a17020e6c3f305c1066628f8517039a06623d9c49b08891ec660b84ef18291ebe27984f718b11eb65f984f318051e8e66784ef19a11e7e68b84ef1a311e766f684e71bd51e6e5be84ef16fd1e666b084ef1abd1e5e653879389de32a23c8cdfb09de37f23c7c4871cf11e3667a844719e11e2e0fe81968f0f3b442594783822204123aac4830ea91df608888f68ef71234365477986b62fea30ac6150d4d1dde0c08d528ee70f3c15940878592021c18982588ee313d46ec476d880609623b5c4891af91d96243848917f11d86244848317fd1d7e2a185a70a711d760e3855e8eb736142238d808eaf0bb43c184228eab13641dd47539a02111c681475186be28044ff8eec8e9f17c4313474d822e1c82189c313002d1d1e17187568e8318ac74a87168e7f2c3c2248b0a8e6f311c2238c428e6b0b2408c80168b2716dc2c9473195da114457e472f975a11445da471f8e3e200a388c7110af917fe35a85fe8e530d44394472b85921942394c34f18011c8624481068e3f39cc328471d86b60624003438b8aae0e2a30bc35b031213a430b471b89da13dc7164719879e0ad238bc17f01751a9613f86a48cb3165432c470b890a325a382cde709ee38a200ec2b7003a09c237fc5f700591bc66cb8cb503b2372a373c1111df91b8e0bf8e608d9f120c2448d908d8b120c66946bf89f213ac6f946bb89d6304a358c1d9020d0e2e1c581b28d53120c2448d82886f13e41a78181086d1a965c082428d3f13cc27b8d408d37037c759469589f213c46e4468784fe09c2292c525096519f65ba84f7174d19d627a84f916fd063e1a8817f031d19be27584f916f519b613f82328cd318a475944718b6e11c2201c4030ce5199613f873c8777131c2808ec882b7110421f85b702b60eea331c27d1d2a39cc35980b90ca212ac235465f87460dca00fc01f00460fd40494323803e0c8c012465d9e1e14121bbc3a306ed129605e84a5048517ee24385fa8afb165c2be4659817a12d4292c6b90c4512b61bc853e886f12b429284368a1b02dc286464b891e1b2a115c22b0a75153e166854e8337066c0114643890e))) (q (q (ReplayFast.packedGroup 6 0x176a462c4f709da38d2461c3d902da159c02185ad118213cc2768c54914b19dc45240c7834e031a460c48711370e4444d815e8c1710fc30548b79e2e02ea44dc2bf0ebf0d241a383af1ced15f61ec81bd008615f4614857d02e20f640de816d0ace010c3af818118791d7e0de889b116e09f43af88bd1072310245ec6810cee211c13948b7889606f461c489b837a2f42423c379146e095a3afc999108e06e23a8c48914f91a761bc88ae8afb05b40b885ad07b315f4021804b186e05b415f85670086012c34e875f02da159c021804b090e225441b852710061fdc1fd82e51d2a39cc1ec824304aa09ec3a88181017a0444548475f8086012c3af8bd30896310a3afc8950afa05b4021804b0ebe30dc3bcc487057e1c7a2efc2bf045d15f62be80430096310c44a816d0ace010c025844b188e2f4c2768181000e294c13f85df087a12243bc48958086012c615475f8ace1cde021872380961a762768c468c37010c0258bd28bbf11042dac6810cee09c401782548afb05b42b380430096311c61584ed04fa12bc2be44d784fa135a2bec441003b1d6438f8e59003915ee021804b095d135e1428ab289970d24003416d82da010c02584cb08a23072265c16d0086012c5e9816d0086012c60e816d0ace010c02584491886311c276818117ce037c05d8e95100612be2448bfa88bf012c61b416d808606f43b2816d037a117c0218c1b037a010c2248c3888bf11740de816d0ace010c60d8c3d08a213b45e8880303023a5444d80ba837b0f2c0de834686bb186c74342bb808607560258c1c82db05b439b8e95090e07542b380430096396c62341d58ace010c40184f709e613b462a84ab18ad05b6021804b116e307445e844b116e121c2b380430bbe07541c8815f068e0d24611816d11290a6e27b84ed1c2d075645b80430ace308c24388b7117a112c2ef804309da200c3ac86b50dfa07541a4816d05360de444a83468537010c14d8c250f4e05a4272429b8896307a0b6c48709da393476a843d0d02200c35a86d5088210fc2cb850b0a2205b42be857b075e169c1a3837904ea18f413982e3053612bc26b845f0996384a0eac487008622dc45e844b09da393476a87590dfa10f434088030d6a177c025834503720d0c1d783791d223a1c31e827305860aec1748c270b2e15f40b6851107360d7434e8eeb0e4613b42cb857d0af205cc0ea85c50b6a1e9c4ea86528bbf159c7028e0709da200c3ac8e4d0d6a1bf476a875f1c1223041a4834503720d0c1d78e0b06f2177a460c54509da139428581690b2e1e9c4e08e0a8ebf0e440af8999068e0d2470583af0ebd22f645b8043179922de22884870ace010c0258bd317ae13b45e7843d0d0222dc1bc8423162922de2288bcf068e0ebc7528b148e6f159c02188b70302308c39b811118011cde0c085670086112462784870e6e2fb245bc043017a02ec08888b708922fd245bc0431137226c06f80e9148d226e52a80dd17d1177e3d381730af9159e44d844d008630642ef8567072222dc243889b06f211340218c2509e610f43408423163922e627b84f31c3122de2b385df116e06f444d844d0086306a45bc89b089a22ce02180471769226e44d856706f2010c02388b3116e0afc4578bb6916f22dc4598043008e2edc2b385df1166226c1bc8043008e09f445c82730cf639cc12b8349027e2f1245bc5df0ace0e44459889b06f2011c65b8cc509e6029c2448c8a9167226c2ef856706f2010c0de88b3116e09f4139867b1ce6095c1a481b9188222e627b8485014d22de45985670bbe06f40218c289167226c2ef856706f2010c15f85ad09e622bc458c391186522be13e87ed0ca1229e21e8e73114b1a442d7489b888e11340218c1f088e010c0238bbd0bbe159c2238043037a30e42ef8567088e010c24388a50692398c33b839111363142452c5df0ace111c1a281b9075e20dc27b84f3072238c23e8c43d05060caa0dec441079606f22efc56706f2113c226804300961f445e98c1d14a6177c615489f84fa1fb439545df850a03a433185de913713cc21e47d1888e010c0258c428e6f037c3e88737017122662448da08e6f3a540bb88028acf2264227844d09f6010c0258bd30e6e307444d889f186e0afc2438c2b0e3e05e40b8856717f5227e025804308820acc15a82b705c61c4c615489b889a012c44c8043183a13ec39b80471776113c5e983af113630dc1e78c4b09ee121452980e91856198c401489b8086012c15f848705421a247398651185522662268043008e0d1c1a183af0692226444a8bb5178a08f43c78bb89133010c02384f7068e0ebc226848511320f2c44d8c1b18323a9458e489b86860d241a383af088e39e461c858f185122661a18349088e11345da8bbd0b1e2eda44ac3af13320f2c613878f1881224e1a381bd837a0d1211ac23500cd060e0bf818318d52246023804117bd223e06e888d834e1d021d2c3a50121214e27a84f919510a5e16e8297006d183621d88b48b7f13ac27c8aa88b7b16fc3f185bc80c71834031484b9096214c5704037863200da445c38d068d221609d813316d9031627a80c49103126443fc2d1050121f617581331d8121ee278821f123921e606b8e410289157e1b5855e90e3011c437c041179521b618e809090d72a7413e8a9e84930924434c283050a) (ReplayFast.packedGroup 6 0x173216bc4f905ad266e0208c0c93030b244c044038592100a4cac11902222be24c7c485091236ba201c40304a926363fe824c8d63122408b86b089fb0efc27e46f18de225d64ba81df03b632624bac975190d0c4e1898254930b01145e14983808a012c0248bb293033b0c28d497f9af22dbc0988d5088d703942354977951228d40988a8492e7012c6bc4971826201ea4b7c297096519660c980748bff101c32c87de8887110c24085390bfe200a4b6c38308450046246801092d713bc24886ca92d3037c0988e9c92cf0de411e496589d2124c401496386923cca4afc68312012566249849115ed1b362438e63057e1b3247fc4890eb1139617a884509c9137e24984de91d7124c0d381db015923661b084a906f21d5e1d78756918b13cc401484182221224420486b8cf216ba204c4090135192e277864a90d33a7c4ab47cd85e204dc76047cb8882080a0adc44d0892056c21981c68f870d941c383408f83039472847a785f6024206dc0db00550b5e27584f51c01098e16b82628f0f13e43c1c4d30e2d11d636f84c687bb04ec1ee416582ca11d227ec3b9012111ee15f8e6304aa0d2413b82fe8453154c3df853f045213f20cec28301ca1adc0ce43259592043c5a2428f8aa6111c22b824508f60c9414745f984fa23fc2fc40e981d202ea3a9c4890f0d14d6273853486a713ec1a946f9891a39fa051c4930145031624880c4885321a4435431f888e0c7a1c9c4290725015e0fd80568acb12243c143c5891223aa073c3c501cd14ce3e6875289cb123c3e544bb89e62312234c4f911b1101e22387c2862b123c3e0421d89ce1e9c272854508d2148c299846d062a0f7c10e839b04ea200c25d84070aca1be24a6c553088e145c10487c28fb30c9c3ec494b8c9619862ee86d8837704c417680d31dc2144a0a6c075023a03bc41d41078222189c32080b9017a041c0a781bb029a06040c382130cc10ec615f81111cee398c1d886730cf2394c35c8629020e053c25a80b9017a084c0a681f50b3a06ec5a143a7874e02424a0c11911ed24f627980b092732b340208ae2926f0b240a04393886606bc1c94933808e2b2a498cc2102662fd2407c495101d0d4e48e835306b63702497c041182924b60888907857e20621d0c855017108460df83a0812708fc04941558422055202bc0f907ca015a37bcc8907063232081c103068d0fce20b83f28d43327c2ecc04b008a2eca23bc3df0d410e8623b83a10bb108e617a823885ff1f7c37b82fe86570cac04745e989360f2415645818b02241a245c48b0f9604dc2f4863a925704dc3f2401d84fa0072494c27d0369175e09885d711ad249e1e3842a924b394472088e29027204c335481d84ee2072491cad11243010457341b18362126c1e482b7056a0b8c38941458222051248fcca710b7010c5e145c58b8a3be2394c85b0e5236b248ecc0d18260d3c60346fb8312139406f86690df5246e3458e590c79221e0488103110d24661658090863b09f4119425b893601e43f78ead063a096a45bc0df116d245e1b38090922b139c78684e4921f2a24484c0431491147621f851c8ddf184417a86ee920309f4423c84711c9099e226836b04cd23fe51f8272824b115c223812487ef0b441fb48fb83b23b0241cc4e9107123e620683d291e70bb409b85288bbf121c2ef47e585ea1f92477c1a707ad204e4098274847710cc77441ef891a08ea0aac1ef02ce055432bc65703c11a862ce86a106bd1efe22b87be84b7126c230825b078a0aca476c4e7016123ae1648117096923a617682708e231214274871088330d141a183b9070e0242130c3cb05a20b2c16783630122080420c824a8403020c03f820104c1239e164824291c704cc74448e1834e1e0246cc4f309da38aa42bc28310ae1c9246ac17702e222da469c0df0afb1d644018e3f1d2a15f406a48cb80620b140a048c3808e2196025872f80862eea305c1e300550c3e13e86330c561a042f586770d6609c4139800b0ca211b41848401058e0c3a2b3c62110c9028e27b80a2899713cc205c1a70fd1001e021804b008e001c2058bba89430e4411e440b8942112c20580070086011c26584f3177a2edc13e88bd087a12245d844cb8942112c0038043008e2ef40238043000e102c5db827d117a2f0c20580070ace010c023839111822f045dc84ed107208f45e244a581ca1e04265846c8943011c00380430816159c5e0804b17762eb40c08bb709da12841a4834306f21294522457f89e613b4670457d82d202ea265c19f0a86182a24fc2c90fed102e0038043008e102c24f84491779127e00388b28817001c02180470e5e011c2b3800700862f0422e8567016a114c023804b000e010c27681811776132c05d849f1d2a102c401848517860e440af8363177e071c5e244cb81be2eba24fc0bb0c42189474a86b70d82200c234849f0a450f6606f81a7116d05b61a38343075e0d243c7400787b206f40b68567008615f44618c3d185213b4265837913320d0c6208349000e2f442258c39107209f445e4007800e30f2265c04311860f640de88cb17a2159c61e84ed0afa05b42658c410afe2fe2265c4cb0371232e2b3804307b206f44618c3d09da30a40b6844b18721d9405348c9917a10f2252c27f112e22f433d8627087a39cc25248c789ee13b471245db85da)) (q (ReplayFast.packedGroup 6 0x69c06a80df0d33010c5de45c79942329434d8bb28aeb29ac537869b148906660cc816b0b1a1a642ba87fc8a1f32945d981891d66143c06c85c68d33157c4df46699946326c64282eb1cae39422bac79313c615d453185e5808629122bac49101ba17944b586250c52069c2ba45e581ba2f044468ca4809b013444444c19d662eea21cc0e50f290cb61b58361095221ac47c419982d61ff419684c10332335c243843919c2037c653857f0d9618a42f2443981be11341778cdd192a13640998111028a1d4c31d82b70d6e23f4132419989820cb40b587fd033213c421c88ab01be1a6402586688aeb3acc5d94439801e0bbc24084f108710666260832d0ffa06644e285748cd3121c365866917651a664e28cd5139a32922bac48713aa234c4e3419989820cb40b587fd001e1204177819914d6299c5368a6107771364175813307750666007844d01ba15d41b581988ae31d6471f857083330d141a18585033115de66480df0ae91306196816b098215da2f2c0bb0302329a2bbc4490ffa3b645e18cdd192a04cc0a286391d2a1b8c65344c182d60cb42ec87fd098229a406e8575199a139c453457585de332c64681331ca239040a244c18ffa13044e287fd098213cc2248ed9090e15d40888a631036328a2bac36b191232442b9c34506860ebc1bc86f88983112476c848708731d6471f80b10ae22982196c7fd18da0cb44e9416b82d6274219ecc8712ea10e2128c3290f4601145db80c589221b1c34c83b5070621ec19e8251018905ae0b584c106521e8c3fe856f076a20da2b8c0dd14863a746428133194515be0258ca8898305ac3fe856f09823392264c8d3194d13066368c950922044448d8ca68213124409982eb0aea04242b9857709921794151410985d604cc248887d021215c426045758266124472a8e870aea00424f5c717178527a664d89e780862eda4f2c2bf1289278e4308ca890eb21d453545078d6e328464d80df0a0d15be0b5856e902b205472a43b182660ec24f0c239166122b665288ad19510cae1bc8277065522b615f8111060118be4568c848adf1ff43ee862f0ade1e4c32d456f8fba1e8c6688c8d057e044441b80ff0ade3c8a3eec491092a325a05bc0b702f51e4e27987928c5f3194637849109de196a1d8c0d705d61f743174333857e121c1d883350665277e45289ca93bb13cc63947d78e3a2eea3d0c4f3193d14ae06b87a10c5e14ac3eb492d831a31a462e82eb034a04cc725868a914f02c4646416b8ffa229c6608c6d190232cc496816b19ad276e4c28cce82d7037c65382bf0ef2198c328862b0cf221d4314816b1d3524b663682bf194e24b42bf818d19ba276464a492d857e121c636843d0d2224b4670871d178524b60c682df19b9229e3fe892d18ea229c4ebc70718f1229e2438c7309e6229c46249d58162323a4e3c0b1190924b63fe892d138e32bc63080df090e275464c49c78ffa24b449a805f138d27560d384f30f29017e05884f31942017c64d49c7990a323c64484f30ef1017e06f827d00bd24d66338c6304fa0afc6b389a71db231a2496c7fd125a32642798934925b1ff44ea892d138a02c464289c713ad24b60c689d7016213cc64d892d19452766088881893af32246428c9109e618d24eacc5f09e6274e0588c5c93a332640218bb4939f31cc27980b118e1273606f81a7090e1e524e5c487020d0d3e1a784eb0b3127260038c98938f001c2d949c589e6139c65249bf8e5e327a4dec0b1192124d60588c868dfb069c3ca462581ba1e52288c3010b2e0adc49a8510843b02ec31086251d2a396435b86fd0d8208721dec2f502760ef24ddc4d31281110e22184110b0e2d624dac44b01f919b6787866c8f0703743c149b38b0e1efa1bdce591c7e09cc1bd80d4935f225c42a84bc8ffb26bc64e45058a0a1ff403d49af80862ee24d6c2850765202e31e82eb101526a609d87e4934f001c62f42f986ca0be24d2c27d0bbd0f4609d83d09347122447849a189ee317a4cec37906c1163662f804317590eae22c85b703660eac1df433185d604cc20c432d98da13cc62f425388760cc4139832d066e163412943318cf619fc739868d04a60cc42e541cd856610d40e645b181aa09f42d84995867e197a48dc4f703b63c8a1d3c40d074d15062088540874b10341d2491999f6245e0218bc883cb079404144df83b6137a456c0431761137e27b84de91533adc06a417f82fe2ec205bc0b70f2921b664e87a78082302a3aecc850b7b01045f945a390e2317a29cc041182d10661418e5700f50efe29c875d0a810db6226836d1d590be620c83bf06890ab624c82ad05f21e9a1dcc3b90701104e209888a840b14741028516876713641d942058412168a091c991040a048a20ec41d0b791e2e45681c90f150e8e1d1891683ff045c4ca8aee82bb05740ff40d181a21fba435c44d03320fac254426381221d7c13184490529098e1b382628ebf0d9c45443f38222175a1d9c07b0da611aa101c20307e60eca2f4c2cf06ce17a443682648caf0c142f4425b889a096a167c2cf123116a66e585a91b89185630a808c8c332b340218af08a27057c1c8875e87ff246c16f425f8d2621aa10ac61103e30bd4740409b892a04c443c8957015a097c0f88633042a1a44151851307fe0f6c04d80a50c32012c32b45cd8796) (ReplayFast.packedGroup 6 0x1f14639415585d610f474386810d9102fe00d816b18b631d405f87fc81d3006c383801b18b605ac0748c710ffa121c63c8111104e31fc639818109da20c2074c01b18b603a407bcc7501ee1ff20a5c2710e7a19fc1a4868d12f20d1207bcc71057e31cc63b87790ca205bc33c40e9803631ec0b58c5b0ffa31cc0748c75090e31c407b8c7909f2200c74a86e3175d03de6388c5b032a31fc5d784ed09a61b8a074c7fd009631e405f8c7f09da16b205fc3bb18e101662268ede8037055400d816b0a421ff402c80bf11be03dc455852510063a543ac8e3f01be0354069804b0432250c49f8ca514c603a40a5872481ef12442b740bf82aa01640b587fd01ee237c05f848701be14943ac816719361e1c5db41679c7e39642db849701aa034c0cf81291db61d1c26a40bf8ac214942d580be81ef055400d88aa80b305543fe8173003605d4429832907aa113422284811156237c3ac88031c7e3a5406f805901ee15bc1da877501aa0e1c0ed816701d229820bac44d088a12042b082ef066e05d405f84f903d502fe06f80bf0f0e2ec41bd8bbe817f250c49f80bf19090e1e1f58c84866f319c6478ca119a6044427c84da82eb16ac6338c6318ba31a426c813305d6131c40b85290dca0cdc7364155803605cc3fe817518ca332464f80df070e33440aa84910e2d0e1e66480df0aee333424384ed088505d600d817302d611ec0ba832b82be0e441b38363068e10441e941eb990a060e1bd8ca282eb05cc0b5847b003603dc3fe838702be0e441b183ab068e0efc2c38589088a101c06f84ad0b5612940f580390656060c3a081750ed107ae65181eb14c512963ac88031c7e1adc74a857505061292256cc9b176e32fc65e8eb309da18a43bd440799aa29ac6508bbd0d8a13b43c1438798ce317c6318c6b09da0e442038343075631a2133c26709520e1c1b0447b82d6209c0b9441188220efa0f5c28303d510be1d5834286f712341bd41eb85d607ac0da4387871a0e1c14a842f07a5110e4018e950981101e17583dd165d006e2ec801a87d71df453143558bba1c82054cc89015232f219ec2eb06aa1a2c15140a98266051200dc17302d61ff400d858d067a33440aa849101510cf62c6801b07c6040c19e888d07d606241d243eb8dae2eca1d2c15f0722110a19ecca50387010c5e0410386d6099c3ef828906c20d141f583a48153200c74a8c8d022223dc534401b88921ff4253801b015206542248487094e057c1c8834906c60d1c08183af0512070c14f832b0086326c65182eb022204cc407432b978213b45d9429f992613b464241c38eb2200c0e18e950d6a010c28741c3976e2efc1aa8bb0832b154c1b5894d0fbe101c0ca8581038614ea054c487191a332c1958cb88037112424384a718ba31a40998c6306aa0bac31d868b053e3a8415b80a904ca006c37241738bb205cc23d87fd196a12446308c9909ee3934729833c88f705cc3fe87dd08f612b46328cc901be327c0aa871790063a5438b8bba8faf336427b8ca088f71ff40b987dd02d621ac6328155087a200c33b86d508f61f5c666486b82e621ac0b54837911a20dc671488d89d213b4654488994e613dc531486b8ffa21ac444860302220c0c45684f709da338a0b7c1110c52177405e816f0e4122263ee865a90d71ff46378c5f09ee318c29382ed165d206606f8818906f13dc65242b98e3e163c0538e8b05720af41cb82e9036d206e06f8c891922206613e82eb04e2082c1d046d782be0e440c084438692110c1a346cd99be13dc6514685998613dc64d4603992e13dc64245ff9462328a084ccd1191a332c0848cb882ab334427b8c9e817f037c08888031c9a3a743ca8e951ca604ac05f81550e4116ae2468495192105ce2ec8172820f16ac083452589d613e465243bb82220c0a1aac13305d606620b9c9bf02e61ff41aa83bb139212b63fe88c102d50fee24383fa87773b64222848107f632ac6578cb10776321a1fdc2bf07f6037c25681110d0a149413e84d9197912b66448c9108e70bac38943fb991e334c4ec8cba876f0bac099820b19e50dee08886031c823a821aac93518c10c2e1d7878e82e705cc1bd8cad18ca333464f84ed0fad069615f89cb0cee1a447318255034a172c1aa835906160fec1db437b82e605ac3fe837b08e6272446087fc88e7158476c848708e6121c15f84ad022217fc66d895112a6277a2ffc81909b632fc2768c9a895b0afc6448c93190a3244276834a86f731844d382bf090e3b6462e8c690266318c17582df03321a2a0b9c16b0ffa05cc6568c6506f6323223cc4870ce21b5c23d4303857e121c2ff83490d9a3c742ca817d06050dee65c82bf090e111c2a98111103217fc66583490b6e06cc731853b06f219c40c2c19f06f505ce223816b0ffa3b64243818508f204444f4817314ca241c53641738222037447b8d6b0e1e18a40b9825f193111e66438c8919220afc17586a514c111ce6438cb119560cae09982eb028a18ec0ccc6df08f106162a98c6118d2318c15f892d033e12b41ff416b830a275c0c2816b03320caa1aecc7300862eba195cc81190613bc3fe849118ee0cac63f8eaf0d020d741768b3086571ff4641849104ce0cac1b04199830a32044e787fc830b066448f414b830e06140a58472833317640cc469b8eb21b2c71f86290b8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a52295ca9f1ba60a76088829c831f0804287877305a20adc0c7852b01ba012c0598b708a57012c54f418f9b162a346bd80dd031e2fda294c131083113563528a7884030804403442589121b2a112c49b044a0382100c949008a012c4ad849b084a143c38c8773079e0b8c10083e30a52043c26a8b7710ae28d2294cd810232215c54442018a5208045be84f1091226ec51a45299b0e04645a58a8910aa23da110c10f01ba088440f4425808a012c4ad85070a1e2c6c0e68773079e1c641718201826208020e6c7730e320c6c1e7849b05c20734212861d060908061008c15012e3b8c5a5450f80921762283c04500962fca26ac16b181d134e0228bf288d70a0c23540e7894e126c09380e6899709fc2da44c981ca0cda263c4890983045c47844b989da2e8a024c0470092173c4cd447b8b9211b2237c4eb1b8d110e54c8127086e2a5a049c021012600f21c5c1310c821592073c54d0716039a21ac0471635102e0208c0e87bb0bd41ee43fb8082301a1f6c2cb07da0fea203c2f5108a238a1fdc3c9095208f41ec83a287e70bd409d87a887b3105c20a43d58222268a1e9c04114950ed611e813f06f20d242e9416788b2059a1d2c04700822c6a1bfc1310ac90df606f80b389120fca03cc2d100f20acc22480b304c90cde099848f1d390cb627884f91bad0ae66f38b0316ea05ac6bf429d81ba2492112c49b086a115c0e682e10b22162c212822508dd099e08f865684a32a8c06e83f2832b010c59141838912127a0b5c10f1049033e175837e8037006c64040c580220cda00dc45918f9004602f80cf0022320c27b8c728023017c0678837003605ac34287fd08b21b340ca80c5002220641338cb509ee3262067c35d00361ff4062816b08b2163402f87b910063a540c180cf0022099c46985c6819f033c64c418391a6060a0b5c16b06b9070e13e814a82d7247c3fe805f0fba1ff4008805f018a16340b581eb038505ae0f5816b19ca1244264416b83d6037c0b58cb51932124437e416b83d6037c0b581a711a61244661827d0b6228fc0ee41eb8f2e1e4c27b8ce483870cb434d41839946206464d416b81be329c64d850704fa1884338875904aa02e414e820a819f28c424688d2818b00440b5405f8022006c3fe858d00be05ac1ae862f018a11640c1862f018a116406784ed03d6209c0e141eb86f632c2067c49501be033c74e813314d90316062821903d613cc42d41eb887e1f2464c40c5892a037c40189690f2a3a5459981a713d5017e0f5825104fa0df424a805f018a116415c8c7c818b12541ea80c485730bac0a5405f84a20df424a81eb04fa0ca406f881900be148422c866912a625441d882b880bf0e9402f83b182e205dc45b405f80be329a1d2c49504fa052c17680df09921e540d38b3286fb31c464281eb1036116464a817f07b10946128845907f631da128c62f04a2326c2798cc084a3125432d41eb991e328424a8cbb03d6335c22c8c7b19a60bac1c883470ffe05e41d7887c83d7125463d84f30eb238fc0d3862510e9033e24a88031d2a2282062c43d0b1e1a041a4834306f2234452f40bf85d60e92054c13b0cd5016e13f868700b619ea008c0a90ffa006c22a85ab08ae00446408c7d098231da008c01b08ae02a44ed87fd0036115405485ab017e031426587fd05d604cc23d8010818b16ac6488c8d0dee13c439340bf8152033c65c40a98ffa006c05f845508ae163405480c5190233745e18c95026615cc1b58ce1031217f453840c588aa163405485ab018a31f40aa84e718fe04261b58572818b11542c680a90b5618bc2ff81330022110c0888878802304cc17587e9087a004434085310c7902a663b8c89015218e4088837d14cd02fe3fe801b08aa16ac22b81eb017e1e8c25c843d0d0209442638109130a03145a48cde84a333046618251197102fe22a8457076a02fc63a8cb3196232ac6438c99196a069c1d840bf88aa115c05f8c8118fa101c63b40bf88ae11541e985ab198232246618cbd026602fa203cc7113c2320a0f5c01b08ae101c4ed87fd0036115c22a85ab09a6131c0f5843d0d0226f45a48c8d0816327a0f5c1eb0f41134e00d84570ffa33046448c9b197213e405844b98b5631d46598cb11956321c65682eb026613c41c1863d102e202c34084b8898f131c63e44cb919a332a263cc81098331e4256c4f1043e2d2223dc4430a55101e3fe801b08aa115c2d584070ac211ec63e8c9119ba2ce465182ed094b069c04d447b8b5605541ea82eb0ac211ec64a8b3b194e05dc04d447b85d616ac2798c8516661fac04d84438a5e14b4405440798ee33046448c9b166a0fae27981a710d10f564ee8c8087a711542d5845707a631f45368cdd194613cc2b843d388aa16ac22b82eb070e297c5318a61099629c21dacc5b18ba31b463484cb18bd0eae10d80a4874b01741a48572870f09fc0a5433790ca1a82195c2eb0a5108664e2857f194d07ae27884f9194d06564d08c6e82eb3964343417385d618f40b7c1cf054505ae34c8ca08207001c22240f785da1a1a05fc64b0bba3b3c0ab82eb1935006e00d8707017d03a6390863f106502fe05f801b01d2316c0b58c7901ee0cac00d8c5b02d603a405f826701ef320c0818c7f175e13a40c483a507c502fe00d8c5b01ee006c63d8c5b01d2320c63880bf18fe) (ReplayFast.packedGroup 6 0x2e4186804c8253012c02640b9817205fc02640b9809a02e40218bf48173013400181e7018a02e4025804317ee0bb409481710a4d04a65fd899906f226bc52440b98006013403fc04317f101ce55584a7154d01360268b5b000601cc0268b73090e2ddc06f81e7018a0dec0888b7901721c3c31386231d2a074433b86911ca6200c0a78129025a2df403f88ed16ea2dec0dc85af06d62dba096c49708b216dc3618592809b000c0f380c5033208ec19c837d1afe0ccc1e6899903720de41a78d85009a361c0fb85b7094e0d9c3e5404d8692121c4c989971afe0cec09c812d0a6a245437d81a3030e01321a7c1b906d607da19dc48701be3b2474e8eb909ce097c6c2836b1af10ce61be84d286671fac6c182f10ea908ee1be8d7c833301cc00181e7018a37740cc8de7037236041a4813107160e6c33b8e631b860dac42c41f79af207dc6bd419980e6041e0228c0e80e7066424b83830006079c0628561067608ec481890516b618140398b7503720634268834916f6041c5b74073920a240c2b0807316fa0f8c1998b6e847715841768339069e04c411d434f890e125c6bf899909a20de46bc82bf11690ce61768497090e087c19c83591b0e0f8c6bc4339890e0bb415f8527067222d219dcb7103320e0c19d84971af6373c1bf864109a222946de433b8332125c1c18d7b0742121c1bf83e30c8236f433b869111b906661c1800303ce0ef4146819883df15745ba419983322de45ad813302220c8451a41998ac21fac0cc81ef04770dfc08888670c7621e440782c30bea0eac01641ef9b0635fc11d80dd151106661ac834f08ae1fac3ea8d8307ea35e422481990d161d6419d81ee87eb18d415f833907fd0d3e1ac834e879f25546e743bd8a5635ea1d0cd7b00e6375a1a7cd83091a12b46c34333869e0cca10fc96d09e2087a1cdceab02890e0e00181e7018a0e0c4cc83791afa2dcc6e6837f022212241ea863b015e39640cf827505c60b642d9818d1bc2139c2388de28707000c19ac3351bb5056e22b815a86b304c41ea85650672211219ac04518150c96178885e82970bac246814a8637010c58f41e78082079c21a430d80862c6217ecd8508da15146c342cd84fe22f200cc48d00321dba15cc4e71bad0946243816d057e0de445a423b9cbe0ef431983790d220d1c1d781ee844b139c6e3420b8b662ffa0ffc5b3185d079e023800303ce071a0fbc0df05da09f410583a111d1079e3d382ed00e216f20e3c0411811056e2a987bf061a14ea02cc497094e01640e3823b02b5073627884eb1bfd06ce2758dd480e713c40584071826201cc2fa802d00de01c47604073892a18ec34580731d95063e24386ca803304ec1768e591c7e1b7c21180191d31062624389e4830b115c17e4181836614ec1bc818481db0bd409d819880e701cc15140e789d62c1203fc4f109f22df2001c5cf000501e60208bce80930a0c0728f04800701e4024800300862f4a03cc0490006343a024c5cf00fe01240018079166e1c643b982e3056e0b445c28b8f0d4a28f203cc003009201fc03c80e70ee60b440768d8f022204c40a786391d2a1b8c60e40ed8006012403f80e700f203b40bfc111031d03b63b982b70e320b8c6cc86a51521039e461807996ea35fc07380790ee60b446e04079893632b403c837d1991039e6bf81310ac2327c3b982b7091204442b286410c7219dc74a86d504b2095405e84b500aa0e6c0fb850908ed01fe00180e70e321dcc1e781e701da05fc03f848915920c9451e80dd137605e4387407f800601fc073817f01da0f3c38c877303ce126c09881810aca18ec31c8e3f1d2a3b243f386e315b61cfc07e8b108303000c073817f01da043c0c7417f879e1c643b981e7056e2d8c57c8a9102321d3c4a040ed879e1c643b981e71afe2dd4244825081cf173c001804901ce03b424d8ae9166e043c0b58cc9000e03f466781a7091202ba076c5cf193d039e07385cf118501fe001807f01da1c643b983cf05c60adc0f38713020205fc4c3819502621c641718773056e0f3c0f3824f039a08941ce810f0086311c0c08e83017a3c7413d82790c42189c1ac8e590bea38fc2f88275005a1f9c0098405140a06da0bfc2b7049e0ae45818225021e37ac606835303123c72080c2011afd03b6024800301da040442581ff07920d1c1a28391069212240bf8ac5167613cc0c141ff966e063e244817f815e05dc478410181da01fc02480031096327c1e4834707222ccc1e4834706f20d141a4836919420f241a28349068e0de457384070306328c0c6821881db012400180e70e5e0f241a2834915ca05fc42582c91e39039e0248c8480ff093c00180e70e321dcc1e782e30636079c0c781ff05c20fd4040807f03a2025c5c7813101da04020c7c18f079e1c643b981e70403010c5fd418f879e1c643b981e71b9d039e02489e70092326a001c18f000608042878773059a0b4c168871905c60f3c24d833519fa2d04684813108fa348c53d84191a3e039c09383050836105219ac50f031e000c3b982b70e320b8c02584d4831f012c68580038402143c0c7877305a2000c4b9804b16de2a7406e80b280071dcc15b871905c61a9438983830e320b8c3b982b700961a9451a8489022223c419c833500050e0e24d8a3315122a4c27c8443086e0e0c54b86ef031a)) (q (ReplayFast.packedGroup 6 0x1992296c25908fb09d415b85fe846308c4686854d046314bc27e83cb0986173c23e860704722f640218d168227044c118452b86f2258a245c1db00862f6458a82f5091513f6438858c88fb11f468c43a39116153a19ec37909c90a2638c877305c60adc352416989ce17ea01cc2890745006600c8d13113a006600c803919f5006627e8169091e00e453c8ce706623444224801908ae0cf4084c3af0985006601c8ce702d2042468a8d1700322cfa27ec03909fa34320b4c0391a1e00e43d5409b85ea04dc4094039922e186c27e852d09fa186c2d781090292050c01c806905d6010c58a8bc7026e1f6c0b4852b013516be27e854c865704cc19545598ab20592297c61b10c513f627e852f0b4613f41ac861a8a5f2f2c31383590bc50ece14183b289fb236c32689190a5e13f4001843f0b5d189e0208c5e8bc7011468745af8266123c22486cb0bba146c57687ef04ee085459f452f853201e448c852f1139168e0218047175914be14c8079099e13f6001847d026613dc0ed87a486b30f2c25442f984ee1fba054c2f5015104ee171842a80f3343403c813b0bc612042d7413b80f2000c68c849319f501e609d82f91a4e01e45e780451a5101e624c855d00f2318a17cc13b1a1a1eac6738d0f06b2342459f8d1100060be405383790496317c7268e531a321f1c67d435980060be421e86810932168c1e58767022a0b8c130852f04e90be668c8499087e13bc68b8edf037a21bc1ac42b189320ac444982f909f916be2ae85ae8bfb09f42fe45f9887a1a0433b85f88bfb17f405346239d96390440f413b8f5604ea30fc5b5087918161a88e4e827734346738d0f1a16344c09d8b3e81eb0a0c07a413b9a2204ec684827d135117fe17182ae82773444001813b05ea13641ee8817133a10fa2feca3f1c9d17ee0ce87588bd30bd409d84188bc7187c67745af8b5e316a231c2c90262045c4c0875308c6175a2ecc045182d0c963e78ee1064902b60bc81770159174e0218c4a839b13dc27c8e108173073405c45c98d2a383c2798dc08a5704cc29545c7858204d22d8c95915f516be0208bc68b5701045ee45a1931a1e022cdc495092637922c8c48719fd162e6ae8af117be3ac46734589808630122c3c4f309ce36122c0c4e7155115fe2738b7a8afb0d6c0c1457780821ff22bac10b11ad02c60588de28ae713bc2798de48ae3011c3fe456f9aaa159e0218be48acb13cc2738de08abb0f2c44943718b360dc22a6c04317a114d6023886083f3069c0fc4531808e31ba297c379068114b602380108a57390c1bd450f891a1e6a283c1a70871135631986410629134e06585a101991316065880d019912ee2738d14895b1774765448d89e613dc5d5447d80862f6a238cdf909d237f2234cdf709d237ca221cd8509d2362221fcd1509d2346221bc4f709da2ea21dbc4bb076d10d621a8d7309de35d221ac4e909ce35da20ecdc9080b13bc6e543f5892230121f3cb5100862c5a112c2251b910f8e24a84911b110ef624a8a9a877713cc27b8e30876f0edc27484e71c050ede6ff84ef1c010ec62cb85788757076c3e643a19aa2010c5f0439b89e613dc6bb438b88a21e2a1c1c3630bd108a622b8228843b093c10e4205887e081219dc56106750b2e1658268845b08b420e437b89263b3a0e6c4f903990da61f3899486b3113c4d3404d816a01321a9c48510590d3e22587bc86670ccc6c0433b89ee170219ccd210916348a0dace510da606d2199c04317f90c3633b8846848b01046084185830a371211dc4f11be906162538dc882c306140b08244843b24741a983511bd507de4678de883cf174c54441a397f206060218d7c82ff23542be41718086294a0b3c18d1b8905560228a4a829f1d642628e548203141c0804129825230dc0218dda825301140258c0a818b01ac00b40bf891a02fc0aa40b988d21e72058c4ed1c450226044847680ff16dc2a98180809b013400181e7018a02e403f81290162012c186814f092a010c59283b111a5053e485890d172e2e641e6899901be12a41bc85d1173608741c88b9c816301fc026800303ce0314025804301622c8c4cc8391165502c600180b900fe0134025804303ce0314094814f09e6000c0588b20829f2d842fd844916c6053c4cc85b309da0de43938b66829f2d8c0a78b68825301fc18d804c80ff01340bf807e8177069c2f187e680ff059c026800303ce03140b8812900fe010c0fb816900862ff406f80bb0c4239640d1842283ef000c03f82ed17fa037c45481a386f226645fd417182ce02e4026800303ce0314025804302e2300c2558bfa830f13b46d641718892069c5fd89990b660de41eb8bfe82cf01340bf81390099053e1b581b88273010c5fb40b9809a000c0f380c5017204e4309814f02ce012c5c2899906f205c42798391171505c624a817111a62e1a0b8c495087a001c34085b30c7a2e220b3c14f0272000c0f380c5009a02e4309817109e6061c0b3899903720de41a483690b85059e24a804b173e2e9406f83b70ace059c5d0418789da13cc0258187133206e41bc83491e6609fc0ccc0431455061e5d283bb174505c624a804b0086001c4698b25092a10f434080430006079c0628171133216cc1bc863d164d05c60f38561122624440588ba5022206941818ba2829f013405c831a8273) (ReplayFast.packedGroup 6 0x4c44654029806204c42f682a51d721774004802b0052255c46b815301c6086c0898408818f121424f40ab82620dea007c00f0c36218c007c00f10ed02a6226836b0952111416583b9040a0e9c1b0400f8152004400780ab09320ff42d140a98022003c24c829906ca02aa03cc283018d003e00880ab001e01e4054839100b102a62c8870719da33fc26f8d3280f3133c2a68079122e0bb410b858c80f31bec38b8916801f004405580a908b2164409280591276125c253800f06f201e43ab83ee824b02ac68685910e0d02a60088591024a24ec03c83eb1a0a176c46c80a887d7345c47688d91a2904962c881251a190d96268807883b33ae437f40ab81562462092c69f0bb5040e24885da81570d940558103024a129c0038d0a824b040c697810307d633aa081c0ab02060ce424484a7024a04c425d8d0d0a2a39540e881d90b260f3402f45158156040c19c84bb1a1a129c24480ad024912ee05584a70672122409285db097602b468444bb8262122415f8189116a1a2c1bc8e3f1cde3b6a092cce919ce04946764339894e125c22c83c9027e0fbc28a861c824b176c4d284ed0f19040e37e80ab08b2049408181310672028c6998499088a06f4298433980f234646868499088a03840de83391029040e09280ab08b2339c67684990205049605582ed097604c438d8721014634942ef82bf024a149a390c0a31a4a269469d471b85da342439787270bbe0afc092c33904ee04940dd44bb99f2339c67484f70a4d0fae09880a31a1502ae0558ceb1a5a12ec69780031a4e12541f58d0a897733ac4758d0a81571c9438d8003091202ac3908d0c8157122424b873f08aa03842ed80ab0976345a39fc72f07d6348c4d28d388e5f34244d28d108e37339c67b893d0e351c9634f86fd0e4a1cbc6848e4d0d1a06246868a7909320af2397c6fd0e2d1c9e2938d088e4b1bf434f8ce91c9a10f4346818919da12642658a748e430fac698471b8b9e33b238bc13107d6028c6a0469f8d3e1e7a0e1c2ed03851c4e27385da8e1f12545864483890612246d543f587ea2fe2386c0450e17121460243bd8e1612441de470b957a124c547470791b20ce42ed43ef8b6e0fbc1a246ff8cf2257a2c8c4890b210ff61e583fc8dfb12242428d068df7121c2c884931a651be624484851b2d0e961d28b328def305c2498bf28817102c6504245848a328a377c4950bb51b9627c84ed1c190fee1fd8c988d7b0bb435e46df89e613e4624457f8afe2df21ecc94716050e0e58284e916110d9e1b383c9047a0f641c146d7890e1daa369c99b193d1b362448d7e8d371f5434d46c98ba202f2362c4890e15169627b8e20884310841a341758b4a05d43b346c38a5e37a2352cddb09ea3792350cdcb09ea370234dc4831bbd0f6e6f084e91bc90b5e16b83da89e313c46f44107820e379a34cc489090a362234acaa309ea2ab2343caa309e22aaa1fec3e905660bec13083fd059d1a1627b8b6c8a2f154c28b894d054d0fbe30e83ef0f9519ae0218b288c0313dc62b4001889200020bac2e302e916961e585a50c0105d60ba86708cd3012c0b840e983be03a2272c2ed04fe1c32037c13705ea139413a806f1dc503162f880c483370bd409b80db0db1059e6e581671b85024e24080a48043024c0cd8020850f076c24982868cb70bd434344b989f212e22f2c0470bc9195e27c84f3174919461e5849911250e06226836b1d5903461e581bd04960e04068842a8c9b04641648014821b04346e0464b8222252a100c04b0401071e0e38c9a8c7f010c56a463d827235ea0c3c4f9030d15a672c85688c6b18f41398a9504fe3642295c3470a560d12317c4f309ee36ea136c27f04d9189e0218c348c3f010c0238bb68bff09fc2fdc9990a5606e22f1c40f04c5172e2b985e31bc514e60f5853909de172a245c4830915178e2b984f71c4d1756023862e8b9724bc653428789ee0a1a202c8b908090936787824c8b5f0bac35e45a98b5237222acc1110aaf0d5421243e387c6166c6be452f89f213d46fe450189f213d46c4447588ea1d62252c043008e2eea1b8c3711df9122e24484851b6d0da61b48228887f111c2ac43ff89f21dc21edc71b1bde13a46f5428b8866155c14581648757220c15f86730d1a172a1b2c01110ed0cf627480a4867310fc27684f71a7d000603e836300020d1c1e1826300730b544214001871a00e400042bd84fe187a118c0310c15085e09880470bc63b72084c3cb0985004600888da8153139c68140a584fe2322008c011123101c63e78501015100661b285d48023042411882eb053214bc00c83ab00e22cfc59e82bd02660e442618999075e23ec008407185d60a640528011042e01c467342bd967e2d3459e80470bc616ba10bc33903b20cf41a340a5826e1584175848f065201a44cc837909ca1be41ff863d1016085c15e80a487571584175848f065234245a0813706720d1c1bc84e50df20ffc31e880b042e07641ed80a58cfe029437f433985320ebc1e687cd03b20042084c2310a5e0064175810905d60ce426183af05461a2c72c8687145e2a041d58a7886730bac19c8607091604dc2fd4339969e34646a08cf900e21292084cd091a4a2d040ed833902121f322fdca791a2e1f8434345e3938200420a5c27f029516be0998edc8b1b010c5ec454f85ea))) (q (q (ReplayFast.packedGroup 6 0x13dc02187af0c5631021a5c27f069614ac1e583bd0082305c27484ef182630543f1815f0722091411483490266141460743bd879620dc0f587e302be0e441228229069204cc28287d6869710ec27b80ad00862cb2136c43b046a09b45f9834b0c5635f21a5c27f065e0104301432f879614aa136c4f70b1105d6136853504da05d40b8832f0b9e0ef4550849505821c7c55285b306962a9a1dec043008e29445228495058226641bc88b514550cbe487826d82ea05c4136832f0b9e0ef43218b00877b010c37b8ad713320f34261837915ba2b0c187c1a70b4509b60ba817104da0c3c1de86d701490ef609f834903050c3e052848f092a0ed40218c3b0b6630e418785e084db05d40b883bd0e7e173c34d826d0b66129c3388d81033a361a1dec27f0bf617520bac1750b6214d41de890f0bca292c55086458582127c212811700a617cc00b45e58086102452e45b182ea05c42f286450b611bde02189328c8b0294249870e8b6317940ba81710b6202922f2c5e5091202940b845e582ea1c9c39f804307e9094e114834682eb05d41298535943e010c511425382ea094c29a8493155a174e0218a5c8a6b094c0ba81710a6a130451a45358bca0f2c0218a5d098628ac4758a5a894b011c575417584a605c42528175092614d437b8041195114d624981750a691296049817084a7094c197caf500862b3a129c90f02e21cfc0ba85d50eb908be0208c848127024c21e4171865e174c12984a5020205c4322827f08761bf40218ddb058208bc5ba46fd887630340568b22894b0cbc2e98253094a05c2129c6fd0202094c13f815484a7011427c8c0b04a62b4237ec1550512260a2e9c5d30dfa05c60b88aa28dfb174c0aac04b02a9174e080832f0ba61bf424a8899094b0a2425246fd8e821d1c02186fc8e8f1cfc56c474189360af22e9c1010912012c022873f15a10cbe197843b05461d3c3a98b03154609fc2e98ddb058208bc33e45d38eae1b82197c101065e174c6f78b031546124c39fcf0f11cd174e19781010e7e124c2e9473f865e0404021873f0e810cbe0258747009601145688a4b093e0cbc44b867b1ce6239a3abc27f0fc637a409989808ea71d3c27b85d28e9f13d427c85d88e8f011437b46d39306129625286d28e83294c3218c368e7f294c62581db1c760af424c8c448e53093c3948e4e8e5f19b46c2429b8536372c2748dc6887f177475c843f16b50a86023879512ba069c59d4243857e090c33886731cb21a3444b81cf05411c9e3938d7c84db2a2457a826d1af91c9e3218a8882eb12040ba4725887a19dc3ac8e59014a240454947219b96371c274859288cf0e440af84670a7901861c7809f00c11c6e0d3879511763c8a049c09309951c5e54f85051ba11c466ea84e91bb11c1e55484e915591bfe6e587111b8d1bf66e78aa30c86376a208ca3d057a2e3a206c427081a104237dcdcf09ee3872372c2bd16e1118e6bd8dd115fe118c5b841d99ba2092407283ab036a0ebc1f78dd280f7076403d45818b022aaa35fcb731352377a352c27d1bc62c046be889f13020de4099842f1bbd1a8635084e71bf216cc6f946a19bf616cc6fa469f858209f445781cf1d0919be6c18587094e361a317cd7d05d62a246be843b070d0a7e1a481b9053d18ae16085128ae317fc2b8461b8172129c2754607826626b4297432d865a373a11dc23b1bcd17160bb85a089e313541758e8081cf039c58142538582094a237c4f11bf5105e41784d4882b1b942378dc0828f051c47242038936105420b82028b8335e46c88b5d11de36522dbc2ed083116961c8842e861f039418789708b4704c441a417389aa1a04348817285d30b045b940cb81960ba4066459392fe2a7447a8dc28a8712246bc447b8896129a0f4c11d0191077613e84590b6e07740cf8edb0a760de42a181e911c9077606a81dd0c560de4359847a8b1b04cc0a74579973625746d241b38af206cc6e7457989f213b470d42f1806204c426a82f10c15158e2b18b728aeb04cc3e94531893621fa16fc45105d61354340869104e2207416f44b9897214c22b1c6d712ba35f22a6c6d711021aa22a2c6bf1bcd14c63378b7489d737e42758de88a5f16fc55143dd87ba2a9a293ceb90bba15d44b04187830e148e6bf84eb1b09107e139827106f20b8c20f451f808e257459a4443888613dc2768db88a2b011c36245118eb239642ed827316ee0a0c51a43db918e0f6a285c4f50a5e13e433a83ff135237da280c6a509f21692268cb5b0e0235f2267cba309d22e9a264c95d16e513164ae8b708977263c4ae443f862a2de216dcb7716b628d42648b7882bb033416d84c502ba020221bc1db0e9910260ed8750880b067c1fdc45901ca0a0c46883fb08d90ff66ea8df31bfe067455443fb86f2158a1f5c49909a1075e228882307a21b0406c80cb019205f408581d6875b012c4c743a789320a021bdc1310912213c478435388a20d4a1b2c4510a8d0d4e06682db05d3042c06c85d68517115c14542cb886610fa161c8b307f507360e686a0854b148420240b18aca02c202fc00300bd0a8e28087ba846b18bc2e0421b87361e6210bc4370a3d08161d6823483af13a42884153822e0d4a007c00f0c0d049641c86910b2e124c27488331d260a8c2bc81d705860ba42e240558a8a148c02a850a8227) (ReplayFast.packedGroup 6 0xbd430542a58dc21f8c465833482e32bf408682c3054a173c0b842a5854a372426183cb02e305c46df40e781ce026c27684f908760014021832f015a00a4600432f80862c8c2af8b2885fb039414181b482eb157c0c140e7813613dc002804300ba309a04dc09b0896114400280070a8636f46bc8dc311fe10e40ce80f51cb21adc0cf8dc907f6371205dc495015725740f7409b813602ac05d817505fa060c073810085fb02ec055809b065e04046be8bf315ea35ec0208c85079a26645ad84c306f200c417684230cf619fc35985f700561fac2d98d8101ca0a0c17e432f82ea02ec0558199065e158c187c49506ca0c3c1d285b313320de4288432f9b9a1254262430f86ca08c616f8b78841712ac0e34199866a0d940f74175817602ac0028174817702ac04d800500ba02ec0c1804b00860404257895d1645060e1b3813e8177001404d80ab00ba012c0218047017604042ea8b1917ee30041e6899909860de460181a700f20f5c1058bfc817705040c18c29164230dc3fe81991332129c2d98379187e02ec61c4183830608c41208365033201e42d98b248483151c58f423186ca2caa0c1c521094e060c61588b113322eda091cc3b094e30fa02ec04300ba2fd2055c09b000a02ac0ae8231024604045f98095045d048e34c80e7012a0e941a98123107603642eb8623022e2132118cdcb15fa35e424984c116dd0576002814702ba040404a85d482bb08c40ae851512b9057600281470462012c25d809587720f2c0ae8123012a0e2c040423180862b0c2048b2c83372c7c26f8c34828f010c02588b317ea30740a38c2681570014055819b07c635e42688d7a8337010c5fa8bf717f20fd43808b188157026c00280ab033607742b1836516fe0904563420186ca2c6a0eecde106ca2dea0cdcdcb15fa371c1208dbe8157026c0028043015605040cd81dd09be2c820eec36504822b0a0cdcb2d06ca31020ccc18318762b5c590813309aa0bd4118418385be0d945934141987a036e1b28b288157010c60d8ad31832309c58e8131015600c417680da8137026c2af810101ce012c0218199098e2c8a073c3cf03de04c41b2833507b207bc01880e7008a045c0a0819b056e0e9c60840e783de045c0a0819b056e0e9c6f4409b800a026c0738175821a173c0ba8dbe81cf017401440e38342038c06a409b800a0b0c0738dbd1af2372c08681751b7e17341e58ed3068e130c5b7849906f2372404d8dc482eb2bf40b8cd7912fe232c5b740e78096010c0148c2715a6306460e84370c821a440738c1b028f0f2c2618b1d11d63092073c6bd1639021e24c84551da50176021804b1166306460e83cd0b9e26642618b1d18360de41878c2480530804021855f17e90016014844f089605c4002805d0b7e001c5448a2314962aa45528a9f15460d6c08b82c9028e021c1bc899914c5017600280290896113c02e80071512292c2be8aa880bb28845128a1f1452289c244835b0b1d00160b880290896113c02e8175000a2b4457f80e70bfe2482002c43b000a148c6bd8d810b9e1a7c6be4005849e092421d8005030614ac1da85ff075e3a1420585650d49060e21d8462800b06cc05c8545000a03940ee84ea82eb01740b880290896113c127824903062fcc6bd872702ea173c136c0450d99060e227818315a22bfc58284890cd9060e127844b0492113c0c1848903ff10f405286771baa08cc60441758e4a1ca20b8c029089e05c40038aad0e0e288c5258aa9018f0d6c06341718052112c227805d0d3205c42218bf30e5e35ea0b8c69902e211a41c1811701ca175c10b4171849e0924727821d014a09b457f405d800e00a6014817102ea017454f843b09f213cc5128ab3156e12843158ab080bb05d40b8802903fe35ec604832f15fe302421d8dcd058201146e780411936144c0dc8dd706922dc4273805d02620b646ea8505031a37420ffc171005204e421d80ad063505d60b8802902ea2a7c27b8ab882eb05c4014817503fd00160998117130224dc002892486972c2427a8b02864b13d42ec41ff887635ec57f8dd918120ffc37d84ef1bae18ac6e68041077a130a0bac4f70c4d05c60b88029153e00a40b88043149d05c601481711af605d40b8c171005207fc1924183843a060a192cc09064a0cbe02285cf1b9d0c9657f8dcd092a0d2a0ffc0290c7e05c401481ff0b9e22520ffc8950086011c6148bb7092a0b044cc8b1f049a22c4616832503fd05c601481710c7e2bfa0ccc04b073905c60b8802903320cbc2cd8dcd0697191460442538722094a197c043081230d20ccc19904db376424984c116e1066644a8043186a011c5db83cb09862c7c4758c3282eb00a409c41718c7a00a60148535005205d40b8826d065e243c0cc8a4b15420b040208a6313320de43068a34833310ec0568198865f10ec12b8aad154213bc1608513155509b62e78257155a292c2778aab00820424444425789ee174a014c17502e200a412b826d0bfe248c2ff86f684db10ec1368243160109b627b804315bd095e13f83b504ae2b44197892084af13dc19784a4805309fc0ba843b02e200a42ff83b504ae14ac1d78e8510d9095e21d84f30086011c5e1862b0ff900a613f8175087605c4136834b091e14ac1d78e850b96302c4dc89b70082057c1a482570cf200a45b9448f8876)) (q (ReplayFast.packedGroup 6 0x1ff2005c03b000e00ec22584510016125403e88030b2639cc033407d882a14bc25c84e5036500ee005803b0e6e01e62a380558096065201dc00b00760152033c21d1cc5018635d8c0c80ab02ec16b8415043a398c33b84d50c3500ee005803a809301145ba403b8176095c16b400b801600ec003844b08a21254024824900aa07fc6de86ef01b50156225845100aa37546de84e703b2375a02ac44b08a2092402a806908160b0c1d583af0a550156225845100aa17fc0a582450816072c10c4055993212ac1124049953e2a7455282bf0d3a05b201dc44b08a2125400380790106027c12481ff0e41002e02a80610016010c01d8043092a01242a38a2b014a2c72024c49509da01241218c22809313b40338aaf057e105a005c06100aa00140458049001600ee61884ed0481002e01d8365092a0504194807d06c61d7c005888700722c9201dc4ed09e600ea024ca5909da0122045c04300c1019e27684f3157e129c560406180aa125403080671812292c1218c0680cf1254033808b1baa36f415f835b04161fda045c1730116151c06d408b892a022c04e82431b89027625b84a70d41022e24a8331011614841218184811708942ff80410431019e24a8aa9153e2a740d482bf0cee105c757807280c30154002806100ce151c1878b7080cf091c16f80670d42129c6f880010489019e16f811316f20a34294406195522a7c16f807309ce0dec51a4055800a0154030804302d2019c2a38a2b011630d43218c26811712540b486cb1d721b1c3578547008e28ac00681db01463c8c271812b025e042c18d80cd0392038c0cb81ed040e07f4104808b0e96190c2cb8c2280cf010c0b48495001a011c2a386c70c8e1abc59681db01461c6c79184e3025604bc085838b019a03240e4817d1322065c0bd80fb03da081c207803900ce178c04e81a1011502761fc8739042202743a487430826156a030c061182e304c03c84e90401018624a80610106151c21e8677013e036c6ea81a91b79036e3218b6e813f2ab455481491539020e1db889b0535018606d8055000a0d945bb80390bc60e941c7809f07860d040f280830446081403040db80aa00141db84690002018e020883680ab125402a806300f205a42a386cb087a200c75c86810cee1acc51588f511c21e044418931033e30641fd8c2480f3302460b8a4b1826301c274864280c70ca424a812502d2036c2a38a2b0336002e21e868105061f44005840104e1002e3658eb901c6200c359828301ca11b42f687d10a9201e41c286ab00c6002a0b4c4ed0c01049624a8c09182e292c609883905be13a44b2843902d21a0460886b3033e0fec60a405580aa010c24a81251baa37646de8149857e0522092c42908ba12542788183087a1d64340867704e60de409282a507fa06741198a9c824b125421e868104e20b9436386af0a420d1c464860f075e372c4d88dc7072a04920c1c3b70e0e11c40e5829a80ab010c22e849504c6060c29083b70d8e1d64360819d07fa01545564263892a07766ea8dd909d213120c1c18315520b140ee418383060edc1b28b7c8307001422e849505b20d9416d807d06c6117421e86811c9a3b5422c818304c60b54132827704e60de41a383bf075e169c1d88b7e85b31c1c162c217057304c42db42a9808a379a105c4e70416375a152cdff063a3722134c0430669097626d8dd284af114430d82df0365091e10582b91ba9031e0638d78838f187c0e34231887a00742658a5483ef0aa477b81bf84ca0dd413441ab92ba1042004c7590d6e1b2c75c843d0bd61a0414180e511ea067446889710f021f04235827108da002c004812f063210040df82f70356179c34b41cb84fa0afc43985a10ce2067c72c86b707f501562cb80548307103444541718be61774035c01700d61d320aec4e90b2e121426e4155833e20020a4c35b09d21fda073c4e90205026e249833c80bb126429b403b987a315416f84a718a500c62538c448057010c3b24005800a00ac0188a89153a00ec2288a9f00ba0554551855f0b02060c2908aa105be01ca02ec7070abe1a5201dc02b0062001454e845114962a240aa8aa30082157c5318a3506ca02545504031800e00ac002803b09f213b412b803115162a442af8a96806313cc27680310cd2157c0c18abb156a2b0416f84a7157d00ee0158909013600ac002803b00ba157c0c1804980860122061c3590129026e0158909000a00ac018803b0086157c0ae804994a20d94515403b805619a2018c043149900ae00280b5013600ac228844f0896105414d85cf0522091c00387311af2370c1248dbf022e0b1407287b701861dfa015c09b000a039c0b8802b02022fcc2af80410886161c64284ab1b0d00ae002809b01ce05c421d802b0092157c03e8183022607dc098835305b2050c0a4899104ba072c39d803b0e8a1cb4027803115a107de5b8823116e5044e2af843b096e24ec25386a101ca15fc1a985d71322042c381883a809307bc1ec8031079e07bc098804903ee24ec253823a8057001404d80e702e20a942af8383022611c409984d503c60bc404a8217038e00c417a802a85e3039c002809b02e20a942af811308e20e0c1ed82f1042d044e073809b000a05c4152855f07060edc76f849907b6044c10b42a583de0d2c0988031079e0a940fbc1f709aa) (ReplayFast.packedGroup 6 0x17fc55040098016002406d40358002154c22b844f0b7203f401a853b04ee0e4c0b24009801202e400580c7000a26d402180cc8253089c11540cd8002049406c80ef1b7e2a8413f80350939031e00080050172002c2278039018e09a201ac55308ae16e407e80350a75031e07883608173002c06d8009018e010c0058ddd1b7e09f405c40c7801602c413440b98d7e3772004c00b01b611640008005001203bc2a985bb0a76000400281af01dd002622c8001089e14840058129001236346d18ed904fa002c4cf8d7d101220fc6d484f7014e3a2c38f8e4f08020c241638351018d002622c8001089e3b64094883f0086002203dc44f019a02e42694009801636fc6ee8aa100160024005807b02622dca094c00b0302010c000845905de20fc0058ddd00022a842af80098a020022005c0430015035600084570aa616e407e853b06f2067c09280d901aa18cc71f86810c6a11e46c54125889e058406440fd8b721efa078c38d0bc503be078844f023a07a406680ef0cb1038e000844f02e5002e092800b01fa038c0228041025204046bc8c85037226641a4837903cd04a60948135021904a622e85610002113c2d98173048a2a9c2ff816680ff1154000844f00fd038e000893b008a157c071400b801604966bd849502920f3a005c0fd025601040928a89020235e464281b916b60d240054125808a04a40928aa300920ae46f34125892a049413f814d0bbe2dda0a6c07b026217fc1d2412b800201142af8de7020207bc1768131025503f602180fd079e35ec6ec8491029300042af8dbd16e204c4227852704bd050613f85de82772a9451a869507b9030e09880c2825f177408940fd81fa04bc0228135954609fc2ef8b74825f03f40978a8904fe177c5ad412f81fa0f8c1218a3512ee0afc061412b88322a8a092caa5038628d207ec3e301fa04ac6bc810d0002113c5b78131024904ae00280b1000203c41f1844f008a04040f7819901c6032c17681310dc2064c0ad85bb029903f607e81299b8635e45b782ed0262106454e41258a4e044e17686830d2605bc21140c385da000422780c281fb02c4022810103de379c0cc82ed0262106434a40e39afe0b7c6f440db80863732063c357036d030e0dd88bb026902e62aa820c8163157c000409d9852293c6168c33090e141a041cde91546373c07a8de680c71c5c6de40618896017201dc3cb04c20d02005c2ed0cc9000600581010076000400580610b9e3012030c00b00762fdc5f98c0109da01845ff876100c62fd40528a4880c72fcc27681d716310186005803b00022fdc002810111022fd424c8c010b9e301441c84cb149100ee021800b000235ec0308d8300c61aa404e800b0886002c00086110d02361454480f50cda36046bc808300760ee4068803905a20082031c00b0002018c04ec5cf0201018e0058d850002110c0808d8915ea018c0634061801601846bd409b88a205d2031c451018608ba030c0010932002c6c28005151222046bc84cb10723624144822e8017002c003800b0896114400080631826301c607848901360874030865d1495026e2288c070b9e302460b809b1495018e005844b000200140418063043a027413688031ce601146f58de7063a373a04ec54503660b5c13e873d05c6010438c8525193d018e2e781bd0d32018c4018e730082326c652831d1941020e00084510882020c0228dc08107020c1598345068e0b4c1bb400b8002002c04e80b1091202e4391895d163d02e62e7819a8163000404e800b0162122405c87230177257402a40b9817225740498a2a8173173c0b440b1813a00140058001091202c405c875912ba396401d8b1c816302c405cc4ed02d214c461140b1808e257458e80d1162502760058489000202c460b85cf00c20272058cc13091213a404ec95d1635002e021800a811725745c2403b85a21fbc140827703ee04ec138400b801600ec000808b013a1aa4055849b0172186c07e86070a890276045803b096e186c13680aa811700ec16b8699015500ee00085cf0d32077434c8001001600ec4ae808b01262a9c5548aad066e0d6c06c894f02b9022e21e8001049e126435685b480770edc012c041021220da005c00b021a0004002800b05a214c47568881037e0b5c1f8802502160974002800105a2002c14081f708560b8c3f782770a620b5c2a6860880170004002800b091200ec4ae8b6e81070ebc1e583c90de21bfa01dc5cf0535002e00085310a9a22043f782770076002c38840678072008201dc95d087e1b2a005c471042e07c426a40018016068c01d80010016019c5fa8c0117ee13b403ec6431491019e021803b801604040058d8517e600046bc835b1af62d6c176873d04fa3604225800b1b0a2fcc0008d7906b61b5c15f87f70016110c6bd80011af218bc33740018016068c00584510002010c3b28c0117ee2c642768700800311440058d7b0dae00040c384d08003002c5ad8bf308a2001436b84d10b0e110c3378d87151217a46c0804100023212015cc1f184a11ec610400b801604a403e802b0016019c003803b001615e44ae8b83164228ec3368b8c80fb00ec00586d71542302c6f08dbf1b9a19b41ed85ff0aed00ee01d800b0056019c228895d0c25019e21d84ed015a2e6a01dc00b066a002c60584510ac60f6c05880410956)))) (q (q (q (ReplayFast.packedGroup 6 0x96c3f7888107020c1c13b8d8316b608546bd401d89120004018800b089e007403e80ba803b00242e7801d0062002c000844f0776257400e85c300610076018801d008a01d42bd404580f6011400580090002007424d8031089e01f402581aa80fb02b432b407b8012173c00e404589120024002801d0a6200c40058001089e01d42e4804480eb173c004401d803a00c41d6800b003a1b8401880738002113c05d40458096022a00ec009000a00041c080310016113c00e848b008a018c023895d00e60a840728a2c80e70f2c125834506f20d24053865d14710076004800500020e04018800b089e126401a8515008a018c00e851e80c702b424640458012051c018c04516ee0114004848900160004227895d0476173c0184045808a002c214807300f601d403180830dc101d600080730d52002c227895d0eb22df451a819d16e1018e005845b0002113c00487b3008a01f43c8802b0266018a039c04500120004227849900ea122403980830b26257400e8b7081070114004800b065a172434382890da501ce02280750912002424c800b0002113c37080730b2625743724075801212642e78001001200d4022844f0d3201d42c9895d0bfa2dc203ac00b0a71018e1e5852b068a0d240314045801200140008381020e002400280010702002c12d86e11102011403d401f84fa029c745871f1c9e10041cb8309058e06da005c0090002113c3f18005003e002c5fe8a55164a313461682f509aa1a0432d827105f2307a005c0010012001400f844f0fc61d8403d800b093614c42e7808301620a1403a8bff17ee26a458c40758162039403d80090ec2027427c82bd0171002e0048001089e1f8c00f807b00ea002c33480c317fe03d45fb40c38012000400f844f0fc601ec03a866901ca030c025809c818700040048005003e113c3f1876105a21fbc1b68295064e008c08585d700a902e619b8c2e816324c461083b31831027660e8c4509ae06d2041ca4f14a6293427c823080f72fcc6088c0905fa292a039c001089e1a544ae8a34803f010c0048001089e1f8c002809d00f614c403e80b1003e379c6e88aa51be22ddc1a8854e803f00040c881930012113c3f180050a6201f41488521085201cc0728083019203ec0b1801f051235ec0da8dd281070024000844f0fc6001408d84e1010502c624d8ed3089e1f8c26987090aaa07142cf851d0e6610b421984270cbe0c1429e85830569020e0048001089e1f8c0a180050322030408e85b90f0a1d8c3c487eb097e2de2039ca9f00e628d44bb87e480f702740048001089e1f8c354807b032202c407d80c9021602e4063824900fa030c3028082818f0024000844f0fc6027405c800500f6064405880fb0192042c3f78277008a030e28580c301ca379a022c0450105030e35482a30a16175c5ba40b982762a7a058c009000a00042278237023607a406c816300460adc16882a900fa1aa421482550ce219dc71f843d01a60a8c2858574813b00242e7807580120004227800500f6064c0c8809d00ea057c1c881af08ce08b4400409d8322064c2278237023607a40b1801f004601fe1e587c3074501f654e8dbd1af2371417e8dc280f335ec00e8d80806b173476940318f6a37d2015c04103d5002e27c84f718950026004800b185200ac3b28030805700ac004800b1816000422784f909e613dc61b8c3f1882001452880ef0ae203f460d803901e100ae0048765001600ac018c0010012113c590895d17f100ae00580090056306c61c8c2904fa302c000844f09e613dc620812313522c82015c0090016302c000855f08bd002e04e8031000a002c004802b006a30642d68894806b00c40058009006a121c0ea834d0c86294a01ac09d0062002c004803500fa2fd201ac487065616b40008c21031a309c0ed8b1d095a044a015c4f709e613e400080ef005630ac6198c35072203f2015c4f709f2121c00080ef00561b7c625855308ae16e401a81290a7601fc111868b025900ae27b800101de00ac000844f180a1eb42d980d4805713dc2798001089e00ac15f841700f216cc05c407989ee121c03c402b88ba00042278c2702e600aa04ec00b00960024018809d183a30ac62189a51645027600480310016033404e8bf500fa2fda04ec0090062002c000844f0a8e121c3ac8e3f1c9a394c5158315013a02c405c8b90813b121c00487591c7e0274063864311c2307a058c001089e129c24380090062002c03d817d0186002407180db03b602c2071c487183e090c52a40db8002113c24386c7087a1d642a386470d021adc515840502f503360048001089e13dc0668bf517ee2ff43d68c05057e129c2398bfe819b13dc2798009018e02c424380cd0187293c60c8c2d057e030a066c0e30173121c05c8c20818f00246128c3318a2269459540b1890e0024000844f094e309c61a80798486297201ac001006a036409240318162002c025800900620004227807917f500c6000844f09f213cc27b8c2b17f6312462582df0061030e2e2824c8173090c52b400b801600246048c07057e2fcc0618b1a80170024604800b090e02c4606821f03dd002e0048c1500122fcc0048001089e302416f8c11094e305c2af8c0d09ea0662004c00b01b6010c00586d71afa09a400580090002113c0588dbf00821ff42648de30ae6) (ReplayFast.packedGroup 6 0xc026859080b7122441e848100b6122402e855d0d890176020870a80b71224386898e8093122402487f1090201562d5855d18e101262438d48808b000448b403d85f60f1c1f4402b808231da012c493004a1b2c0d381db0bba192405b856a80532f9c0218d56804b124c00440238082320200fc4a7089e0fba004c01f004600241ea8b7080430b244b7864c8013007c0048021009a0ffc6e74009803e008c0268dd909de375c0048dcd09860f2c0e34009803e0024011804d1bb213bc44d8dd68047007c010c0011a15007e005801f00420f540f740218012002c00f8e4d1ca601340108093004a10f434083cb068a0d1c1a4837908fa1fda00fc00b009a008c00f8048804700a4011800b00120084015804d07960d142958347069209dc13e8379007a0dfc31d86411cb219dc296403d8796224c24c850f16ee01fc18f82ae80430024005803d146a0084550402b809a00ac01ec111007900ae1e988888053008c005804d001200a4022834b021e01240b588d70c7600ac3708005088e115c07686c2809319d433e40458046002c00480490052011402683a502d60884531840b0082001412987b08093002c004802300520114087804d0796224c1a3849906f2130c3c884070a1d01160268b0915a213bc5838109124100f6166882a806318541af4029805200c4087803d04420ba4188403d946a25dc55082ed0b8d00c65808a23158e0bb402d402b8e0a13d46fb4029809a302c60b8ad1058213bc08784a3182a0c0c607402592ee2ab40328a628047002c011811110063a5447886c88047008c005804d05ae0edc0128c1709d2304a011c0090016008c0148c0b0e3a3782014c0230012002c4018e95087a1a0401480f70ba212f2014c00900160134127809f1495008e005804d07b60b5c10b80218262007608985dd0289002e000800e80130004007800916de36f4005804d07aa02cc1bf829b083a037c31d8dc3088e001422b80ed1b89002e0048b6f0002003c6de8dbf009a0f541bf812f039900260048001001e002c1ea804d1bb20ffc27484ef1b9e37544138dd68013002c000800f07aa002c000800f009a007401082d70dc211343f1800880430004007804d004202a41ac838109521264122811102420aac0a183f2804301341db837f06fa18ec234844907d6115c0768470803b002c000800f003a007e098804d02220c8434a401d80160004007804d003a0dac46c857302be378a00ec131009a0444190870680172c6c00e800b00922c6c000800f0222109431480411dfa2ccc1ac8b7a80170004007804d16fe002c10b83590749007658d8b7300920074000800f0222063c420862901ba157c1e0401d8002003c0268b7f0a1e13d410b882716e9002e000800f009a13d427784cf174a11343f185750002003c0888321147900260048de9053a2a8a004c04d06490016223805c8003002c0008005004200240258483031a263a004c00b0012000400280870b9e122a002c01d020200242e780010012002c00f8023010e007411a80051b3a366c6cf81f916bd00160008009003a002c00f82350046001400e80a5121100160008009000a002c00f8023010e0e0400e8d8b1b2a17045ae8d9100e20de411e8d968047002c0008009010e00746bd8b5b1b061fac17a80291b0e055c2e78d88803b122400e40218d52063434c401d803a0084011807d00e50086011802b001200040058021003a008c018803d031a126c227846f09aa132c343403d8002113c37080aa8063008c1e7402b8002113c05540238012173c011801d0002008422780630056257418d402b80c6163400580010012021c227895d01262902011c0090b9e00740008021089e008c6eb8dd916e213bc4ae402380020024227802312ba024c51a40238016000400480870046113c28784d50d02208432d8379068e292c1e5802a80470004227879112ba2de200ec021049e0004002800b01de08dc004844f0fc6049c22b812509360d3c0608323041e1f7c1f8801d06e60ea41654021801600040048005004200c4298818d0d9d0086010804500ea0aec0008005001603bc11b8009089e096c1688881007200f4011810b00aa019c0d380af172201e45ca40679c3e137c5c94055800a0004227800905a2002c756836f00ce03bc11b8039007a008c0858461124e106c1e380a10fde09dc20f867f1ca6235c02a407982660a4a03ac0010012113c3f1800b000a0494093849b069e03040108075028d01160008009000a0e0401085cf028d00862448045079e04340008005001603bc11b8009089e0b4475687ef06da00e41b7802104ee024401e892700460b8c08582710cfe394c46b81ee80eb0b443f787d9004501160058009000a00042278381010e36f46e2813300522dbc06582f509aa1a040f185cf04ea00b42d48379012e140c0aa83428053002c0008009003f021c00ec5cf04a5002e00e8333003a040400e80290016007c2408001001200d42ea401f80122fcc34c8d7b03622172005c01d020201d400e800b046a040401487591c7e011400e8329003e23845468009014e0de412585d4803f00a4005801d101236744d5801e808b007400480290016361c5ad8d7b04fa26a443d8d831afe12640d8823500f100c624588810df100a600e8001005200740058001001200142278d791b0e)) (q (ReplayFast.packedGroup 6 0x177412a874d04f607cc01340138026014c02b401383f6045c16480310316004c01680d2806307ec16485ef0ce600c2009c1fb0592004c018c255005b09ec013c05307c200c2009c1fb07c20b2433986771ca6054c3a6856d01720b74379803f00a60232005c1170592000c12c80bb0ce219cc33c86771ce639642f78e530d7218a40c58013002e146c3a683c502b20c640fd83e50426002c016843702a615b400480b905ba00cc33386e90de61bd437682970c9e00fc31b8ee5004e0234028804f035a212407581c10a960e641cf826e805b07ec07c80158e2a195400381e0801707ec04780cb099a03e2001c003022e0b2400582590ce617bc729806a8017000c00582c9002a0ca41a4834306f200b43f68254805b00b4164811704f600dc36e83c500da17c4320874d03a6010423b406d9cca022400b4037822e05c2016c2c9022e139c06180c50aad002e001811d002a018c005856f0942001c6af400b80060b0406a8d5f04be177435840038b560054000800b005a341c0018cfe805b0054096400b84be17cc016806d0e6a002a016c25f0be602fc12880c901da1a2413f827d0daa00840054015865203cc0ef811705921d3431d86410c7217d42f886770daa004c00a80171cca1cac473825504b20f1405780a7062e0f8413d859702b20d7c35386a31dd601dc23f8653006e15441798099026e00b2079c0070b7903960478a9881bb00046a140db9b5213bc6d340d7800e350a067c0091b122fcc5448d8501ba02f2060c0070205028e2b78007010702c4673405b80b615ba02ec0071af101660038008809713b42738d5e808f110c004804380c613a404e403b879636a2012c0bd1631001e003800100862f8c0218007004a00ec0258047079a0ebc000805d00c62fac27b80ce8097001c000804317ba009402383cd0076001c01e83af00020174031809d03b60f9c17688bf0d1e1abc41940478076001c0008043098601740258bee8077010c003800117c6010c01285cf0796130c3d7800700f600ec02480591456296c52e8a490472295a01dc00117c1009600380010086011c5d74007808e001c02184fd17622ebc02f82871789001e021800700762f3c0418c3317c601340128c348107001c021803b09860f3458f8be30262028a01dc139000f001c01d891880b31264041403b8076036c06e8007121100ee3f980078086001c02c80c107ce04dc06b85cd07961ecc261839b17d6126408a803b01062f8206bc05901820f9c09b856f07ce010c5f58a4701fa03ec5f040c180b204c4021800f01b6037451540598182035c02c890881af03940bc81771c862012060c0590086291a02cc0c100862f740608043014601642ff8be080b3173c02c856e8183041400740a3814603cc402863b1c7e018c06b8177018103ce0ed806302f2039200cc4470032157c1c88553051e14fc0e280f3047e13fc1538518807b000409280010abe0f9c02e813500c60f3400f83a1026616b4279803c826b00042af83a1026613dc2d641339aa60504542412f9312040a096c04d10a104ae0048ce68207040c6bd40b386d2145a041c0831cb21d9c08a83cb05c60adc13a89c30165044e06f827d0cc624a433d830d0da1041e17686830d26108c0e788be81c70de41d78106817b13a408940b781563a5408c82c901c602f428480b68253222c1c6854081ff03fc77e4107820e09d207dc55f013a039e1f380fb01ce018a092c89106b900f60218bee807700f401d402589de009203dc1bd00f5048e224828a8243019c442411d808e002202fc00100bd046e004858a81cb03940044113905202aa022c001008a33ea087c001001233ea037c00105cd012e025800117bd012e00084f300de012c5f3406f800201ba07dc93b0abe02741f3805901f6010c2d28d5e80b3157c1f38299013a03ec5f7839109862f7c02c83af09da033c5f5410d8ade02c6058855f013a3584274806f1aa5042e0208c728163354c228810b0d021a4405883e682172f7c2af809d008231cc4cc83910186357a084c0091af9041e73d88be820b037406d41038012354a07fce95015503f617680f680df03d41f3406580de0bd41bc8064809309fc295400980920022049c049012503ee024871281ef01241c340f58092176a078c04908e903be02485f881db012474240e58092053a071c049093d036e024817e81b3012431240d58092144a069c049080503460248e8a819b01244a240cb80922312064c0490ff1023e024808e818f012417f40c380923aba060c0491ca902ee024876c8173012438f40b7809203fa059c0490fed02c6024826a815f012476b40ad80921b2a055c049100502a60248e4c814f012425940a5809212c2050c0490969027e08183e6813b35740218bec812f010463d408b809220c2043c049014900ce02481170eda096433985ef1ca6062c45181050e9a00cc16e82130279020e024875880ff01cc3428b5a8043012408c802080fb19ac5bd407b8abe034404a40798792128409f823d07720fb41b182ad0405016e1e4813f047a222c02d862d06ee18741334075892e0fbc76f407380ce0f9a038c0490bf9019e000804d001d019651b8664807700ec1c482ce80c735840218bf080070004001405d80023554000856680b7016c316834480b70d141a3863110210126024800100b6) (ReplayFast.packedGroup 6 0x445f7401980020f9c1768005092e0a6401e89b500ea038c2174017801e00040028299007a02740058d6317c635b41ad830b00e9002e00780010146003c228855f000a220404a855f001e114400287e30002026c21a80631102002c009800f0002002c3a886188027076c0ef8c728023062473a81a8801b00240958bdf0dce0272002c013000a005400680190026030400381111ab60f9c3308106801b001403985cf0026001c2b7808302663542002c019002603040038017001a356c2b782eb000a004408880f71aa2157c04e804701fe2f7a002c0c1000a001c0098017001a12742b789b50162086c3218d50802f004c0038a84801b00740608093003a004c00380250026001c6a883b90032004c06080071ab6018c0558e95001a357c11c83e6801b00142248019001a001c22b81290246005c048803902350076003801d008e004c01040258abe354200ec0c1049e09fc2958013000a018c10d84e9013a111c059401981ae004e00280c1000e00240098d79021e0094084804d1b1211745f986171b0a1d6c5448093009202cc19d4013800e043c026801c801b030400380130022003400c8009009a35e400ec55f019d006600680c10026001c6a18d5b1aa2157c00e809c801b030400c800d0ade09441f3400d8182001c00c85cf150a024c10d800d008d006606080130022001c004804d00323614221871d17e500960608007001209445ad40198182001c0048013002201340cf800d046a03645444013800203040038d4300262a1400b8d5104fe052c295856f079631cc03283e6802f001c00080b501062f7c2b7807b021500362618391000a094c4d98126800b03040038027003200140128017001a0f9c0168d5109d2018c04d810c805b0bd409b8431015203c43408e5304e21b6413b88f3022e13642b78d6507ee2bca013c00d002e009400c801d80220f9c09b864b09d2018c2e783e7003a15ba012c00500320274010c55f003f001c6a8401980b2003200bc017001b00cc00c8005001a01742af802c801b003400f8d4507ce1364010802500c613a42cb80ab042a1b5435a84650a1a0292012c0250ade03d42768d42804b13ec03c40218042018c5ee8eb30c4218a472c81071042259c2b74021817a2f7200fc0df003e019c5b6812105ea1d5200fc4e907a20092006cd4f01be01345ff80bd1b6d0016002800d0033001c6c0400d800e00140048d58800b0034002827d1256005e00380138012356a006c00b0022001c6a181131b05002e00080d6800b01641f340038016045c16480050602000c00380091ac200641e6800b001a001c0028003022e0b241808329001225ec4be81a50256358400c80130096007c05f8d5a801b002c08b82c9000a0c04001800d002e001c00cc00918e5005e08b82c90602004c27680091ac200562e7856e8027045c16484250aae17cc0e88017010a0202006c003001a0f2c1e680071bc900363fe83c9000e32a2005c00509f60b24001800d00160ebc00a8031016e00641e5801318e10066022856e802b0b24749878f053e110a009c00100be212c1808c9680170d14164834904b2002c0028677018603540038d8680170014164834904b219dc06184c31b4e173c41c8dba800b0b24001800d049e002c013834904b219c43398e590d1a0014649803b002636941a3837904ea0b8c157811f0ff60b82009c2c9004e0d2412c86730d1a0014066807c800b0b24013834904b219cc35c868d0bde002c009845d000a0a6406480cd0b5e0ebc1a38b67007a003c1c883e716d62c645ad888f00410016009802705920d2412c86770016000c127803f067e00541e4800507960da464b808f192900563fe8015079a023c6d38457045200f400c403f8026009c164834904b219c472c8677001600fc0038d7c807f00140038d83068e0de4308882100fd004e01382c90692096433b800b000600fc13e804f0026368c1a385cf1b6a023c1c88db2809f002c01f827d0592009c1a482590ce61a340668b64807f0b24013834904b219cc34686711cb200fc06483af084100fe1648027069209643388e590016000c01f8013084100fe164800b01de000c01bc52b006300c400a83cb09ee35f2018c7fd0792180a013c2c9004e09542b48670804f002c13f8a97004e165413e827f00160b241a2803101420464299803705322a4c01f8585093a00f453b40378592165401880a1023200dc1a2403f888a11540088001150500de0018013006600145474033800e00ca018c345075e000c36d86b90d22032400984470062145c2c28126806300c41a2402784fa002c00180270db61ae43488037068a0ebc06480130fbe00c601880a8806f1b6c3488003007d009e00580270d2200da01fcc93068a00ee1d783cb0192369201bc27f00060d141d780c914c20f2c547403381ba0042018c031192a1ff427783c9192d00c60dc83cb01b5009e0058027005b001c6c2402784fa09fc001834514c20f340138db5011e057c6d94027868a000c13b827f14c20f3416480c701ca2a6a00ac3cd0075004e6d183cb191d002e1648003022e002c0098313002e09e413e85ef0be2190436d851b0e9a0f1405381f507be054400a85510dd63c942ce856d015100561ef86410a361d3410981f502a600542ce401380160b24001832900260f1436d86dd0cee))) (q (q (ReplayFast.packedGroup 4 0x15ba006c55f013a039c0024003825e000c00283e7001a03d42b7849900a9003600583e70006003400280f50ab215bc24c855d0672004c03140038006007c002800d0abe027427485a500c500463bb808a801b1fd4001800b016a00440568629000e35442af800c8023012c04e855f1ad213cc6a8400387ce00440978015002e09f4295800304a215bc1e583c900c613bc0114003825e002c1f3801704fa14ac12780b5000a000c128856f07961f8c22982b11271005e00a812f07ce0014001825115e615bc2e7806309d213bc04e82b11add00560978011001602b431480711a9a1b8c6ac4011800e2f7a005c005001e00040088015002e15bc24c8061001600645f480ef005e034200cc00b000a003c00080170ade01843288015002201c404b400b800a003c00080170ade1944005898a802f0054007800107ce004407a4015801e00045f1800b1ac6004400a809d06b6005c2cc856e802f003c0008be3000a19440154015801e00045f18005007a126401a802a80230054002800f000200442b7849900161164769805b008500560078001000a00442b78499096e005c7698035002a018c2778bef0082006a00ac00f0002004400a4017801e0004008856f0b9e10d2008c00b001e00041f38005053200f404e84e909ce018c00b80191ad2) (ReplayFast.packedGroup 3 0x4c6b18d5304be076c1aa40138022004c0018005031a005410d8063013e15ba008c09d002e001c0084017813a012c009c0150ade2304009401581ae0034002800308aa002c24c80e1013a005419c80630f8a354406b800b000a005419c80630006115424c80e1013a04441b880d70016044400280150672018c24c855d00061154070809d11262ebc1d780e88027001c009401581ae002c001800508aa1264070809d0b9e018c21a87c5002300445ef4013801a3542008c0d70016044407f400d8abe02740028003089216cc03184e90016004c00a856f001a04440084015800a0fac0014013800600146a3800d07d6)) (q (ReplayFast.packedGroup 2 0x140038105000e000c3344007800a00240034001801e0004037800e8003000c0008028800f000c080400585ce00a4001c007000a1d740348007000a000c033800b1512033c00680050182157c6bc808704a209fc01b400d800a001c5ad400580b2000e00a856f01ae0034001800b000a00440c680630222) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27306 : (runProg 6 (evenMask 217) (s27306,get4 s27306 0) p27306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h67 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27306 := ⟨⟨⟨⟨⟨⟨Z158,Z5562,Z158,Z158⟩,⟨(R u96 Z1548 96),Z6643,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R Z7731 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5784,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1824,(R Z6805 u68 68),Z1824,Z1824⟩,⟨Z2681,(R Z7421 u83 83),Z2681,Z2681⟩,Z3649⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6124 u71 71) u85 85),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z2026 u71 71) u99 99),(R Z6984 u89 89),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2953,(R Z7506 u85 85),Z2953,Z2953⟩,Z3855⟩,⟨⟨Z1316,(R (R Z6416 u83 83) u99 99),Z1316,Z1316⟩,⟨Z2201,(R (R Z7128 u71 71) u99 99),Z2201,Z2201⟩,⟨Z3133,(R (R Z7637 u85 85) u89 89),Z3133,Z3133⟩,Z5374⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5622,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1582 32),(R (R Z6719 u68 68) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2467 48),(R Z7253 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3489,Z7802,Z3489,Z3489⟩⟩,⟨⟨Z766,Z5815,Z766,Z766⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6831 u68 68) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 Z2742 54),(R Z7438 u89 89),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3710⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z6174 u74 74),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2067 112),(R (R Z7045 u71 71) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7527,Z2999,Z2999⟩,Z3879⟩,⟨⟨Z1362,(R Z6464 u85 85),Z1362,Z1362⟩,⟨(R u48 Z2261 48),(R Z7154 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3206 u118 118),(R Z7660 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z5414⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z5684,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1650 96),(R (R Z6744 u68 68) u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2507 113),(R Z7271 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3524⟩,⟨⟨Z920,Z5858,Z920,Z920⟩,⟨Z1931,(R Z6881 u68 68),Z1931,Z1931⟩,⟨Z2797,(R Z7459 u99 99),Z2797,Z2797⟩,Z3765⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6306 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7085 u71 71),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3051 u121 121),Z7566,(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z5053⟩,⟨⟨Z1437,(R Z6509 u89 89),Z1437,Z1437⟩,⟨Z2333,(R Z7199 u74 74),Z2333,Z2333⟩,⟨Z3262,(R Z7690 u89 89),Z3262,Z3262⟩,Z5473⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5744,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1755,(R (R Z6781 u68 68) u85 85),Z1755,Z1755⟩,⟨Z2646,Z7401,Z2646,Z2646⟩,Z3614⟩,⟨⟨Z995,(R Z6000 u68 68),Z995,Z995⟩,⟨(R Z1976 u118 118),Z6932,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2888 u118 118),Z7486,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3821⟩,⟨⟨(R u96 Z1242 96),(R Z6365 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2162,(R (R Z7110 u71 71) u85 85),Z2162,Z2162⟩,⟨Z3105,(R (R Z7587 u83 83) u89 89),Z3105,Z3105⟩,Z5329⟩,⟨⟨Z1489,(R Z6572 u99 99),Z1489,Z1489⟩,⟨(R u48 Z2361 48),(R (R Z7217 u74 74) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R Z7709 u89 89),Z3333,Z3333⟩,Z5526⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5574,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1558 96),Z6652,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,(R Z7739 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z679,Z5788,Z679,Z679⟩,⟨Z1856,(R (R (R Z6818 u68 68) u85 85) u89 89),Z1856,Z1856⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R Z7425 u85 85) u99 99),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩,Z3661⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6136 u71 71) u99 99),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2032 48),(R Z6991 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2965,(R Z7512 u89 89),Z2965,Z2965⟩,Z3862⟩,⟨⟨Z1327,(R Z6433 u83 83),Z1327,Z1327⟩,⟨(R u75 Z2219 75),(R Z7133 u71 71),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3147,(R (R Z7642 u85 85) u89 89),Z3147,Z3147⟩,Z5381⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5643,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1605 96),(R Z6728 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),(R (R Z7257 u74 74) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3496,Z7822,Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5825,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1905,(R (R Z6836 u68 68) u89 89),Z1905,Z1905⟩,⟨(R u54 Z2749 54),(R Z7443 u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3719⟩,⟨⟨Z1148,(R (R Z6190 u74 74) u89 89),Z1148,Z1148⟩,⟨Z2083,(R (R Z7050 u71 71) u74 74),Z2083,Z2083⟩,⟨Z3009,(R Z7532 u99 99),Z3009,Z3009⟩,Z3883⟩,⟨⟨Z1378,(R Z6484 u85 85),Z1378,Z1378⟩,⟨(R u112 Z2279 112),(R Z7171 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3222,(R Z7666 u85 85),Z3222,Z3222⟩,Z5423⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5706,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1656 96),(R (R (R Z6752 u68 68) u74 74) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2551 113),(R Z7276 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3561⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5867,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u54 Z1943 54),(R Z6894 u71 71),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2813 u51 51),Z7468,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3773⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R Z6316 u99 99),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z2136,(R Z7091 u71 71),Z2136,Z2136⟩,⟨Z3066,(R (R Z7570 u83 83) u85 85),Z3066,Z3066⟩,Z5145⟩,⟨⟨(R u96 Z1450 96),(R Z6524 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2338,(R (R Z7203 u74 74) u85 85),Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7695 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5484⟩⟩,⟨⟨⟨Z618,Z5751,Z618,Z618⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6786 u68 68),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7407,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3618⟩,⟨⟨Z1005,(R Z6020 u68 68),Z1005,Z1005⟩,⟨Z1988,Z6939,Z1988,Z1988⟩,⟨(R u49 Z2898 49),(R Z7491 u83 83),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3826⟩,⟨⟨(R u9 Z1257 9),Z6376,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2168,(R (R Z7115 u71 71) u85 85),Z2168,Z2168⟩,⟨Z3109,(R Z7595 u83 83),Z3109,Z3109⟩,Z5341⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R Z6592 u99 99),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7221 u74 74) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R Z7714 u89 89),Z3351,Z3351⟩,Z5537⟩⟩⟩,⟨⟨⟨⟨Z262,Z5582,Z262,Z262⟩,⟨(R u32 Z1573 32),Z6672,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,Z7753,Z3452,Z3452⟩⟩,⟨⟨Z697,Z5798,Z697,Z697⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z6822 u68 68) u85 85),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u49 Z2698 49),(R Z7430 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3668⟩,⟨⟨(R u54 Z1102 54),(R Z6141 u71 71),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u48 Z2041 48),Z7020,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2971 u50 50),(R Z7516 u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3869⟩,⟨⟨Z1348,(R Z6448 u83 83),Z1348,Z1348⟩,⟨(R u75 Z2231 75),(R (R Z7141 u71 71) u99 99),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3156 u121 121),(R Z7648 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z5389⟩⟩,⟨⟨⟨Z354,Z5655,Z354,Z354⟩,⟨(R u32 Z1642 32),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R (R Z7262 u74 74) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,Z7842,Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5833,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6848 u68 68) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7449,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3756⟩,⟨⟨Z1160,(R Z6208 u74 74),Z1160,Z1160⟩,⟨Z2089,(R (R Z7069 u71 71) u83 83),Z2089,Z2089⟩,⟨Z3018,Z7544,Z3018,Z3018⟩,Z4865⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z6493 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2300,(R (R Z7190 u74 74) u85 85),Z2300,Z2300⟩,⟨Z3234,(R Z7675 u85 85),Z3234,Z3234⟩,Z5453⟩⟩,⟨⟨⟨(R u9 Z465 9),Z5714,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1723,(R (R Z6756 u68 68) u74 74),Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R Z7281 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3579⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5872,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1957,(R (R Z6906 u74 74) u89 89),Z1957,Z1957⟩,⟨Z2837,Z7473,Z2837,Z2837⟩,Z3799⟩,⟨⟨(R u32 Z1210 32),Z6333,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2145,(R (R (R Z7096 u71 71) u83 83) u89 89),Z2145,Z2145⟩,⟨Z3078,(R (R Z7578 u83 83) u89 89),Z3078,Z3078⟩,Z5179⟩,⟨⟨Z1466,Z6540,Z1466,Z1466⟩,⟨Z2342,(R Z7207 u74 74),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7699 u89 89) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5492⟩⟩,⟨⟨⟨(R u9 Z631 9),Z5764,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6791 u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2665,(R (R Z7411 u83 83) u85 85),Z2665,Z2665⟩,Z3633⟩,⟨⟨Z1030,Z6046,Z1030,Z1030⟩,⟨Z1993,(R (R Z6960 u83 83) u89 89),Z1993,Z1993⟩,⟨(R u49 Z2907 49),(R Z7495 u83 83),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3830⟩,⟨⟨(R u9 Z1264 9),Z6396,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2183,(R (R (R Z7119 u71 71) u89 89) u99 99),Z2183,Z2183⟩,⟨Z3117,(R Z7627 u83 83),Z3117,Z3117⟩,Z5362⟩,⟨⟨(R u32 Z1521 32),Z6608,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R (R Z7226 u74 74) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R Z7719 u89 89),Z3378,Z3378⟩,Z5541⟩⟩⟩,⟨⟨⟨⟨Z287,Z5597,Z287,Z287⟩,⟨(R u32 Z1577 32),Z6704,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),(R (R Z7248 u74 74) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,Z7768,Z3462,Z3462⟩⟩,⟨⟨Z739,Z5811,Z739,Z739⟩,⟨Z1871,(R (R Z6827 u68 68) u85 85),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R Z7434 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3703⟩,⟨⟨(R u54 Z1114 54),(R Z6156 u71 71),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2050 48),(R (R (R Z7041 u71 71) u74 74) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u121 121),(R Z7521 u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩,Z3875⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z6452 u85 85) u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7146 u71 71),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u54 Z3166 54),(R (R Z7653 u85 85) u99 99),(R u54 Z3166 54),(R u54 Z3166 54)⟩,Z5405⟩⟩,⟨⟨⟨Z379,Z5669,Z379,Z379⟩,⟨(R u96 Z1646 96),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R Z7266 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3517⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5848,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1925,(R (R Z6855 u68 68) u99 99),Z1925,Z1925⟩,⟨Z2789,(R Z7454 u99 99),Z2789,Z2789⟩,Z3761⟩,⟨⟨Z1165,(R Z6232 u74 74),Z1165,Z1165⟩,⟨(R u9 Z2099 9),(R Z7078 u71 71),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3046 u121 121),Z7555,(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z4910⟩,⟨⟨(R u32 Z1420 32),(R Z6503 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,(R Z7194 u74 74),Z2326,Z2326⟩,⟨Z3250,(R Z7686 u85 85),Z3250,Z3250⟩,Z5469⟩⟩,⟨⟨⟨Z472,Z5731,Z472,Z472⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6761 u68 68) u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2612 113),(R Z7292 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3593⟩,⟨⟨Z989,(R (R Z5960 u68 68) u71 71),Z989,Z989⟩,⟨(R Z1971 u118 118),(R Z6910 u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2841 54),Z7478,(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3813⟩,⟨⟨(R u32 Z1221 32),(R Z6356 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2153,(R (R Z7101 u71 71) u83 83),Z2153,Z2153⟩,⟨Z3092,(R (R Z7582 u83 83) u89 89),Z3092,Z3092⟩,Z5257⟩,⟨⟨Z1483,Z6556,Z1483,Z1483⟩,⟨(R u48 Z2349 48),(R Z7213 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R (R Z7704 u89 89) u99 99),Z3322,Z3322⟩,Z5506⟩⟩,⟨⟨⟨Z654,Z5776,Z654,Z654⟩,⟨Z1819,(R (R Z6795 u68 68) u89 89),Z1819,Z1819⟩,⟨Z2677,(R Z7416 u83 83),Z2677,Z2677⟩,Z3641⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z6088,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨Z2006,(R Z6975 u85 85),Z2006,Z2006⟩,⟨(R u49 Z2913 49),(R Z7500 u83 83),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3847⟩,⟨⟨(R u9 Z1273 9),(R (R Z6404 u83 83) u85 85),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2189,(R (R Z7124 u71 71) u89 89),Z2189,Z2189⟩,⟨Z3126,(R (R Z7633 u85 85) u89 89),Z3126,Z3126⟩,Z5370⟩,⟨⟨(R u32 Z1534 32),Z6628,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,(R (R Z7230 u74 74) u85 85),Z2401,Z2401⟩,⟨Z3388,(R Z7727 u89 89),Z3388,Z3388⟩,Z5550⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5563,Z159,Z159⟩,⟨(R u96 Z1549 96),Z6644,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R Z7236 u74 74) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R Z7732 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5785,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1828,(R (R (R Z6806 u68 68) u83 83) u85 85),Z1828,Z1828⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7422 u83 83),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3651⟩,⟨⟨(R Z1064 u17 17),(R (R Z6125 u71 71) u89 89),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z2027 u71 71),(R Z6985 u89 89),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2958,(R Z7509 u85 85),Z2958,Z2958⟩,Z3859⟩,⟨⟨Z1317,(R Z6420 u83 83),Z1317,Z1317⟩,⟨Z2203,(R Z7129 u71 71),Z2203,Z2203⟩,⟨Z3134,(R (R Z7639 u85 85) u89 89),Z3134,Z3134⟩,Z5376⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5624,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R Z7254 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3491,Z7815,Z3491,Z3491⟩⟩,⟨⟨(R Z774 u71 71),Z5816,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6832 u68 68) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 Z2743 54),(R Z7440 u89 89),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3712⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6176 u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2071 112),(R (R Z7046 u71 71) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3000,Z7529,Z3000,Z3000⟩,Z3880⟩,⟨⟨Z1369,(R Z6468 u85 85),Z1369,Z1369⟩,⟨(R u112 Z2269 112),(R Z7155 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u118 118),(R Z7661 u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5415⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z5692,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1651 96),(R (R Z6745 u68 68) u71 71),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2511 113),(R Z7272 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3525⟩,⟨⟨Z922,Z5863,Z922,Z922⟩,⟨(R u54 Z1932 54),(R (R Z6884 u71 71) u74 74),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2807,(R Z7460 u99 99),Z2807,Z2807⟩,Z3767⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R Z6307 u89 89),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7086 u71 71) u99 99),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3052,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3052,Z3052⟩,Z5062⟩,⟨⟨(R u96 Z1440 96),(R Z6511 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2334,(R Z7200 u74 74),Z2334,Z2334⟩,⟨Z3264,(R Z7691 u89 89),Z3264,Z3264⟩,Z5478⟩⟩,⟨⟨⟨(R Z588 u11 11),Z5747,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6782 u68 68) u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2647,(R Z7402 u99 99),Z2647,Z2647⟩,Z3615⟩,⟨⟨Z997,(R Z6004 u68 68),Z997,Z997⟩,⟨Z1977,(R Z6933 u83 83),Z1977,Z1977⟩,⟨(R Z2890 u118 118),Z7487,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3823⟩,⟨⟨(R u96 Z1244 96),(R Z6367 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2164,(R (R Z7111 u71 71) u85 85),Z2164,Z2164⟩,⟨Z3106,(R (R Z7588 u83 83) u99 99),Z3106,Z3106⟩,Z5330⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z6576 u99 99),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,(R Z7710 u89 89),Z3335,Z3335⟩,Z5529⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5576,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1559 96),Z6660,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,(R Z7740 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z692,Z5792,Z692,Z692⟩,⟨Z1858,(R (R Z6819 u68 68) u85 85),Z1858,Z1858⟩,⟨(R u49 Z2692 49),(R Z7426 u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3663⟩,⟨⟨Z1095,(R Z6137 u71 71),Z1095,Z1095⟩,⟨(R u48 Z2035 48),Z6994,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2967 u50 50),(R (R Z7513 u89 89) u99 99),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3863⟩,⟨⟨Z1328,(R Z6435 u83 83),Z1328,Z1328⟩,⟨(R u75 Z2225 75),(R Z7135 u71 71),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3152 u121 121),(R (R Z7643 u85 85) u99 99),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z5386⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5647,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),(R (R (R Z6731 u68 68) u71 71) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R (R Z7258 u74 74) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5826,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1911,(R (R Z6837 u68 68) u89 89),Z1911,Z1911⟩,⟨(R u54 Z2750 54),(R Z7444 u99 99),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3724⟩,⟨⟨Z1149,(R (R Z6192 u74 74) u89 89),Z1149,Z1149⟩,⟨Z2084,(R (R Z7051 u71 71) u74 74),Z2084,Z2084⟩,⟨Z3011,(R Z7535 u99 99),Z3011,Z3011⟩,Z3885⟩,⟨⟨(R Z1383 u11 11),(R Z6487 u85 85),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2280 112),(R Z7172 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3223,(R Z7669 u85 85),Z3223,Z3223⟩,Z5427⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5707,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1657 96),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2552 113),(R Z7277 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3564⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5869,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1951,(R Z6902 u74 74),Z1951,Z1951⟩,⟨Z2834,Z7470,Z2834,Z2834⟩,Z3774⟩,⟨⟨(R u32 Z1203 32),Z6320,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2138,(R Z7092 u71 71),Z2138,Z2138⟩,⟨Z3073,(R (R Z7571 u83 83) u85 85),Z3073,Z3073⟩,Z5146⟩,⟨⟨(R u96 Z1451 96),(R Z6528 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2339,(R (R Z7204 u74 74) u89 89),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7696 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5486⟩⟩,⟨⟨⟨(R u9 Z624 9),Z5757,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1770,(R Z6787 u68 68),Z1770,Z1770⟩,⟨(R (R Z2651 u50 50) u51 51),Z7408,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3619⟩,⟨⟨Z1012,(R Z6024 u68 68),Z1012,Z1012⟩,⟨Z1989,Z6945,Z1989,Z1989⟩,⟨(R u49 Z2901 49),(R (R Z7492 u83 83) u99 99),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3827⟩,⟨⟨Z1258,Z6380,Z1258,Z1258⟩,⟨Z2170,(R (R Z7116 u71 71) u85 85),Z2170,Z2170⟩,⟨Z3111,(R (R Z7599 u83 83) u99 99),Z3111,Z3111⟩,Z5353⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R Z6596 u99 99),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2377 112),(R (R Z7223 u74 74) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,(R Z7715 u89 89),Z3357,Z3357⟩,Z5538⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5583,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1574 32),Z6692,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7755,Z3456,Z3456⟩⟩,⟨⟨(R Z720 u74 74),Z5803,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1868 u68 68) u99 99),(R (R Z6823 u68 68) u85 85),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u49 Z2699 49),(R Z7431 u85 85),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3670⟩,⟨⟨Z1103,(R Z6143 u71 71),Z1103,Z1103⟩,⟨(R u48 Z2045 48),(R (R Z7038 u71 71) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R Z7518 u89 89),Z2988,Z2988⟩,Z3870⟩,⟨⟨Z1351,(R (R Z6449 u85 85) u89 89),Z1351,Z1351⟩,⟨(R Z2236 u99 99),(R (R Z7143 u71 71) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3157 u121 121),(R Z7649 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z5393⟩⟩,⟨⟨⟨Z365,Z5659,Z365,Z365⟩,⟨(R u96 Z1643 96),(R (R (R Z6736 u68 68) u71 71) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R (R Z7263 u74 74) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3505,Z7851,Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5834,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6849 u68 68) u99 99),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7451,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3758⟩,⟨⟨Z1161,(R Z6212 u74 74),Z1161,Z1161⟩,⟨(R u9 Z2090 9),(R (R Z7071 u71 71) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3020 u51 51),Z7545,(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4875⟩,⟨⟨(R u32 Z1414 32),(R Z6496 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2306,(R (R Z7191 u74 74) u89 89),Z2306,Z2306⟩,⟨Z3235,(R Z7676 u85 85),Z3235,Z3235⟩,Z5456⟩⟩,⟨⟨⟨(R u9 Z466 9),Z5722,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6757 u68 68) u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R Z2574 u118 118),(R Z7287 u74 74),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3586⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5914,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1959,(R Z6907 u74 74),Z1959,Z1959⟩,⟨Z2838,Z7475,Z2838,Z2838⟩,Z3800⟩,⟨⟨(R u32 Z1212 32),Z6335,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2146,(R (R Z7097 u71 71) u83 83),Z2146,Z2146⟩,⟨Z3080,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3080,Z3080⟩,Z5183⟩,⟨⟨Z1474,Z6544,Z1474,Z1474⟩,⟨Z2345,(R Z7208 u74 74),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7701 u89 89) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5503⟩⟩,⟨⟨⟨(R u9 Z637 9),Z5765,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6792 u68 68),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2670,(R (R Z7412 u83 83) u89 89),Z2670,Z2670⟩,Z3635⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z6048,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1994,(R Z6965 u83 83),Z1994,Z1994⟩,⟨(R u49 Z2908 49),(R Z7497 u83 83),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3831⟩,⟨⟨(R u9 Z1266 9),Z6398,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2184 u74 74),(R (R Z7120 u71 71) u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3118,(R Z7630 u83 83),Z3118,Z3118⟩,Z5363⟩,⟨⟨(R u32 Z1522 32),Z6616,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3380,(R Z7720 u89 89),Z3380,Z3380⟩,Z5543⟩⟩⟩,⟨⟨⟨⟨Z289,Z5608,Z289,Z289⟩,⟨(R u32 Z1578 32),Z6708,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R Z7249 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R Z7779 u99 99),Z3465,Z3465⟩⟩,⟨⟨(R Z747 u11 11),Z5812,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1873,(R (R Z6828 u68 68) u85 85),Z1873,Z1873⟩,⟨(R u113 Z2724 113),(R (R Z7435 u89 89) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3704⟩,⟨⟨Z1133,(R Z6160 u71 71),Z1133,Z1133⟩,⟨(R u112 Z2058 112),(R (R (R Z7042 u71 71) u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2995 u121 121),(R Z7522 u99 99),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z3876⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z6456 u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2253 48),(R Z7149 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u54 Z3167 54),(R (R Z7656 u85 85) u99 99),(R u54 Z3167 54),(R u54 Z3167 54)⟩,Z5410⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5671,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1647 96),(R (R Z6740 u68 68) u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2499 49),(R Z7268 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3519⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5849,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u54 Z1927 54),(R Z6860 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2790,(R Z7455 u99 99),Z2790,Z2790⟩,Z3762⟩,⟨⟨Z1167,(R Z6300 u83 83),Z1167,Z1167⟩,⟨(R u9 Z2102 9),(R Z7080 u71 71),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3047 u121 121),Z7556,(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4971⟩,⟨⟨(R u32 Z1424 32),(R Z6504 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2327,(R Z7195 u74 74),Z2327,Z2327⟩,⟨Z3255,(R Z7687 u85 85),Z3255,Z3255⟩,Z5470⟩⟩,⟨⟨⟨Z475,Z5734,Z475,Z475⟩,⟨Z1749,(R (R Z6762 u68 68) u74 74),Z1749,Z1749⟩,⟨(R (R Z2626 u83 83) u99 99),(R Z7398 u83 83),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,Z3595⟩,⟨⟨Z991,(R (R Z5964 u68 68) u74 74),Z991,Z991⟩,⟨(R Z1973 u118 118),(R Z6911 u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2852 54),Z7483,(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3816⟩,⟨⟨(R u96 Z1236 96),(R Z6357 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2156,(R (R (R Z7107 u71 71) u85 85) u89 89),Z2156,Z2156⟩,⟨Z3101,(R (R Z7584 u83 83) u89 89),Z3101,Z3101⟩,Z5284⟩,⟨⟨Z1484,Z6560,Z1484,Z1484⟩,⟨(R u48 Z2350 48),(R Z7214 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z7705 u89 89),Z3326,Z3326⟩,Z5513⟩⟩,⟨⟨⟨Z660,Z5781,Z660,Z660⟩,⟨Z1820,(R Z6796 u68 68),Z1820,Z1820⟩,⟨Z2678,(R Z7417 u83 83),Z2678,Z2678⟩,Z3642⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z6092,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2017,(R Z6981 u85 85),Z2017,Z2017⟩,⟨Z2946,(R (R Z7501 u85 85) u89 89),Z2946,Z2946⟩,Z3849⟩,⟨⟨(R Z1276 u17 17),(R (R Z6405 u83 83) u89 89),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2191,(R (R Z7125 u71 71) u89 89),Z2191,Z2191⟩,⟨Z3127,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3127,Z3127⟩,Z5371⟩,⟨⟨(R u32 Z1535 32),Z6632,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R (R Z7231 u74 74) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3390,(R Z7728 u89 89),Z3390,Z3390⟩,Z5557⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5564,Z160,Z160⟩,⟨(R u96 Z1556 96),Z6647,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R (R Z7237 u74 74) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3401,(R Z7735 u99 99),Z3401,Z3401⟩⟩,⟨⟨Z671,Z5786,Z671,Z671⟩,⟨Z1834,(R (R (R Z6807 u68 68) u83 83) u89 89),Z1834,Z1834⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7423 u85 85) u89 89),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3656⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6127 u71 71) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z2028 u71 71) u99 99),(R Z6989 u89 89),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2959,(R Z7510 u85 85),Z2959,Z2959⟩,Z3860⟩,⟨⟨Z1322,(R Z6424 u83 83),Z1322,Z1322⟩,⟨(R Z2212 u11 11),(R Z7130 u71 71),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3139,(R (R Z7640 u85 85) u89 89),Z3139,Z3139⟩,Z5378⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5628,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R (R Z6722 u68 68) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),(R Z7255 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3493,Z7816,Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5819,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R (R Z6833 u68 68) u89 89),Z1899,Z1899⟩,⟨(R u54 Z2744 54),(R Z7441 u89 89),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3713⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R Z6185 u74 74) u85 85),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2073 112),(R (R Z7047 u71 71) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,Z7530,Z3005,Z3005⟩,Z3881⟩,⟨⟨Z1371,(R Z6472 u85 85),Z1371,Z1371⟩,⟨(R u112 Z2273 112),(R Z7156 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u118 118),(R Z7664 u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5416⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z5702,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1652 96),(R (R Z6749 u68 68) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7274 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3536⟩,⟨⟨Z924,Z5864,Z924,Z924⟩,⟨(R u54 Z1934 54),(R Z6886 u71 71),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2809 u51 51),Z7466,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3769⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6308 u89 89),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7088 u71 71),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3054,(R (R Z7568 u83 83) u85 85),Z3054,Z3054⟩,Z5107⟩,⟨⟨(R u96 Z1444 96),(R Z6512 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,(R Z7201 u74 74),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7693 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5480⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5748,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6783 u68 68),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2648,Z7404,Z2648,Z2648⟩,Z3616⟩,⟨⟨Z999,(R Z6008 u68 68),Z999,Z999⟩,⟨Z1978,(R Z6934 u85 85),Z1978,Z1978⟩,⟨(R Z2892 u118 118),Z7488,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3824⟩,⟨⟨(R u96 Z1245 96),(R Z6368 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2165,(R (R Z7112 u71 71) u85 85),Z2165,Z2165⟩,⟨Z3107,(R Z7591 u83 83),Z3107,Z3107⟩,Z5336⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6580 u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7711 u89 89),Z3337,Z3337⟩,Z5533⟩⟩⟩,⟨⟨⟨⟨Z247,Z5580,Z247,Z247⟩,⟨(R u96 Z1560 96),Z6664,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,Z7751,Z3439,Z3439⟩⟩,⟨⟨Z694,Z5793,Z694,Z694⟩,⟨(R Z1865 u99 99),(R (R (R Z6820 u68 68) u85 85) u99 99),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u49 Z2693 49),(R Z7427 u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3665⟩,⟨⟨(R u54 Z1099 54),(R Z6139 u71 71),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R u48 Z2038 48),Z7015,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2968 u50 50),(R Z7514 u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3866⟩,⟨⟨Z1329,(R Z6436 u83 83),Z1329,Z1329⟩,⟨Z2227,(R (R Z7137 u71 71) u99 99),Z2227,Z2227⟩,⟨(R Z3153 u121 121),(R Z7644 u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z5387⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5648,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1608 96),(R (R Z6733 u68 68) u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),(R (R Z7259 u74 74) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,Z7831,Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5827,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1918 u97 97),(R (R Z6838 u68 68) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u54 Z2754 54),Z7446,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3733⟩,⟨⟨Z1154,(R Z6204 u74 74),Z1154,Z1154⟩,⟨Z2086,(R (R Z7052 u71 71) u74 74),Z2086,Z2086⟩,⟨Z3012,(R Z7537 u99 99),Z3012,Z3012⟩,Z4818⟩,⟨⟨(R Z1386 u11 11),(R Z6488 u85 85),(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R u112 Z2281 112),(R Z7188 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3229,(R Z7670 u85 85),Z3229,Z3229⟩,Z5429⟩⟩,⟨⟨⟨(R (R u9 Z429 9) u11 11),Z5712,(R (R u9 Z429 9) u11 11),(R (R u9 Z429 9) u11 11)⟩,⟨(R u96 Z1658 96),(R (R Z6754 u68 68) u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2556 113),(R Z7279 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5870,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1954,(R (R Z6904 u74 74) u83 83),Z1954,Z1954⟩,⟨Z2835,Z7471,Z2835,Z2835⟩,Z3793⟩,⟨⟨(R u32 Z1206 32),Z6324,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2141,(R Z7093 u71 71),Z2141,Z2141⟩,⟨Z3075,(R (R Z7572 u83 83) u85 85),Z3075,Z3075⟩,Z5154⟩,⟨⟨(R u96 Z1452 96),(R Z6532 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,(R Z7205 u74 74),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7697 u89 89) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5487⟩⟩,⟨⟨⟨(R u9 Z625 9),Z5758,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6789 u68 68),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7409,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3620⟩,⟨⟨Z1015,(R Z6028 u68 68),Z1015,Z1015⟩,⟨Z1990,(R Z6948 u89 89),Z1990,Z1990⟩,⟨(R u49 Z2902 49),(R Z7493 u83 83),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3828⟩,⟨⟨(R u9 Z1260 9),Z6388,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2176,(R (R Z7117 u71 71) u85 85),Z2176,Z2176⟩,⟨Z3112,(R (R Z7603 u83 83) u99 99),Z3112,Z3112⟩,Z5359⟩,⟨⟨Z1519,(R Z6600 u99 99),Z1519,Z1519⟩,⟨(R u112 Z2385 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,(R Z7716 u89 89),Z3359,Z3359⟩,Z5539⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5585,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1575 32),Z6696,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,Z7756,Z3458,Z3458⟩⟩,⟨⟨(R Z723 u74 74),Z5807,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z6825 u68 68) u85 85),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u49 Z2700 49),(R Z7432 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3680⟩,⟨⟨(R u54 Z1104 54),(R Z6144 u71 71),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R u48 Z2047 48),(R (R Z7039 u71 71) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,(R Z7519 u89 89),Z2989,Z2989⟩,Z3873⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z6450 u85 85) u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2242,(R (R Z7144 u71 71) u99 99),Z2242,Z2242⟩,⟨Z3158,(R Z7650 u85 85),Z3158,Z3158⟩,Z5394⟩⟩,⟨⟨⟨Z377,Z5660,Z377,Z377⟩,⟨(R u96 Z1644 96),(R (R (R Z6737 u68 68) u71 71) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2482 112),(R (R Z7264 u74 74) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3506,Z7852,Z3506,Z3506⟩⟩,⟨⟨Z883,Z5836,Z883,Z883⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6853 u68 68) u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7452,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3759⟩,⟨⟨Z1163,(R Z6220 u74 74),Z1163,Z1163⟩,⟨(R u9 Z2093 9),(R (R Z7073 u71 71) u99 99),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z3023 u51 51),Z7546,(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4900⟩,⟨⟨(R u32 Z1418 32),(R (R Z6500 u89 89) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,(R Z7192 u74 74),Z2312,Z2312⟩,⟨Z3236,(R Z7677 u85 85),Z3236,Z3236⟩,Z5460⟩⟩,⟨⟨⟨(R u9 Z469 9),Z5724,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6758 u68 68) u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2602 113),(R Z7290 u74 74),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5922,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1963,(R (R Z6908 u74 74) u99 99),Z1963,Z1963⟩,⟨Z2839,Z7476,Z2839,Z2839⟩,Z3810⟩,⟨⟨(R u32 Z1218 32),Z6336,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2150,(R (R (R Z7098 u71 71) u83 83) u99 99),Z2150,Z2150⟩,⟨Z3082,(R (R Z7580 u83 83) u89 89),Z3082,Z3082⟩,Z5187⟩,⟨⟨Z1479,Z6545,Z1479,Z1479⟩,⟨Z2346,(R Z7211 u74 74),Z2346,Z2346⟩,⟨Z3318,(R (R Z7702 u89 89) u99 99),Z3318,Z3318⟩,Z5504⟩⟩,⟨⟨⟨Z647,Z5767,Z647,Z647⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6793 u68 68) u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2675,(R Z7413 u83 83),Z2675,Z2675⟩,Z3637⟩,⟨⟨(R Z1037 u83 83),(R Z6056 u85 85),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1996,(R (R Z6971 u85 85) u89 89),Z1996,Z1996⟩,⟨(R u49 Z2910 49),(R Z7498 u83 83),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3832⟩,⟨⟨Z1267,Z6400,Z1267,Z1267⟩,⟨(R Z2185 u74 74),(R (R Z7121 u71 71) u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3121,(R Z7631 u83 83),Z3121,Z3121⟩,Z5368⟩,⟨⟨(R u32 Z1523 32),Z6620,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R (R Z7228 u74 74) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R Z7721 u89 89),Z3384,Z3384⟩,Z5547⟩⟩⟩,⟨⟨⟨⟨Z293,Z5613,Z293,Z293⟩,⟨(R u32 Z1579 32),Z6712,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R Z7250 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3467,(R Z7781 u99 99),Z3467,Z3467⟩⟩,⟨⟨(R Z749 u11 11),Z5813,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1874,(R (R Z6829 u68 68) u89 89),Z1874,Z1874⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7436 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3707⟩,⟨⟨Z1138,(R Z6164 u71 71),Z1138,Z1138⟩,⟨(R u112 Z2061 112),(R (R Z7043 u71 71) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u121 121),Z7524,(R Z2996 u121 121),(R Z2996 u121 121)⟩,Z3877⟩,⟨⟨(R Z1359 u74 74),(R (R Z6460 u85 85) u99 99),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2254 48),(R Z7150 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R (R Z7658 u85 85) u99 99),Z3181,Z3181⟩,Z5411⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5679,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1648 96),(R (R Z6741 u68 68) u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7269 u74 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3521⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5853,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1929,(R Z6862 u68 68),Z1929,Z1929⟩,⟨Z2795,(R Z7457 u99 99),Z2795,Z2795⟩,Z3763⟩,⟨⟨Z1173,(R Z6304 u85 85),Z1173,Z1173⟩,⟨(R Z2104 u33 33),(R (R Z7082 u71 71) u83 83),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3048 u121 121),Z7564,(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5001⟩,⟨⟨(R u32 Z1426 32),(R Z6506 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2329,(R Z7196 u74 74),Z2329,Z2329⟩,⟨Z3260,(R (R Z7688 u89 89) u99 99),Z3260,Z3260⟩,Z5471⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z5739,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨Z1750,(R (R Z6763 u68 68) u74 74),Z1750,Z1750⟩,⟨Z2628,(R Z7399 u85 85),Z2628,Z2628⟩,Z3596⟩,⟨⟨Z992,(R Z5992 u68 68),Z992,Z992⟩,⟨(R Z1974 u118 118),(R Z6915 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2853 54),Z7484,(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3817⟩,⟨⟨(R u96 Z1238 96),(R Z6359 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2158,(R (R Z7108 u71 71) u85 85),Z2158,Z2158⟩,⟨Z3103,(R (R Z7585 u83 83) u89 89),Z3103,Z3103⟩,Z5303⟩,⟨⟨Z1485,Z6564,Z1485,Z1485⟩,⟨(R u48 Z2351 48),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z7706 u89 89),Z3328,Z3328⟩,Z5521⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),Z5782,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1821,(R (R Z6797 u68 68) u99 99),Z1821,Z1821⟩,⟨Z2679,(R Z7419 u83 83),Z2679,Z2679⟩,Z3644⟩,⟨⟨(R Z1041 u68 68),(R Z6114 u71 71),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2024 u99 99),(R Z6982 u89 89),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2947,(R Z7502 u85 85),Z2947,Z2947⟩,Z3852⟩,⟨⟨Z1307,(R (R Z6407 u83 83) u89 89),Z1307,Z1307⟩,⟨Z2192,(R (R Z7126 u71 71) u89 89),Z2192,Z2192⟩,⟨Z3130,(R (R Z7635 u85 85) u89 89),Z3130,Z3130⟩,Z5372⟩,⟨⟨(R u96 Z1546 96),Z6640,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R (R Z7232 u74 74) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,(R Z7729 u89 89),Z3394,Z3394⟩,Z5558⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5565,Z161,Z161⟩,⟨(R u96 Z1557 96),Z6648,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R (R Z7238 u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,(R Z7738 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z676,Z5787,Z676,Z676⟩,⟨Z1844,(R (R (R Z6809 u68 68) u83 83) u99 99),Z1844,Z1844⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7424 u85 85),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3660⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6128 u71 71) u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z2029 u71 71) u99 99),(R Z6990 u89 89),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨Z2962,(R Z7511 u85 85),Z2962,Z2962⟩,Z3861⟩,⟨⟨Z1325,(R Z6428 u83 83),Z1325,Z1325⟩,⟨Z2218,(R Z7131 u71 71),Z2218,Z2218⟩,⟨Z3145,(R (R Z7641 u85 85) u89 89),Z3145,Z3145⟩,Z5380⟩⟩,⟨⟨⟨Z310,Z5634,Z310,Z310⟩,⟨(R u96 Z1603 96),(R Z6725 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),(R Z7256 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3495,Z7817,Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5824,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1900,(R (R Z6835 u68 68) u89 89),Z1900,Z1900⟩,⟨(R u54 Z2748 54),(R Z7442 u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3715⟩,⟨⟨(R Z1147 u118 118),(R (R Z6188 u74 74) u85 85),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2074 112),(R (R Z7049 u71 71) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R Z7531 u99 99),Z3006,Z3006⟩,Z3882⟩,⟨⟨Z1375,(R Z6480 u85 85),Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R Z7157 u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R Z7665 u85 85),Z3211,Z3211⟩,Z5417⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5704,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1654 96),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2550 113),(R Z7275 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩,⟨⟨Z927,Z5866,Z927,Z927⟩,⟨(R u54 Z1941 54),(R (R Z6890 u71 71) u89 89),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R Z2810 u51 51),Z7467,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3771⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z6312,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7089 u71 71),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3061,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3061,Z3061⟩,Z5137⟩,⟨⟨(R u96 Z1446 96),(R Z6520 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2336,(R (R Z7202 u74 74) u83 83),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7694 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5482⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),Z5750,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6784 u68 68) u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7405,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3617⟩,⟨⟨Z1002,(R Z6016 u68 68),Z1002,Z1002⟩,⟨Z1981,(R Z6935 u89 89),Z1981,Z1981⟩,⟨(R u49 Z2895 49),(R (R Z7490 u83 83) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3825⟩,⟨⟨Z1255,Z6372,Z1255,Z1255⟩,⟨Z2167,(R (R Z7114 u71 71) u85 85),Z2167,Z2167⟩,⟨Z3108,(R Z7593 u83 83),Z3108,Z3108⟩,Z5337⟩,⟨⟨(R Z1516 u85 85),(R Z6588 u99 99),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2375 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7712 u89 89),Z3339,Z3339⟩,Z5534⟩⟩⟩,⟨⟨⟨⟨Z261,Z5581,Z261,Z261⟩,⟨(R u96 Z1561 96),Z6668,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7752,Z3451,Z3451⟩⟩,⟨⟨Z695,Z5794,Z695,Z695⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z6821 u68 68) u85 85),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u49 Z2694 49),(R Z7428 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3666⟩,⟨⟨Z1101,(R Z6140 u71 71),Z1101,Z1101⟩,⟨(R u48 Z2039 48),Z7016,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2970 u50 50),(R Z7515 u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3868⟩,⟨⟨Z1333,(R Z6444 u83 83),Z1333,Z1333⟩,⟨(R u75 Z2228 75),(R (R Z7138 u71 71) u99 99),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3154 u121 121),(R Z7645 u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z5388⟩⟩,⟨⟨⟨Z353,Z5649,Z353,Z353⟩,⟨(R u32 Z1628 32),(R (R Z6734 u68 68) u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R (R Z7261 u74 74) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,Z7832,Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5832,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6845 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7447,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3741⟩,⟨⟨Z1159,(R Z6206 u74 74),Z1159,Z1159⟩,⟨(R u9 Z2087 9),(R Z7068 u71 71),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3015,(R Z7538 u99 99),Z3015,Z3015⟩,Z4848⟩,⟨⟨(R u75 Z1405 75),(R Z6492 u85 85),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2295,(R (R Z7189 u74 74) u83 83),Z2295,Z2295⟩,⟨Z3232,(R Z7672 u85 85),Z3232,Z3232⟩,Z5430⟩⟩,⟨⟨⟨(R u9 Z460 9),Z5713,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1712,(R (R (R Z6755 u68 68) u74 74) u99 99),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z7280 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3572⟩,⟨⟨Z941,Z5871,Z941,Z941⟩,⟨Z1955,(R (R Z6905 u74 74) u85 85),Z1955,Z1955⟩,⟨Z2836,Z7472,Z2836,Z2836⟩,Z3794⟩,⟨⟨(R u32 Z1209 32),Z6328,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2144,(R Z7094 u71 71),Z2144,Z2144⟩,⟨Z3077,(R (R Z7574 u83 83) u85 85),Z3077,Z3077⟩,Z5164⟩,⟨⟨(R u96 Z1457 96),(R Z6536 u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2341,(R (R Z7206 u74 74) u99 99),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7698 u89 89) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5490⟩⟩,⟨⟨⟨(R u9 Z630 9),Z5759,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6790 u68 68),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2664,Z7410,Z2664,Z2664⟩,Z3632⟩,⟨⟨Z1028,(R Z6036 u74 74),Z1028,Z1028⟩,⟨Z1992,Z6952,Z1992,Z1992⟩,⟨(R u49 Z2904 49),(R Z7494 u83 83),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3829⟩,⟨⟨Z1261,Z6392,Z1261,Z1261⟩,⟨Z2179,(R (R Z7118 u71 71) u89 89),Z2179,Z2179⟩,⟨Z3115,(R Z7621 u83 83),Z3115,Z3115⟩,Z5360⟩,⟨⟨(R u32 Z1520 32),Z6604,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z7225 u74 74) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z7717 u89 89),Z3375,Z3375⟩,Z5540⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5586,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1576 32),Z6700,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7767,Z3460,Z3460⟩⟩,⟨⟨Z724,Z5810,Z724,Z724⟩,⟨(R Z1870 u68 68),(R (R Z6826 u68 68) u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2718 113),(R Z7433 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3688⟩,⟨⟨(R u54 Z1105 54),(R Z6148 u71 71),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u48 Z2048 48),(R (R (R Z7040 u71 71) u74 74) u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u121 121),(R Z7520 u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩,Z3874⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6451 u85 85) u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R Z7145 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u54 Z3163 54),(R Z7651 u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5404⟩⟩,⟨⟨⟨Z378,Z5668,Z378,Z378⟩,⟨(R u96 Z1645 96),(R (R Z6738 u68 68) u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R Z7265 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3515⟩,⟨⟨Z894,Z5837,Z894,Z894⟩,⟨Z1924,(R (R Z6854 u68 68) u99 99),Z1924,Z1924⟩,⟨Z2787,(R Z7453 u99 99),Z2787,Z2787⟩,Z3760⟩,⟨⟨Z1164,(R Z6228 u74 74),Z1164,Z1164⟩,⟨Z2095,(R Z7075 u71 71),Z2095,Z2095⟩,⟨(R Z3025 u51 51),Z7548,(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4903⟩,⟨⟨(R u32 Z1419 32),(R Z6501 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2318,(R (R Z7193 u74 74) u99 99),Z2318,Z2318⟩,⟨Z3248,(R Z7684 u85 85),Z3248,Z3248⟩,Z5464⟩⟩,⟨⟨⟨Z471,Z5728,Z471,Z471⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6760 u68 68) u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2603 113),(R Z7291 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5956 u68 68),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1968,(R Z6909 u74 74),Z1968,Z1968⟩,⟨Z2840,Z7477,Z2840,Z2840⟩,Z3811⟩,⟨⟨(R u32 Z1219 32),Z6348,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2151,(R (R Z7100 u71 71) u83 83),Z2151,Z2151⟩,⟨Z3086,(R (R Z7581 u83 83) u89 89),Z3086,Z3086⟩,Z5189⟩,⟨⟨Z1481,Z6548,Z1481,Z1481⟩,⟨Z2347,(R Z7212 u74 74),Z2347,Z2347⟩,⟨Z3320,(R (R Z7703 u89 89) u99 99),Z3320,Z3320⟩,Z5505⟩⟩,⟨⟨⟨Z648,Z5775,Z648,Z648⟩,⟨Z1818,(R (R Z6794 u68 68) u85 85),Z1818,Z1818⟩,⟨Z2676,(R (R Z7414 u83 83) u99 99),Z2676,Z2676⟩,Z3639⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z6080,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z2001,(R Z6974 u85 85),Z2001,Z2001⟩,⟨(R u49 Z2911 49),(R Z7499 u83 83),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3842⟩,⟨⟨(R u9 Z1270 9),(R (R Z6402 u83 83) u85 85),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R Z2188 u74 74),(R (R Z7122 u71 71) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3124,(R Z7632 u83 83),Z3124,Z3124⟩,Z5369⟩,⟨⟨(R u32 Z1532 32),Z6624,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7229 u74 74) u85 85) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,(R Z7722 u89 89),Z3385,Z3385⟩,Z5548⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5621,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),(R (R Z6714 u68 68) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2453,(R Z7251 u74 74),Z2453,Z2453⟩,⟨Z3488,(R Z7796 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u75 Z763 75),Z5814,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z6830 u68 68) u89 89) u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 Z2736 54),(R Z7437 u89 89),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3708⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z6168 u71 71),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R (R (R Z7044 u71 71) u74 74) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u121 121),Z7525,(R Z2997 u121 121),(R Z2997 u121 121)⟩,Z3878⟩,⟨⟨Z1360,(R Z6463 u85 85),Z1360,Z1360⟩,⟨(R u48 Z2259 48),(R Z7152 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3190,(R (R Z7659 u85 85) u99 99),Z3190,Z3190⟩,Z5413⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5681,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1649 96),(R (R Z6742 u68 68) u71 71),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2506 113),(R Z7270 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3522⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5857,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u54 Z1930 54),(R Z6878 u68 68),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2796,(R Z7458 u99 99),Z2796,Z2796⟩,Z3764⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z6305 u89 89),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2110,(R (R Z7084 u71 71) u89 89),Z2110,Z2110⟩,⟨(R Z3049 u121 121),Z7565,(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z5028⟩,⟨⟨(R u32 Z1432 32),(R Z6508 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2332,(R Z7198 u74 74),Z2332,Z2332⟩,⟨Z3261,(R Z7689 u89 89),Z3261,Z3261⟩,Z5472⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),Z5743,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1752,(R (R Z6780 u68 68) u83 83),Z1752,Z1752⟩,⟨Z2645,(R Z7400 u89 89),Z2645,Z2645⟩,Z3613⟩,⟨⟨Z993,(R (R Z5996 u68 68) u99 99),Z993,Z993⟩,⟨(R Z1975 u118 118),(R Z6916 u74 74),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2865,Z7485,Z2865,Z2865⟩,Z3820⟩,⟨⟨(R u96 Z1241 96),(R Z6360 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2159,(R (R (R Z7109 u71 71) u85 85) u99 99),Z2159,Z2159⟩,⟨Z3104,(R (R Z7586 u83 83) u89 89),Z3104,Z3104⟩,Z5307⟩,⟨⟨Z1486,Z6568,Z1486,Z1486⟩,⟨(R u48 Z2360 48),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,(R Z7708 u89 89),Z3331,Z3331⟩,Z5524⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),Z5783,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1822,(R Z6799 u68 68),Z1822,Z1822⟩,⟨Z2680,(R Z7420 u83 83),Z2680,Z2680⟩,Z3645⟩,⟨⟨Z1044,(R (R Z6120 u71 71) u83 83),Z1044,Z1044⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R Z6983 u89 89) u99 99),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2950,(R Z7504 u85 85),Z2950,Z2950⟩,Z3854⟩,⟨⟨Z1315,(R (R Z6408 u83 83) u89 89),Z1315,Z1315⟩,⟨Z2200,(R (R Z7127 u71 71) u89 89),Z2200,Z2200⟩,⟨Z3131,(R (R Z7636 u85 85) u89 89),Z3131,Z3131⟩,Z5373⟩,⟨⟨(R u96 Z1547 96),Z6641,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R (R Z7234 u74 74) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R Z7730 u89 89),Z3395,Z3395⟩,Z5560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27306 ok27306)
