import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 909817289648783396) (lf 57349)) (node (lf 12416524453) (lf 8855337961075482624028) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285802504204) (lf 9372081008709192351820) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9372022478413690945710) (lf 630578721601978376) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 42333143965709) (lf 6862900443329807499280) (lf 1107978974741200938) (lf 42333143965709)) (node (lf 11879702701) (lf 7379481348182792060968) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1157562552315494408) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950943288) (lf 9076743914961557405704) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1126015363751673938) (lf 1220629)) (node (lf 11585104751533025091634) (lf 9371909854331165917228) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070931) (lf 945844442366623764) (lf 14967070931) (lf 14967070931)) (node (lf 2105593) (lf 909804097522712588) (lf 2105593) (lf 2105593))) (node (node (lf 14698373267) (lf 7379535382582227583000) (lf 14698373267) (lf 14698373267)) (node (lf 1548465) (lf 9371864823832450269238) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 141300532576326) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 1125977980356329486) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3342711) (lf 7748542328248197529636) (lf 73735)) (node (lf 1053944578930204810) (lf 7822176178857304195102) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300559) (lf 9298276022413756923988) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 6051198663690790535176) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891648401546) (lf 7527055287578597376016) (lf 1107996566926999602) (lf 918828891648401546)) (node (lf 64324987412517) (lf 9371765736944066543656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 88520082128908) (lf 1761367) (lf 1761367)) (node (lf 139105067163867) (lf 639588116256112652) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 99516339658901) (lf 7895963151853741735960) (lf 1126030756914511976) (lf 99516339658901)) (node (lf 4094074925) (lf 8855274920576303972398) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 909817295487451172) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 1125976880844734476) (lf 3547567) (lf 3547567))) (node (node (lf 12684861589) (lf 7822347312344609701912) (lf 12684861589) (lf 12684861589)) (node (lf 1468220762757857351) (lf 7896107285733515526202) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023655) (lf 1157555959674814538) (lf 2023655) (lf 2023655)) (node (lf 3391797) (lf 765693303869227028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 1107975676206317604) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 7896017198347805163550) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 9372081028500401651824) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 7748371176069194350600) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96216999387275) (lf 9371864802941729341456) (lf 909835983359918150) (lf 96216999387275)) (node (lf 1098981675520925844) (lf 7896134297435675148328) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1108007568621101266) (lf 765700456868823054) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 114852675792889672658288700) (lf 9076464693983683182604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691241479) (lf 6862972505321892069400) (lf 3691241479) (lf 3691241479)) (node (lf 1564735) (lf 9150548926545760272430) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 93469293740074) (lf 8523604059) (lf 8523604059)) (node (lf 3293455) (lf 7748371179367729233934) (lf 3293455) (lf 3293455))) (node (node (lf 270365) (lf 9150566928849641881624) (lf 270365) (lf 270365)) (node (lf 57730333745161) (lf 8855419042361449857082) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 1157560358258262098) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 9076689878363098628116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597722763) (lf 8855121781696298680336) (lf 891806191687614506) (lf 9597722763)) (node (lf 12819226795) (lf 8043708244528061857822) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 765700456466169864) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 1071931485487251464) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849072136) (lf 7379400274593406222360) (lf 945866979670638666) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 9371765739143089799212) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1098966829294845966) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 765688909715030028) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972878685320454292) (lf 7822230218754297856024) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819292319) (lf 9371864822732938641460) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 141301337702450) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 7748524301755060109326) (lf 3326231) (lf 3326231))) (node (node (lf 12081004709) (lf 6420223628153316507676) (lf 12081004709) (lf 12081004709)) (node (lf 120410416455883) (lf 9298239987019668127816) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856700463) (lf 141304022384748) (lf 62129856700463) (lf 62129856700463)) (node (lf 3277139) (lf 1125981278891212820) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 1071946878650040356) (lf 155655)) (node (lf 828759099802157192) (lf 9371864809538799108124) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13758980237) (lf 9298122896727891165262) (lf 13758980237) (lf 13758980237)) (node (lf 62129856913489) (lf 9076428662987640897544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 7895918111459421437968) (lf 1107978974741233706) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 6715425583125804515368) (lf 11879686313) (lf 11879686313)) (node (lf 14564368595) (lf 666609719321985036) (lf 14564368595) (lf 14564368595)) (node (lf 1121531563521802424) (lf 1098953083654569992) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46730922074117) (lf 9150296712871999160344) (lf 1126015363751706706) (lf 46730922074117)) (node (lf 138001394393259) (lf 9298239971626505338924) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 141297177165844) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 8781596011980690964492) (lf 3219847) (lf 3219847))) (node (node (lf 981886983952629906) (lf 9297996766251510611992) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 1515681) (lf 9371900852629469298742) (lf 1515681) (lf 1515681)) (node (lf 1990891) (lf 1157555959406379078) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 1125977980356362254) (lf 3326251) (lf 3326251)))) (node (node (node (lf 581639) (lf 3473785) (lf 9002920925262728740900) (lf 581639)) (node (lf 59926403964965) (lf 7527046288075924013086) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 9150666042126304673878) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 7453151213295266594824) (lf 2007157) (lf 2007157))) (node (node (lf 17043571204107) (lf 9371729694952907980816) (lf 1098993765584617522) (lf 17043571204107)) (node (lf 93089501971846011145191444) (lf 7896044225443127574568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151175) (lf 1071945231396356108) (lf 5839151175) (lf 5839151175)) (node (lf 140204578857147) (lf 639588119879991308) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 810733705035423890) (lf 9297915701458217795608) (lf 1099009158747635820) (lf 810733705035423890)) (node (lf 8389107757) (lf 7822320302841473335342) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 90170758889508) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 6051198666989325418510) (lf 3227913) (lf 3227913))) (node (node (lf 14832607389) (lf 9150512885654113337368) (lf 14832607389) (lf 14832607389)) (node (lf 1468220762757849094) (lf 9298077849736501100602) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7584161833) (lf 1157560357721391178) (lf 7584161833) (lf 7584161833)) (node (lf 3350935) (lf 765693307761541140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3506559) (lf 1107975676206350372) (lf 110512261243017)) (node (lf 846773498580123788) (lf 7896026205547059920926) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965257) (lf 141301337702433) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863572) (lf 9002749773083725561864) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113811198697611) (lf 9150666003643397701648) (lf 9076743949046417866822) (lf 113811198697611)) (node (lf 7986421815) (lf 8855401018067335692328) (lf 7986421815) (lf 7986421815)) (node (lf 1777753) (lf 891801246435426318) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 7305649320498383061004) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10256632915856673882118) (lf 7822203197156533583896) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 8523341883) (lf 9298239972726016966702) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 141298653560874) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 9076536752677232869390) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 9298239960631389061144) (lf 1319069) (lf 1319069)) (node (lf 14564270279) (lf 9372026955618059157562) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 17247862888) (lf 7584194605) (lf 7584194605)) (node (lf 3539273) (lf 8781559987581718446100) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1171595) (lf 6198808649475800924176) (lf 909820590197129258) (lf 1171595)) (node (lf 131403384971407) (lf 9150548917749667250206) (lf 131403384971407) (lf 131403384971407)) (node (lf 1522263958689046546) (lf 945844441561317384) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204310421687) (lf 8781541966586139164680) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7674638256168252850312) (lf 8043483061248158040088) (lf 111057923014730) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 7896107278036934131756) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 1125988427059118094) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824383) (lf 76972793675788) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10671595659) (lf 9297969744653746339864) (lf 10671595659) (lf 10671595659)) (node (lf 17114325151) (lf 9298140896832749518900) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 141303216980018) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 7748542316153569624078) (lf 3490073) (lf 3490073))) (node (node (lf 15503646895) (lf 7527046286976412385308) (lf 15503646895) (lf 15503646895)) (node (lf 129206375243915) (lf 8855365009061525962828) (lf 129206375243915) (lf 129206375243915)) (node (lf 1648386740299874350) (lf 1157560360539963508) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3391829) (lf 1125981278891245588) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1196170) (lf 3441009) (lf 7453376408669798318116) (lf 1196170)) (node (lf 1342104577746755594) (lf 9372080982320913285148) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 990906280989769868) (lf 9150666037728258162766) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 111225898279994892218925104) (lf 6272532570977943535624) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 95118293049483) (lf 6715389541134645952528) (lf 108858899480626) (lf 95118293049483)) (node (lf 16174686377) (lf 7896017203845363302440) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 765700456734605324) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 1098953083654602760) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 83418980732527781374738436) (lf 6420223625954293252120) (lf 9224471030620763357266) (lf 83418980732527781374738436)) (node (lf 16845889723) (lf 8043591159733843034158) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675210) (lf 1157559254585868308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 76973062553612) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 7896107267041817853976) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 9298122883533751631926) (lf 2105505) (lf 2105505)) (node (lf 860197) (lf 1126008769299300422) (lf 860197) (lf 860197)) (node (lf 3506477) (lf 7453223277486374420500) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133315338245) (lf 3244411) (lf 945846088949710884) (lf 40133315338245)) (node (lf 90671650296583557193433100) (lf 7379481342685233922078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532717199) (lf 9372062999808240975958) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131061) (lf 8781316786604770230280) (lf 8121131061) (lf 8121131061))) (node (node (lf 43433863553039) (lf 9371765723749927010320) (lf 130849266532402) (lf 43433863553039)) (node (lf 101716973625493) (lf 7600959370658021179432) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1107974028415385612) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034555501134010) (lf 666609714020384780) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 954862087519273109) (lf 7527046284777389129752) (lf 1126034055449444460) (lf 954862087519273109)) (node (lf 12685107357) (lf 8855355985369596788782) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 1157562554194542628) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 666610817155891214) (lf 3178765) (lf 3178765))) (node (node (lf 4228112399) (lf 8043735262827291246616) (lf 4228112399) (lf 4228112399)) (node (lf 1035945575865450695) (lf 8855364999165921312826) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129453998121) (lf 141301337882706) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 945837291111596052) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109962438312073) (lf 6346364587667236257808) (lf 9224443983734231646244) (lf 109962438312073)) (node (lf 61026184060971) (lf 7896044219945569435678) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027448521) (lf 141303753916449) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982617780) (lf 7748398197666958622728) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 927837190414786698) (lf 9372080975723843518480) (lf 1098987168515031110) (lf 927837190414786698)) (node (lf 16577405111) (lf 9372062974519473537064) (lf 16577405111) (lf 16577405111)) (node (lf 8120901717) (lf 945844441963970574) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 738667311950757900) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1253401) (lf 9150368770466037219352) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9372080992216517935150) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 1157559256062263338) (lf 14967070927) (lf 14967070927)) (node (lf 3195157) (lf 765690008958222350) (lf 3195157) (lf 3195157))) (node (node (lf 3557105701) (lf 9372080980121890029592) (lf 3557105701) (lf 3557105701)) (node (lf 972891882211819656) (lf 7896134315027861192776) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8389501005) (lf 135250735710312) (lf 8389501005) (lf 8389501005)) (node (lf 3260747) (lf 945837292588253204) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1663115) (lf 6715317483540607893520) (lf 945849387484594218) (lf 1663115)) (node (lf 8781505959783715651726) (lf 9372026940224896368670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211795902611) (lf 88519813726216) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968363702) (lf 909801898499457032) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3422724115) (lf 6346391613663047041048) (lf 1126010965705162826) (lf 3422724115)) (node (lf 12416622745) (lf 8043699245025388494892) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 765700457271476244) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881518900173848766) (lf 7453376395475658784780) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14698127507) (lf 7600878297068635340824) (lf 14698127507) (lf 14698127507)) (node (lf 499761) (lf 7896044233139708969014) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 141303753916466) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 945833994053369870) (lf 3473693) (lf 3473693))) (node (node (lf 15436529832) (lf 7379481341585722294300) (lf 15436529832) (lf 15436529832)) (node (lf 1053955576194228362) (lf 9298122895628379537484) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411798191) (lf 5239505895649074839560) (lf 131407411798191) (lf 131407411798191)) (node (lf 3375457) (lf 7453250307880231714852) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409392645) (lf 3211639) (lf 8781541981979301953572) (lf 1409392645)) (node (lf 129205167038635) (lf 6715371534432717832222) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556239) (lf 9372081009808703979598) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731607728) (lf 639585920856735752) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 112711552868493) (lf 9150359758868735950864) (lf 111057654333490) (lf 112711552868493)) (node (lf 1378133375436873746) (lf 7822239234749645635624) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16443482325) (lf 891801246301208588) (lf 16443482325) (lf 16443482325)) (node (lf 1702429936701104218) (lf 9224479997138087886856) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 117108257235091) (lf 7379454317788934766616) (lf 135247849947240) (lf 117108257235091)) (node (lf 4094124085) (lf 7896026214343152943150) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 1157562553120800788) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 1125976880844701708) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958036) (lf 9298059816646293913624) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1671368) (lf 9298276005921082507318) (lf 1671368) (lf 1671368)) (node (lf 16577847527) (lf 141300801011786) (lf 16577847527) (lf 16577847527)) (node (lf 3227955) (lf 8781388850795878055956) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 9224317882944665042980) (lf 40134926016521)) (node (lf 97318390292621) (lf 9371729702649489375262) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 9372026973210245202010) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320661) (lf 6272631650169745866760) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 43433863667727) (lf 7600959357463881646096) (lf 130849266565170) (lf 43433863667727)) (node (lf 134702859460757) (lf 9150485872852442087464) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 725160913396727822) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372076526007534436538) (lf 666609717644263436) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 5838725145) (lf 8855211858086892765208) (lf 5838725145) (lf 5838725145)) (node (lf 16980091061) (lf 9150512897748741242926) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1157533967294447658) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 6272631653468280750094) (lf 3293453) (lf 3293453))) (node (node (lf 14966579343) (lf 9150548914451132366872) (lf 14966579343) (lf 14966579343)) (node (lf 126458200178887) (lf 8855401027962940342330) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040943819) (lf 1157555960211685458) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 1098959680723894292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033271307) (lf 7526956208386795044880) (lf 909820588183666730) (lf 5033271307)) (node (lf 11879702699) (lf 8855355976573503766558) (lf 11879702699) (lf 11879702699)) (node (lf 16174948557) (lf 725157614459142152) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 909801896485994504) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26939175854089) (lf 6420169582758764707864) (lf 1098987168515063878) (lf 26939175854089)) (node (lf 3825655861) (lf 8855220876281263800364) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 88520216379406) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747998) (lf 9224110704167666089996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 5972893705) (lf 6862999526919656341528) (lf 5972893705) (lf 5972893705)) (node (lf 12819325103) (lf 9150422829054728552500) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 108862456250418) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 945833992576712718) (lf 3211543) (lf 3211543))) (node (node (lf 10773132750418941878276) (lf 7526983236581629083676) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12175256455500821782538) (lf 9150548940839411433544) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13429788193594314162220) (lf 141303216980076) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3490125) (lf 81371109064724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 15944059559941) (lf 9150287701274697891856) (lf 9224317886243199926314) (lf 15944059559941)) (node (lf 7583703085) (lf 7600833269868454576168) (lf 7583703085) (lf 7583703085)) (node (lf 981902380739747986) (lf 1098966828892192776) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372058511608756486326) (lf 945830695518486536) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5570453523) (lf 6862900447727854010392) (lf 115455969525842) (lf 5570453523)) (node (lf 16711622809) (lf 7896134299634698403884) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 891801246838079508) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 8781541968785162420236) (lf 1056889) (lf 1056889))) (node (node (lf 14698143891) (lf 8855256894083166552088) (lf 14698143891) (lf 14698143891)) (node (lf 1564849) (lf 8043681236124437119030) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1157536168196784198) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 78072574181390) (lf 3490079) (lf 3490079))) (node (node (lf 57727112224777) (lf 7379517370382741323804) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 9150666036628746534988) (lf 59928820162635) (lf 59928820162635)) (node (lf 9372026984762366017710) (lf 630578717978099720) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3490145) (lf 8781415881189735350308) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 945846087204618276) (lf 90117)) (node (lf 11342749833) (lf 9150485866255372320796) (lf 11342749833) (lf 11342749833)) (node (lf 14027432139) (lf 8043744299713359953998) (lf 14027432139) (lf 14027432139)) (node (lf 62129856946281) (lf 630578721870413832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 7379409277394614468624) (lf 1125993373519118378) (lf 42334217707533)) (node (lf 11879702697) (lf 7600842277067709333544) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158293) (lf 725157614727577612) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 9224317867551502254088) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 7895918115857467949080) (lf 1071972167417954386) (lf 29139004497941)) (node (lf 11585104751533025091626) (lf 8855419034664868462636) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 138003676356811) (lf 1157540562887917588) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 9002920912068589207564) (lf 2105585) (lf 2105585))) (node (node (lf 14698373259) (lf 7600896311467144855576) (lf 14698373259) (lf 14698373259)) (node (lf 1548449) (lf 7896134305132256542774) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 108862456561734) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244331) (lf 1071934784022609934) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 909817291662245924) (lf 4764803079)) (node (lf 1053944579064422538) (lf 7895963155152276619294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405666967751) (lf 9372081013107238862932) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846348531) (lf 6272559592575707807752) (lf 16846348531) (lf 16846348531))) (node (node (lf 918828892453707914) (lf 7895990169053459496976) (lf 115455700910130) (lf 918828892453707914)) (node (lf 64324987412501) (lf 7379535391378320605224) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401683) (lf 141296640262156) (lf 5973401683) (lf 5973401683)) (node (lf 139105067163835) (lf 7305550241306580729868) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 117108525703317) (lf 8043537104443686584344) (lf 1108019656671527016) (lf 117108525703317)) (node (lf 4094074909) (lf 9297996778346138517550) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 945846092506480676) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 9003083041655174840332) (lf 3383707) (lf 3383707))) (node (node (lf 14832345237) (lf 7896134288639582126104) (lf 14832345237) (lf 14832345237)) (node (lf 12027664488512367419398) (lf 8043681238323460374586) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1892551) (lf 1098989370558283850) (lf 1892551) (lf 1892551)) (node (lf 3424565) (lf 7453250299084138692628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 1125990074984235044) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 6863008537417445982238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 9372081032898448162936) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 738665112659066888) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 96217938927759) (lf 7896134284241535614992) (lf 909835983628353606) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 9150512894450206359592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 1157518572252381198) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672121417788) (lf 9224038646573628030988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838725127) (lf 7379481339386699038744) (lf 5838725127) (lf 5838725127)) (node (lf 4228341815) (lf 9371909855430677545006) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 141298653528106) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 738668411193950222) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 9298140881439586730008) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 9150566947541339553850) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1126030764498567338) (lf 1126015366369067090) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424585) (lf 7748542319452104507412) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155211) (lf 9297843639466133225488) (lf 891806191956049962) (lf 1155211)) (node (lf 11745452175) (lf 8043735266125826129950) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 88519813251080) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538359) (lf 7748524298456525225992) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82209907429036952849055752) (lf 7526974227183351070744) (lf 8781596046065551425610) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 7379535393577343860780) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 1157559254183215118) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 9002776796880513089548) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 972878685320454280) (lf 7896017195049270280216) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325175) (lf 9298113875234985246772) (lf 17114325175) (lf 17114325175)) (node (lf 1056861) (lf 10805379122) (lf 1056861) (lf 1056861)) (node (lf 3408153) (lf 891790798524825614) (lf 3408153) (lf 3408153))) (node (node (lf 12282355881) (lf 7379454319987958022172) (lf 12282355881) (lf 12282355881)) (node (lf 129206509478091) (lf 9372026963314640552008) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438094895) (lf 1157559260625666158) (lf 69826438094895) (lf 69826438094895)) (node (lf 3293523) (lf 1071938082557493268) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 1098968476816916516) (lf 155659)) (node (lf 1400875) (lf 8043744272225569259548) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 9371909873022863589454) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722695761) (lf 9224002615577585745928) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017453136196747268) (lf 8043492064049366286352) (lf 909835981346619442) (lf 81000834017453136196747268)) (node (lf 11879686289) (lf 7379508369780556333096) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 1157506477490077708) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315055288) (lf 1107960283043528712) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801155093) (lf 9297870665461944008728) (lf 9003083080138081812562) (lf 46732801155093)) (node (lf 16845873339) (lf 9372026947921477763116) (lf 16845873339) (lf 16845873339)) (node (lf 14698569931) (lf 1071945231933227028) (lf 14698569931) (lf 14698569931)) (node (lf 3227907) (lf 9002956940865608237068) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952629898) (lf 9371783742546483036184) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 2105529) (lf 8043744286519220420662) (lf 2105529) (lf 2105529)) (node (lf 16242262246) (lf 1098987171535028294) (lf 16242262246) (lf 16242262246)) (node (lf 3391789) (lf 6272631656766815633428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3506553) (lf 9076707901557701165092) (lf 1122313)) (node (lf 33538124898317) (lf 7600833264370896437278) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 9298239994716249522262) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 7748299118475156291592) (lf 8389599349) (lf 8389599349))) (node (node (lf 25839664226315) (lf 7527091316375616405520) (lf 1108000964973576242) (lf 25839664226315)) (node (lf 93091568025198314593337380) (lf 8043618178033072422952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667603) (lf 1157555955514064908) (lf 7986667603) (lf 7986667603)) (node (lf 140204578791611) (lf 639588120148426764) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 954848893111279762) (lf 9371702677753190219800) (lf 1108016358136594540) (lf 954848893111279762)) (node (lf 8389107741) (lf 7896107279136445759534) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 141298250907684) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 6272559595874242691086) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730829) (lf 9298086838244058185752) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393167559) (lf 9371864826031473524794) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121032777) (lf 1126010968322555978) (lf 8121032777) (lf 8121032777)) (node (lf 3375425) (lf 8781415872393642328084) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92369178460297) (lf 3539327) (lf 1125990074984267812) (lf 92369178460297)) (node (lf 846771849111306380) (lf 8855256897381701435422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436416017) (lf 17247830049) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863540) (lf 9076536749378697986056) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 113811198828687) (lf 9298239956233342550032) (lf 9224317901636362715206) (lf 113811198828687)) (node (lf 4228309043) (lf 9150548923247225389096) (lf 4228309043) (lf 4228309043)) (node (lf 5973401685) (lf 1157533965415399438) (lf 5973401685) (lf 5973401685)) (node (lf 139104664395965) (lf 7453223273088327909388) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10256777031044749737990) (lf 7895990173451506008088) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 4228309039) (lf 9372026949020989390894) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 1071950180607967274) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 9224110705267177717774) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 9372026936926361485336) (lf 1319065) (lf 1319065)) (node (lf 13490512009) (lf 9298276008120105762874) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 130852689133672) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 9002920916466635718676) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476787339) (lf 6346382602065745772560) (lf 909820590465564714) (lf 11476787339)) (node (lf 12819226767) (lf 9298122870339612098590) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157712302098) (lf 1157540562082611208) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 135805995245751) (lf 9002902895471056437256) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7674638256168252833928) (lf 8855139800492854706200) (lf 1071967769371410506) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 9150485875051465343020) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 1157562552718147598) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388927) (lf 76973062111244) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12550660253) (lf 6863008534118911098904) (lf 12550660253) (lf 12550660253)) (node (lf 516157) (lf 9298239976024551850036) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 134151224066098) (lf 1827025) (lf 1827025)) (node (lf 3375389) (lf 909805197034340366) (lf 3375389) (lf 3375389))) (node (node (lf 12215238824) (lf 7600833263271384809500) (lf 12215238824) (lf 12215238824)) (node (lf 129207314800843) (lf 9298086866831360507980) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507191861423) (lf 1157562559563251828) (lf 132507191861423) (lf 132507191861423)) (node (lf 3424597) (lf 9224480003735157653524) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 7748524313849688014884) (lf 872488965)) (node (lf 1342104577880973322) (lf 6346436652957855711262) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 639585917232857096) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 112710479093899) (lf 7527046280379342618640) (lf 1098987168514752562) (lf 112710479093899)) (node (lf 32439284441139) (lf 8043591156435308150824) (lf 32439284441139) (lf 32439284441139)) (node (lf 14295916693) (lf 1157518572118163468) (lf 14295916693) (lf 14295916693)) (node (lf 69827377979451) (lf 1107960283043561480) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 83418980840614172431630340) (lf 6641584554839210524696) (lf 9224480037820018114642) (lf 83418980840614172431630340)) (node (lf 16845856939) (lf 9297969756748374245422) (lf 16845856939) (lf 16845856939)) (node (lf 1810525) (lf 1107974028952256532) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1071933684510949388) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 8043681219631762702360) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445588753034933305504) (lf 9371909859828724056118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 958573) (lf 1157562556476244038) (lf 958573) (lf 958573)) (node (lf 3522863) (lf 7748371182666264117268) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852209157) (lf 3277179) (lf 8781596025174830497828) (lf 40133852209157)) (node (lf 90673421238059478307651596) (lf 7895990176750040891422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491847) (lf 9372081014206750490710) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528305913909) (lf 9002677715489687502856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25840603750411) (lf 7896044212248988041232) (lf 134148204068914) (lf 25840603750411)) (node (lf 134702591025317) (lf 7822320299542938452008) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1157560353560641548) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501002938) (lf 7305577262904345001996) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 2080579603) (lf 7600833261072361553944) (lf 1126035154961088620) (lf 2080579603)) (node (lf 16980091067) (lf 7896134300734210031662) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 93469293297706) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 666610817424326670) (lf 3195149) (lf 3195149))) (node (node (lf 6375596047) (lf 8855392002071987912728) (lf 6375596047) (lf 6375596047)) (node (lf 117661570236615) (lf 9298086856935755857978) (lf 117661570236615) (lf 117661570236615)) (node (lf 66527500509225) (lf 115459526328402) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 81370840186900) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 6420151563962208682000) (lf 9076897052742051069988) (lf 1138699)) (node (lf 34637770743823) (lf 7600959365160463040542) (lf 34637770743823) (lf 34637770743823)) (node (lf 16174948559) (lf 141304022384673) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 765686710423339016) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354310794) (lf 5829873772398985314328) (lf 1107994367903989830) (lf 927837191354310794)) (node (lf 16577454263) (lf 9372080988917983051816) (lf 16577454263) (lf 16577454263)) (node (lf 5973385241) (lf 1157540562485264398) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 8781388846397831544844) (lf 2089087) (lf 2089087))) (node (node (lf 1677893641) (lf 9297942723055982067736) (lf 1677893641) (lf 1677893641)) (node (lf 8523341871) (lf 7896026217641687826484) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 1107978977626996778) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 765690009226657806) (lf 3277077) (lf 3277077))) (node (node (lf 3557138469) (lf 6198817663272125448220) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 8855365006862502707272) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 141303753916520) (lf 8389500973) (lf 8389500973)) (node (lf 3293515) (lf 945837292856688660) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624500363) (lf 7526974222785304559632) (lf 8781596028473365381162) (lf 13624500363)) (node (lf 3288719405) (lf 9298275992726942973982) (lf 3288719405) (lf 3288719405)) (node (lf 120410819158163) (lf 141296371859464) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957968232630) (lf 909801898767892488) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5570207763) (lf 6420178589958019465240) (lf 1071967769371443274) (lf 5570207763)) (node (lf 16711622837) (lf 9150503889449974857772) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844770185298) (lf 1157518572655034388) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105473) (lf 7748524300655548481548) (lf 2105473) (lf 2105473))) (node (node (lf 12550643851) (lf 7822239225953552613400) (lf 12550643851) (lf 12550643851)) (node (lf 96718788214909369626001440) (lf 9371783759039157452854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 137449758998578) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 945833994321805326) (lf 3490077) (lf 3490077))) (node (node (lf 15436529838) (lf 7527055294175667142684) (lf 15436529838) (lf 15436529838)) (node (lf 1053962173263995018) (lf 8855419052257054507084) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 131407143362735) (lf 5460866824533992112136) (lf 131407143362735) (lf 131407143362735)) (node (lf 3408225) (lf 7748398213060121411620) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483134469) (lf 3252619) (lf 9002902910864219226148) (lf 2483134469)) (node (lf 129205167055019) (lf 6862945487022662680606) (lf 129205167055019) (lf 129205167055019)) (node (lf 61029271330887) (lf 9150548947436481200212) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753663295664) (lf 639585921125171208) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 112711552966797) (lf 9371720687753653223440) (lf 111057922768946) (lf 112711552966797)) (node (lf 1482805) (lf 7896026211044618059816) (lf 1482805) (lf 1482805)) (node (lf 14832803989) (lf 909815644810723340) (lf 14832803989) (lf 14832803989)) (node (lf 1702428837122097210) (lf 5460875833932270125068) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 99516339626131) (lf 7527028270378879615000) (lf 137447141638248) (lf 99516339626131)) (node (lf 4094124077) (lf 9150404811357684154414) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 1157518573728776228) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 1071933684510982156) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958028) (lf 9371846792941266337816) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1736904) (lf 9372062982216054931510) (lf 1736904) (lf 1736904)) (node (lf 16040911047) (lf 111061479817290) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 9002749779680795328532) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 90167202086948) (lf 40134926082057)) (node (lf 103915460059301) (lf 6715425577628246376478) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 9372081016405773746266) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320629) (lf 738665109035188232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 81605370651179753903570950) (lf 7600977371862391160848) (lf 134148204101682) (lf 81605370651179753903570950)) (node (lf 134702322458773) (lf 9298059825442386935848) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1157506477624295438) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 666609717912698892) (lf 2072701) (lf 2072701))) (node (node (lf 5838675975) (lf 9371720692151699734552) (lf 5838675975) (lf 5838675975)) (node (lf 12684992669) (lf 9298086850338686091310) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 909820594022334506) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 738668407570071566) (lf 3162383) (lf 3162383))) (node (node (lf 999903581619609742) (lf 9298122867041077215256) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 9150548933142830039098) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1098993768604794962) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885804043) (lf 7600743184681767469072) (lf 945849385739501610) (lf 2885804043)) (node (lf 97318524510351) (lf 9298077834343338311710) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 725160912994074632) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 945830694041829384) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361898505) (lf 6641530511643681980440) (lf 1107994367904022598) (lf 44531361898505)) (node (lf 3825655833) (lf 9297942734051098345516) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 141296774512654) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747966) (lf 7453250294686092181516) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 84628054252200188107194376) (lf 7379508360984463310872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 7822320306140008218676) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 141300532297778) (lf 14967038111) (lf 14967038111)) (node (lf 3227927) (lf 78072305303566) (lf 3227927) (lf 3227927))) (node (node (lf 99517413531813) (lf 7600770212876601507868) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486230763086635018) (lf 9371909869724328706120) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1957999) (lf 141303619682412) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 1071938082557460500) (lf 3162451) (lf 3162451)))) (node (node (node (lf 24740152582149) (lf 9371648630159615164432) (lf 93465736970282) (lf 24740152582149)) (node (lf 3288670225) (lf 9150359772062875484200) (lf 3288670225) (lf 3288670225)) (node (lf 1089988771796639890) (lf 1157559253780561928) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2039929) (lf 945830695786921992) (lf 2039929) (lf 2039929))) (node (node (lf 1220755) (lf 7379409281792660979736) (lf 1071972167417921618) (lf 1220755)) (node (lf 1531963) (lf 8855364991469339918380) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 1157533965818052628) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 9002902897670079692812) (lf 1056881) (lf 1056881))) (node (node (lf 12550660235) (lf 9150404799263056248856) (lf 12550660235) (lf 12550660235)) (node (lf 1564833) (lf 9371846809433940754486) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 945864784204152902) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 1071934784022577166) (lf 3178789) (lf 3178789))) (node (node (lf 10920724719606218129416) (lf 7896026204447548293148) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59929625469003) (lf 9372026965513663807564) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 7305541231908302716936) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 9002776810074652622884) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 90166933209124) (lf 155653)) (node (lf 11879653513) (lf 9371846795140289593372) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 8855401038958056620110) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 8781280757807751200776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42333143932933) (lf 7526983229984559317008) (lf 1071950177185398826) (lf 42333143932933)) (node (lf 11879702673) (lf 7895990182247599030312) (lf 11879702673) (lf 11879702673)) (node (lf 12544200349672429731860) (lf 1157503178955145228) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 113643749955258445145505848) (lf 74774039298056) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190542357) (lf 8043492068447412797464) (lf 1098993765584830546) (lf 46731190542357)) (node (lf 11585104750433446281258) (lf 9298140892434703007788) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967070923) (lf 141297177133076) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 945832894541742092) (lf 3162371) (lf 3162371))) (node (node (lf 837756402579685514) (lf 7896044216647034552344) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 2105533) (lf 9150512902146787754038) (lf 2105533) (lf 2105533)) (node (lf 1925351) (lf 141300532609094) (lf 1925351) (lf 1925351)) (node (lf 3260715) (lf 1098956382189486094) (lf 3260715) (lf 3260715)))) (node (node (node (lf 122887) (lf 3424633) (lf 909817291930681380) (lf 122887)) (node (lf 1417261) (lf 8043537107742221467678) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 9298140915524447191126) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 666607514997129224) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828892453732493) (lf 8043564121643404345360) (lf 115455969345586) (lf 918828892453732493)) (node (lf 64325524299813) (lf 7600896320263237877800) (lf 64325524299813) (lf 64325524299813)) (node (lf 6376054867) (lf 88520082161676) (lf 6376054867) (lf 6376054867)) (node (lf 139105067032763) (lf 7453124193896525578252) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117110136316053) (lf 8855193843688383250456) (lf 1126034055449444456) (lf 117110136316053)) (node (lf 8389107765) (lf 9371783754641110941742) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 90170758856740) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 9076870017950147264524) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 8043708241229526974488) (lf 12684861581) (lf 12684861581)) (node (lf 1468216364308684806) (lf 9150485882748046737466) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 8121098345) (lf 1157559258209747018) (lf 8121098345) (lf 8121098345)) (node (lf 3359035) (lf 7748398204264028389396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187435657) (lf 3408255) (lf 1071946878650515492) (lf 110511187435657)) (node (lf 846773498580123812) (lf 7527091324072197799966) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448841) (lf 88520082333708) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 738665112927502344) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124972175) (lf 8043708236831480463376) (lf 945864780378947654) (lf 113810124972175)) (node (lf 1499191) (lf 7896161319033439420456) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101254) (lf 88520215904270) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792886373586534460) (lf 6272631652368769122316) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838921759) (lf 7527055291976643887128) (lf 5838921759) (lf 5838921759)) (node (lf 4228341807) (lf 9371927869829187059758) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 93469293772842) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 738668411462385678) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 9371927857734559154200) (lf 270353) (lf 270353)) (node (lf 12101532535098593320968) (lf 9371927876426256826426) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8389533805) (lf 1157562557281550418) (lf 8389533805) (lf 8389533805)) (node (lf 3457353) (lf 909808495569223700) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11476770955) (lf 9371630615761105649680) (lf 9002902914162754109482) (lf 11476770955)) (node (lf 16040452267) (lf 8043744273325080887326) (lf 16040452267) (lf 16040452267)) (node (lf 1522266157846528083) (lf 891801246032773128) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672183) (lf 891787499989942280) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 79724190736521) (lf 7600761203478323494936) (lf 9076743951245441122378) (lf 79724190736521)) (node (lf 8120639513) (lf 8855274919476792344620) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 909804095509250060) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7969822190145161560200) (lf 8043591147639215128600) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 9371900851529957670964) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 17247830066) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 891790798793261070) (lf 3424537) (lf 3424537))) (node (node (lf 15503581353) (lf 7600815248872875294748) (lf 15503581353) (lf 15503581353)) (node (lf 129207314784459) (lf 9372062992111659581512) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648386740367253582) (lf 1157560360137310318) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3342675) (lf 1098959680724369428) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1161938600137375748) (lf 3342703) (lf 1107975676205875236) (lf 1161938600137375748)) (node (lf 32438747504683) (lf 9371909845535072895004) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 9298140911126400680014) (lf 14027432077) (lf 14027432077)) (node (lf 111225898279995991998988336) (lf 5460875831733246869512) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 95117487743115) (lf 7527028265980833103888) (lf 945864778902454322) (lf 95117487743115)) (node (lf 16174686381) (lf 7600869298665473605672) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 738678858970333196) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410180837560) (lf 1125974681821446152) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801187861) (lf 9371657641756916432920) (lf 9076870056433054236754) (lf 46732801187861)) (node (lf 12819325099) (lf 9298276000423524368428) (lf 12819325099) (lf 12819325099)) (node (lf 16846119123) (lf 1157555956050935828) (lf 16846119123) (lf 16846119123)) (node (lf 3252619) (lf 9076743917160580661260) (lf 3252619) (lf 3252619))) (node (node (lf 981886983818330250) (lf 7600959361861928157208) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 1450145) (lf 8855401025763917086774) (lf 1450145) (lf 1450145)) (node (lf 893033) (lf 1107994370789785670) (lf 893033) (lf 893033)) (node (lf 3440941) (lf 738671706104954900) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 9224281854147646013476) (lf 13745036271621)) (node (lf 59926403964941) (lf 8043555122140730982430) (lf 59926403964941) (lf 59926403964941)) (node (lf 131406606491851) (lf 9372026971011221946454) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867093) (lf 666607518621007880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25840603766799) (lf 7600878292670588829712) (lf 1126015363751493682) (lf 25840603766799)) (node (lf 93091568025196665124454420) (lf 9371783751342576058408) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7986733143) (lf 1098966829160628236) (lf 7986733143) (lf 7986733143)) (node (lf 140204578660539) (lf 6051198665889813790732) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 954862087250813074) (lf 6420241640352802766872) (lf 1126030756914511980) (lf 954862087250813074)) (node (lf 12685107381) (lf 9150485876150976970798) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1098968479837356068) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 666610813532012558) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 9371873814539030609944) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 7896134307331279798330) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 1157562556744679498) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 891794094777843732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109961364504713) (lf 5756068777307456864272) (lf 9003083054849314373668) (lf 109961364504713)) (node (lf 846773498580074636) (lf 9297978755151535980574) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 17247862817) (lf 7583965201) (lf 7583965201)) (node (lf 1117027414004367540) (lf 9224110701968642834440) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 783713206245908618) (lf 9372026932528314974224) (lf 108858899759174) (lf 783713206245908618)) (node (lf 7986405427) (lf 9371909852132142661672) (lf 7986405427) (lf 7986405427)) (node (lf 8120901719) (lf 909815644944941070) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345000124) (lf 7748371178268217606156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777044238889271302) (lf 8043564126041450856472) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 4228309023) (lf 9298276001523035996206) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1157555957527330858) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 7453250295785603809294) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 9298275989428408090648) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 9372062984415078187066) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 141303216980072) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195211) (lf 9076707892761608142868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13624270987) (lf 6420169578360718196752) (lf 9076707904856236048426) (lf 13624270987)) (node (lf 16040583343) (lf 9371909846634584522782) (lf 16040583343) (lf 16040583343)) (node (lf 1522266157846519826) (lf 88519813693448) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 140204310192311) (lf 9224263824355973709832) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1204243) (lf 9371648634557661675544) (lf 1098989367538286666) (lf 1204243)) (node (lf 16711622839) (lf 7600977387255553949740) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 738678859507204116) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 1071933684510507020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14698143901) (lf 7379517368183718068248) (lf 14698143901) (lf 14698143901)) (node (lf 516145) (lf 9372026952319524274228) (lf 516145) (lf 516145)) (node (lf 2105567) (lf 141303619682354) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 909805197302775822) (lf 3391773) (lf 3391773))) (node (node (lf 126456052433064) (lf 7895981168451274506268) (lf 126456052433064) (lf 126456052433064)) (node (lf 129206509461643) (lf 9371900864724097204300) (lf 129206509461643) (lf 129206509461643)) (node (lf 140203773485263) (lf 1126035157578367094) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359067) (lf 765702099962249252) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 891802893152731172) (lf 1409359877)) (node (lf 102816082665643) (lf 6420223629252828135454) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197556295) (lf 9372026966613175435342) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663541424) (lf 7305550239107557474312) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 112711552835723) (lf 7600833256674315042832) (lf 1107994367903711282) (lf 112711552835723)) (node (lf 1378131176279400466) (lf 7379517376979811090472) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16443449557) (lf 88520081686540) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 1125974681821478920) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 83418980840616371454885892) (lf 6715371531134182948888) (lf 130849266565224) (lf 83418980840616371454885892)) (node (lf 1126004373065261226) (lf 9371756733043346669614) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241869909) (lf 1157560354097512468) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 1098955282677825548) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799912972) (lf 8855337958876459368472) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295867593) (lf 9150666024534118629430) (lf 14295867593) (lf 14295867593)) (node (lf 892965) (lf 945866983227408458) (lf 892965) (lf 892965)) (node (lf 3162419) (lf 738671709728833556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3309947) (lf 9002956954059747770404) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 8043564129339985739806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439662223) (lf 9150666044325327929434) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 9076464691784659927048) (lf 8389566517) (lf 8389566517))) (node (node (lf 43432789794827) (lf 9297996761853464100880) (lf 135247849914418) (lf 43432789794827)) (node (lf 103915996881045) (lf 7896107275837910876200) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 1125988426924900364) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034554964132026) (lf 7453151215494289850380) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838675987) (lf 7895981166252251250712) (lf 9224480053213180903534) (lf 5838675987)) (node (lf 12685058221) (lf 8043708253324154880046) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 141298653085738) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 8781316789903305113614) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613844549646) (lf 8043744270026546003992) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 126457663258823) (lf 9371873833230728282170) (lf 126457663258823) (lf 126457663258823)) (node (lf 13282196226605859799080) (lf 141301337915474) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3547567) (lf 81371108622356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 6715299469142098378768) (lf 9224471005331995918372) (lf 1006739467)) (node (lf 61026049810447) (lf 8855337962174994251806) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 725156514947497992) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 765686710691774472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1187857) (lf 6198808653873847435288) (lf 1126008766681907270) (lf 1187857)) (node (lf 135252682408119) (lf 7527055302971760164908) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901705) (lf 88520216346638) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 9002749775282748817420) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3825410069) (lf 9371729699350954491928) (lf 3825410069) (lf 3825410069)) (node (lf 8523341855) (lf 9371765743541136310324) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 1157560355573907498) (lf 14967070879) (lf 14967070879)) (node (lf 3293461) (lf 9076563774274997141518) (lf 3293461) (lf 3293461))) (node (node (lf 3020201989) (lf 6346391615862070296604) (lf 3020201989) (lf 3020201989)) (node (lf 50033081294923) (lf 9150539933640156676168) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 141304022384744) (lf 7315497005) (lf 7315497005)) (node (lf 3342667) (lf 9076743921558627172372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 7600761199080276983824) (lf 9002956957358282653738) (lf 1155085)) (node (lf 3288703017) (lf 9372080983420424912926) (lf 3288703017) (lf 3288703017)) (node (lf 133605361377491) (lf 1071945231127920648) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 9002920909869565952008) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417811) (lf 6641539518842936737816) (lf 1098989367538319434) (lf 417811)) (node (lf 12416524441) (lf 9298077842039919706156) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844770185290) (lf 88520618557460) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056895) (lf 891789699013197836) (lf 1056895) (lf 1056895))) (node (node (lf 14698127499) (lf 7896026202248525037592) (lf 14698127499) (lf 14698127499)) (node (lf 1564861) (lf 7822320307239519846454) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 141304022384690) (lf 2105565) (lf 2105565)) (node (lf 3359007) (lf 9076743918260092289038) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 7600842270470639566876) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212746) (lf 9298140910026889052236) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773255855) (lf 6051162634893771505672) (lf 140203773255855) (lf 140203773255855)) (node (lf 3440993) (lf 765702103586127908) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 2483200005) (lf 3277175) (lf 9076689887159191650340) (lf 2483200005)) (node (lf 837765199746654346) (lf 7379454321087469649950) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 61028197523471) (lf 9371909876321398472788) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 8781289765007005958152) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 6715398548333900709904) (lf 1071967769371164722) (lf 774704907479523466)) (node (lf 33538661834773) (lf 8043600163634562908200) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443416725) (lf 945844441829752844) (lf 16443416725) (lf 16443416725)) (node (lf 1702429936633724986) (lf 6051171644292049518604) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 117108525670547) (lf 7600815246673852039192) (lf 1099009158747635816) (lf 117108525670547)) (node (lf 4094124061) (lf 7600896323561772761134) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 90170758414372) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1098955282677858316) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 7600977376260437671960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1736908) (lf 9372080996614564446262) (lf 1736908) (lf 1736908)) (node (lf 1958119) (lf 141300801044554) (lf 1958119) (lf 1958119)) (node (lf 3309875) (lf 9076536755975767752724) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 1071946878650482724) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 6862999530218191224862) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 9298276037806919712880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 7305649318299359805448) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 81605370723237347941498886) (lf 7896125277042280857616) (lf 135247849947186) (lf 81605370723237347941498886)) (node (lf 846777897163456660) (lf 9371864816135868874792) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798002144061571270) (lf 738678859104550926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 8781316788803793485836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921753) (lf 6641611576436974796824) (lf 5838921753) (lf 5838921753)) (node (lf 16980091053) (lf 9371873826633658515502) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 945849391041364010) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 7305649321597894688782) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 9371909843336049639448) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 9298122885732774887482) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1157559258746617938) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 891794097328144404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033287691) (lf 7895891089861657165840) (lf 93465468092458) (lf 5033287691)) (node (lf 11879702671) (lf 9371864810638310735902) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 1157506477221642248) (lf 16174948553) (lf 16174948553)) (node (lf 1684412239320891446) (lf 74773770420232) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 44531361882121) (lf 6715317487938654404632) (lf 1126008766681940038) (lf 44531361882121)) (node (lf 8120639543) (lf 9371729710346070769708) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 1071945231530573838) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 7748398199865981878284) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828750302635262088) (lf 7527082313574408159256) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325179) (lf 7896107282434980642868) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 111061479538738) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 78072573739022) (lf 3277079) (lf 3277079))) (node (node (lf 11544101029) (lf 7895918118056491204636) (lf 11544101029) (lf 11544101029)) (node (lf 1486237360156401674) (lf 8855419050058031251528) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69826572574799) (lf 135250735710316) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195219) (lf 1098959680724336660) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42332338626565) (lf 6346391609265000529936) (lf 1071950177185366058) (lf 42332338626565)) (node (lf 7583703081) (lf 6641611585233067819048) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970819895442) (lf 1107974028146950152) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528440393833) (lf 8781596009781667708936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161191059) (lf 7526983234382605828120) (lf 1098993765584797778) (lf 14161191059)) (node (lf 67624193450035) (lf 9298086849239174463532) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853195) (lf 909815645347594260) (lf 14832853195) (lf 14832853195)) (node (lf 2105599) (lf 9224263826554996965388) (lf 2105599) (lf 2105599))) (node (node (lf 14698143883) (lf 9297978751853001097240) (lf 14698143883) (lf 14698143883)) (node (lf 2105535) (lf 8855355989767643299894) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 1157540566243360838) (lf 1777825) (lf 1777825)) (node (lf 3457321) (lf 1098956382189453326) (lf 3457321) (lf 3457321))) (node (node (lf 89464347826477860678565896) (lf 9371765730346996776988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710733) (lf 9298276018015710412876) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372026984762365821102) (lf 7453115184498247565320) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3539297) (lf 9224137738959569895460) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3244399) (lf 90167201644580) (lf 90119)) (node (lf 12416524425) (lf 7600977378459460927516) (lf 12416524425) (lf 12416524425)) (node (lf 14832738507) (lf 9150548944137946316878) (lf 14832738507) (lf 14832738507)) (node (lf 62129856946225) (lf 9002641686692668473352) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42334217805837) (lf 7600770206279531741200) (lf 1098971775352274986) (lf 42334217805837)) (node (lf 16174686383) (lf 9150368779262130241576) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230484) (lf 725160913262510092) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955257345633878072) (lf 1071931485487693832) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29138736029701) (lf 8855148807692109463576) (lf 1108000964973789266) (lf 29138736029701)) (node (lf 12685107371) (lf 9150666019036560490540) (lf 12685107371) (lf 12685107371)) (node (lf 16846151899) (lf 88520619032596) (lf 16846151899) (lf 16846151899)) (node (lf 3195139) (lf 945832894810177548) (lf 3195139) (lf 3195139))) (node (node (lf 981871590655541386) (lf 9150422813661565763608) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1515697) (lf 9371873831031705026614) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 1071965573770756166) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 1107963581578444814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 8781559996377811468324) (lf 4764852231)) (node (lf 24741897609229) (lf 9150341752166807830558) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439695047) (lf 9371927891819419615318) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846315731) (lf 7305577260705321746440) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 8855220860888101011472) (lf 1071972167417741362) (lf 1171471)) (node (lf 64324987297813) (lf 7822257249148155150376) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 141296640294924) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578857179) (lf 7748272099076415275020) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 117110136348821) (lf 9150341748868272947224) (lf 1126035154961088616) (lf 117110136348821)) (node (lf 4094009373) (lf 7600959373956556062766) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 141298250874916) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 9224470992137856385036) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 8855364980474223640600) (lf 14832345229) (lf 14832345229)) (node (lf 1468220762355195910) (lf 8855355991966666555450) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7584161865) (lf 1107996569813041226) (lf 7584161865) (lf 7584161865)) (node (lf 3506491) (lf 765693307493105684) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110512261177481) (lf 3473791) (lf 1098968476817391652) (lf 110512261177481)) (node (lf 792728653582860428) (lf 7600878300367170224158) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 88520216551438) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 8781388844198808289288) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198713999) (lf 8855401004873196158992) (lf 945864780647383110) (lf 113811198713999)) (node (lf 3825655859) (lf 8043744278822639026216) (lf 3825655859) (lf 3825655859)) (node (lf 1108007568553951430) (lf 141296774037518) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245789) (lf 738667308058443788) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921735) (lf 7600842268271616311320) (lf 5838921735) (lf 5838921735)) (node (lf 4228341791) (lf 9150666020136072118318) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 93467146289194) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 8781388847497343172622) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 9150666008041444212760) (lf 1319071) (lf 1319071)) (node (lf 14027399367) (lf 9298239979323086733370) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 10805411944) (lf 7584194637) (lf 7584194637)) (node (lf 3490121) (lf 909808495837659156) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13624254603) (lf 5829873768000938803216) (lf 7748542331546732412970) (lf 13624254603)) (node (lf 105015105904783) (lf 8855401012569777553438) (lf 105015105904783) (lf 105015105904783)) (node (lf 12470404365078758055954) (lf 909815644542287880) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 136905775308983) (lf 891787500258377736) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252850316) (lf 7895909108658213191704) (lf 9224317903835385970762) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 7822320301741961707564) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 1157560353694859278) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824415) (lf 945832893065084940) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671595667) (lf 9150395792063801491480) (lf 10671595667) (lf 10671595667)) (node (lf 17114325167) (lf 8043744285419708792884) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 17247862834) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 9224263827654508593166) (lf 3473689) (lf 3473689))) (node (node (lf 15503646889) (lf 7379472334386467536924) (lf 15503646889) (lf 15503646889)) (node (lf 120410282221707) (lf 9372081006510169096264) (lf 120410282221707) (lf 120410282221707)) (node (lf 1648379043718479918) (lf 1157562559160598638) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375445) (lf 1107966880113328148) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1125990074983792676) (lf 1204363)) (node (lf 1342097980676988938) (lf 9372026939125384740892) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14832738445) (lf 9371927887421373104206) (lf 14832738445) (lf 14832738445)) (node (lf 111225898279995991730552880) (lf 6051171642093026263048) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 112709673787531) (lf 6420241635954756255760) (lf 108858631045170) (lf 112709673787531)) (node (lf 11879653521) (lf 7822230227550390878248) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785941) (lf 1157515273583230988) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 1071931485487726600) (lf 2056315) (lf 2056315))) (node (node (lf 46732801122309) (lf 6346436649659320827928) (lf 9224444009022999085138) (lf 46732801122309)) (node (lf 138001528610987) (lf 9372080991117006307372) (lf 138001528610987) (lf 138001528610987)) (node (lf 16846119115) (lf 1098966829697499156) (lf 16846119115) (lf 16846119115)) (node (lf 3260675) (lf 9224317869750525509644) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952547978) (lf 7822320290746845429784) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 2105521) (lf 9150548930943806783542) (lf 2105521) (lf 2105521)) (node (lf 958569) (lf 1157560357452955718) (lf 958569) (lf 958569)) (node (lf 3457325) (lf 7305649324896429572116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541129293829) (lf 3219847) (lf 945846088681275428) (lf 22541129293829)) (node (lf 59926403915789) (lf 6715398556030482104350) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 9298276023513268551766) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867061) (lf 666607518889443336) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43432789811215) (lf 7896026197850478526480) (lf 7248609330) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 7527172394363048755240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667591) (lf 1157559254048997388) (lf 7986667591) (lf 7986667591)) (node (lf 9372081034555501134042) (lf 6272559594774731063308) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 954862087519248530) (lf 7379472332187444281368) (lf 1108019656671527020) (lf 954862087519248530)) (node (lf 12685107373) (lf 9298059828740921819182) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1125990077601628196) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 7453151216593801478158) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 8043708259921224646714) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 115459526295634) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 909808493555761172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109962438246537) (lf 5829855753602429288464) (lf 9076870031144286797860) (lf 109962438246537)) (node (lf 1433647) (lf 9371765731446508404766) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 141303216980001) (lf 14027448525) (lf 14027448525)) (node (lf 1135041812513849524) (lf 7453250292487068925960) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927828394321764490) (lf 9298275985030361579536) (lf 1071965570348154950) (lf 927828394321764490)) (node (lf 7986470967) (lf 9372026945722454507560) (lf 7986470967) (lf 7986470967)) (node (lf 5973401625) (lf 1157536164438687758) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 738667311682322444) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10256777044239291924486) (lf 8855220865286147522584) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 8523341879) (lf 9372062977818008420398) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 1098971778372239402) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 7748398200965493506062) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 9371864833728054919240) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 141303619682408) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 9224281845351552991252) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 6641530507245635469328) (lf 945849387216158762) (lf 1400971)) (node (lf 16040452239) (lf 9150666011339979096094) (lf 16040452239) (lf 16040452239)) (node (lf 120410953392339) (lf 141296371826696) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363734) (lf 7748542312855034740744) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 172051) (lf 6198817661073102192664) (lf 1107996566927245386) (lf 172051)) (node (lf 12416622761) (lf 7896125292435443646508) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905995) (lf 1157515274120101908) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099197104318) (lf 1098955282677383180) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12550643859) (lf 7527091320773662916632) (lf 12550643859) (lf 12550643859)) (node (lf 499769) (lf 9372080995515052818484) (lf 499769) (lf 499769)) (node (lf 1826977) (lf 135250735710258) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 9076707889463073259534) (lf 3440925) (lf 3440925))) (node (node (lf 15436464296) (lf 9371720694350722990108) (lf 15436464296) (lf 15436464296)) (node (lf 981897982156300426) (lf 8855401037858544992332) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 140203773485231) (lf 1157562559697469558) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 7305676355290286866468) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483101701) (lf 3506545) (lf 891802893421166628) (lf 2483101701)) (node (lf 129204361732267) (lf 6641584558137745408030) (lf 129204361732267) (lf 129204361732267)) (node (lf 43435743043599) (lf 9372062995410194464846) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731607728) (lf 7453124191697502322696) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 95118293082253) (lf 7895981161854204739600) (lf 945866977925742642) (lf 95118293082253)) (node (lf 1378133375302656018) (lf 7600878305864728363048) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14564368533) (lf 141296639819788) (lf 14564368533) (lf 14564368533)) (node (lf 69827243499579) (lf 9076870015751124008968) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99516071190675) (lf 6862945483724127797272) (lf 134148204101736) (lf 99516071190675)) (node (lf 1548349) (lf 7600878309163263246382) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 1125988427461771284) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1107962482066784268) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 9150485864056349065240) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14228750536) (lf 9372026953419035902006) (lf 14228750536) (lf 14228750536)) (node (lf 958501) (lf 111061479784522) (lf 958501) (lf 958501)) (node (lf 3195187) (lf 738671709997269012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852274697) (lf 3342715) (lf 9076743930354720194596) (lf 40133852274697)) (node (lf 97318390292645) (lf 8855220868584682405918) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532684431) (lf 9298239996915272777818) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 9224038644374604775432) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863536651) (lf 9371783738148436525072) (lf 137447141605426) (lf 43433863536651)) (node (lf 134702859460773) (lf 8043681228427855724584) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068499) (lf 1157562552583929868) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298289549712696230074) (lf 7748299120674179547148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691241497) (lf 8043555118842196099096) (lf 3691241497) (lf 3691241497)) (node (lf 12685058205) (lf 8855364992568851546158) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 891806195512819754) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 9076464695083194810382) (lf 3260685) (lf 3260685))) (node (node (lf 12819095695) (lf 8855401009271242670104) (lf 12819095695) (lf 12819095695)) (node (lf 126458200129735) (lf 8043744288718243676218) (lf 126458200129735) (lf 126458200129735)) (node (lf 16846282987) (lf 1071972170840522834) (lf 16846282987) (lf 16846282987)) (node (lf 3162439) (lf 1071938082557018132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 6862873421732043227152) (lf 9224480012531250675748) (lf 2885787659)) (node (lf 11142328850567662002190) (lf 7600977379558972555294) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027432137) (lf 1157502079175065608) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 9002776794681489833992) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9346855575561) (lf 6346382606463792283672) (lf 1071965570348187718) (lf 9346855575561)) (node (lf 1515577) (lf 7600842279266732589100) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 141296774479886) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 9076536751577721241612) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5972893717) (lf 6715425574329711493144) (lf 5972893717) (lf 5972893717)) (node (lf 12819325111) (lf 7896044232040197341236) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1157562554597195818) (lf 14967038159) (lf 14967038159)) (node (lf 3162391) (lf 909805195020877838) (lf 3162391) (lf 3162391))) (node (node (lf 3557072901) (lf 6715326497336932417564) (lf 3557072901) (lf 3557072901)) (node (lf 1486237360290627659) (lf 8855401035659521736776) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68726792233005) (lf 130852689133676) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391821) (lf 9224317874148572020756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 15944059559947) (lf 7895909104260166680592) (lf 9076743933653255077930) (lf 15944059559947)) (node (lf 3288702993) (lf 7379472340983537303592) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954121427) (lf 1157555955245629448) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372063017957162926262) (lf 9076707886164538376200) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 679955) (lf 6715326495137909162008) (lf 9076870052035007725642) (lf 679955)) (node (lf 16711622825) (lf 9371864818334892130348) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 141297176690708) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 891789699281633292) (lf 1056893) (lf 1056893))) (node (node (lf 12550660243) (lf 8043600154838469885976) (lf 12550660243) (lf 12550660243)) (node (lf 1564857) (lf 7896107283534492270646) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 909835987185123398) (lf 1810593) (lf 1810593)) (node (lf 3473695) (lf 9224317870850037137422) (lf 3473695) (lf 3473695))) (node (node (lf 26940786647049) (lf 9297969746852769595420) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 9371927886321861476428) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017742) (lf 6272523563778688778248) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3473761) (lf 765702103854563364) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1006706695) (lf 3309943) (lf 9224263839749136498724) (lf 1006706695)) (node (lf 1053937981860438154) (lf 7600815249972386922526) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912858300615) (lf 9372026969911710318676) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 9076437670186895654920) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379338) (lf 7379481334988652527632) (lf 1098989367538040882) (lf 918820095555379338)) (node (lf 29140480991253) (lf 9150404808059149271080) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 1157540562351046668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204713140459) (lf 6272532573176966791180) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117110136283283) (lf 7822176175558769311768) (lf 1108016358136594536) (lf 117110136283283)) (node (lf 8389107771) (lf 7896044228741662457902) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 891802896977936420) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 1107962482066817036) (lf 3514795) (lf 3514795))) (node (node (lf 10537312397) (lf 9371864807339775852568) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 7822320309438543102010) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1071967772794011722) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 9224110708565712601108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 1098968476817358884) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 7822230222052832739358) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 9372063014101892137072) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 134706483601589) (lf 7453223270889304653832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 81605370723245044522893318) (lf 9150503874056812068880) (lf 1108016358136594482) (lf 81605370723245044522893318)) (node (lf 1098981675520925860) (lf 7822347321140702724136) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962176198) (lf 1157515273717448718) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 114852675792889672658419772) (lf 9002677717688710758412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838725139) (lf 6715398552731947221016) (lf 5838725139) (lf 5838725139)) (node (lf 16980091037) (lf 8855401021365870575662) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 1157540564364312618) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 7453223274187839537166) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 8855419023669752184856) (lf 270367) (lf 270367)) (node (lf 57729796874249) (lf 9371909862027747311674) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 1108000967859552338) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 9002902902068126203924) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033517067) (lf 8043465042451602014224) (lf 93465736527914) (lf 5033517067)) (node (lf 16040468655) (lf 7896134291938117009438) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 738678858701897736) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 74774038855688) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849072140) (lf 6862891440528599253016) (lf 945866979402203210) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 7822230229749414133804) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 1157555955648282638) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 765688909446594572) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972865490711117960) (lf 7600869289869380583448) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819292335) (lf 8043681235024925491252) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 115459526115378) (lf 14966972575) (lf 14966972575)) (node (lf 3293463) (lf 1098956382189010958) (lf 3293463) (lf 3293463))) (node (node (lf 12080971941) (lf 8043492070646436053020) (lf 12080971941) (lf 12080971941)) (node (lf 1486237360290619402) (lf 9150566955237920948296) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826572574767) (lf 141303753916524) (lf 69826572574767) (lf 69826572574767)) (node (lf 3227987) (lf 1107966880113295380) (lf 3227987) (lf 3227987)))) (node (node (node (lf 24740957921293) (lf 6420178585559972954128) (lf 1098971775352242218) (lf 24740957921293)) (node (lf 7583703057) (lf 6715398561528040243240) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954113170) (lf 1125988426656464904) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528306077753) (lf 9002956938666584981512) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1728659) (lf 7600770210677578252312) (lf 1108000964973756498) (lf 1728659)) (node (lf 67623924949035) (lf 9371873825534146887724) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356819) (lf 1157536164841340948) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 7748542315054057996300) (lf 2105597) (lf 2105597))) (node (node (lf 14698373279) (lf 9371765728147973521432) (lf 14698373279) (lf 14698373279)) (node (lf 1548473) (lf 9298077847537477845046) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 108862456528966) (lf 2105553) (lf 2105553)) (node (lf 3522857) (lf 1107963581578412046) (lf 3522857) (lf 3522857))) (node (node (lf 11879653541) (lf 7379535384781250838556) (lf 11879653541) (lf 11879653541)) (node (lf 12249052440094493458444) (lf 9372062994310682837068) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9372026984762097385646) (lf 7748263089678137262088) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3309929) (lf 891802890870865956) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p38142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b491382d906860d3c8da898892bb25944af83d512b92a9e05381c7037615842ad85550ada159c29d81c5154e244c46a892b1246248419181950dea146c3b5876d090a1c8c38c891f0fda1fcc25284f30d1e1a5c348891712520ccc555c6410d992a9e05381c7037615842af855b0ada15ac2b481c501aa279c54792331336078c549c6f514052a3e1e891b90d15280e4b6895b068626024f3c1c702ee05ec4f38289065e0e4a4f3c09d24250c6e0e38031005e036406d81c5014e0054009801700560c6c16b8377070e0bc417a82eb05f206ec2b485550ab6157c2b0815f01f6280c4f3816b02462a3c5498343153a2a6c2428a9895272aa45558485154d2a3e5498a8f090a2a424f3c02f1406036405380150026005c4f3801115c701bc502c2710b3a07c2501c6f50df22b424ffd1730eb127e60cb89f18aca1db441e87f293cf07144f389f1064606543b6876f0e321c6c3d687a306e60aa41658aa106a629fa4f8c9e5016227824f3ca7d01622a3218dc1c702ba474c26485690ae215ec27284e909d6137c0dd80fb06820d6c1b0836506d20c6c0b6812113ce27c44fc86f50df22f924fcc9f90a2a492c5ae922316ed27e65af922316f127c65ea8b5b16ea1be491149e7974a1be45cf8ba11746121628a924a86370d0418d8aa315722a544f1831d0df20b741b7d1f103290c6e097837906820dbc4f889f9140a280c4ff86f505ba08240ed89e7063608341b982310f5a20f43c5436f86f20dd41b781950eda1dbc3b887190e361c743f987eb0f1e08240ed82bb15c61484242848716522b9c118820d0da22cb43168b2e95cf2ba45738aea96532e845d28ae78df21292571cae7173e2ca4106823086df0dd41b7831d064e2e7c5d08ba515c6148491081db0c520afa929c5130a5e14d44828901249714f49255251872a02821a1c34324450b3e37c82af0f421c643d6882306e60b3c341524f88ae4936204843aa497132c2318565090a49263f9883d0fd11fe638f87f90ac9491e1ac88f906820d7c1b388f7121a491637a92228f1b1bfc380870312162424483851f065218b426885cd090e08d43f588270f19490e907924181360e723ecc33b03c208223c8c5230bae08d420087910ff61f6291fc373236e48f63d5923b9086210291cc82f0eb148de37986fd0dfe1c04486890b12120d4c91ac32505be48963179224a467250c058898ca463195c32d89b8a4470c6416c829306e6488c154522f907a1e82916c955016226b2915c93f016225c2914c93d0162257a913c8d901622392912c2af06e6488e3d0883d0f59488637c84870fd21c643f988230aca12b4341521f89ce1a2a90ec2df2369486e22e861aa433127415f521791e20aec90ac32709360e5447e8525033a1dc438e878f046a175c368890aa42704a4908c1e11d59483e144833503b648366478c8d0725482e144833503b6090a8fec32323f934be6978d31072548260e591d30af60e4a903c1db041148160ce82af0ede209c3d152038c46162a900c5bf0b1547fe0ed8335057d47f61498343235346a415451fb8b46162a8fcc33523ef0a241c951f5839605728f9c9830162250250dca1b05ea23e28f8c77306e61c7c3d851ef8a6e1b428f6c92923aa2aea8f5cd351a660e4a374c6e90bf147a615891e78402077a8eec12923ba04ba8f2ca3123aa23ca82ad0550b26412a8f1c46d230f461c3ac51e190121e128efc3f707b9477627291d2a3b733c46798392a3b3000c8aec3db22ba08428ebc5b70b3a162a8eac1cb09d2058a8e9c1cb02c547462d183b88e7b1cf441787cca39f1f3c3ef48358fde20d28e6c5931dd5472e8c4846ca39317042c551c78b7647028e2c81b0e7d470e2e083f4894b12942518564a38316642c551bf8f721c243e683daa37b210c3d251bb8b6e162a8dcc59f07710ffe1ea83fe8dc31bd42a486e0a36f1bd437051b58dee149c1b9819d0f5a46ce41e876ca3631f7c418c81b106146be032823d013920064168800a35b45748b151ab857607828d4c7a10f461c6438d87ad0ede0dcc2b1819c8ebb20243ae51a78e061bfc37e8c190bbe304a8d2c57f07220e3c04c80e68f7f1fbc3df51a387be46868ae8212a33f0f441cd519d8b26373a8c5c7030e02462a3c4c64b093d1c5e38b8788a3371e1c388c00d0e261c428a8d151074946661d487170f81465e417873ca32b16346e9519387760e628c8c7b90e121f341ef518f88da46368c483a8a31716c42d98c28a3131ee48c3c82f0fb91f3e40d87cea30b19f46e6518388120e723a7c82d0e9d46062c78dcca2ff18bc316917d852e45d423547e38fde1f8a8bdc8090fc145e62c68dcea2ef11b414c91758fc61fbc3ce5173905e1e5a8b8c10b1a2145be2c68cd68ef71e54416877a8e6320b4398516d90121e6a8b5c3dd22d300343e7881b0e15459e072806101a1459632d8b4ea2c7017c1ee51618cb2305a8afc58f1bb545368ad83de95b71c0c37f914d15b545763c3915b8fde1f4a8acc5931aa1455e20a915587be454e1d49151a2861f328a7c7010dfa12e4337514d8e061bfc2e785d716912b6e56d85cb15b1452e6ed91498b1e37228a3c061002145163c38212a28720bc3dc478390361e0a8a0c4bf0cdd44fe2e785d7186d44f620a83a8a2771c0c37e82650bf144e62d08670a26f112413e85b10c1d) (ReplayFast.packedGroup 6 0xcbc10781890f0e13b438987d307be02bc47b88f9068623d2156cb2f014e0044031806f00e2322c9098c871d5e3ad41448393065e062415688db8aa224fc30ac5290a560e72156cebb1916321c1c98317038a489c91488db23e606543b7871b0f460ab417f82d51d861684311858b1d7216dc75e8615151d2d6e6778ced07250ab615482ad05be18a45cf870109ce1a32597c0fb02512a4e1b3835906be2a4a4a3c8ff015a251a593c0af248e23d2164c341038a489c91482c906460654273876d173e1c6416f87ad06e52aae1b3835906be1b345494a8f8832180c4d34a5384da10f2518c6030bcd1e3e0a2897085930df41a081c5244e48a419181950eda1c643d6837305b20b7c9158b9f05a61a2a118c283064e06543b5876d0ee21c8c38c871d10821eb43c78231041609c40f185db0bea25b44cd86f5236e0b241b9493f88a22d6c2c1455591ee02b449f431b872a0292163c02b23a613a4272839a832f065c05880af1461065e52980ad164d05a6018802d005e036406d80150026005c015831b058e05a40cb44f38dba0d6e91e8372832f029c0e38377037615842ad85550ace14ec1c5837f038a0d6c46a892b1246248437a851b090a065c48f876b0eda1c8c38c87ed0fe6159425284cd09e6249c3478691155624a21adc0a7038e0ddc0dd85610abe156c2b5856905ae071417782e905ee262c1ad8b29152605dc0bd801086b707149169227245248ac191834f165e46a2163c169058d0d161a28f9d1d82076c0504345824e0e72180c5a103e50b1e1a2836906ca0d841ad837d06820c6c0e38031005a00bc06c81c5002a004c547891911aa24ac48b891512221bd418e80b1032a24743b5876d0abe114439187190f4a1eb41b982dd058e249c18084e70d2e1a4c2c189230a5a24a2547c34506d20d941b0835b06fa0dd41a0831b006200b406c81c5014e0054009802b16be1b345ae855f151d2d761b4836506c20d6c1be837906822e82366c8e1133626044b686f5063a06543b5876d0e461c643d287ad06e60b74163899706021a3c34b869313262664321852d0d992a3e01680d5002a004c54784db09ce19cc5ae800f01f603fc1e48b791d823adc75884ab059a25d25aec4e116ea2d725d1c61d0ce12e860e280d5245648cc91691f3244e1bd418e8195165e1db438c87ad06e60b745cf820903b62cb4273868d05763ac25cfc9a9016225425afc34506d20d941b0835b06f20dd418d8031005a03640e280a7002a004c00b88db1526157c5af4a939526266a5afc0d5002a004c00b8451151e13840988b7516be259c1e4843b087e16e4111824916f3493c04f4b7588a201c45ad4b5f89c22d76228818d15d22d6e1e4843a95d30f841ce4a8f8056261a4f3c43b087e16e42fc498788a20f444aec3ad03e5236e0e2922b23e6489c914867785b247f21a2c34502d3059c0b480108ce719cc2c386768693078c5014345814e071c0dd85610ab615542b685670a760c6c016802f01b6071400a8013068a0d2446a892b1246248437a851b090a065c48f876b0eda1c8c38c87ed0fe6159425284cd09e6249c34786970d22191448b8929065a1b321a4c0a7038e06ec2b0855f0ab615b42b58569063600c4016802b06921bd44c58a8f13350d2605381c703760d142b0855f0ab6155429d831b006200b406c81c5002a004c00b802b13ce236c91981e30691236e574802b002e004c00a80d9005a0c6c1a280a7038e06ec2b685610abe156c2b585690a76236c015898705a9236e8fc81c516b60a0c916922711b648ac19381950ed61db43b887230e321c7442087ad0f1e25741184b5b81aa47e45968393062e2d6c15a820896b73ac45948b2f838a48b4913922b032a0d3c16391f095d300ac00b8013002a0364016803106360d144f380a7038e06ec2b685610abe156c2aa856b0ad214ec0e28ae9151e078c9194b2d80c60272574c34915cf1a341e8868b0c762a9e2cf8678869326444708993133626044b6865b0a360d2434b81970dba48ec3b549e7814e071c0dd85610abe156c2b6856b0ad214ec0e2832d07260a241419233245a489c54788db064e06543b5876d0ee21c8c38c871d10821eb43c782310416257491582d5062a16844c4c6230cdd25761a79231236e0dcc12a82dd12a1236e49680b112650d1605381c7037615842ad85550a760c6c018802d005e036406d81c5002a004c00b802b154e262c1a2891311aa249c4918921064625721a2c02d0636029c0e381bb0ac200ac00b8013002a036c06c802f00622a9c4c5855b0aaa15b429d81c501aa279c1a280fb1312236a4c5c6f50df2273a4c4c0a7038e06ec2af855b0ad615a418d8031005a00ac0f182d52466261e2d08ae891bf0bfc14c48db92ce47dc18b88db067a237c1a1897f12f623744be83492439237e46f898712d6262c4c482df069e46d24b3c00f013a484246dc96511b6258c4b3895d8a36065426689f08eb31c843fe4345802e004c00a80d50636029c0e381bb0ada279c01580db01b200bc0168031154e15842af855b0aaa15ac2b48567035e07140028003000204a40c6806300de01c49098c891d5e3ad4112828907260c5c19e841107322574594922715ce0654162876d02921c643ac87ad0e121e04107821101620d144d482df06e52ca60f28ae987720f42573c1c52456)) (q (ReplayFast.packedGroup 6 0x19de30f858a855b235400a8013002e0c8c0ca876b0e462104156835906be245c33b8914855b2cb41408063013e247446a80150026005c3898189122e06142a8852b07c219dc07f843d122a14442f585f505aa1a3c492892b0ca61bec36e418ba3aa0ab407d812b12ba01bc1ca891b01f604ac59788d5093612743448383070a062a344c2c7121e07741938791191e1b4449442c785020922156d1d501f6018c46d812a846305a4018802d01b2071406a80a7002a004c00b82c7055a23ec47080ad036206cc0578943131a1b343548c8b1912321c1188375155508c614182310d120e4c497832f06911aa600a801700c62cb404f844f0d522e7c54946a991c2005400980170d4e1aa40f1895b130219dc4b646cd91c203ec59783010d120dd41be836706b20d7c36646898462483c497430180c60042156c2c702d200b406a80a7002a004c156868906f60df44b38b9f0e1223940c4835906011c2615689670026005406a81690d122e7c1638031005a00ac164836706b20d7c0c486150e1206140388eb516f2136c27383c90ce63acc7608417095e268a5bcc4ed005600b4018816905920054009837d06f6000c000826d03ca3af45bc8419078e0f7c8a88eb28e1300540098615005600b4018816905920d7c1b3837d06f60dd407f82c11d6e09b40f28ebd0e120e7422b8b7909b60f2475984a9083a268a384c4ed002a004c015800500021204270863f0c8a11ac5bc86710fba0f1c76087091d6612ac5d2c7b9074d2e7e1ba8b2d03b60af24b3c68906fa0dec1638169006200b401580fb025613844b38359031214a45cf8451174315442c14b9f8d1200ac1bc8209058e03ec09581690d1200ac009802d00620ab44ae806312ce0d640c4835f00de482c1be837b06ea036400a8017057607145cf854f1742234c90a88f0973f124c29484e1038a160c1e384bf173e2e860578971028a268a5cfd21711a5259e270837d06f60b24228896703121544294858292cf13841ab89868d130ab41638169006200b406a80150026005c015868912ce1a9c5968c8b190e0b245cf828307252e7e015802d006205a4163896705920ab400b86890026005406a86a7165a3ab419682b703123ac40f28b9f01fe14340c28ec300de3abc17f88f9015e260a5cfc615190e322c75b8b5d073a115c5bc84db07923acc2548903015e268a5bcc58307a2153c1dc4b5d89c2127a164c2c9128d1a9e14486a692cf1a24156816901aa029c00a8013002e259c1448b2d03fe3ab24b3c6a7165a322c643839303170cb447281898316003c0c448e588a22d72353c1db066a2d6a344c2ad058e05a4018802d01aa029c0098017005603ec09584e111ca259c1418b9f03120614294806f00e209c40f281e30d4e17c42a88b79056a0aec2c584930a22188c3448ba50726325c6578cb31742328a5d2cc95195a32c46508ba1859a19f44bd46a782560a0c05386a704112ca62a785828d4f0a0c0f282710a52138415a8a8f092614442db858b0c461a9c26085f708ba2ca25cfc28300260cb424e8b9f0726329c2c98cae973f32942c98cac96bf1c0c90d496781f604ac05382c9128e2d7c0c4818500e2259a5bccc8f191a24fa4b3c5510a52138424989670a212d7e07d812b014e0cb44ae806f00e22d7c0ff921896bf0cb42708a8f12ce0c52547c56d0ade0e4a4b3c451087a10ec2cd85b70b16261c31182d492bb03ec00848e580c6236e1ca809e855b0b1c0b4802d01b2071405380150026005c156800f11b6259c1bd837d06b20d7c0c5895d015e2394228855114a60e7430a8a8e94a7154422883e114a5259e46d80170026005406a82c7165e0ab44b3828901fe003c0b4802d01b2071405381e316be322c6438393065e062c593c95d0c2a02bc4728451164d2d7e1448b2f005a03640e280d5014e005400980170056027c22b86a9031614ac4ae80af11ca15441f0843b0a2210f41d685b704120a24120858b0c3e2d7c1c98d090b2634425afcd070b26343a472c8e512be260c33b897092bb234c47b88f90cee23d2354c289065e08543898271062a104c0f285b70b161aa42fb861b8e06186a46dc02b002e004c00a80d5058e2cbc156896701fe003c0b48031005a029c164894708a2236c1bd837d12ba0c045af4b278aa22c9a4aec0a701aa05a41638b2f055a003c07f802b002e004c00a8967005a00c4164894711b60df41bd809f12ba062c2a8852b16eb0f8449f495d81aa0ab400780a702d20b1c59780ff0056005c009801512ce00b401882c9128e236c1ab8b7512ba2de25bac02b0ad2261a46dc4510512005400988db1916321c1c9832f16bf062c5aec5510c2a2c9e5ae893e91b71144144802b013e1c4c0c5852b0aa20f8421d843d0a2216dc1d6858b0c460f2416a89868e270fdc1128015002e0bec1978b5b235e476c8ec87130726102467f4713881233f2164c0b1015e4792156c2c7165e05a401680d9038a0054009801700060ab4164824f06b206240c284ed00c601bc03892131d5e3ad4112820f0f0e1c4c3e98b2707bd0b261be837b165e029c008806300e23224164830111b60622180c3571d62155416683011d812d765748a8f89c2160a156c2c7165e05a401680d9038a0054009801700060ab412782830022018c0378071191632249098c871d5e3ad4112839303c6) (q (ReplayFast.packedGroup 6 0xd060e280d50f1a23840f188f7068223fc38689030be6242432c87d911ee240c48486590df21144141833703920e4c3448367120a19cc242893d12010d060f188f705060d0437986fd0dfe1c04381890d121624244838549069e0b7432b85dd236e210439187ab06e60ca490388f08683078c47b8283066e07241c9834106ce0d6448688f90a921c4c4e989090cae251448084d112aa2784482852f1651278637a85150d2e253e2b2894f0db9274e37a868d0c8a1a2c31486431202194c48586cd863e1a4c28f86cc8e270cdc0e4828307260d9c48686f503c623dc481865b0c7619cc49e8713120125562a486f508ae117447e89070a3a17742b291b7129f48ec3f8493d866e072429a8127035a018c1ca83448c771a3431d868b03ca19e23c6c1c501aa0b2447084510e1a240c49e89090df225144808485120a1a241be878d248623c24a2c337039214d409381ad00c60af40ed9250927b1144380868d0c8a1a243218901120a242c37b84848fb31bf433989668e131a9c03192508d1307244a745f388a20724380868d15ce19142ae836f873a14e42c1434b8056005c009801501b60364016803102d2062c11881c5014e0dbc0d881b3015e1a241a584c90af6136c27384e10e121e3c0f1828303921f644ba89b9135e0b6437c863306860b3c4c283170be51f6614181c9028a25ec4b986f905be25143198485072648844bb851d14a625ba3c7c9a303c61e3a1a5c283127a1f64228834b0e1a078c0e4895512ea26e437c8343130a0cc41ac83930dfa19cc4de865712cd25560a2897b128a255437e897f0ce6261e32a89679a2a067c659495583920e4c1b3835912fe25ac32a84f312ee253e2978ba0928b0b7c37c8317067e0dcc4be87ad0c5e1c644a0c7a1055d1f6614181c903c625c416c89410fb226a437c834313060cc41c986ff129e26aa4a0c36706b226b49228982927b257c386870992c605140f189568697114414187010d1a1f641a5868b07a218741b3835f154d1a2605681c9038a029c164893d0d1213242b485710af6136c27384e1129625444a486f905be18cc2429221129a14745ba89448d13114405681b30362071438489510df20b7c386894b028a15544a086890dfe254c4a7c32524491a260e486890b0525062978535129a12144a44689899a0b7c37c85510aba25344aa865509e625043448289052224b44a783210eb70dcc3d587ad0f5e1c8c38c871b10821e2c41291b7046a1cfe301868489e70b7c37c84f28e1b11441d583d08e1302b40d981b10392071405387010d1a0d2c34586291296194c0a288e50aaa253433289550dea12144a486410e12254a1b7c02b002e005406d80d9005a00c40b4818b0462071447a836f049e0a0c92381e311ee1c343ec89088e1b062c0e48169005a03640e28015002e001400180010df20b7c1a1896711f202fc198873f07261c3437f875b1216052c192862f099a0b3a4b3c2df0df207241a188f906620e4c37e86ff0e0624344858907069e195c19285dd06b70d6c37047d983921c043ec839286df071405382c923ca0dbc470c4db09ce1384481890912021be4389c485120a15060b8817500210dbe47a923708a207241a58903130e150448486f906dd1506346868b0c52194c33288e5121a241437a854106a61214480864112161c2619285190d221b3636e86c10d53210442188388a7705bc0b9801086df0dbc929858286df0b7c37c853b0aa21574482890d0caa0d4c1b7868911f213ce18c869709e51a260e4833106ae0e4a1b7c35305be1be4144829111e2241c19085df247d0d2e22881c90aae160c29a853907390c7624e82a981f604b2118c1c902ba4754091839a831705a4018802d005e03640e280150026062c16b82310552246450e89e305e20be40d88a8b0d122ae2154c2d705de0bd417b895b11f6238435489968463062c1c3837705ae05a4016802f01b2071405380150026005c0158231055223bc46a80ad036202bc488891d05960dbc18e8323064e245c489890f05ce085450242cb88a20e2c1c386f50df624ac49285f50c310aa61c58389070e0ddc16b81c5014e13a417882eb05f2057c1a582a9036202bc16580fb15c623940c342cb951a2b0c34489e48553274c50b8a2714320c8c37c81950eda1dbc38c871b0f5a1e8c1b982cb05510d2e0e2834b015a06c453e89e10d122a1a1a5c9d3142e289c50c8a1506461be41a5836e8463062c16b8169005a036400a8013002e0bbc17482f505ee08c4366870904023ab2384c2f505d20bbc1c58389038a03540538b2d0e12085459381888e130e1c1bf820104891b360e285550d9a02b41a588d311ea1a2448446cd91e6236449e89510d5306c4344c3230df20dba156c0b1015e23ca118c18b05ea0bbc597418b82d200c4016802f01b6071400a8013005608c40c58919143a278c8e981b3099213942758ab31572148437c89f8831708c40b4802d005e036406d81c501aa029c00a8013002e00ac8ea88ef015a06c40d980af122224740c582ad19163ab464381df03ba239419a8281031217ce1ac8392855b00ac8ea88ef123a1144031809f055a244c2f9837b06fa0d641af8189122a154429581450b06136c49045f3965a0cd41408063013e005400b871316b62a3c0c48185235e14ac1f080ff04e20b0428885f30be2) (ReplayFast.packedGroup 6 0xdbe17f834b81f245da1a4c46d068b00343f088090e1d0d0e0c08010868312ac6ef43178b360ee217cc2ff1acd0b5e10987830fbd0b3e4168724859719c46ef42c981fe0042118c0ff031701a4008416989e211aa0aec6fd0aba160a06dc6f9099a14f42b240d98ada1bf44f3402f806200b401780d901b607140538015002e00ac0b4818b0392057416b838b04620b244778919015a06c40d980af1222247416582cf123e0d1426485690ae2136c2738921124e0514242891512460b9c4898633244214745ba891a859f11441c581c90a6a13842c186890aba155c491892b1242051448a82ed05ce249c489865509e614ec48b42c98462071405382ef05d20bdc17c82c9036206cc05782cf132e1be429d8a02859f0bdc17482ef07160b5c1a4834b06820c5c321897512c626e42688633059e0c8449a8343063208544c24343870e0dfc100924104850d0617b82e905de0e1c1bf82d712be25c44d489a10df213443198343059e260c190834112650d2e0e484a1028a190c4b8895712f6134431992210df2144c28e863b12de15445ba434985ee0ba417784e106920d2c386897512c626e437c83430a7626121a5c2f705d20bbc4af897113521be41a1853b13050d26270853505ee0ba4177838b039205144b8895712f61144344858312ee15744bf865509e614ec4b542c985ee0ba417781c511ea0b2447b4341842a08041218091066305bc00842f985d208c41568555128e0be405681451286252c18bc4db0e190be611882e90aaa0bdc17781c511ea0b2648486f9068614ec50d423187160e1c1bf82d70392071417882f505d60be41188317036602bc1988a8b152a2ae40a286f9156a0d0c26f8aa302be048c55984d10c660b3c19082c914ed0cc617c82eb05ea0bc41c582d7039213a40af812306621144344834906822a445658ac5158e1be426886330a2a1c4a1a4c145153a2a2454c8a9f0a2a1344319922086630e1c1bf82d715862a3454b8abf0df213443198343059e2a9419082c914f10c5e17c82eb05ea0bc41c3837f05ae072450e8a171432289c27486f902be0d0c0918a1b1442134431982cf0642284c164c215033e077c1214231846228740568a80846308c40e481c509d2057c09182c9015a29fc0a2834115090b262288689144e288451283410df212145114231846202b40578a82846328540588a1e82bb062c0b48031005a00bc06c80db038a035405380150026005c015823102ba23bc48c80ad036206cc0578911123a0b2418b86f30dfe1c048f6892706621c2448f43318e06249409383951236172c684431786620c5c48f834509b62484242854112450c5e19b8451039214d427081270b0606b42ab80631242051448a835f07260a0492842c992260b2437986ff0e0247b491a89268593244c48c845103920cc418b891f068a13242b484db09ce24844938145090a0b7c3198915124648841af851f0a3a24a4164891a868b247c22886890682248c2428920862f24642708316868311440e4855706dd0cc622886f50df624ac49285f5050e186218bc913123211440e485350b0615742ab892b12421bd40a2891506be0c5c1c98281050e243c49283210662249c16f8655099a1d6a198c53503920cc41ca81ad067f018c0504331893a1a3218bc919062e0cec19f890f23da1e441ca891a82bb07240e280a702ba474c8ea8121024613242b485790af613ac26f8a1d15162acc55c8ab5015a02bc31986f905be05142428a811562488454a8ab70a3e14741af8abb155e0b2619f83e10726097c21e4231831607240b48031005a036406d81c5002a005c0158231059223ec05681b1036602bc4a1898d05060cc419b834507260d041b3835906be13244cd898112da05144c884d909ba263c4cb865713c215044c943458de61bfc3808999132e0d140938709131d0d1638189950dfe26641be86a7125e17346844341866e0a0c0e4839306be25b40a289910aae0e6c0e485350b06113c1cc4331850607244ad8a9306620e4c37986ff0e02266491a899686630cc419f89990dee0d22164c02b002e004c00a80db01b200b40188169031608c40e481c501aa029c1a58337068206c40d980af059213242bd84db09ce138429782830f1e0e4c1b3835906be19cc32185f312ea26f44c2923113c226d452983448be70d9c1af86731316051431d897f12f6294c32a834582ea0d12297c0ad038a252c4a889490df212142a0894c859302bc0d981b1038a0354164852f0de61bfc38085f30d9a1c344d489ab13421c26268878c8d9b078c38086fd0ce61b344ba89bd2462259a366c7010dfa05144bf898712f5190e4b98145135d17ce1be81270e12322a297c283066e07241c9836706b20d7c2f9898b0c861c344d6898312e226a432b82dd128a268426889e1134a14bc2a7858308ae11744ce89a70a3a15943f887f30fea1c8c38c871b10821f5c41291b70e7e1002321c33703920a0c1c9836706b20d7c2f9898b0f1e114434489450c7625d44dc89bd130a26bc4da84d12462278231dc14512e612144bb45f38d1a191431d868b0c52190c3868653135626b44c189a10dee1b32164c1b3015a071406a82c90e1a252c4a28949099617cc37986ff0e02254c4a8878d8c5a147c389c5652492121a2f9c4510d12253424286f70df2254c4a886430d19)))) (q (q (ReplayFast.packedGroup 6 0x18a4317862d16c22fb41618101024e0494504899f0382149c195819d09ae0b940ad86118eda20f43b145558e3a204a297c4d70f1914761c78385049a01941224401832208942e6807f014a329a13cc68704670f1441488150f8907f61dd839a82471c0c38086ff0dfa1bcc5ce8b97173608cc5bd844909aa16b40fe8ae104f2173430888110e361f0c1e2840100ea1bf4091897f04662dec2bf8391071e00ac01b80eb1161100637e8703172e08cc5bd84490e022e6c2d686ff173a07f457085cd0de609e4308880f0e321e2c3b6852f1bb618bc5aa8329024625fc0e1851d07160e1411a81cf0586049c47089fc83fb1bf43818b970e022e6c1198b7b0b5a1bfc5ce87d90dfa048c4bf81c30e062e5c20081fd00ea026c04c89fd116209fc3c887450e321db447041fd88021bf43808b9b0dfe2e742aa862f16aa048c4bf82e50e062e5c1198b7b0b5a1354224838f070a09340e781db078a2a843e4827d03fa1c843bf45558dfa1c045cd812312fe0b942978703172e08cc5bd85ad09aa112437f8b9d0de6376c34385cb10522e0438e87c5078a100637e812312fe08cc5bd802b006e1c9445841238a3a1bf43818b970e022e6c1198b7b0b5a135437f8b9d0de60e3c1c284010c3218ec080812502462d544fe832505be1a1c2aa8823049a1c640e789408c33147437e870117361bfc5ce862f16aa049431d44018dfa1c0c5cb8701173608cc5bd85ad0dfe10045ce455580ea1bf43818b970e022e6c1198b7b0b5a135437f8b9d0de61e342aa85cb116202645c0452f8dfa1c0c5cb86ff173a1c045cd823316f616b46e485cb1702173457086290a3a13542bd83910716127429780750132026c45889fd0aaa0b9430c452f8dfa1c0c5cb8701173608cc5bd85ad1a0a1bfc5ce8dc90b9a2b842bd857507220e3c1c58385049a06b44fe852f0c3305844bf452f839e1bf43818b970e022e6c1198b7b0b5a135437982e502061a1c5aa882903b61c74550877d04fa00ec0fe451d84660e6a200cae10b9a3722119c52f073a08cc015857f0af60f4437e8703172e1bfc5ce852f1702172c62684470a4608cc015870117361bcc1c7838b06fa37242d78aa10412168c0f9851d00ea018c200878f0fae1c643a287f3101e159438488b1014209fc06f823d0c311c2637e857f07220e3c07480c701861c2228ec6fd0a5e2e04119802b0afe0e441c780eb0a3a22c2297c3950dfa1c0c5cb8701173614bc55085af05c608cc01586ff173a1bcc2bd839107162e2431684d10a3e1a1c41187190fd220b42e68ae10e4a22c401a897f02ca0404243482d8dfa1c045cd8703172e14bc55087e18b5e3722297c23300561bf438086ff0af60e441c7838b0a5e1f846ed8209072a194415d8d0902ca054c4bf47e18dfa1c045cd86ff173a18b41ca8b888f1f08cc01586fd0e022e6c2bd83910716135c4bf8165023200422aac6ff0dfa2e741958527038a1c045cd86f30d0e2424411452f8dfe1bf45ce839517121c045cd862d0e062e5c119802b0b9a2b842bf857b071e0e2c1c283d10412076c2d181f30ca2373c3018de304ca092404a809b0a5e0042119c6fd0e022e6c3818b970dfe2e741c7838b0fc216bc550823318e608242e685cb15c22e040ed839516aa19443178c7a84671bf43818b970e022e6c3f085af15421bfc5ce882d0092011c4bf88b1038611341198b810a46172c28e807501c61d1438c87d70801147637e8703172e1bfc5ce85cb071e0e146538081010627f457085410a3908ce37e8703172e1c045cd87e10b5e2a8402388b1009225fc420882d0afe15d41198411072a1e3c2aa8ae100fe27f42a0891180e200422aac6fd0e062e5c3808b9b0b5e2a8437f838f070a09342aa88ef83b619423c7c6ff0dfa2e743808b9b171218b43818b97071e0e146538caf0b9a194457086bf83b60932119c6fd0e062e5c22687011736135c0e186ff173a1bcc03a80e30e8a1d1c38c871b0eda1e2c41d876502b6040447089fd0136024c570801101fe05bc2e6832904661e3c6b38b7305fe1afa470c6ff0dfa2e74293832b03351f8647787e111c1242638c876d033523be37e8701173615ec1c582e51082474c4bf48e198de1bf43808b9b1712134437f8b9d0c5a1bcc34388290e3a1df4412871b0e8e1c0c5cb8dc90b962e042e68ae1071e0e144168791049a073c6e781fd0ca2076c550479180ea026445881c50f21210617182e5154201244bf482d84fa09fc550804711611f8637e8703172e1bfc5ce83950fb32e042e58dc88f231134071478f8dfa1c045cd86ff173a15ec2ba86290c5a127c5c4478d8656149c34386c50eb7208c39fc83d10751c962bf8391071e026407546438c42124432446198c1a029c2ed82708aab1bfc37e8b9d0e022e6c5c4862d0e062e5c2d68b7b0b5e2a8402486190aaa482c09686428e27026c2a0470d9a2a19f46824709970e152c52746cd8a4e0672353cdeb1aa20bfc6b64689a366208a2ffcd49194e089c69545fd8bfe16142fe46438dfa0e142ba8391035a27f4688838b0c7625fc08182c116a918ee2bd83910716058230cc5550a2517ce03580108aab1bf42a0852f8a5e27f22a0c57507220e1407d81ac8a5f1bf42bd839107160e1407d82c102c234445aa810312fd1476124851380de0042279c05d07b513ae6c984151bcd) (ReplayFast.packedGroup 6 0x70c03a811f024e004450782fd011e149c0ce8395119a1db45f18277107a1d12494c38b06fa24a24a0c935057624f637e87030d1229c448f89cb0e021bfc1c5837d046a192430e892985aa24a249ac6fd0e061a24538891f13960e2c1c282bd0582076c3148b0b0f5f1ebc49449338e021bf45d146438e021bfc32147af8dfe1bf43818c4106521a245388701187e247c4e582e509ae070c379838b06fa078c5a5835104e60dcc3d7871b104a1a0c32982d4925f15fc1c8838f018e03a2344c38b06fa24ac16a806300221bf4381806312ba194c3808c3f123e272c17284d7038601d437f8c410de6059c07f8a0f0556149c195862903361a24341492b80c61bf4381891f13961c0449585a10ce21874312895d05571bfc37e870318821c0461f857b0aea0e2c1c282c1093e0aaa495c12300c6004437e8703123e272c2bd856d01fe130409e8c2c925304dc091492787160e1415f42ab983e0aac5b640d98e061bf42bf80d90bf9148e29185648ecb070c0ad80e30eca209c3a34925983e049c5b649218dfe1bf43818c410e0230fc316862f183e04945b6491f80c600441c8838b0af603ec0b047458e061bf422581c10e8a15ec1c580e3005600dc8e989ca923b07042a189f10335246e172868302b620ac3fd87688c3301b400845b18b62186248cc7030dfa167413785f8922f047c00849159b02366420a8dcc92270cac0ce49098e061bf42238441182923861c7838b240d22c62b280df105a1fda420c0fb025520b638e874890331b1441f871f0ee60662408c8430ee9203e2bd856d01fa12fa3f4c48107391eb632f87970f4b20bc40c47a18406077a3c8c0f90e021bfc37e861d0cde19c432584a1058a0a6c3c7c46922ea0a523c5cd6707160df416a8ddf0e430b3409147098e021bf42cf86708a3b0e3c1c2824d0a3a027a28ccd851b6a129c6ef43258e061bfc37e83250a3231021b7c4f106dd1b362c486488c7703ac4664619807231ba2d9c9cf0cb226f228cc5cf161d0c9638186fd064900ee38187010dfa30fc4e58acf17c616cc01d8c6e88030c540c243258b96175c585431f893a0e72182c38b06fa0b52155c62f22e108d61c5838524320af20b5c2ab02d608d428e8010855703ec38086fd17fe1c0c5fd82ab157a16bc6b2816b1a4e0e2c1c28d05057a0c12155c16b0e021bf45ff870317f608d41c7838b04120aac5e785ad1a4e0e1428e801101f6341415e8d65060b0a7c5b042ab870a0e3c0b5824d0a3a1bf4008807500561864122820b0e022ffc37f8c010e062fec379838b06fa011c02488c1013e267c0e2827f089a038c26b82e50e861d1c391871b0f4a1d94412815b0d060404329853b02e20af416a8bab17ee2d84091831f05261a54182423582d61bf43808bff0dfe30043818bfb071e0e2c57b85cd1b9216b42d78bcf157a082402388c10802282419f85ff0a82144a0b5c7010dfa2ffc3818bfb02d62af42d7863a82db0e3c1c5838506fa09c40308011023e0b020b5c3990e1201d40e786fd0dfe30043818bfb02da00ac02388c1038a09fc22680e30e8a1c643c5816b16c2076c57b85cd065208d20b5c6fd02da01244cf804711821c045ff86ff180218bc0b5416d8e121bf43808bff0dfe30043818bfb0af60e441c5816d0c5e18b45b08bed03b62bdc2e68c7305fa049c15542fd8afe0e441c780a501460184074416d8e1201d40e787010dfa2ffc37f8c010afe15ec1c8838f071605b446080e900c20bf450480a30a4e0cac0ed8b6105be0c9408081030e410c960e0920485fb0e4438486fd0dfe30043818bfb0af60e2c04b8af70b9a376c63981e105760aae0b28d0902a6267a0b6c70901aa05b40ed833e82db1bf40e2870900ea073c3808bff0dfe30042bd839107162d8419282df02d6267c0b28101055e1e8c38d876f033e1b34504416b8e021bf45ff82df0dfe3004192870317f609fc0e28709039e1bcc1c5837d09ae1e3c0818a0900c61e4438c87a110760aac0b583730f5e1c6c41286830ca614ec5d5829305aa048a0b5c6fd0dfe300437987ad14ba05ac0b68bab17ee0bf428c86c08f5b1bf41a3853b17551e4638086fd17fe0b7c37f8c01064a1c0c5fd827f038a1bcc3d683730a7600445d58167068e29723c7c7010dfa2ffc16f86ff18020c943818bfb089a09fc0e2870900ea073c379856d07220df415787a10e321d143d680df06e6029c0d881bb14b91c260e787010dfa2ffc37f8c010e062fec2bf857b0aea0e441c7838b070a1c242d685af179e2af43c688c10f1e07143c8824903b62d8419287e9035a282440783d102ca168c4cf87d9020634343018d08901f0b7c0158049133e135c081815b055e48bc3b147e98e021bf45ff82df0dfe3004192870317f616bc55e85ad179e040415787a10e321d8c3f4802b0092267c26b815a8fd315fc2bd83d1073a168c24e8ddb0c06378c3ecc5bb22751e463c786fd0e022ffc3818bfb0e1216b45e785af157a1e3446086ff180215d41c8838515ee17346538ddb00fe28248d581ac8f1f1bf43808bff0e062fec38485ad179e16bc55e878d11821bfc600857507220e14317862d16c22fb40ed8af70802282409381ac8f1b15fc1c8838f008e03aa3bfc3130d611c860b2899e8e131bf43818bfb0c771bfc60085c51b91186638086fd17fe1bfc600838b070a)) (q (ReplayFast.packedGroup 6 0xec37e86f30e3a149c195852f020a1b142d785ad107620fc38c871f10461dcc341819b0cb22c0460e8acd17b601fc043878d072a230210bc03b0e021bfc37e86f3127623b44e789d1137a085c194852705ba173426682af0d8906761c78385033a0922391c61d0f221204324419d833225740ce471d8a4e0cac40c471b8ff61dca297c2e50a5d16ce30e858a842f1c0437e85b2833b06640ce87010dfe168c38d816b002203fc38e861d0c96162c0ed821703dd1c7601d86ff0dfa15ec2b6839107160df4260878b02c20b542e58123186604f44e8471b8b461c0437f857f0af615d42b6838b06fa104432185c10b16187426082d5076e07c41ca88ee8e1b0e2c0b0804c8a7f05ac192853e8e130f2c02746bf80761c0437e8bcd0b5e2ab2308c61d0e1106761c78385049906662bf857507220e3c1c281fb00e201a403780e7033206b40ce816b0a7f1bf41c78385194e092427ac19f10f6021c44d419f8102020c4f7419d8aea01c42bf8410833315fc2ba8411063d00ee1c2803b0aea0e4437e87030332283c0d6819d033e0c7a0cec03b0dfa1c0c0cc8a0f033a150400881fb1bb5067e2a0857f122210420cec385007615d41c886fd0e06066450781ad0dfe31043808c3f0c5a18bc492419980761bfc37e870318821c0461f857f07220e3c1c5838506fa06640759209119a272c0ce816b0102315c0a9803519162b3c18f8caf0c5e2db40cf82ab864a329a0cfc38f070a1afa0cec57f00760aac2ba841083330aac01d857f0aea14fc0e086ff0dfa1c0c6208527065600ac27a8c1f033e066c0cc89cb0e0230fc26b82e5033a040c5b6803b0afe0e441c783850102021c4668b0b01ce092412681db04c607bc34481ea8a7f10440b5419f8dfe1bf43818c410a4e0cac01584f5183e06644e58701187e135c172819d0202067c314810316da0e2c1c282c0833f1dcc38f883f0eda1c6441186fd0e0600ac27a8c1f0332272c37f8c410a4e0cac3808c3f09ae0b9437986870b1a1b120cec1c10a7d066615586ff0dfa1c0c620832b0a4e070401d8701187e1bcc2bf857b0aea0e441c7838b070a0584490812502022db40cc876f0ee61c6c38f87a3107e067436281cf049a067a27ac6fd0e021c0c61f84d10dfe3104316832b0a4e07042bd8391071618444e58161020213d231dc0fb1221184626881c105ca041429fc15b0c220662155c53f0e061bf41558c3900e2004428587030dfa15ec2b6839107160df407d817902c229c44e581370272048c61682d50d1212fc335858b07960f941cc453f8e061bf41558c3900e200ec2bf8391071e0e2c1c2837d01d6482446689cb122205e453881370272048c61682d50d1219ac2c585c107d60f941248c15019e05ac192853d815e336a27ac1990ede1c6c3f58486875f15ec2b684c1097e167c1da42ab80e21bf4381857b0ada0e441be82ab0a7e150c29e8c1514e230b40dd842b059212fa155c6ff0dfa1c0c62082ab17921a5427a42ab89da0aac038838506fa0c542e091c3075e257401d87030dfa15ec1c8838b02c2322c31d89ca875f1c0c37e857b0ada0e441c58385020205844e58103020a2db460f82c10c7e162c2488689024604f461683af097d1a261c5837d0b420b5227ac3d30dfe1bf43818c410656149c0e08701187e1bcc1c5838509ea1fb4391876b1072066436081010c5218bc1608b6c855713b41e986ff0dfa1c0c620832b0a4e07042bd856d07220e2c1be868f0b7a13d435787ed0c46189c39182d509821dac0918c2d033204f408082aa8c771bf43808703187e0b9426b86ff18820cac29381c100761bcc2bf8391071e06643b687190ec61fcc0ad85650056037431d45238656149c36082af8eb61a0a155c161139509ee039801083f715fc2ba838f070a01bc0388249033f1044192816a833b18bc16f82ae80771bfc37e870318821c0461f803b16da18bc3448a71123e272c17284d700ea1bcc1c5837d027204dc616812305aa194c335868310461c643b6819d141e018c0cf801101fe192c155419d8386149c081891282db1c34688403b8dfa1c0c0ce868914e2247c4e5838b070a00ec16082bf03ba05b4494403b8e061bf40ce857f007615ec0fd83d10b4607c43448a710e0230fc48f89cb05ca135c0e186ff18821bcc1c5837d0c520b54329861d0cde1a0c32483ab104a0e5460a871b02d6152c22087f50a4507ee0ce891f0056012c0fd80e5127a190c0ce86fd0e060e2c1be81dd047a025c8d28a0f02d60e7431f827b0b420b54495427b8dfe1bf43818c410656149c3448a710e0230fc48f89cb09ae01d437985750ada0e3c1be81ef0b1609c42dc85b70be21444484891d187107ee37e8703033a2b3c3448a710e0230fc48f89cb05ca135c0e1838b070a0b0415f8101039e056c494876702da1c74585877d04ea07ea01dc91f00a200ea0b6c7030dfa16840f8865302022b3c3448a710e0230fc48f89cb09ae070c37f8c410de608f409c8c2d0cd6162c0b68c1f0c5a246c01a88cd01320e720b6c7030dfa07bc0808acf0e0230fc48f89cb05ca135c03a811f02da00442f8808d012a3054466816b088200d413d8764833b1bf4381838b128247fc5858385057e080c49a868914e2247c4e586ff18821c0461f819d183e18b43d7419d8dfe1bf43818c4116160ca4080891f1396) (q (ReplayFast.packedGroup 6 0x29d4121801085870e442b6837d037508ce37f86fd04662f9c2bf838f0722047407488d10586011437f86fd072215ec2ba856d071605944e880ff02e200dc24f84bf187631ac611846318650b0e01d86ff0dfa1c046218be70b5a0ffa121c6fd0dfe15fc1c78391023a03a4468803b0ada019c048809308762c3c6008c190b9e14f2119c11d0af615fc1e84217808a1bfc37e83910af615d41c58385020205944e88063002203fc5ae82c10327308c0858b6e823b1bfc37e8701188600ec1c8857b0ada0df401582170b5a16bc5f38ad30b62012402389d111a2070c17284d7089a047407187650e961d343fd87b50f621ff40dd8a75027230cc25f82e30dfe1bf42b6837d072206ec53a81010de615d41c28c85035a06c40d98a1106e6064c2b2411d8dfa1bfc01d87011886085c2d78ad3040604720fdc0750076113437f86fd0e02310c4e884d705ca070c02286f302b61da43fd88170c1a07ec50882db01022c3c60081db072a2dbc1218c230c6634420fdc54103f6004208ec07500761bf437f87011886085c2d68be70b5e2b4c02388d1009227440228233058604744938243825a1504098411d80ea1bfc37e838f070a0e54600808101062844587811d0a26090a161c0450dfe1bf41c583851a220b0c6778b6f054233da119c0450dfe1bf41c8857507160e1408081ad058628440818b6e842f08cc2d8803b0dfe1bf437983910afe15b41c78cd71b02147410b860f089a110c22388d11832300492680e6842f1bfc37e8813102a085c25289d08c23341416182a716dd085e4148d810dfe1bf43808c430de615ec2b682e509ae085a2d8c03b0dfe1bf413e827f15a6011c468451d8dfe1bf42bf856d0bb6107421f8c1884671bfc37e8be700560e442b6837d037629d4252823313a112961c8857b071605841ffc6ff0dfa15b42bf8cd71b0203ec008807107fd085e10b868484671bfc37e87011886135401d85ad08921bcc2bd856d05ca04e461984c50ca608cc34242178ca612bc10b43ff9b3210ec20b8c18864b1bfc37e8c1900762d442f086ff0dfa30643818b510bfa02c466f427984fe113406f4217898a30ca0b3c61d0cdd011619286ff0dfa1c04621803b072215ec1c5827902ca27440228be70b5a1292022c6ff0dfa1c04621839107160c942bd827902ca274426b82e5070a15d402281ad00ea018c314803b0de615fc1e886430022059c0b88a751876085c329861d0b3e1a0c324866f10460e541d5883d180230643eb84470a2e0ffa13cc385064a15d41c88045035a018c31486ff0dfa1c04621803b0de615ec2b6838b0056004407f816714ea05844e882e504f22f9c09c83cb0c2112b66c082fd895236c2171c0630591011637e86ff064a18a43808c4300761bcc1c8857b071601145f382e3005609e4172816113a10b8e01d86ff0dfa1c0462185ad1a0a0e442bd838b02ca31bc0a989d0808b1bf437f851d16de28441928701188600ec1c8857f0af60e2c022816507a227440cc82e305fa238456985af094b34140a98c6e85c7190c19287010dfe1bf42ba856d072a10246118649020a187c6818d1919fe14442788c3a808b1bfc37e87011886011417182e515a601244e84045879600ac32183250c521bfc37e8701188600ec379857b0ada01144e884d7094a16bc569804711a209fc22686810d06194c25e8c33095a30041ca8c23020a340c2d88cfa895b0704292808101c61d343da87fd095a1592340c03b089a09fc37f86fd0e02310c26b81c1104a20ac41387fb0e8e1da4071815b0102041460083951845129637f86fd0e02310c02289d109ae0f2c32181c1064a18a401d86f30af615b46828db10d0e04144128c23104e0e543fa8c01088e14942528611897e30ca022c3cb0056190c0e086290dfe1bf43808c4300761bcc022804911a22b4c13f844d0b5e36c46c085b11ba61a0430e88250c92209c1ca87471802020407145b18dfe1bf42bd856d0ca6129c25e8c328a3b1bfc37e8a11064a18a43808c4300761bcc1c8857b07160a6c16f85b113a2059401582790a3a2f9a13cc4490b5a135413c451d864a0e441c5857b02ca1bfc38086510dfa28441ca80450092300446881df01021474052819e8b631c0437f83250dfa310c01d81030b4a3412242cdb1095230ca192c325063e040437f86fd00761c04379857b0aea15b4321849d1846192430f861d07ce12f461d8c3308c614646248db10c1612121f3c51107ce2572297c1bb14e90ebe037895c86d7045c0084195838a02bc2a580df0e861d2442188150eea1dc40da836b03290ca656985b117cd0c960ce8198855708a469342178dfe1bf42bd856d07160df426082d518660514091419d80c625720ccc19912ba06720cfc2ab02d506762ba857f033a190c0cf821702460e2c1be82d50c3a1a242c587010dfa19bc37f8649072a0ebc1f1841085b700ec37f86fd0b9a01fc508419f87220e2c2bd8161070a15d40d686fd0afe0e3c0b583251a12329c0cf82af01d631cc0a98864855f0f2c1cc42178c860b143088391071615ec0b083850aea06b40ce862900761bf42b684c1042e0b6c19485cd055e04f450643298dfa04f458042af858a18442bd856d098218a40ce83850aea0e440d6838b02c2085c16d87010dfa0abc09e8c3085b71bfc37e813d18650abe26b82db0386) (ReplayFast.packedGroup 6 0x2ebc5da86911765110e2d28dc8878b017c8ae4045889201120becdd902f716346e6404580de110c02283c500e2368426882551b5a029c306838f072215fc03180e706fa09c437e817d0b4236a436a8b3d115214f4057817b147114f637e8037168a1a54592417d80e236b4053838f072215fc03180e70e061bfc2ba856d030614440be86431b4a183c29e8b3b0d262c72307c7010dfa00dc3158b4e8a7b177445380af146d11ce56c85dd15ad0f1626880a700e20f12022c4d1014e01bc22186ff0dfa0e3c1be83d30c1e0f1413880630892011429e86330d0616c412a8473167a2cec3488b348d071bf43418afe808b1344053838f072215fc03180e708920df403783d3078a09c430784430dfe05d40c1853d008a18cc34185b108e61a1412a8b1c8d0b08343498b3a8d0715fc1e9857508221c0c5768afb15ae177c2a0463387a6134405383c50c651a068c08de28c67106420b85a31b1118462bf856d0b3a168c21c460f87a601a4306c57f0ada0f1421e44d180d213440388cce89a301a426845b1995608b46ec454199560ff46ec453f996e0ff46f044d18a7a018c1e984d08a7b018c037838f070a0922297d1ad042114762f185e10075135645088bb01722212268c57f0aea10442b68c85199e336c2ce85a307fa10f466f8ccb082a0ffa252c58d1b391216242888b01722292242c0af016228d2239ccb70afe15d42088de107fa0ffa221c4431a9111262c385850dfe1bf435881830d5d111e5fa8bf30b9a2bc2221c58d1a850ffe0b587030dfe2fa42ee8aed0b9a2faa1e2c5850afe15b41b8859b08750f0e0cb88b886e31c0c37e859d0bed0ca614580e6864b179c1ed915b10150a9e2a986f0854b2c6c8b28b40848706d43ba88430e861dac06f8371033507ee22b852b0b0506b637d860e833f117c0734195839206b20c9c215058d05b6145824882c70cac361415b8ace15ac208411d89b6155c228858282330e0c2bb83910d4a1b3a071c09b06760b1a070c2a1054e3eb206dc06707dd01162bf8575071e0e1412484110a7d00de01b80a7008a1bfc37e8701188600ec2bf857b07160e1408e80db1846134407185ad0b5e2f9c56983d1008e012401585b111a227440e2844d01c20b943a488150ece056c080810b05822dba071c119023a038a06dc119023a036c071c0111b021bfc37e80e31a0a03f4407848481c701146e786ff0dfa0e2c1c2810101c5036e08c811d006e029c02286ff0dfa1c04621803b0afe15ec2ba85ad0b5e2f9c56983d1072a011c01585b10092300400888d113a2111c0e282e509ae03843a687490f6a20543fe876702b6040424f847108e630cc61d851701b504861318222823b00dc0c580450dfe1bf41c8857b0aea0e2c1c2800f12ba03fc0b0816d0582127c0c989d0823301a401b40e3858235941518b6e811f167c0cf4037806e023c65f80450b2e338a047c08f0dfe1bf43808c430076038c2d78ad3006e0e3c1c581950411038e0228dcf006e165c693408f806e04741cf86ff0dfa1c04621803b17ce11242d684d5011e0f0c3e288150ece312c071810102322744172815a82331bf437f811916de00dc01d870118862f9c2d6808f01c6312c22484d5023a0e7c1e187c3104e1fd437983910ada0df409281210376308c5088a75036614842b24119811e00ec37f86fd0e02310c5f385ad006e038c0808c4b008a373c693844909aa04741cf83c30f8a20543b387c70ff61ec437983910afe15b41c7837d05be18cc152815b1846274408c80110376018c53a81b101ce0dcc13f88d081c701146e78d270dfe1bf41c583850c21023e37f86fd17ce00dc1c8857f071e0e2c01580e911a200e41048ad2806f038c37e86ff0afe0e3c1c8808f01d2234408e857b0ada0e2c1be81630376274453a8037006a2f9c56981fb07560c9409b81e3173907ee37f86fd027230ca071c08f0dfe1bf43808c43072215ec1c5816313a2135c172803b0dfa1bfc2bf838f0722023c07488d1089a09fc07181010e02310c0a88765048616b42d78be715a607ec3018c72848731bc047c195011e080c027408f81c60e442bf838f01ce0e6c1cc808f0132245c0f040e3823a011437f86fd072215fc1c7838b070a038c46880e901ce0f2c1cc8099042f0b040f040e3823a038c1e5839101c603542bd870c832b0f2c08e40e3823a0654071816d808a344437f86fd0e02310c2bd857507160e140b6859f05822dbc3198c23093e067e312914e81c71bfc37e807501c6085c5f340e38dfa1bfc1c8838b0af605944e887011886038c01d41958dfa1bfc1c8838b0af605944e881cf007615d41c281ad04662844082810318462dbc0ca807f01022c3c60081db072a0ca20cac6ff0dfa1c04621803b07160df462b80e3006a2f9c5698395241e067a08ec57f023a15ec1e881950dfa1bfc2bf838f0722047407488d10e02310c01d8be70b5a335c63780d7194508ce6458c5d01ae32ea0cac6ff0dfa0e442b6837d0a5e08cc2bf838f0722047407482db0486040437f86fd0466284403a803b0afe0e3c1c8811d01d22344226827f0ada10ec0ca8c1885b71024033809e84871bfc37e80750afe0e3c1c8811d01d223443808c43007615ec1c5816513a2038c1e88be681c7135c226827f038a16b401b80e3078a1d343da87c884671bfc37e82330586))))) (q (q (q (ReplayFast.packedGroup 6 0x292405788ae82471c0437e876322c2048a3b1c6550cb62e12385c70b0019011602280ff0ec51dce20483f08ed3190c6e746bf8b1a361232cc67d0cb913ae28583f487cf0ea432e87bd0723202440e42a5901220ca022c5a3008907966f284ab1b7101162d0876d071e16741be84eb014e0794138857b0ada168425e857f087e01142c385850dfe1bf43b4868907ea13b43b986b10722079c1f3851d083a0a946c743e78e021bf46f28db91a9a379c6b482ff06962efc32b8bba872315b42ba85850afe13ac053859d087e01142bd85a1097a0e3c1be81e504e21da434483f50dfa161c37f87730d620fc41c887010d7e196428e83951bca0f9c32487748ee713ac2ce856d0afe029c21f857b0b4212f41c7837d03ca09c43b4883f0d111da62d0859d0e061c0437e8c051816301c3a28de51b9a195c2d78b8303ce2b020f2c5870b0a1bfc37e877f03c90e466c0841d1b9907962d0876d008a16143b9822303ca07a4110857b0ada168425e859d0aea209428880450b0a15b42bf84eb014e10fc1f8876909d6029c8d28045072215fc2bd838b07a2012c4ae8160904b15b42bf84eb014e10fc02287010dfa470c35286891bde1e8e3d18c0a8ee716843b6857b0ada168425e857f09d6029c2ce843f008a16143b981e9042a2094344834307e91da63b486590e41209638086fd1816301c5c1883b0cae377a3b9c2fb0af615b42d084bd0afe13ac053859d087e01142c2821f0ee61a241f883f5234a05fc41280b1017222223b9c7010dfe1bf46058c0718121d146f28d691b72379c32b8772905320a46aa483f8b0e161437f86fd070a0df418a883d8a1e1aba411cd93104637ba41dc7030dfe301460485cd15f120e66c08dd3094e36c2412c0a70e061c0437e83910afe0e3c5998b3f16862d0451985dd015e373445186bf0b5a03a40238b2a8d1320943448d8890571c0c37f8b370b9a2cea414cd3f094e34e2413d1430f01209620c841d1af1208e2538dc48e3336242538db88d13105c6d044eb8b0e161437f86fd09d61dfc02287190d12004238cc5a10b3a1c62344c5a30b3a13ac02285850afe15b41c7838504c6087c111818102ee1a2406980cd03d610e41f980990e4a080c12648198aea15b440bc0ff0a21205638186ff007630dc3498bc090271c0c37f803b0d22304a407c3f70731201e3fe87ba8e9746746e446598e0219643a548058dfe1bf46048c0b0d22300a352c6ff0dfa1a943428bbf0d222ef23fec81b100d1fd68b483de8fdb1b543f5c0370faf171401d46598b4a16a432c46a58dfe1bf43528bb68f93164c6de47c78b4a2f0a3e2d1990f3d1dce348834a8edb1db43b98d8e8edb12bc3b647c3982e2ce42ef8c108e8b1c0c37e874516651ebe11382108f472e0c32b8c068efb1c0c3808c290cae2e323bac57b0aea127c3808dcd1b1236e46868de3095e120c33e8c1a8ee712ac6be474b8e061d2a275c6fd0b0e161437f84eb0d5e1ac402283428edf12a401487648c6712ac1a544eb8b3a13ac2d08d4d0c66355a3b6c4a91b811da62b6857b098a1c0c6f38d931baa37bc25787690e972b248c58bd68d8b1a748d8846c8d7f1c0c380876c8d0f1c0437e857b0ada12fc33944eb8b460df41c585a105aa13ac2ce838506fa0c543b985a10af615b43a5877d0d8a12f4390876f03ca1e8c36a86bf0eea0bfc3438d5a8f4715ec2b684bd0e061c046c78d711b820bfc2548bbb155216bc5dc476f8af615b425e82a50ede363c6e084a9163d1df6275859d070a0df418a87730e961684381857b0ada1b1425e87210efa1b542ef8d8f1ae2370417f84a917711df62d0803b0c061e2a390c7211ba51d2e2d0874a8ee716841c5837d1bce35d416a85a11baa1da43b947758e021bf401d8c310b5e2b323b9cdef1b261c0c2bd856d098a12bc1668b8c8edf1c0c37f82ff0ee61a4c3b78b488ee700ec3b7c6031acd1b1628586c48e9737942bd856d098a1d2a3b6cb41150a16bc59f47698c0637823b3c51d0e061bf45d885df17691d961d48749801a1ee441787068e8f20bc5d246598b4e2ae2275c4eb1aae16746a685a10c67350c6aa86d50076180c6a44611872a1922275c59d09d636b46d085a30b4218446cc8da90daa19643a181e50c651d0e6d48d790dfa15ec2b684c5095e2d0a32ccda91af21bf42bd856d0a3a13143a144eb8b4216742d186110cb21d243a381e903ca13aa3adc6d50bd113ae37e857b0ada0e141be8315098a13ac390874b0daa1afc17f8d5b082a1d0a275c4eb0eb635d23b1c04500211d6e6c9857b0ada13143a6c4af059a2e0a3a3c5a30af615b41c5837d098a0b54152c7010dfa0a9232cc5a30af615b426287470e921c0437e838506fa0c54344874b0a3a1b540918c170cb2302a3a5cd891ad212bc17f82cd16e11c866e68d650daa1c823a4cdd30b1a377a3a3c56d0af6131438186fd1bce37bc6c984eb095e1d1660585df18090a9615287450cae195458c47458dfa1c0415281230cb22d0a3a1c4af18151c7e41788048e3333ac66f8ce70daa00ec386ccd70c06336a362c5870af615b407f84c508fd1b0e6f486431b811a966128693184d1a1e2538d608d0b1a5c34a80368c671c0437e803b0b521694568462b8b1e16343218dda8c1f11246078693181918366ec84151b0914f66ea84d18b1a3782224c6ff0dfa) (ReplayFast.packedGroup 6 0x261621b86e693070c441c9498189da062249fc2b503c122ce4b6859d08c2194c373891b12da017c2098423086610dc45983db12e624fa459c0f9044a1f448b688b305291b9e2db8317076a136c5af84c10dce17da4b9c19d08c20fdc031839d055e0e64270849f01d2069c04f496d8b3a097c4b3c1ff03dd24fe1e983f707fa328c6508f15123e0e7475c8399093624fa4afc40f0739256e1b081ba92ab0054388495381ae02224a1c94312a316344a3494981f20bf414a8481053619324a3c5952079250e2c68942928b114c148861a928716dc2ce85951279250616281f2927b164c2c5861f207d24ee2508413077124d6067825d01d524ce8e791629257008438847398e721e1a494c26f03dd249e19e86d0924b0ed41db84330982248626c839a923f03e424182a30f1d247600f80d700261c2c39a8088923716dc2cd867692271fa417e4909865e0922477c7f91091238617d87b4919b084414b88b9844a22ce14d81e0905f20cc1d348298742206e1ed880f8776203a404c029074d1d1e3a387068fdf009c3f748038002043c08487fb852a27fc0a647f7879601323f9c3fd07b51fbe20b83a88f6b197c23686d309da1ae2121c1c10485148e37b85228a37146c48e477580521dd238ec1c10e390ab615689468f53048c414477d8efa00ea0b1c6f702c5066e0e0819a8dbb1bd436e46df8dea1b7a36cc6f50db11b6e37a86da81bf071406f46c18dee1b023c9c7b50f251de63fd87788e2b1ea438a479f8f521e7a3b0c7a90ec11cbe3d4872e8ebf1fbc3af47558fde1d5239cc7ef0e711cb63f7872c8ea720243a947f19036200a39ac81b0e691c9e41787268acb1fdc2b247b18fe61592382c7f10ac90dce3d88372801b1c1400647158e2a0032383c707001906d60df81b4854f1bf415348a98e02487a194c1cd0651067e0e6819e83270cbc0c94279838a09e206cc04501b1229e37f91ee914b14748d340eb839a03aa074c1cd01d1039e0e680e68377071c0dd46178e06185a309c7030c2521ee37d913682cb072c0b2415f8396057a0b0c1cb02c11b4637f86d08d1b1c0434646f18dfa1bc2345c7010d151bbe37e86ee8ddb1bf437646cf8dfe1b3a41dc045126520d603991c2904b048c69c47b385321e6c108475986e615943ac87b290471654870481d8b22165487448058d4a408a3f0c58d21451eae3d583728f8b0dcc3da87b28f730a64109879ba3c21e6a3d1c58f208d1dfe03080e501411db62c690308e8b039406646a58b2216348124009894e13c4352800700121c661ef86bfa39e11b2352c4a709e21a94005918e8d4b129c27891548ce718842c544eb8812093217ec0f908d1048e09186bf1b01048e3ec80450e021bf409182fd0c4a19c433782c5094213ac2df85c110f619cc01488a907521ee441787970f9a18ac6ea8d6519ae366402e80f507be1a1414c467380d60b222d7c06b04c6034a275c04502460bf4312858a824301ac09042fd8246011438086fd0af615b417e862322810bf609180450e021bf42bd856d05fa16248a042fd8af615b425f887b0ada15fc3ec84eb087e048c38086fd0ce616bc6ea82fd19ae107438c88a68b5f16bc09146818c3a1a02275c123008a1c0437e857b0ada01ac27582630c1e088c16282fb097e19bc30e86a5082620746b282fd01ea0a6401487c48d4b0fd40bf80d28b5f011438086fd104a19ba275c06b0fb215fc2b6843904c6088c44d81770021048e2d784eb024516be09185c100e61a943ec874507ea229428785af1bcd1d162b687d90afe20122d7cceb083a16ba091c6a5008a048c29e86898b7e1c32091c6890d4a15fc3ec856d08721bfc37e857b097a229445485af0b7e0c4c35a84ed060a048c6e98da919ce0174013876d07bd1c663818701180e1d1460281e3042a2b0441d87e08b5f15ec2b684bd0e061c046f78dd51046048c6038745180a16bc0f18ac08d131a943ec80451bce16fc38687d91bca16fc6b486ff0dfa1c646dc80f9114a337c0138689231e13b43bf470d8c4e162a091c1230e021bf43d146a58d4a13ac3864813804e4552386c56d0af613143ec887b0afe15b421c88a511521c323e9c69d106a1f4a386c70d07160df416a87211166048c0138da900ba1db41ef88b910251c3637e8c0b0daa36a4673805d004e1c3245cc603095e377a459c4af19cd22a63448415199d229e37f86fd18122eb43498c0a914729445d680af116513ae2e080730fb215fc2b684eb100b229421f47c78f8e20523b6c7030e021f3441787b9074a16ac3a1c5a718211c3640283a909da4642352c68f0af615d42b684bd10f61a942e087428d4b1db443d88a300e615ec2b684bd0fb215fc45386a5044613b4131843f11521bf401d8c0b083a1c32453c0730af615b425e87d90afe0bec452843f07ea13b445388a98daa35c46e08ce701f2009c20e918e914f1bf4605841d198e334c07c86c4914b0114182860e914721ec2bd856d097a1a3c2ba87438a221db42bf87d90ada10e440286890a3a10546678da904c61b543a1470f8e1e0032307c26303e5112622486850c1d228635e8dce8c1f1bfc37e860e913701ac069487b8fb205f2421c6d5007520fe06b80bc8fb301143ec4833a2861e5a412c61d10391d2e3a5881d8b1e16346ed477f86261ad23a0c7ef0e811dd625783a88ec7)) (q (ReplayFast.packedGroup 6 0x76c12486c90c9e192c24a868a94e3078414d8a70905303e402f820b03ba077c14d8335058e07bc0f585a3058a1e6c14a82550f2e1e747b1914322b6129c20a8828950b1f8c3df8fb3095611a4240839b07760e8484783cb09fe397253fcfd1002a39e2373d19b04210ace54286e707aa194c2c6862707a6164c88e849114fe0acc1cd839d1152115c32486c705c6104227fc02109fd2a2628680ff13cd2a1e16680f505312a1651186e695070a241244a8180d2034253fc4910736077c32682f7115129f619a8281072529e607a829494ef166c1da452d8d721ac42968a0894eb327c64e839294e30b3414a46e98b6e09b43744097812e062252ed19b041d294e2c9858d21a1293e2c6908e94930a3414883991473116430d4a278b26163478a479b83be077414d8225052a1e6c107498b81e23ada40dc02710351b9e3738a270b6e262c5124a3788a60ed251ac55b0981289e2c690fa944b164c2c690fc943712042354a198b2616347be428d96be0a4414681dc941f116c19449f98956286a4cfc4ab133d254611680888f9b27e43ea44f7858a0a621eac3d50b2a286427b89510f9913de2d18a190b2a0f5402f85930b1a13dc1928413076a0ee469383cb141e128472180fd200a3e5450dc2cd0da113de2d18a190b2a0f54329824f04aa07bc0f982e90b1a164c3138a1b1e86349c692903f09ee0ed41dc83c9078e22a425a85830d8e192227bcd251a4e109407f84f692a30fdc50d839c864b017c19285c70baa179c107880d8e2e20321eac95107aa288e31391d69003008c40049aba2da1c3a27bc62708fa11ec25884f68847108c35a46d181de26aa357c3bb074d0a9e35b86b106c60a9a199c6b90d5e0ccc3684a0986721b421eac3d50b2a40cc2db859d07aa282240dc41710352886108879b052d287e1fb839c943b03fc23e4a1b8b1a164c248903e943316342ca83d5205d206e40d83a4941f189c1e483c7207e349424884f708f9282633b89558b2640d227fc0ef12a913de27b84ff0b0527f6248839c93cf189c23f494385f60622499c93308d924f601080150e1d200600f8f3c87ab16544a183d5127a1f3602f858d202a10541ed87cd2286200249ec59512860f544fe83f70b26163481f901507320e741dd8481093a0e847ca87bd01e6279a400d0150f9710543ba43d58b2a017c2d184ab07aa1f2c11685930b1a03dc81f861f14311f2e25583d50b46250c2ca85930b1a24f481f858901ee168c230805f0ca6286403a87cb07b6104c20c83b9076a3d0c1e583c7079201a450447cb8f9a1f2c3e887d50f4a20048bd871708d2083c240824f03e60b1432e865f0cf6177c507864894333b3c0ce8f95200a0b3450b83db08260ed41e589ab1c85285e3e687d10f4a45b48bd89e193c219721eac4ab128616541fe83f70b4616341ea82af1d9e093c12a81ef03e63d0c174820900c20a3c14480a0942b0f7c8e7846a9427163481f4a1180460e9a507c6bb0bb128362c9901a941313042ad8935926a034a502c1870392069c2c14a03890611a23a0c7410f0d27fe1a28468864b017c19249fd894e17262c69014864b0f6c19287d50b9227e638b820e93e30f2c1cd46b5878e0ed21eac05f07ee17542e3820f0f021e1c38f87e307aa179a359c6b50b121aca4f7c255041d279e8bd8468874310541d0492b802e24aa4f2c77906e5278e27683de8f4f1de43d349e18cf625224e9c39b07321364298858293a30a8414a49cf877626b6240839a87ab0f544d0c39d090211924c7c3bd074d1b9e2c686e691c30b14384c1f503e11b9e4a186e70e12433c85888e10b264472470c0f9094e017c30f898f0b0a00a4166898d07ee26bc7bd806912ba3f6c4d68e870f42080c14d81dd052a08943cb879d0f661e943f188e0931f249402f865313423c4c11683fd135e3dec034895d1fb600a400c898f0e22093c4e5c787041d26be013841722a60f6a4d0c9251b9637340ce8fdb00520b344d68e870406268411f81dc935b054c00a89a893431e8410182b703de07c41af8392931b0e641ce83bb09020e9c8c482fc8e131b9c85889430dce017c10580f90956164c88e89a1131a3c4c11687091d0e24740098f7b059a008403489a912ba054c7ed47098f42080c38482b702da07724c6c0f9033a3f6c166898d134e3a1c4d5c153002a00844d4c14d0eba1c3a4d3c2030e1202640ee49a187ee26324cfc2cd123d267600f871093371c443ce82949333120417e498f83e607bc16a820306c23a1c0698021002a104c38a87d507b52636157839d1d0e008407c8481093a0bf47ed87e5002a1c524c5c59d0ced1b9e4a189850dce25b402f84610ca6262c2c990d1131e26341ed87cd22861dd24c6c59d08262634034826f01a6265e0f981ef036e264617482d4931f164c1fb83fd0b8e17441cc839d1e2a2d7c270819d0986127c2998c2a931b434420b8f7c9317129c2c990d0930b16744c1c5b70ced25ce1858982924b0acc8f346e792361b9c459c59321651b9e25586e7059a22ca373c4ab01f2246c4b6859d00be1184329859312e626147be86e7123a249474446e78ca60b3437349258b3a0f2c49246e781f2246c2308f15033a1b9c7ee8413086e0f6c7be87cd0fa2009491c916d22f605344c3c29502160bf24b9c91b0b26118432983f707fa0e6478a83c712e6) (q (ReplayFast.packedGroup 6 0x129438186fd122a105c2fe826f19ad2c9e1558123071e0e145938add06020922593c4bd1b02048c6a184a50afe15ec2ba83d107320fdc208914719ae2d0420b824f0f990aae25e8dc90246350c1168ca30602047e07684bd1b0208940918d4305562b7463780230afe15ec1e881e1094a017c2ba839b1686120408f8db11a0a127c00a863f0e2a2c9c6b287e510720bf25a1c38b070a190c07e82c09677124c1ce4b378e061bfc59d87cd0b962cda5a0c4bd1b02129466b84171b9215fc2bd83d101b237343418398967f188c58c4b3d8b7e2ae2252c4a51b312ce6162867095e72bcc5fc44478e061bfc2234b3380ca0282598c57f0ada0e3c1be843d04e211ca579c7010dfe2ff42e68af2965734142498db0965345ec2354b27808a1c0437e857b0ada4502155c2ab1b912c9602d80bc957b00dc38186ff157a2cea590c03b0b9600da450c03b006e180c4504b1f885616ba362c6d50d892c7602287010dfa1284255866f1bbd0b2e02287010dfa0b1416682ca962b1d0405f4a4394a2290c09e88f895ff01cc1104aab80e6088a3b3c76715551dce03387729057091404e46838b1a15fc1c7837d04e215b421e8aff0d0620aa2d2c3bb0b492bfe1fb86830f9a350a341c2551a850ffe2bf8575071e0e1412484110d0620ac1ff8cab04aa324a1ffc3fd045a0ffc6a645b1871e0e1412484191a9a16c444980b115a92afe6f2808f1b711d0e02287030dfe1bf42db8b190d6617e431182fb049e084c6aa44bd8b1a12f22d2c417004e454427945198c0610545e944bda2be1294091858d1b0a352432184bd02ce359c01485a482cf011438086fd0942059c28c45a58c8636d407c87010dfe26341fb839512661924278861f1bc112f62c686431b6a134438187010af615b46b38abf097a14645eb85a517b1183664586d118ad134602287030dfa15fc2b68b1509a218342db85f7123210ea306cb150b5615fc2b68439094a1d0c2c6860c8e871c0c380874289a32bfc2684b1b847a077258cc04523752c562c683bb0c5601141db857b0ada36d42608d67157f01142c78ddb157e0e6a589c38f07160e141be8de11a5e08a46ab4b118c4613022ffc5ff1622346c1168c8e962308a41178c92961f15fc2b687d904c610f2585c20300a12c2636a8de2960346cc0cd4aff8b4e1c0c38086ff15fe16ac61e4aff8b4e00ec34786910e061c042ba856d0c5616ac2888c3495f32b340c44af780be2b9e8d08aba95c715ec2b686230c4e1302570cd4318de341402f86d095bb080c0ee4ad99b0200a41d24ad780be468a569c5750ada11bc2884ad18e021bfc30e86490902011469f87911a692b3e07c917c8f9b017c3e683da959b0e141be8314955f2abc6a64acb8e061c045ef85a517b92b26253846c958f36c41a58d64958b011438186fd085217da561c57f071e0c04073473f8e7e1ec2560d14d0f0d2afe2408790953f0fdc55d47c3953e1c0c38086fd0f852af62ee8b489577017c1ed4ab980de0c4c1114ab787c214424bcc9790272292a555cb1d0e061bf45558b24956b2c5458886911625254e02a8952956719ac182491d80aa2472558cdc10daa3712557cd570daa3552556c1bb03112aae2ee8b209553375436a8dd2954f13c44994aa58e5e1f02239c7030dfa11ca551c3d107312a8610181ee953f147438187010dfa2d1c2ee8b4e953b17745984473953211cc56e4a998a3a1c0c37e8afb0bbe2bfa54bc057041d2a5602b82ff0f652a4e01189e0952317d43784a8b85da1a2a542c33b049129fe143861694e309c414181f0943b0f241cd4a178c4e143450e49e18e920e924a4c28501d525061278940905310541ed47b5882a0c923cdc2e705a917560ee81df044a0a6c5104097905203b4007858d07aa0acc02f895d012e428c7e882cd0baa07d41018e7914fe00840a986d1001a128425782cf218a010c2d183bb076d1756166805f03be1e6c14d824f052a07bc3cb85a322861f2c862409787aa20a4007895d01da0acc546858d0b26017c329809721663d6c7d98a8509561e1c49285d503ea080c72e893d0042054c00a917b001a11a4167848103fa010a2eac05f041607740ef8225066a083c12781eb058a0b541b086d106f2033472e80e50491025e1ea8829001e2574076858d0b26017c3da8203012e3f744fc8e88812f0f54414800f01da16341598a8d12ba1ed40ff82030402292402f809703c20a6c15b85d5059a25743298a71052a1e5c3ce87a522b61f8c1ed841310422a3c16a84ab0cbe11a42ee8481171a0e6c26383c9098120860db826b01a517560f083f70b8e17442ea839d0c8e2c2204bc3d503fe080c10082b30416194c54582cd044a187c4ae805f0f660bec5388097041e1e043c387850f4a1f8c8b684ab13c1025e30f86530956285c04b865f103e20843f1879f129211a445489ac812f093c36985e307be13b435c858503e60b541b08097019929c67988e1909561b423dac3d500be07740ef83350f6a0b0417382cd03d6093c3cd47b587aa017c30f82cd03be0a6c0ee82250f361ecc14a824f05f61e5c3ce81ef0f4a1f8c2c284ab0f6920a61ea801105662a342c6859300c601a47b88f7d1eb603e44928829040607fc5384a8d883209541924a7187aa0044034806300be082c3298f7d1c322a2c8d58a711e6213fc3ce4a8b8c3e) (ReplayFast.packedGroup 6 0x11429f87690b63188c900453f87160df416a853e8a83195c5c885c50ef914fe05080450ada15ec28ec4c10a7e0ee210bc0e7008a15fc2bd85750822004410b851d2402187c31380fb093e0e7229fc045161e07ca28ec57f0aea104406c84a5196e01640b980e70022206407687d901b21fac07d81891aea346417d853f0f3a0a5c14c8a870c5e0b146f7883b1bd5085e0b980e700221f6410b83ff90322be210bc38f070a09240b980e70afe15d420880110fb203641c5811501f6150428e83ff0bfe187c10b45418afe15d42088341094a0ff464f8c93192e0e741cc809716ba112465943ff81422c640b980e70afe15d420880110fb2045407d838f070a09241a080d90e061bfc28e85ff03ba0e643c683ff019a033c0f183ab0a8217345bf8a5b028a2fc22a0ca5916fa05145f7451d8af60e2c0b086ff0aea15b41c289e915ea28a449882e509ae04e457784c10ca6148c314862d0c5e127c1608ade822b03fc286818681cf05cc3ec84bd0142003c029806301ce01bc0348ac3022a13b40c482fb0a3a023c50b862708fe2c64250860d07fd147625e84a5008a1c0c37e838f07160e141be851d07fe2a642db85f90826093c1ed87d10faa45b438b874304262a1c8f54115801e12f43ec806301ce01a4561838f070a01bc124857f0aea104402984a506820454286851d07ba1f448bd83ff167e05d407b87e908d50ffe1c7838504920d042bf856d06fa10f413883ff190a337c598822d19850ffe2bf857508220d0425285b107fd14761c78385049215fc2ba8411068212942b6837d07fa3214649809719662cfc21e827107fe14742a0460d8afe15d42088341014212941fe8cb3055e124c32b860c82eb12941a08dc1012e34fa0b9c769108605d40b9451d8a3a2b6c48a4919894a0d0448c80a082e71bfc37e81730d65246655f82b31a992456381851d1539210e3b486ff0dfa0cc642183310d65210e0b880108a7f036405084ff055e3202073c34101b212942bf8575071e0e14037806300d2355c124841101ce14fc65b8ceb045a28a444980af015a1f323f5c4bd0682036425286ff0afe15d41c783850fd6004403780631aae0924208853f196e08b457a47eb8dfe15ec2ba838b070a03ec07f8d191b8a35d43f584491bd60b0424f88158546120c5b147eb9b8a1bfc2bd856d07160df42608def05aa12ac32b8b908fb315b41be81bb00d21da439280108f8f0394026476981b21da41a047718b7e0c4c11047698b1a3752392c6ff0dfa05e40bb86b28e47066c13c882d0ee112f63f5834088cb0b9426b8522888f180c6dc4341868236d43158dc8868303646f087010dfe359c07c91491bb6187c324864b09020a6c1a084690fca1e7c165829486830d04050808f1b6a359c224914a82d72c840b541158e061bfc08a8af1160a172c5814115844a1c0c37f913f088d036606c862b022906663018842822b37248ce864301b3129434785750ada144408a8dc91b6213c406c819908ca11ce55487ea88cb34146e486ff07160e146b284491b9e0b0435e82a316d106660ce819881b304546e680d90fb2350a224c0450e021bfc3914115894a11cc232858d09a206642ba868f0ada144406c80a10e021bfc6a48065002203b42c88acb0b1e34ac6ed823d079646ac0f08c731a120a6c00a84490b121924240839508d6028c3ed81910e9e0452224c23d00ca15fc1c7821f0442098c29d80e9235d06662ba868f0ada144406c84bd08921c946a48dc90fb237642bf857508220284022858f1bb60e740cc84810daa359c3c88dde8e4b15fc2ba8411094a1c0c37f858d19460ff45f985c517e912f625284f1089311946d840d981b21294224847389e211962c6862b1b69112606c868f0aea15b4224862b0a21112606c858d01b20be4105868f0e020e141be83150f8d047e41887830422175c34d40d9894a017c105868f014201146e4811f08260ee425084bd01b20fdc590839d09022b4c2398db1055611943ef878310621122239c0a1008a0ed41e58c6f0772128425287010af60e2c230808f09262cac6e991d315c2054c32b89c081b3372434785750ada11cc06c851088e7129425e805f07ba1f5438b87d1054a11ca25ecdc9094a13c406c8db0823f3724252805f023e2aec1ef83fd09e2328c1718db0823f129402f868f0aea15b43e887d5054a1c5c08f85111b6213c4239c2ab08933724105868f070a0df434d82110b9a0c5440a411f9b9203662c98768814315fc2b680d9087612f40918d431b9202841168ca3023e451a050c4bd0afe15b421c843b123216dc6ea84a50246350c20980a108920aac1e244499b9212941fe91471945028625e857f0ada10e421d89190b6e375425281231a8609bc20982ab078a0fdc05042ab85fe3592050c0ed001e01140f982c503de048c6a1857f0af60e3c1c2839907a22a8402382450142328c54a8d6481b312f409184a51a86017c155891501b2003c2248a991b9a2b34239824f041e1f343c083f722860e641dd8ad888e7048c2bf857b070a0344239816d01ca1c945514acd9b9a37246a1838f06fa335c1388255166d2a662db8370889312f40918dd510322b3422440d9922a0aac25e8dc90246350c25287030dfe15fc2ba838f070a2c9c1228afd15f6172c57687cd0822093c54c914701b2373248ac4bd1b02)))) (q (q (ReplayFast.packedGroup 6 0x247c6ed40e781ce023c6ec8d490a7a02841c7838506fa359c18a82ff0ece1864138415988862f32073c0a1008a162c1f68010811f01142c5808f014216e40bd408f808a162c29e808f01ce1a443eb40e7806e14f4047868501421c0c37f838506fa0c545e385dd17660f8c2e38ba881bf180c554408f8b260e141be83150a7a011438086ff0dfa023c33780df0c92192c240829b01ce05646b882ff159e1b0a0acc1990daa05ac05080450dfa162c1f282ab1789039e29e8d550332350a047c08f0b1a11ca06fc53d0fda37a2047d1790e02011437e8671058a128429e80df011e2b442c682ab158d037e2bd856d0c8612fa06cc0a10b722b12063c22d152d02861a080d9094a011438187010dfe1bcc2bd85750ada0e3c1c5838501ce05cc59083f907f6031c3b480a1185e30f419285cf161a09243ec8a73037e0b8c0ce84c102c2194c06f81e509a6055c6108cf71a061e4424f40a182e60fdc05082af01421da438080e7018e1c0c0b983410b9630a4192838f070a175c583824915c62c641fb857b0716474c06f815918ee0e6411a8331075629bc0308137172a0674172415983861c04073870302e60d042e584a507f60fe459080d90de6056410b8a6f026e07945ca86530609085e3b4870101ce031c38181730682172c6148325071e0e142eb8b07046a09220f2c54d06aa253a06fc7030e021bfc4e385cb1399031e1a081731642031c32d865301ce1c0437f838b06fa037c2e582d51731037e1a081731642031c32d865301ce1c0c380838b06fa0b545ca40c7894205cc1fb80e70682036405087030e0215ec1c580c7099e128c06f808f1bde0abc1288dd323a6180c4e340df9b8a0b746e040c781b212840f280a1008a0ee41a081731642151425283fb07fa0fe407387010dfe1bcc2bf856d0ff21594424882d0db21b742ed836d06aa0d4c21e80a701be085c2e58b4d018e233a10bc7030e0229bc06288c883cb314c16e8c5082e70d043b4817304a2085c25082dd232a1da4050817304a2085c25082dd03ca246c1a084ab14490b7602287010dfa2622128c4610c4e17fc58c8918842f05cc2bf8575042e10443b480450e021bf42bd856d07fe094457184c10ce20b140ce82dc84a305cc1ff8c4f04a21da42bf8575042e104411a80e70682036405080450e061c0437f86fd0de615ec1c583b7185229a46188c2f07960e54305854d06aa474c60d86df1372147c26988ee87ff1da42bf8575042e104411a80e701420114380857b0ada0e2c1be8b3f09820b541db8a69171e0f2c09b91d3137109460b9876901ce1c042bd856d07160df46e68b3f0982374c16a8d65059a2e3a0b9c0a10afe15d410b834104a2180c02281730ed210441ff83b7079631bc2bd838b23a6039c38086ff033a34140a985c513990ffe050857f0aea104425280450e021bf42bd856d09420c9457182e3033a269c2608b3915c10c96022857b0ada0c92198c5db01ce0284022857f0af615b41c7837d087a0ee43e18271064b17fc588920084a300ec38087690afe15d410b8411046a1c0c0738a6f06aa15342ed834101b21294022857b0ada0e2c171819d02c2271c09c813718522e542608ab30ca6480436e88490ef206d405384190d0508d62b6837d03761c948a3421781ce1c0c3808bf906821bfc2e28bfc82eb24f43ae814882e7039c06c80a10e020e3c1c58385042e09140b98dd51626134457583cb041205d453d417381ce05cc2ba80a1008a1c0437f857b0ada09441db839b060211c4260862301f608d43c44251871602841c783cb04120e140738173042e09142528341008a1c0437e857b0ada0944250830105c603ec26086230ce20b1423242518602028402283b90dfe1bf400781ef125e0cc404e4217814201142bd856d07160df43b485ff2402188c16a851c82eb375464081f91a6105ce1a087030e0215fc2ba838f070a10441268af281cf1f640b980e70a7e0ffc08a84bd0fb205cc07382170a7e0ffc2528341008a1c0437e819d0a82025c0ba8b3f0c4619c433782c509420b74303825105ca16345468cd685cb0b14252860506810946250857b07160584252834101421c0c379857f0ada104c1d5843d014e1f1c57084d10c06280452a8995064a0704195854d06aa06d4172825113c9181e25082c5097a1f6407382170a7e12941a080a10afe15b43038413075610f41928703094a1bfc12785df019a2f8407285ab15c1181e16284a506820e3c1be88a5157a09c4302c0cf01ca11962c68ae085bb36e46868d690892247c6f141758af60e2c0b084bd0fb205cc07382170a7e0ffc03a80d90dfe15b41be84c102ea0b546288d711a2a11941a782dd0c0a18b430389bb026e29aa316c9dd026e239a303c34101b21c0c379832b0a4e066c3b5871b24760dcc36e86db0a9a181c5334605869e15140a2813d0dba242c46988450656149c5804465842e01d40b987d9097a036437f8465099a15143068605149a04e44be460d93ae04e446e46058682036438186f30656149c0cd876b236648ec3d886dd0db20d543028a4a88cb2e444fd8975123e11922a0c57b07160d0437f856d06fa33cc30684c105aa355432a85408c1b0df41c2838b071e47ac69f80450e021bf43118ad10ce219bc6a882c50942247a1ffc3ff002114fe10b82e30a7d17fe02286888a7f) (ReplayFast.packedGroup 6 0x147619e804489a7088c197821e89a3096414881ee899f0bdc0a644bd8b761674300411d89b60472256c41907bd12962df8265157111be2d181ef08de088a247c4070792023a239c0730b82168c555847183de11be10f835708cb0ba41ff445d84460ffc10f444986c2156c0dd44478e7a02fa221c5c115fd0ffe144832f00890fb60f781eb0b0a0d5c1114393839a072c101804a871f07340e3838b84c603321c2c05b0e290df61be8cc500aa0e1464a437d839a071c06681cd038e033c10a800b000e07340e381c908260df48d78c9500b235740c4850b085613b46af8d590952463a1c2c23d06fb34742c88d6286e3073446181c711120db409b876307120dec16a436d839a071c0e589a310ba02bc481434188a617ac53f43318b460ed2192c2650b3a07ca182c45d0c250be60a783a905ef1d843e042e589b2155c04742dd8bf218044a281ee8113022402087270e650b2e28483f2858701b42de83f285571374345425189b211bc260423585ee1a32119c55906c619b437642178b82088c10f832f051609320fdc33d0d9d070e31191c08333019410f8359044105f6295853108f905ee051809f051603a20b9c48f02d704bc09582f123a500de01b8a7c82cf00dc4e94159806e2812091c03712e5047601b81fa81b300dc08e40a1806e2392047c0370b05011601b839280770cdc1604037806e00ec30f874a8077028401b85bd0dfe1bf441e403781420e3c1c5838506fa14f4047858901b200dc5628371082610c4022868502b2209466180270076355431291eb1a7e03e48c780d902b2023c01d8d550c4a34fc2c480a1006e2b1425488248077028401b808f0b120dc421880d902b2330c5628825004e14f402286850826194c0918d3f0f52463c07c803a8247023c0ac80d9024618848ac4159808a14f417f8235024714f402280d905f23522022c0a1011e162401b8ac5024616340ac80451b01056606c8d42808b048c050808f0b1200dc1b8843122de048c04785890e061bf402280370bf2093c1b8841301422b1402d802704261e048a183a90b2616346e7861d0c8620e2091c08f0b121c0c37e8045006e17e412780a106e210c42098ac501b235246c28cdb00b6009c109878122860ea46e4862b0b1e059c6ed40df804e0e9201dc0d9071e0e2c1c2837d23d500de1c2837d01b20c5406f8037007614f438086fd0b8a35246b382ff02b1039e276841307e9037e29e80d90e061c0437f838506fa0c540918d491ace0bfc06f8bc708862f2a06fc0d90246352429e808f01ce359c17f80df01f218746ed838506fa0c54050870107161a448bf863500e22d644ae82c0824703641c2837d062a14f40b581230d260284381838f070a174c2e88ae5174e1024124416b8b8a048e04780e701b2048c30e85930d4d048e091838506fa036404780e7062a037c23080a10e061bfc1c78bc70bbe17743018b23176609c421586870cd612b45de4123811e1a04073c17d0a7a1b540b58dde81bf023c29e817b01ce1884312812301be376436a8dde82472c246f440df82f6036404780e70c4a2abc29e812305fe0e141be83150e061c0437f86bd17962f1c06f91851bc9048e0b98d6881cf05ec0478db50246039a0bdc08f0a7a00dc0bd861d0c4a36f435e8db482f7023c29e817b1b9237346d88621114105ee1c2837d01b20c5401d808f0a7a1c0437e817b0c4206646a48d671bb6377c17f867d1799066601b803b0c061af46f1417b888e36d20b5c58d1551048e30e87c881b302840398123011e162429e80450dfe15ec2ba838f07160e1406c821f044607cc11280110a7603b40bb8181060a03fc07d8b1f07e61874160849f02c20fdc10b824d154208cc0b58d611b7a340c35e82a3033105ae0508073011e162406c821f044a088c091804503e60044076838502ee2c7c0c083f307ee085c1c7824d154208cc182838b01f6187416081c302f605ac11ac58d1ac908ce66d8ca7123a31ca10bc0d9011e02840398589044600440c0840907e505ce36a8d7081cf2ac46dc40d982e6039c091837d07160b5429e80d90b1a1c820e1c53d0d7a45e20b9c0e702e605ea0cccb6312d204144fb417b811e18748bc41738b26039a0b5c57b0aea118424f812301b21bfc0b588151a1905ae38186ff0afe0e3c1c5838506fa05ac15182a116b6077c0f08d05040608f430180e90466232a0b5c57b0aea118424f87030dfe2d8c5b584830c063412073c263024603640508073011e14f46ec80110586039c6da862502e5039e23080ed024603646ec824f011e14f405086ff0dfa15ec2ba838b070a359c0b582fb042a03ec0c081991a1220d4209817b01ce0a5c3cb871f0eb6377c30e82c1093e2d8c3488b6482f70a6c14f81e11a5505ae6b3812301b237640508073011e162429e8aff02d6066407380fb1a120a8c0bd4199811e14f407d8d09090605ee0bd8dda81cf359c047853d159e039c0bdc61d02e7377c36a878a82d7023c2c480a109da0fcc389818881cf359c23080ed0a7a15ec2ba838b070a1a1423587e501f61e7c0b082c1093e0a544b08137147d023e050804523920284022808f0b72162a047c08f01ce05cc6b380ff01f61e2c6da8d090596112458e816a82e7023c29e8dd901ce359c02287010dfa1b546ef866f0ce2128416280ff01f636d4684844902d7)) (q (ReplayFast.packedGroup 6 0x19c232447188e21712128c54f04a10b2e2de82ca871f01ac1c7438b80d60e2a25ec26509791ba62ce86e882c7149c0b14a698b8229a2356c35d0d5926ee19d89ba8c8b138c322483980da20e2399c3690e6529b62d183b6846b139c11a477180de1dc20fdc53703f51a160f881f3040207fc3424a6b85ea0582534c07307e514ce19e85330d9d299e228839894c312bc1d34a5b9ec63dec20a8f6a94b3161452ac403073211441f846ad8d5a154c3774a1b943604aa526c06707e5292e2d0858a8acb1adc35986230ac928fe0e381c9031123160e681c714c223140568b34946f00943fa48d18b3216ca45bc4310fb122d61c6837b0b3a09c234ac6d50cbd1a4645a86950d2222da45ac8b50d2e234250ac0f50e211afe35f83dc940b106412a87cc9217071c0e5890b149a04f45354a019a9635043018d4493ef10243b983f30dfe02841cc43a1882a0e6c1ce83bb07ee46fc1d049e98e42023a415c38d070607240e6882a93cf0a0412649e58a9e12fa0b2c2f1024a13940b249d384c607ba4e6c5bb0bf5179e12a85e68aff17042bf49bb81361812322c2f30c8a1a324d3c28b01d5268e24a8499011d265607c834892e70c5c08e8a7692d30edc22883b892c30cd415e494f962a084a4a2c52b082124be1e583b69253007c20c87f492431e643ef829708d60a6c240812e91cf14ac1cd84570cd5099e04c80cc84b7099c12d8044914b162432482f30c9d05be0b780a288cb10241f743338b7a0cca172c35703c211940ef417d889e189c0be862713ce0b9423e47d98b720fd23e1c0f309e211ac8d8869a8f4f0d1c18187a703691d6e02981c7039a1d6c3e187d907161e2a3ecc1c9039a1ec48d787d91a5216446e347d98b1a165469247c38eb61fb440c81cd039246bc3e1805d0fb1206640c805500ba326a40ccccd00b2320a3bed19307491d6e3ad877d09da2294209881909020f84005800707320eec1d28b290f79206657488a48eb722941f0839d00a6239c46480b712ba1df4421850f114a10a42d183eb082611842be8577001613b4240849f08d61f742c580110e3e18740c0881919622aac6548cb5049e1d6a48cc38907060e341bd920d00aa32f2464c1cd038e014c41c838b1191239e45283e111cd245664380551971239e0e681c900a6027a464cd3700ae3262452c8c9039a014c45248c9839a07244648cd500aa0b6c65048c9919207340e482db00aa23962c68ca4919f167413285fa91973354464c58d19b1230e0e688a5838e033a421c8431922016c641481980aa2062450c1c703962e345338137136d21260e381cb172629b409b89bc908b071c0e588ff027a297a40cccc519ca11842be856f071207340e4837b09820b5425582cd1031210e02b805519811e260e681c70392072c3c440b79932015466440b3839a071c05980b70156221a41ecc950f1b015466247898c5a01dc125477d8efa1e343c481cd038e014c40a805507161fe241dc1cd0396012a41cc1cd038e209621580ce903322bc03b89fa8ff3142c668477d8efa1e323c4c78d0f121fe240ac38907060e341bd850b14e91fe63c6850b1a791fae0e681c901391e363c687eb0fdb1fb402f805d19811fb669d805b19991fae3c681cd03921fac6668055193646bc3e147eb8f1a016402e8c830fb307340e491af0faf32f42ca8cd88f1b071c0e4838306f6014c3eb878d00be100469e478d838e07241c1837b1b2a100607f811508011e2e3c6878a8faf014c1c747c9853e0a5a3e3cd230b2a36ca3e1cd210b2a366a3d8c79100be1ea66a2858d1a811e466cd858d1b2d1e3602f805719351e2e64880591a751e261c48383071a0dec02b850b14ea1df60e681c905b51dae408876a8ed303d467a476783e21d862be856f0b42168c262474b81e2266a3a1c9ab05310bae17581f08e7b0bbc17381f08e77012c028845f0651092e444813710b9091e12383810495131e01384170ec906b613f844d0359130e263856909851cce2b081ba8e4b10241cc472189c213641db47138cf219c4259868c8e07159c2b9843c847f08fc12080448e03109421a80d9011e0f241db46ff80da10ac1f840d9875603641cc8531073517f61dc85fb0bfa16dc11946fd96be28dc30d46f38b3a24a236fc5a124051b6e25484688db316741018add154225b40ef826d0d7a00da361c45f01d11af635e82f103bd1af6025819f16150b762ce82dc8d4f1b3c32746878442088c11d82370d0b09840224199847a0662229c4530682087c11b861a8333087c11081990bad1a0e27384e307351a061b385648c1701cc2e085dd03c20774110832d0c1519f62ae83630dd917de2fb8601050f0a1c30d466b8a9e023c26d892081b303642ab839b09b2023a32bc39d07e60e6427085510a52114404746438b8215fc41a83b5077204762a7811c8c0f116c07545d7847a2c6c2eb860703c118d62788a148c5f093c10f4607865a181a315c5bb043d182e2e08443043e0d64303c2830089181629c81948bff14d40ca45dd83c20bbc0ee45d7847a2c6c17781e08ba3035c02045cf8406160a2e2c59d04de07ca2c1c1dd066a077a2bfc07307e115ee278846c89bb19c433c84dd0d1915d62ae86ee8adb0b3c39d45658aba2a422a0c0ad007914fe2d181f28a7b054c021453b89e21c62238c06b04c616ec2ce84710241) (q (ReplayFast.packedGroup 6 0x11f25f6c2950f2e450c5304beb8c3e193c32484e705e61a2a5f4c153002a044a5f3c621092211ea549c3bd1525136629484d90a9e023a08ec39b073a047423e4be5834604aa41fd1c5107d1a063408b0497c70aec0ef4be18b3e4102165c7c10fca0b2a202c0630809096e034825a8d0316fc340481380ba204a57fc59b15fd2b6e07c8ada83cb1bd40f24b8980ca2e2229ec0150a7905f62de817c8d7b0e1c35e48e791ce0e7222ec06b08b92f3e2d08bce96e703c45b94a7d80e229f2582c071160911c61c7847097bf035c457418f89da063a4c8c2650b3a07ba300c60f13a6048422e83571321114e30084530bf12f7614886fc97b70a2419e824897030e3c0358b8095e71d4c088445d8b42098c1c78af308b90c5e2148316833301940cc4b8780ca2e1a22ec9d304c62f3c22e46ff80da10ac37f4bd988560ee25a1c06d1685201e518880707492e262df8b8897af104c57a4bcd8b9e0e4c1018add046e2f3253ec5bd14f92c162de8b0481cf1c543b287e501cd2f562d085b0860746f41814bd383be0784100823e979f0b4c13581f2957b13c420a8abc979b0fb40224bcb877620225e4c0fb1f752f1e07d8fbc978b03ec7e048d18b7223425e1c61d0d7745b415282970d761a6a525c61d149518ce166863295b3167456c46818d022cf234cc6d50d3103a614780e8978303ec7d9436986d21bc25dfc61f24011e3e16684ab0f1d2ef607d8eba927f24fc8f4804496a713c434a8b5308d92eee010815302992ee602b8ea4976f41a45dac0571e012ece3ca811296cb167c5b24bb184aa084a2bac59f0ae91d0e02f82ff0e852ebe2f1869c975b03ec7f44bab80be0f7a5d4c4f1125301744944ba795620af237fc3b50dfe0ee25d2c0fb1fc12e8e07d8fda974303ec7db4b9f87221a520bdc53502f52e762de83f4927f08ec49f4ab989562ae45434aa187262a825cdc2d505ba19a42c5446f84ca16ec2374a778b7a480a37fc839085629dc37f4b8d834e05ea5c3cb8717192e6607d8f9e972f03ec7cc4b9581f634025c9c64d0a66192a12dc04504b60c3410e4405880a023c5c8c4fd07dd2a862e78aa104062b740f881df05020d7c39e8044971f1cf401b45758cea19bc2ba83b8971b16ec0cc453d804214f25c4c199170f08f43f54b85886e09bc2fe85c49703098c2374b7f8c9e192417982aa92e716e44b94b7d844a2b7235dc6bb0536193a5bdc59f0b612de6151901a96eb0bec14c4b7385460a525b8c3b7046a19d25b7c24f16db0b1429f4b6b886a10940474b69897610d41dc4b65897610cc1dc4a7d8a1e0fca340c6810a1e29f25b1c0211c1d046e0078c9502361faa5b0c461012d2d7e12a8a5c95ff10dc13786f316be2bfc5404b5f886e09bc3798a81008e0ed25acc14505312d5e07d8f8e96ab12ac166865905fa2d4e3f1881e96a3008470c4b4390722d0a5a7c42b1072190a5a6c113027a11a25a5c025070915d61b1857496930f84198811d23a12d1e1668694968b12cc1db4b438dfe10ac1988a7723a12d06241846a85db0bb43464813882e204a59fd14315c52ce607f902e966f03ec7d44b3581f63e9a598c0fb1f892cae07f90de965303fc8104b2785fe084a591c0fb1f292c8607d8fd8963f03ec7f24b1d81fe41c258cc0290e931d244044b15a2a20f6a589c22d04212c4607f8ee6961f20248c486da8f2b1d3c3ca4b0d8676088232ec2cd0cb92c2624186da809f0eec0274ad9858a2b62583c4af059a0be2582c50f07e9013e06a804e96071e1c1084b0183e60ba40f74aff851e2baa57ec0e500952bee2768ace95f3080c3794af5a31a11a2579c2d103e518be31780bc95e312a48e5880895df129c1d34aeb83de07cc17482088f5b0b343d64ae98546044a572c00f07c205e40674adf80522b7a535ca6b009d229e568804a8d6f229c35b4ae3895200a41d44ae18c3617ea56fc4a9231a1b6a56dc029068a1b6a404c4a910112b6613281f295a7129c1d44ad1a3ea0584274804e951f0114547857d097d2b3625091d095970eec2098330958f12845364ac585e61a32561c25f03d92ac619b833515620e0419b833501d2027255fc0f7157b12a4014918e942b00a450a4ab9a2ea11a2559c3670ce12ac6051845b0139102e1ab8044880b10142054aaf83e626440f74a4186ae0d6429f4a3d840e07c24abcb53147604e44ab495996ae28f409c895892c723d4520813712c523d60a2813d11e92aae1b281ba8253072c0e4812895530d9c3774a9da30e053254cc26503dd1b6e07b86da92e710a41fa897307e129e6294853107e5142615082cd14f10b2e1d480e781ce11b20bec509059605f41fa4a918faa0f7253ec3130d7129ee2fa86788817102c0474a77823a0fd2539c34508d5206e02e881a924303e4490408980260222533c35705a91c4e2cf8712898f0174263494f80b6253a133c09504cd0be601482f883cb06fc0f2415980c60562401c0f1100527de03389f68d7b080c35e45fd8b3617f236cc3930db1175e1ac85d6891f0f1c247421780e6085a237c46f0a7d195e32b83f092a3015c4a8493d81de24f24d7c05d135d254e2278a668a5f017c297416f801e05ba239c01312a5070e2db81c287db09841f6437d88e614fa08dc05306f900ee08d803a8e3b1bdc38e4a6f893a0e6a467c5bb119d2096036882488cb) (ReplayFast.packedGroup 6 0x15f41c481cd038e0b04389868d03be0b144c481e3094203343f68c1d032e11d41088a050f0e342c27f8c7488eb11d469947cd947e30e43d4803507060e3461d824900c613b43ad8791039a072404f83f707ba1f5438b81c3033a227c112856f038e1604107824f019a10f460e91d1094224ca1b8c6250c4630ea01ac035046200d461a82250afa15bc1c481cd038e07241c1838d06f630ec0348c1f019a033c2d1824f08260b54260895d03e229b40ed868b06e2187c32688db04910dc62b7857d09820dec1c482d5038e15dc0e5849f073a0fdc4ab83710f9a1d9e6ae8cfd0546368a3b1c069030d1d866668c67123a326a3a6c4a9095e36fa386cc6702a633f21b6c56f0b0210ec0e38c3706da2e0c09b8a5e8b6f291c008419798b21b4465c4035806a3104112857d0ade0e242bb838d06f60b540cb85a30a7e093c13885b712361c34260895d23a2127c209839d07ee0dc43e68d5d1b4e36546d1899f19f90dc66998d531a7a353c4cf8cf0832f0dec1c482d5006a3104112857d0ade16041c6843b098a1d841278271116a16dc38687670fda30d41c98029032e35746318cc51ade357c20b84af01ee0dc40178764832f1fb461a8393044a065c63e8d5319ca36fc10784a906e21e1c0178a14832f03d40148393039a071c0e582cd095e1d340cb8975115e1d8c383802d18b11d9e2be856f098a0dec1c482d50fda07340e38d591992363469b8d771af603d416684ab0ec6278a3b0c56f0b0210ec01a8c41186a0e4c1c687670ec216742db8ae08ecf15f42c083d10ade13141bd838905aa1d9c62c8cc519ca335416684af077a2dda3b3c767082e319c3f7c1291b2d1d9e2b78581087615f4262876706f60e2416a81291ac61d346e8476786f60e2416a8c630e9a31f23b0c56f0b0210ec1bd838905aa35646648d8d1a6e361c61b82cd04aa2c5a23acd4f123e33c20cbc3932286065c62c8023074e0ef466a41978726009c3f783a718ce0ef46cb41298afa15bc2c0839f077a10ec1e88196806b1fb461a83930afa15bc1c4858106f60b5401a8d5d18c633146b781290a7e358c21d84c51ab20f441de8417095e2f42094c39318c634cc0078225049e22d410781f10f0e076c27f812919e900d600787ed186a0e4c112857d0ade0e341bd80350ece0b343b08ccd1992168c29f8c4903e2093c13884c103b611d23b3c00f186a0e4c1128c7d1b1a354c2d1853f03e2093c10781db0f0e04a427f8d128ec3003c3f68c35072608942be856f071a0dec1668bdf0ec213043b381f303b6093c13884758252128407a847519e21b4463044758f66083c17d82ff0f0e28fc610847523752f7e1668025186a0e4c3f6803501ea08940e68c2f189234dc63287b305f60bfc51f8d910a1a018c6bd8c9909562f7a624c2cd01ea003c1c982250afa0e241c6837b0396168c29f91d103e2093c13885f50826076c094868b0caa278c678815318c1278e3d9820f05f61e1c51f915b13c519564bd89750caa25fa617c00f072635dc63385a314da07c41dd81f503b604a467e8c2f15370054456c7270e0d00d62be856f039a071c2c0839f0876131401a88ad082e369c16684af0ec522b62be856f073e13140e681cb108a1d3463e80631962035c42d8137115900d62be856f073e131400781cd0396316467282cd095e25d445786d1006a32e454d81db025130de6248d77186e361a624c417083a367a621c1390ec9291e1c1838d148d31062008c3a987f04f40a288f2945f27f42c78ce093eb071c0e489f5015a276a44ecb17113a02bc5174c3d9b76163c6d74c3b8ade0e0c2bb837b062a144451f4c3987060e345238400886f07340e38437019d10060e381c907060dec2004a4780c60922422c1c7108a291a462c1cd0392003c04f4485839a071c24288c4986f105420c8cc895832b041074c35871a0e0c1224c338ade071c0e48577030e06141898510986332e44948d0a985f14f467e44eb87060e342754c2d89522652615cc8d0b223282614c0ed01fe1fe440a891d18d1309e1088cc0832f07340e38196984b28fc611c38306f60c52610cd1709fe31fa44fc0f701de34021e1cd830b1a35fa0cbc1970786227c05c8882878707340e383c2983f15bc0e681c70b020334067826f087130766db8d3d140a334260dcc1912be28740474c19892e126c0474ae981e22ba211ac683046a2b140ef451d83be07840ff851c982f1a0c345436589ca07cc1b2804489bf137c0b04c1585ee0e9a609c1df07fe0782608c06d01a513960f8828303e5137e26f84e508f5049627281248dbb0a3c07546c183b6193a354c5450d261b7435486c08c0b019c008453590a621441068856832b065430285350739303e16a85a103dd117622e82d4981b019411e821c98170a245424c098a6a127a603c4ab08d130162d18aa0935b26b436d4c038db6273c4044c01866e0652246c48d17dd2ffe1a881b49767015c00c870688170b9c2054b5996b226524b1c5a112c5259e079848305462ecc5b9496384ba259a4abc96312ad0496092816097fb16fc35c44d18b76167426885f897f712ac254901c93d327a421f4bf98b42168c261407380e617043434bf7842a07825fac0730b82087a5f9d1e3029d2c360378b0d03092fc626184c109b60ed211bc1ff046d1e4e3c9884a846f08dc0ee4bef8c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30dc1ed87d122da0b8c40b851105f6121414c8bd11ae50db6457836d01f601f21b6c1cd038e00b403c81c905b622bc007882b07161a8c192838907060e341bd81cb0fee0db41718a8e86db30dc2b78581087a072c422836d028a2222457c3010059222609c8970910701e40e481cd005a0b6c690801d19f92156016885500ca07240e682db0b6d21560e481cd005a0e3403c8383048a2cb2351c07913e607340e4802d05b601942dbc89501f630ca03ec07900fa317c00e8c5a80fb01e41c48383071a0dec00b801516b501e601681c9039a0b6c8d78b16805b1a8c3b1801900f201f401640798ec61a8c03c85b68ec7239465046a3985607240e58019003633b4692858f1a5a1274420460d8afa15dc312861d093d16de00c80130726316a03cc57d0ade0e240e681c703920dec0e588950b6e0b5426080788b6f2254009857d0ade07340e381c903961a8c2db859f097e01e644488af0272183403c88548d47072c0e480fb02561204597829b112a00142b78581058a0e4c6348c63052a1e743f186db08d211ac63284a109da474446d8763122204a421e45b78396072459780fb0256120414d88950026071c44181c30b6e1a8c46d818509da0bec1c98884915f07340e489fb00f222ba444c1cd038e07240e581450c5a01e4125488598d22b3c6314883871a0dec629895d00de09c40f9471389022c3a018c599238e162c2dc8128805b00b41cd84810732071c0e481cb00620e4c6368c5b112a12746348c6318f22d5463e888318ca167c43380fb165e1a8c14d8712910715f42b7839f095212fc4ee4031839a072c6438c55112a1fdc442402d838e072c441802d006223ea442c37b07120e0c1c68a750afa15bc25f8c9909522222433c5810aee29dc20840858546255a03ec57d0b020064009807d072a240c0e681c903961fdc4208c5a80fb07340e381c9010a219c03e89d8810b07340e3808500f22212481c39307a10bde17b814e911307340e381cb1112240c016839318a9314e07d818a93bb07340e381c9111201e44ee4c51839a071c1c58aec989f089c48e4c4da2d20f62519c0350fd5252e51981371295312642c88d701023086043885091af07340e481cb10b2235c041884c93ab07340e480a5013e019401a49318536266a471cc2113a921660e481cb11c607340e5893100fe2162617c22d19b130860e681c7039230844ec807f110930860e681c70392021c041886695db00840128c589453085406649d5839a071c0e48a2913aa020443e4a07804a015c0e681c9039602e40578c39184204cc6248850917707340e488bb15da01fc503494f804a015c0e481cb042630e44a787810266465c5928c4b010630ba625c1c90396235c0408930986b16e461a472995f635ea05dc02500ae07340e481cb0e521c9c8e287830e0e02ec1088c2102663126043884c98731c448a24c3580e20fc2617c07f11c530860e681c7039622140998858983b0a8c2d98dba97bf35cc1ee8bd1838e072427684f1030e03fc6af48178ade071c0e48577147e205c0c242c980de0b2241fc83f0e152c0e00e8348925724ac5814afb81fe2bea315c2650c552e0e013871096ef07340e48b2c912b03f444a49e3838e072403889e3030d2bee0e381c915f52dd607f850b0ec52c5e01a8b2c95f7142c03881868d1329b42d18688910707340e381cb110600cc42746898afa15bc2d8868895c30a7c6914ad58626143c51f46898d1213023f9c0590fe52a8e18c87a684d315bc0e681c70b02033c13480cc948f321c06b8cb8942322b4020426984d210e24f9ccbd003a32e23b1c1c703921d8a45eccb509e2327244ec4ed0691225e0e681c71139135643b8897010e22f223ac1cd038e072423a84d514222b5403f89f2942302b40588a5693eb1d6c276916307be104c23a49a187ee26824f1c50b0a1e16da4d5c393133f347c2c88d7e926716e42dd8c4091b7071c0e4806f030d22560e481cb092604aa447ccb9053e32f2436c0f9132a1c44276879d16ea28fa3f7c41516291f362768a3e8f53093410f4791a2862842389c185030e0bec57d46ab93560a5a351c06f0b6f071c0e4838306f630ec18a8071030904a609481c31881146600c87148253070c2cc8371006a07340e48b2d0b1607840078129187511d60e681c708ea14642db808710fa02e444745b7839a071c0e4886d0172219a28cc1c70392020c057808113a911d61e2808113e90f160e681c9112a021c43a41298b322b7409484b923a211ec2f686450cdd04a62c08577082215f45514035825200d40e185b7001e3102094c38d06f615bc2c083c5087211d41388c35072608942be83d10a321a8c1cc83f70d56281409446ab98ce1fbc6bb4519986a0e4c2c083c50ade10e423a85188253361c63a81291b951a8e1c6837b0ade16041e2843908ea09c461a839318c234dc0948d408a3316041c686170afa0f442b78439199a316466a8cdd19b233241de851888eb07340e38069019d0f1611281cd038e0e0c1c687910f9a0bec124830100c623141fb8475019e104c1e287a888eb11d43e6838306f60c5401a83710b4230d41c682490b161a8c0e18301118a15bc2c0843d04e20cc40f783950d8111d601a85a107060dec3e68c35071a0dc418a8249033a0c040e182e300c6162c35588c507ee0bec3c88393044a) (ReplayFast.packedGroup 6 0x31d4415890680f300940e681c700f2332441d806903c6033203ec181109201f42608181832e01f40c081c9039a0b6c41c884303961fdc5768afb0b5906060e481cd05b620e442181cb0fee2bb457d802d132a278c1218d3d19a232745ca80d702a6217c28781811b860bfc42b419780fa2bec0e481cd005a072c0cb85350fee0d2c12185ad01ea11b42f58153068a24c459745eb805a26a22d6c02d1112357a236c2c500fa2bec29a8839032e0d2c45081cb039a1fdc12181c905b600b407a8995059a32746df80d70b3e07c40fa846d02a622b401e446d80fa14d41a5807115f607240e58345172a2cbc48b812a869720e40e481cd05b6002c3ad883d147e236c17d80fb122a15541a5846d058a1f9429f879f042a0a5c14d829f03c224622aacafb0392073416d8cd100aa327229ac07d032e130657d81c9039a0b6c26088c9016d065e0e681cb18a21fdc424407d839a072c0cb838f00fa12f60128aed0fee332203ec19700de16dc0e3807d039204541898a3f0eb60d1444f802d039a072c38384c10e4e1fdc2d1868904860eec36888e10a79065e03e802d039a071c0e4819700c201a43c5811518a6227c25e87150faa033c2098535132a0f7c6ca453587be3572260c02d1af626546ac44bd80d207340e381cb0042033c20984bd0fee307a25ecc690e32319a1a2c1cd039633e429a87f70042316a0cbc07d0392072c3f68197097a13046648cf91af6009407d812b09020d12260c7ed005a07340e587f715da130457687ed0392072c07d812b09020d146688c691b2a03ec0e581c902561274597829b005a0e241c182bf1abe03d4494899b1b6e0b340948dbe8a6b00b4260cd01132a33d225ec02d112a2a242868cf9197212e451f8cf5004a344c17d80f504a31c443ce8a86832f03bc3f6807d005a15f42b781971aee332469b8d59004a0e144ca87d51af60f7c5448c37038613120cbc1010fda00b40e681cb0fee2bb41288197198a26541668cd119ca12e45444251839607343fb80ef0fda00b41288d3b18c234cc3688929059a352c0e18d5284a3072c0e687f715da1fb401a84bd05f62ddc12844bd81de00b438a87d5020207340e384c101fe143429a84bd07be30e4058888a8a6b1c342f544c1805a03bc38392390486054c0a584bd1b2a26546ae44bd8e2a1f541ef80b91871094601687ed01de072c0e687f715da1c1c39387150faa1f9401a8a3f0a1a090c0a986d1058a09446ca8c9d13ea035c45a84018e1200f2128c02d132a35744d09162848700b4631899518d101f6016856f039a07242c081ad112a090c03e8d770876332467c802500ba03bc38a87d5106e0f7c1ee8c3707ee094401a80a519320ff46c142519b2201bc40b82fb0d3a1b4c25e407d835a225412880ff11b61d6c20080ef00de205c17d81cb039a1fdc576802d0e221e7403e8d5d150e0a5c6d3876709722f9a03ec89501fe236c3ad81cb039a1fdc26087cf0eb601f2200c06f102e0bec0e581cd0fee2bb40168cfd18b633d407a8c310e221e7456c829884a30e0c1bd85ad035a22541288cfd1a2e32e40e581cd0fee316c67887ed006a2bb45bb8c87148e10040c18535049e33d401680f505fe30e229ac02d039a071c0e589f50a6a1f545a58133110221fc106887c84a31fb401a81cb039a1fdc57681ad01fe22540778555199a1c342f5825116ee326a128c1cb039a1fdc63388950e1a00b406b885d0e0e12e4128872703fa00fa2f5c57d0ade07340e381c90b02072c0ac88e910be24dc03f8c9a8aab0e0c1bd85550b5b0c5451f455581de00b40e581cd0fee2bb43f687150faa06b403ec3df07ba0fdc209807c8a9b01fc641407d80fa4744128839c898300b4628870b08cf03bc3b4444b80d2307a121c231035b15f42b78389039a071c0e483830aee0e341bd81cb0a2228fc17d8855097e221448288e910be06b405380691876033c06684370b6e0eac10a86ef13262cb449b89c508960e6c03f83550a9a090c2408c87193632d453a85270f8506b644281cb039a15bc2be8855097e1fdc2bb851109820e240e381c915da06b466688a100a61fb402c8819030e16dc08d91af0fd625844478964835b07340e5885f038e24143fb86530ade0e242c0838d036606c405780ad134a25341d5843d1326176c2f585f5137e27148db88470aaa06b443d85ad12462704104866100610d1601680f7068a119a450c02d19a2222607b8348910b072c0e6856f0afa215425f87f70aee144451f82fb038e07241c1837b062a01bc2db8c510e1a22140a9888318d2318c4ef81370695221601681cd038e340467a899500ba0e2c65c488382a6040c082888490ab15bc2bb8511147e0bec1c481c703920e0c1bd81cb136a29945058137062a01bc2db885502a6040c0828b67110a0e4c15e48559a020d2c67a44c18afa15bc1c481c706f6072c26089b514ca04dc16a8b8a909326ac03c48459626360a030c061071e28ca415c60318e112160e381cb090a25e4450436d838e072c1b6894a8d47071c0e58849028a04f44864485838e072c4508145027a241a1b6c1c7039630fa03ec4b923a101e6014802118c900b60168063005a07240e682db13aa215403e81cb071a160430d836d0096078c3fb888306f60e2416a85a1058a01e41fb8005000615bc2bb882b183e1a8c5ea843b139a)) (q (ReplayFast.packedGroup 6 0xf5a030c75b038e07240e681cb10be241447480a900ee021406e838b00c21e2a06ec1cd03961d6c42f81c7120a02a40e488e900ee0214029834b0fd902160e681c905b620e46414079838e072c0a2813d1209010e03c807d0086021407b80ef1af6225467c408580fa01e40218d5900f200b438a807d00f2010c3f2812b19f2040c6bb87d5094204d406e80851af6120c08c408599f20e240e3838306f6072c07f847b17ce18946c582c105aa021206ec07d00f2010c0958cf9005a1c3c3a980dd09422ba42358d8b1af603fc5f3413580fa01e4021812b19f200b4387875301ba1204574846b1b1612446bd412b8392072c44a80fb143635ea081c07d00f2010c0e481cb0e5211ac2408841090201f403c80430e5212ac6c680dd005a071c0e58cf90906362c081899b028a241452583e50739040e03e807900861ca42558d8d0906362c30e848101ba07240e5829b021a0a7c32788e91a3e143c0f081fb0739037603e8079008600b40e481cb026a04f46ac80dd0e521c544cd87e5053611ac240810b026233e206ec07d00f2010c09a810301ba356409e802d1aee16dc38a871119f21f943ea879d16e604666c591df073a27f4240846b1af504160e681c9235e267a06ec1cd0392037416d8b1681bb01f403c80431a6e04e409a802d07060e3464c80dd0e161e0c124807d00f2010c0e38d83045a0844516850f1b220bfc6ac40dd80fa04e409a8079008600b406e410380fa04e409a8079008600b4031806f00e2326406ec0351aee238c38a83f71521010e250802d039a07240e587f701ba003c031806f00e200d453691d10826010c09a813900fe238c1fb839502563134386407f805a45a40cb40438942474420980dd00e201bc01a806900c607340e381c90396010c4698905109e23c40c1807f11f2320c6488197041a111a021c4a123a2104c53683bb01ba01c4037803500c6072c0e687f7005a072409f8043109a214438a87070faa1c9c0cb803f010e0f64633404380d201c48e8841314da0eec037803500c6072c0e687f7005a040c0fa810518aa065c021872f0fa904160e581cd0fee16042bb8118820716040348071082601bc01a8063039607343fb857703ba040c08281198232104446b4119805a020403f8c4d0ec1041662a8ca103f23232081c035005a07240e588d5068a243a06ec4a101ba04d409c813d039607343fb8581071a168c53691d1023220e418b8617048607240e682db038e09ec07d810307c20e544ef888b14c604145238c5a820703ec57d8389038e07242bb837b23920e745ae860d0c5218f431f82d5147612144eb890b148a040c2e5871c848720e457d85a307120e0c2bb838d06f609c429f895d05aa29dc18a8a3f07c20fac1ce85b316b904668e88413039607343fb802d0ade071c2c08119087a0e2c01a80610e2a1f540cb88e307ee0f64629870c823347442d1838906f6090c29f81190b762e6a121c41304ca0b7a06ec4a10ade1604121827f01ba2b34209843d0b36046416fc5f1002200b41c481c707060dec0e580ed01f6310433b87150582070c3ea82d512ae0f7c3b341198b36072c0e687f707120e341bd853f15d604a416a40dd84fe090c250856f039a071c0e483830aee0e341bd82db15f60c5c13880dd0656061428780fb0dde0b7c08c82490d9e0d3a16fcafb07d60f8416f42ad875a0e6208cc4a1038e072c1dc82ad0b3e33442558ce481bb0bec57d81c9039a0b6c13f824303961fdc01681c7037a0e341bd82710656143c356811911da234c42688d90dea151409f80ad0e2a31646688ce917fe320c3f2883701ba128c34d881108d6147c38241198d5a0e341bd827105f607240e682db038e0e0c2c081cb0232092430b834f0686241c47888f3121a01fc2ef8ca8868704fc1a1434f8b020e3430b81cd03962184428886510a6218c2ef85cd1bad0d0e1c181c9039a0b6c1c6824906f609c401681cb068601fc496870b015a1e0c61343438392073416d802d190632440568c38865707240e682db038e0e0c1c681cb10be2414474894d049202b42a6893684ff090c0e581cd094200b42b78389038e06f40e483830b0215dc1c6837b06962b542e083170c2e1bbc536834f05f60d0c53488db10be241447489bf138a0e5407686cf089a09fc0a285470e221bec1aa89b123f6270c4bb879d0996148419582d50cc60a643ac8a4b1382358c33f8d6a869f12848e885c115f6071c0e48a3f030a0f8407d82df894229b41c481c7039215dc1bd81cb23f60e745ae860d0c5218f431f863905aa255c1a788dd12d625ec32a897f12fa133416f86930a450d3e25081c70392072c0a286a311a623f4521890b0cb60d3c19185250d510d2e250856f0b020d2c2d18b3d0772099421e434b8942072c0e687f70ade0e242c0838d06f6168c8e8843d126609941928aeb05aa114c3348030848707340e3838b039a071c0678413094216041c684370c2e20e405381cb0fee00b40e4803514da0eec0c0813f04860184475886112720d1638a807f0faa065a121c02d0e2a1c1c3ea8727005a0f7c6338d970b52010a0cbc3df193506060e381cb120e07340e381cb109e0724469803511e229b403f83270e4614842928901072a23f203cc07d039a071c0e580210286051c09d88f700f21fdc5768c6d00d2033c21b80cd0682) (q (ReplayFast.packedGroup 6 0xc9c222851a816702e40188c991922311403c80ab001600b42b781cd038e06f40e48581039602cc57d8895006a10ec64d8c87082e03bc52b8a2b00fe221c4ed870b04ee0c9c28b91c5033602fc47f871b04a605541b940b3817200c464c80790afa15bc0e38581193a12fc25480870876326c20b8a5e810f02e464c84a901ee01e4055800b005a22740954031817201e4055857d0ade0e0c1c6803115f604ac25f84ed0492021a057c00b005a04cc09c87150f820e8a043c043001600b447180bb015e02dc0998c42806315f42b781cd037a07242c080350876238c0598475036606c461b80af0bb604fc09b80bb098a12fc329837100622254043889310d6224422085250cce19b444c84f50df2135c47786e0810f194c05d88e3027e04dc0e681bd0392021c43988ab064e078c333866d111a22fc46082e104ea1be41ad40878ca60e240e681bd03920e0c043887103c6199c336886910f213d415e82e104ea1be4370886f10960c843e240bb91c604fc09c81cd0392135205cc0790156002c01681cd038e07240e5839f0fee010c276818905f604ac08c80bb01ee04a405c8c3909da04ac01a88e3001600b463080d7027e04e409b886d1a6502e61cf804309da04ac01a88e3005a02ac00580f70e2a1f543888787049e02b405c8475027e04e409b886d1a66071c0e4839f008613b40c482fb001608446ae800b039a07241ed808701ba21da094c00b005a03dc0e381c9073e010c276818905f60e241bd8c9b192213c465a8c39049e0954654853f03860b5205dc119073e010c27681c70392062417d81cb039a1fdc03c80ab001600b405d8c9d1922315444a8c8701de054c49e870718721d74393824f04aa32a42cd853f03de0b140fa8541029102ee08c839f008613b40958035038e07240c482fb039607343fb80790156002c016856f071216041bd88e3017622544fe813518b6318463c80ef140e165c61c80b318be093c21e812905aa14fa09ac895073e010c276812b006a238c08c81c70392062417d80790156002c01680d7027e04cc0a98cf1026a30e209fc1cd0396216461088d6826b04641cf804309da04ac01a824f08ea071c0e4818907060dec18a80dd151102ee1cf804309da04ac01a88e3038e07240c482fb039607343fb80ab005a15bc2c08d3d18d2035c50380bb0166253c21e824f0b3607bc0fa9193008104661cf804309da04ac0e581cd0fee01e46418c5902360464668412b94fa309208dc0ab001600b407b87110f3a1e1c6238cc1038e0724276818905f606f4666803509de238c61c821104e60d445ff822b198a20443d5829705b20a6208cc1cd03962bec44a80351972054c62440ab839a072c01484bc80f3002c01681cd038e07240e58069015606240c382fb01da03fc066824f00f234f461c8029004235ec3fb8c6880f301a40e681c7039202ac0c380cd049e01e4076818905f6029c005802d0b020e3409587110232046c3ce84a10532307c1378145027a185c0c0412b80d201e40e681cb0042307c3fb8c63004201a40e681c7039202ac0c380cd049e03b40c482fb00f200d400581cb183e1fdc62a8c6111c605043dc411b838e072403480ab030e0734066824f01da062417d800b005a1c543f289130233002c0168c391a65040e07b80f51abd02de42c8083189502ce0e488bb078a020c04089ea815701e42768043073e112a03cc069001600b42be81c7039215dc5ba8a7d1186104c61284ed07d6010c0148079030a03b407d8715073a0e643e0849f0776292c03ec74d074501e653e8c228017071c0e4838306f6014c3ad8189030e002c462807910861e2c161831480f3071c0e480530eb6061c00588c500fa29a413488188017002c02981c7039a0334131800b02061024029875b038e07240c381cd019a033c1a083e3086215bc07f857d00fa12fc0c4838907060dec18a86df05aa12145008057194232943018ca88017002c3f684091085002e0e381c900a61d6c0c3800b0f1a046a005c07d0392014c3ad856f039a1604005809d103220d42e0843f04ca087a005c56f038e0724029875b030e03fc2be807d097e062417d800b039a072c10c821500f210242aa80b7095202cc14c878904960db40558c82816712a4005800700a61e7c1654079838e07243ad8189062607ec10a821900fa014c0c380fb0ade0e241c18581071a0dec03c843b103208f430d82bd02320b5446787d70dde01740598a4b0ece2ad208cc1c70392014c3ad818707120e0c07d82bd0ade03fc2be807d097e072c4ab888f01660db444b410380fa014c13487b080fb071c02981cd00fa033c066842b04c61ec206ec3ab073101f60e381c900a61d6c0c3807d118a2064534884280fb03740e581cd0fee071c0e4875b03120e241c6837b00fa00d440c823d042a0824607853e80fb01f4204876281bb01f40e48053039a02743b1407d80aa232a03cc7b10626014c6d5805d00b207340e381c9062632d46748a291659018607f81031729010e03e804300161d6c51f82fb00f2037414c80608207054c6344061838e072402180530eb6061c07d807d039a072c6ac8cf50fee01840a98c6281bb01f4021875b038e0724029818701fe03ec51f82fb094207340e5879d22b60f0c3fb80610272277c44580771106321c8e882db013e104c386808587ee) (ReplayFast.packedGroup 6 0x36205cc00b07fd02de005866a8167002c2eb40af8016182a056c00b091d02ae00586428143002c1be409d8016195a01bc00b006d023e0058166810f002c091408380160282040c00b02b901fe005808e808b002c0224079878e100c1cc4061801601b41d984d907e9010e27886be806b01b445b40318132269a016c069037224d2005c5810392071c0e6856f0afa00b4005803100c6027c1fb8083010e010c07f815909da1c543ea83dd0062018c0e681c9013e0fdc16d809d006a071c0218115005a021c041800b01fe1c543ea807f0e221e740c282fb0b6e08f467e87c91a41010e04381c9039a00c416d8063013a00d4041809f07ee002c01687150faa010c03f8313147e13b41ee8d5c8087018404080790106002c01680870e221e74030886d053212a417d87cd008501e60e481cd00620b6c031809d006a020c04f83f7038e0b14149807900860414276853f042a0622040c1c9039a00c416d8063013a00d4041800b005a021c388879d00c216dc1c4823d12c2071c0e5899b052e23d404040878392073401882db00c6027401a81c7071602aa030c1c9039a00c416d8063013a00d411e87c680630184038857700621604208406180c2020e23388950205020617d889d147d01e61cf856f0b021184134843b0b6e15f425f84a9005a00a400587150faa1c443ce81c70392072c03c8313035a01fc56d886d052e18b40868cfd09e2345a03fc00b00fd01e6005802d039a071c51f8a51114613b45ac8cc480c315dc0188581082201e4014803107ee07340e381c915f6018417d8a3f030a13b42878ae5010e02046e182ff1a7a110c11284eb072630a203ec41315c5018657d80790052002c01687110f3a01842e0807d1496020c6af8a871b7d020e57d874d0b8200b4014800b01cd01f657d802d0052002c38a87c10afa071c0e48577187a12a404084ed030e20d407d8413093e07f41d14061805a01e4014800b0e2a1f0438887870ec601f4030800b07060dec18a8b050b7a104c36f87751aa62c4c6ee406195f601e40148763006207340e381c9039628fc0c284ed15ca02043fc8c6900c2035c42b407d8ade0e7c2be8afb097e00a41c481cd038e0e0c1bd81cb0726013400883bb01f60af403e8c25062a13b44ac8081010e2b845ca407d95f600a458285bd08261b7c03e407980620fdc0e681c70392010c276818905f601e401080ab019e0334209824f010620941e14083839a071c1c5800b0396307c3fb8c6715ce318203cc0310b0215dc03c841080ff2f7c6ae4079838e072402184ed03121d8c01883f7001600b40e681cb0e221c2c3ce8735238a01e461288350b82104c03f87f7104a020c6318cc508e6035c112862e81070bec14c8297058a0a6c0e581cd0fee0e241c685a303e214fc5fb820880ff071c0e4804309da062417d856f039a16046ac8299058a0c941c5843e80f3002c01687110f0e071c0e4804309da062417d8763062601e44228d3680f32c14005802d0e221e740188763039a071c412842900f234cc5438d530b3e219a03cc00b005a1c443c38211185e002c01687110f0e30e41088255045a375a018c0790106010c01480af00622bec0408814806300c403c806f039a071c64d80ad186601fc1c58c82815b01e464d8083008600a41cf803100de03fc13480ad190502be0418043005201e4018806f038e07240c380ff01023272041c079006201bc0e381c909da06240c38a69062603fc45e8c9a80f300c40e681c7071601e2040c4a9001600b44ca808680f301e4005802d015602046628cd10106071c0e484ed031229a41898ccd09e233a2040c0ab00f2040c037800b005a07340e381c9039602041e985b70e221c1c3ce8727015a010c276818905f60c4c05784f11ae6345c6c88a870fee37b414c8c7f0b3e0b1406b8153080102be0e381c9008613b40c482fb00de01e41e98c33020607340e58d7b1abe2e543fb8a8718d2018414b8dbf01ae0a8c09f8dbb0432292a056c02d0206002c38a87c1082e1df2040c0ab001600b4040831314fa28fc6ca8d5d09da020e6168042810302ac081806f001600b40e381c90102010c2768189030e29a417d80fb1aee3574388879d052e0a645438767058a369c525821b0a7d02060558103001600b438a87e5010213b45348d951aba0e74254899881030e7c055856f0b0202042bf85c1082610fc04180878016357c25485ac810700b4081800b0eca07240e5874d09521664041829b183a2cbc68040838206002c0168ad9133502066ca84a9035901e6037800b005a071c0e48afb112a03fc46d818509da0bec021802908ce1c4438a838f0f3a1f5403c808100fe0a5c4fe876680ff03fc46d84ed008600a4005802d112a119c38a87d500fd0206021800b1aba01fe20b83de80f303fc46d84ed008600a444a8afb001600b46628ccd197203c438a87d507ba0ff466c403180f202e40188c8300fe28bc66a407f999202ac005802d0afa15bc66884bf01ee12a438a87d500fe04ac27688a080ff33040e48035199a046c05d9163010602044f64031817201e40168031193202cc03f8c9d01ee12a404384c7193501fe64c8c91188a02ac005802d0ade07340e381c90b02072c57d88950876326c643841701de01fc388871509da1e1c3ea818915760bec61c8211015a216c43a80af02ae)))) (q (q (ReplayFast.packedGroup 6 0x16d62d181ee8b5b141423245a58d8e10421d5c427083e06141d580ad0739166611086b30a6e249a2c0ceeb0b1a3ba22bec00f036115de12a89ef101a28c22b7c017133915964bf8145121915762b48571156d155e21685f68aab3e542c78f9a8a9b163481145479da2163476743e58a8e0f9483d45478b2a15162c68ff48a8315ac2bc84be8a6b0fdc3be4529803237da292c40300fd148e20e8ade8a4303dc55e451f81fe244228ec49117dd146e0148a608a2f13940f9873d068513ae19685a314821394275447d88fe11f425a848b00fd13d62038403084e02b42cf8b4500fd13ae39e804489b3162432644d78b0e193213fc59f04fd13561e3807e899b114422f80ce899712cc53644c588420fc2260c55f01962aaa25ec3bb135912de1dd8724895b019c170448f807e1216393875087b729b41ed8330837329b40dc833088f7126c0964475894e11a2237c2cf0ead11b637582d309b9119e2c3832688ab13b440944539c8a164c72442dd84da0b741b181f288970014001844785fe28820f6c5a104020b440f64445883a0e22221c5931cd511062c68e54887b1074403443b85aa0dd416042e587721ad4172443780ba12b2205c2c5133501ee03d80bc86e7167c25c847f08f60c861dc89690aa214a4390807e84eb09d4190837281730d6405c4167865a059a202c551089e01fa200c0f70e0d0ffe2ab808e87eb163c84341f9869e07e42489070853b0ef429e41f981da120482f81f920c600a425486db0fba1f948a192390f4a1e7c83d829d15be16742d090852112106c20e82cd15722d1c0a78aa305290a76014898f1caa2a841f241f9a0be12747d485a3053a0f2c0fc8e5487cb16447fb43938a7a39521a7d0870b1e41ea14ec3b503720eda0fcc015004200ac07681f905360a8c14f90871fee077c0fa907b069e0e4c29e872b0e4e45ec1f287070db611a416282cd20c6128484485a323a2187414e89690cf2157408c439387760ef41cc839320c50f9600a815300421d4c3ae916d22f604440a4829908d606440d782fb13010d3e0fc829b053e3fdc0ef81f5002a054c01080ed09020e6c1dd853d0e561c9c3ae8707069e422425582cd029907e658e905f166e03b41fa81f503f20ffc7fb829507ca0cac3cb84810736418c8a18bca87eb2cdc00a8b1d20be0fd40768401069e4224166837c88032fa43a8874f0e4e1f6c29e86db08d20eec5639062869f00ac58e8b3709020e6c1dd853d059e1edc14e880920c50a761cd839d08ae168450e840120d60a748c18407069e3d4a200c05d00b23d4c7708b6912be01fa1bec0ed052a0f943cb84810e4e0df21ffc2c5059a07c42d0908883f307e483d43f582a60084076870f001a266c3a982cf058a0b340899089090216840f881f506fb0e6c1dd853c853b395400f80a7000601547708b1d166e417c2048a7d053a0b1416690890b4207c40f981f502a603b4007839d073212041dd837d0a7a027c395819115e50a76770840902a603b40078d4712ce421c3929183077612041f2829b053e0a747fb81df03c20b8404e81f50a6641ec84285890a7a192c395872d0cf61d4c3ae917b0ffe16d4088814d029211ac30484a30a350f9614a879517d10f8e12e81ea87c3016c5d843dd81de07840ee829b03ea2fa44e7853c87b7155c1d543d98eea20cc54340df93de107441380de83d3077c02881250735061e0f48186878b168c0f843c385a20b4c08143b383c217741418342875b25a45f2807e87570e641cd844f03090e4e1988a6d089e02ea1c7c06f0442087c186830704b201121c6c493142d02061dc896901010e263ba84af0f7a0e445a3438381ee1dba1bec2850d85095e8db879304ad0dee1ba838104e10dc6163828106ea09c21b6c41900ba28da1b2c3670dd90d6e1ab80b886ab2aec02f916883830cbc022830f0491058e0e085270e7e058a1a8c4e30c821a32018c45b00610d3e22b83d100fe04a4016434b8c4a12dc23f434580e21f621a1c32d06b201121a0c5a30bfa07ca195c5a3064f07bc0f881df03ba061e1af8186827f01bc09f43178b822c1459e850f0626159218ac237008a0c3403942e5a30605f423242e18b72102404e42df88aa1b7216dc7ad150d0b0e27880f905fe18d423587df0f0620c45d782128527139c228807e84ff12ec1dc426988be0e6212dc45b0731094e37d827d0f55092e0c2839a848712d403f423f844e006c8cd8a9684573e5c1168eac84373f2c14f909e843303e414b421587020e1c160420d85e247d207ec0fd0926002a103c5a323a225a42a8807e83fb16fc2dd86ee839b0c1c58641cb8472096410e41c981e61e5c3ee8986838f460c3b9848117ad06f61028207008906e62ab8399089e023a0d9c2c511bd06c63108491001506b62de86fe833303e402e84170a75002e005847a832f0e741cd83f70b49047600780d08017002c08e418780162e3a0c2c00b1831060e005851c8303002c60d4073801601ca0bec00b09b1059e005840a82bb002c6094159801627a20abc00b06c905560058bd28283002c49f413f801611ba09bc00b080904d6005825a8267002c0cc412b80162d22094c00b16d5048e005817c8237002c4b941198016268a08ac00b0d09043600589f6820b002c3804103801608fa073c00b0d0d037600588e681b3002c17240bb8016) (ReplayFast.packedGroup 6 0xbfc3af81c91fea05345a780251e8519ae8028b2301da2f84820841b076a10ac21385cd09ea3d0c04183cb073a29a4721848102323fd400a84cf054640fa1dac561001e0ed413f80ad172201fa334c1c9029919862de86768cb70ff4116891c8c030f2425883b68bb3005472345778e822c922b1c05f00b63d5a2b0c3c916890bae17a82ea8abb07cc5808aeb0ab30de416a420986ee0822197c32f0311152e02a80190e1d149e25582cd029d066e209819a874f10641d344e389061162268cb6d11bd133e012805b070a1c3c4cd87e50ea62d3222cc93d0ea60b62158c2d10229083602f8b2682cb059410682b123aa0e6a0bfc5c1106a16bc0bf8120887b192c32784e3151510ee17e917504e9108e2d183ff925e0f2c20d83ff0769106e4a986b486a703e43c7425786a6095a161c05f058508fe02b823e880b00a45f643a981de133a1d3c05b0aed0da6013843c85bb167416e435b85ce10ea030c42b00c100b62b5802c869b01ac300432381ee2c62170c0f715e1037e02d80de85b303bc5f4427981ee2ae213bcaf90db109d607c829484b715740a0425980b627ba0e5c0650395094e1ab879a83ef166c21141bf84b213420dac59d0cb50666174835a828314ac20240e98ac20da2067c59f16d101de11b8140807b19d42ac86708073117c02380e8806303ec0184033801e034c067803904b62522018c0770fba48e40768023095200cc0d7814b02a6053c16287e500621c548a1898f007a06643078eb900ae3e9a0ccc5a11fbe0b345e0403d83321f7491c80ed004612a401981af0296054c8a1898f007a16747ed841d1e6100f63ee9143004612a44c787e501da00c438a8033247206bc0a5815300ee20241dd803c83332cfc3ee40eb8b2a3f1a054c5c10ee501de3ee923901da008c2548033035e052c0a9814f058a1f940188715228601dc1d3407d82f2119203bc7dd2286008c4c783bb0e4a01dc7ed913d1f8901de2ce865b0b8a0b843304033804612a43ee91430d5e00ca01cc00f099a24d2019c07d00721f748a180230952263c015800f073201dc2ce83a91fb644f420e8fc500663cc203bc39b090201f401c80230fca03b401887150fba450c254898f00ee1c9405482e10cc2196c075805d0a463f22075cf35227a3cba054c72500ea01f401c80230fca03b401887150fba450c254898f0056029c2d7819b0cd244f40754077873200ac007803d01a6033c22d8948807b0e6c24082e10cc2196c79880550a463af201cc0230fca03b401887150fba450c254898f0fb61d3c91c872708c2003c0a9814d02960b141a6879107760e6c1cc8199090204445f482d9064600e40f881f5007a03540548076807306fc8a18023131e1c9c007859d17f20ea405a854b036a204401c803d01aa01de03b80cf1d5100e601581f50072094c0f581f7129229fc46341f788b2116c463419980ea1f7491c8023095203b40a9814d058a052c3f280310e2a450c4c787db0e9e1c9c1cd83990e4a12041fb8be9053606642ce819b0cb607c40f981f5007a02a4335829f0b2a3d5c02f8f528333054c01880ed0fb61d3c0888be906461f7491c80230952053416c87e50e2a052c1a681bf0fbe1fc43939143073e003c336913d075202d420d81b503321ddc40887790ac6149c41687ab03ee00f406a827904ee033c2ec8f6c83ef1eac14d81f504a609d40fb81df0bb218e2336c29b2286008c4c787270cda00f40fa81df128e4452336c00f01aa02a40678f7a80fb1f748a1807c8cd717141368f6b02aa017c79c46699f56017c7e442e180b6017c02b82e11e5d1986795805d00aa3e8c3928eae8cb7003c19282650c5616ec0f78b0106b6088a0cdc00f04de034a0ccc7db0e9e1f7491c815302222fa40a6814b06460d340da876b033500ce06980cf0e4a100c4a440318fba450c01184a9131e48e401580ed002a004c0cc8661227a0ea44048413083a0eec019814b035e00c4075c00f0732196c06980cf04ba116c07587251f8900c63ee84a9247203b40119143033219844048033029606bc1dd83a9227a004c00b898f00561074209839f001e0e6c1cc8a6f122e196c06980cf050a116c01880eb03c21c9431c86638b2640a232dcf6b0e4a3aa2170c7251d35066600b80150fba450c01184a9131e2c8c07d87dd2286008c254898f002a004c3f2879f01da003c75c8bc1170e0b8432d8b351f8a3f7c0e18fe111be066416285c51e61198600a87dd2286008c254898f1745196e91c914300460e9c16680330299195e0a980ed0e4e48e429e88e1029919561fe805909e245aa321c20905d214fa2ebc5d7044e08a4755422f844e08bc7a9463d883a105c8794639a08a409420a90168c170a8c305462f8b2e4192316c05f1581185e259807e8c1b165474240e18542424c0708ffe8c170a7c826460982321922115c22b044e08a475d45fda12a12a485542a18bfa0a7c1508fbe8bfb2de47c745f58b2a417a2f8c4ed22ad0d661b383590d61058e2c88ea8806f0d9c01b41478b2243120a1c6f702c504ee0a38143027623da2f5c50700fd107e2a884fb083e01fa239c22d08e5177e23e85018a0201fa168c2d305a201122ebce9d045a3d122e6c3ff076d04961788124861f0c3c02245578ad616e42ab45cb806209a436e45b785ea47d2267c4af0042054c1de84cf14c1)) (q (ReplayFast.packedGroup 6 0x3fc0d18172891b13e424646b5a00a168c0a087f68877070c80642fd8956041e000880308760bf40838a9c884b109435a4837802a38ea1d0c3a109022b7a419c58f205119a63de91430eba19a2085c9a9021627fa416c7e3180520ae02f80591dbd20a62c6909a8f7f1efc8ad8535882a14d44144827803a005c71446b181d21ac2412c4a9103f03e436c481981ee12a436c481781e63eba396c72d101120562ca8fb49027164483e418f835e063a3bbc01b0eed20462c8877889e71064279480d9eb6163c7af48078b1a3ea23ffc59120d11fe63dd878304b11fde2cb90b28fe344541ea911e8fdb163c78047eb8b2243ba3edc59121311f5e2ca859721e91f4e2ca8e728f63165c3d847cd8b223cc23b5c5970ed51f262c88f6a8f8f164487547c5877601023e1c59121811ec62c890fc8edb004c549466d8eda40ba065c50f14fa2c1418b8313167a1dc4065809b031119ae0418724889f164433543178a1e0c4c59e87710cda0c5c1b386b286bb1644830433394fa2c1421380ad080e113c28785bd0b9a0edc1cd858702320d7419946a780b61a9a3cac79520811ade722858d1c8517262e49016883f1adc20f47ad9e8616347a247ab885237d400a8eac8f3716347cb47958b1a41223c9c58d202d15162a28ff68f23070c804478f8236162a3c6c58d200d1e2e2c7901a883f149420f47899d9200647c7477d8b22165478842938b220a4a3bcc595215d1dde2c88ee88eeb165c83f476f8b2241ba3b5c5911ef919ae2ca8f78898b1024262866a8ed3165c2ca90d880cf019c3b147678b22423a3b1c72508121dcc0418a4c839316443b1406780ce1c948c1877314b207223b1c59521991ade213850310690d76378837506ba1ada3b0c59521491d7e2c88f708be32f9c2f8851c8e8b03cc58142e993a6183c131806b05d2157416a83610e8a09320dfc1bf06491d6e24e8a6f073a0eec1fb8b148be312842f84759882a2bd424083a08087010c40782e08eaf12ac2bd475189e21fd21a4c7f509760d223a6cb8517ba1bca3a0c4bb0af51cfe17f85f980be1d0c4a08c38846716ec54c832504ca2f7411985f88e5f0b3407a872e8e670b34397c02513351b8e3e98baa8d3f10541d246098c3a162c4c486e30d3e18222a9c55305d91cb6552853c896b03dc6034009882a00220a0c4b5028106fe132859d084608cc2da81bf0c851ca615d8a6f23aa0c72391c7db0e9e0b6233ac5a1011f19d401e854105ca023a390cb9f0f790a4614886948e3b16841688045156614fa25dc4131599012615d8a6f00920c721dbc59f076e106c25d808e8db327fc4e7874689731e742844405859a03d4202447785460df20a0c47713fa18040a083b8896b12e425a84b109221b64356807e8e3703bc5dd43738c4a0dca38cc0f314051c360798b4089f7140c27d839b0bf70f3c2fd470987360fdc1dd87ee8e0b24ec1a4404d94d601320beca5b02fa43ac20b90ce82fb107420c90c081a706dc06940dd82fa0372320c64107351c061138a948dff07540eb844a8df70f3c0bf46f78b2242da353c255187119be0138ad28adb017c10942ed8cde0bb433c42c18582029619b80a4884315b405e417f884205fa345c399073a2a8427083d08c93159c2b4849e8a5715fc0418a68872f0f241cb4501873603fc2958457072a0f24280847885e7161c26b868b06fe0bcc35344d78b0e135c37b86488a5714ac298847883f707ec367833903c11bde19c86ce8deb085419ac335049111de248862108ed1bb614489088dd7036c30246e182b60e7236cc62116fe14dc4fe46cb9cea054c7e546bf8d7e01fa361c40d07311afe245895e88df2eec237853c8523207c3af8bba850f186c14382910b691abe39986b28d5b0f1c1cd46178976185a2fdc3cd00fd14962038524883f15fc20f8a68898b01b426245f78c4a03f22ebcf53003e3952259c0551dbd10a600c801b002638821d8ced50b1e3b3a1b2c3650bed0d1621483450d5a175c214859b0b7214ac2828079015a01fc2fb83b109660d961b286ed0bf60de451c45578aa6155a356c4291869175e2148b04845f175c74f822f1e711aa62c891008d4700a407787108d37003c0228ab102a909361af835706f20dd4126821c8d2707fc10080448cfb07fc10081550bc70adc02242578bc6095a2f6c61f0d92192a044c0d7003e0222149c59521f104364b68a6d23a22d9430e8a4b021a17b4168866f056e0a4c36584990c9d0f8e3dd87df18050a1602d8b82833f049c2ff40c180ba1c42040c0810cdd0146028804b01820a140cf4205840a0f8a119c2330cfa0ee2344c0f70a75048e03880ff02451a1e25382ca8d0b124c0cb445597ce14742508454829f12a40a7467f83ea093c2da434385de0d0a33dc099141d19b619e89e6897f01a406943eb8b8202a4210866a85cb136c25f42ad88262a7a0dec1bd03dd05ee20c825515ad043629f859f14f6474206dc00f0812460c392810d01b60abc1568721078e10ac213817b00fd0436086858507d60b92335c00f23061c943b981c994f213840bfc42f00fd046e59c8585023603b400790151646401425480290596071c76780190e2a015c02a8ff51e861684820817f0242104c17d83d882372ce42d18b23200a19ac25582cd123e40fc007811b207a03b433090430daa2d1c16d881f0f4a) (q (ReplayFast.packedGroup 6 0x127406b8f7c90a716445a846bb80c6103c5c6467f890212ea0dfc1bf0b22165488c452f8b0e1aea25dd1df073906fe33f860d10ae165c25d85910a5e1fc442b886d037e179616684ab052114be42b80f900ba179225dc8690cfe215c2c8859510d614bc7f08f3109762bfc7ed452f90a6314c1138f811efa13c417f849d143e14ba435cfd9075e314c7a841bf90d60ba40df8f7a90db420c1748f8090d3168c33f860d002e215c07c801f10d21cfc2c88fe1224a12740ce839d1e320fdc627486990ae03e4306867f002e16542d187050b2213c483d83af1fc1214e0ce8c531d511fc602f89f88cff19fc2c885970b2a1fc402e805f0b4641ec1748bbf1ef91fc630689f910ad08fe07c823f16de266a33fc60d0b22165c2ca8869075e41ec02f83db077616542cb8591002e215c07c819d18a61fc44298f7d01ae007c11f867f14211fc62d189831ef23c4436287f090d73d4457f907c90d3168c0208fdd177e3f6404b8fa68c1b108c2c8860c90cf03a4359470580ba007c371c7050fe912ee07c82ff09751b1612a801f047d12ee27886d50d8a12ec371486592aa40c2060c01f0181218e08c895e90c316fc5c0485f860e087242ed05d10b7163482f480390063d4242cd06f0b1a41c242bc0410ee30a4c336412f857604ba358cbc30fa107361898b3d0ee216fc4f381cd0d921ac242ac7870f3a1346268820c8e9b3b1474e8a8d1da5139e2c690e085db139c176874d0d1906360d4818c849b01ac131860f1602093416a48539e2a165c76748518f46213e81d8593207d0ba6174884f17010ba62d182e8909f1614035826313a6183c6028b0105aa29041b08c0d11360b7c066484da09a163c81e484b844a0f723a1c0150e85212688a858f2251171e2699054808308c402044f98b8e13e21face5d0b1a397a032c3f500ca41ea1fac58d07e913de12784f70a7d211e7bf87758b1a3e1a16dc6d505b5010628f80408e9b0ddc377419f833e1de2179c2eb23a501063a682f300822112179c77501fe0bca422c8450b1e164c8744845a1da163487a484398721e74268c24f09a11e8e2c687a28bcb00742f2483b8b2243c241bc8332045094607a82ff00b6009412847ab804a1a9e17f86a6841313941e2820914e111f623e801500323812361c3c70d8518863108015003237e2310ce2500263ac2248c4911c4a005c7c64491803a20da23ecebd002638c222dc7ab0852005c00e8df28893163c77142af837611241ba815682e705cc707801d1c1905ce00b80151e51050672e80131dd101363108491001703fc005404180820f2c1ff89f1055e161c2498489009a116c23e404185c601042d1814102e620ea420c8411c12006471a484180260054760483b9076210400c8e010b1e381a420ce2d0b1e38ca41dc013002a20ea41ece4b002a3e7241dcebf0b1e3ae241ccffb0b1e3fd2405ca191f0a163c7bc48038b1a3d4a3fbc58d217104be3bc812e8f8b03bc3d4cfb50b1a3eca3bcc1df18160782246c48d0caf1634459448d8cae42ba179c49102822f9c24682f28c03016474e437386e61de4802450186e64012269c5910b2a165c88b44b189a61ea21d3cf330da2386a12fc05900ba017c74f41bd808a097c0de42f389620bca121c22d074d010612180410a02168c0b981410b1e03bc7dc45018486010407781731f65090e07a804082e7168c30083ff07b6124c59d83c702e6090c280404180821d362d186270e9902c63f983fd018e02c44a8474d8c0206e41e3847c80cb164c83f40418eea010403285a302821cce2c6858f1f09019602085a302823df42c98f788083009402e85a3001a0b3c03280410282163432bc58f21750dce2c78591201501062d1837306560ffc0dc81f51cba0eec02080d705c63ba2032c5a300ca050416487330b1a195a399c58d0b461cfc1fa46578b1e44c22e3c58f0b223fea032c5a306e6050439980650467164c89240658e66017400682cf0e2a1f5406085a30e7e171c0328aa10cad019611980648b8f202c20c84f30fe61d3436a85c68e9b0b8c78b40658b460cac1ff81b903ea080474383bb0072010406b8f1300ca08f48d780110076078232bc6571ca60cac0dc80d703ea1f12399c5a31542017400682cf0e2a1f5488d8e850e7e0cac0dc907b03ea0eec01c82330082445406b84f31e220fdc11e8b328caf0b8c76f45998f3a1e1c2cc45e5853e1cca2efc2ff02f5171e2e385e48b330bfc46641338b1204ca2b0c191022108ce2d18232852303bc14845498b3e2dc20b9c57102e50bf607b82fc820f03dc0834333868a0cca237c0ef08dd14ae295839884af152412b452781ee149a1dac59f076911b62d0846c8a6f100c1ce41fb8a6e07ea289c5a30e9901260248be28643168c19043438b3e15820cfc337033d0a0e1418342875b03ec1d645098042195a25cc5bf0b3111b61bb846c88fb03fc23e43738a120dcc07680f50a2641721b9c5a302820dcc3fb900486e7168c0a080ff06e6144c2ef84b88eeb03fc1b945df804a3d4225ccf511fea420483f80c1097113e63ba8ff488fb177c27c847c8d6b093c8b684d08a131ad428485a320863d0c17f802501ea17e2380c02516c5142635a80ff06e6168c180814101ea14240128f7f1f023aa416687008a13017c07a87110e7e1e7489385092249123607f848c82e7) (ReplayFast.packedGroup 6 0x40447f890011e7e40b421186a7003e38fa126c66d03a2093421186eb0cda09e4096854505ca163418642e59e8a0b94722430d9e86390c172c01f0d4d09e67fe8f4b1f3e393476c8255003e1474825424d9ffe407c7f787ab1e7901862c28060838f071c402421f8d6a1c3a0e3c1d1038e16245a185c8838f062c33681d1047e071c375842f23061c947ff90131fde405c24082e505fe09e480e85a1179e1bbc33c82c511be1e743f1846b09da11944a981191419071e2e4842b00f2108c2d191d1005a0ed45f840cb838e3932035c26300d6032c25841d1801203fc0d888508243017430040cb82420c340358263043e0e1c144845d03d501ee390913c80130744096800900f6032c18b85bf07121b7c126438980f60c5c007802907c612a44c687cf0ffa0fdc402841507ae13b41898b3d049e17a436984b90c3e2ff218bc771100a148411f40cb8196002210bc4fb080e0f3c19140cb80f6032c2e0821714961e8a10bc0cb00f617043c7861d109d032e10b807b019614ac2048316842f085c1c49037207211147a043898f5a1e5420e8ae3095200a407682cd071219a45cc421780f60fac2e0800f04c6048410b8177019900263b883d901ea002403d83e917aa201401485210b8e01747a5443780263b2a1f4c07b0b820f9e525885087b317cc03d42f980b2004c3fa418f80aa198a004c07b103e00240c7824d8d1e03d4014820b206e408416684af082a1f2c1f382f907b21eec3de82fb0f9e45b41c882950cbe18c418c86d30dae40d430f8bfd09da10dc3d3418f81ea00a40c7902b0b8e01641808ed6831f063c2f9824c831f0f6417d806f031d093620a841d1e7d063e07a8abf031e2c1a004c00920720fa481b40098012415c290902a801320cc004824d0b0a048417d82db07b21054816483381ea00a420e8389205a01742e3424da28e093240fc27b00f5203e127822517e91ed631a81978902065a3acc4a7103d00260048f3e8e8f039471f42db895e0b6a389c0f701ea400a362c2ff05b519b62d6900301e63e3203dc07b03a1010e25480f709e2010a31cc45506e501ee03d812c8afb1f043ea881a801300247a5455580be171a165c4a70eb101ee03d82cb0aaa03fc014857c8be31c543e087d50a6915f641c8ff10be20c0431c45558afa0b2c02f80ff005217c407f805f0cda155418080f10d8a1c2620a84948d8b00641d8466d89261c241ce457d859601ec81180ff0afa00420d9c1b303e515f62be88328cc7004c41f463980b23b122e3c4a90eb1125602f8355101e27821f4d02107ab10541c443a180ae3b2a165c3e505962194165807b0e8e198c02f8383882a0e82165c66d059601ec1cf8383204a18e402f83a189520e821c1c3830b420f521c1c54d00be1ed412781f3058a00a420a875b0b1a3e54254810707050f562a683d507d110a61fe842906a90b2e03d85c30ee212542e38713059512565258771047e0b2c43483e98b1a4102165c5212049071e00a8f9e80f701ec0e8411b80ae1e34009919a80f704b41f288510236142c818807b0a323b4203dd03101ea40ec02b83e9209616f45259049094e030c72281c71f2e127453784fb073a0eec1e784070596000457787bb238a1e0c1918f45083a095403d8258864701b40bf8b9c859729bc1dd8322838f015c25380c31c8a19842de82cb001e071c52c8f45091e13ec362448f892a126408c817f0a062e72061c01301850fa681888692092292c2478f97093a0e741f4895c891f40c4014848e90d30bfc25382da823721441f2812d0a16046c8c1872509020eec5878770823721a4330858d02362442434c58d0ee23b3c8218057045a0bfc306821090a70bfc3c6c05716251b6625386d88e8f411c2c7903a8e27164c50946fb8902460a362c39d07362e7420386fa83a3074481e45ad81e203e47c9451d80ae0064362450b81fe142c28e448f8952123a217c42f0b591b168cd80c68cdf107433745e7883a179a0e3c0270b1a071a165c6191e8a009c165460d8f060f8a2d8c68d09ba15a4554423f847e410a28cc72523060eec389448f80ae0b621edd18908e90b2e02a84a705b1071e25380f3038e0b2c76880550a310b6607980190db108fe2c6904a83a31634822412d8f1a4012061c023077a1d1a003c0c300be016402e800700a6000c0df84230b3e0d0c3068591025a033c212807f03a20a7c11f860f13a6165416281f51e220df4180423f9dbe103c0d38153076e0e7404f83bb0902035424782d883a325747d38eb904c6274c20781a715d60a24051412d92ba06fc211859f06860bcc42b8f511e623aa414f815308362dec35d8f8100fe13c413f855112ca1cf45d340c3837e108c1a188570c1a04b40618aff16ca07dc03f813f0d76074400b85910b2a3c447ec907b053e08fa061c12d0c1a06fc42b85b10042167c2128343019e01fc034801701f21b8c38884ed09e21e742c8859507b641ec7ec829f1336086411f82c505f63c440f9840f034e027c06181888b63108c0e880170b3e03e437187110e2a1c2c27887870faa47142c8859507b641ec7bc9115083213cc362825904aa0fdc7888225164a035419f43db8b62446a096cc530c1a06fc211859f06860bcc42b83af033a03ec09681d1803e214a096c01701f216442cb859507b63c4483d83bb047e0a6c0e8812d1422))))) (q (q (q (ReplayFast.packedGroup 6 0x53c37b87db00be13c4254868903360a5a0a7c5c5058a057c2e282c501da237c3cb9239228600a40a78ae3033706bc0cd415f81da20ec02f815f04af16445d2415f803a0a7c014899a81c3034412b835d04ae057c03580d1031603ec3b382ff0f86017c278863304e60a7c0708bc50b86292a139c219159e1e74240915b0975095e12b815f00d603443ff85211025095e0af806b01a2062c12b84a900521f6c02f84f10a421d145d04257831601ac07d82ff029a03ac122c29f04321e5c3ce91431059057e06883e901a20f6403580d1031600a4076883b00be171c1db410780ae12e2068c06b031603b406285c5058a041c0688fff1fde4044278811e81a3062c03580c50b8a0b1408385c5058a09bc07680d11fe204de2788297035e066c55f40d181f6057c07680a7026e03420afd001029b017c021413781da003c46f8797247212a4014814f06de05340d78f9102a61d1c06640d181a2400476384b107fa401a068c15f05fe237c3d987b90f3a1e64068827322b61f8c41884f107be1a741438256820f403c8168ffd203e017c5cc84a90052041c41240c5887e062a035c06b086101f6392918309c2102400780fb085e01f4604849f0146027c2b984fd051604dc12280c5065d10c60c584d5086214643b4807d885e1c948c184e1001e126408c817f00fa133226ac4d507c90d5602b82ff06aa28543c344d588621df40e484bf80ae12fa218c18b087e00d61378035086205e4608443f81f610fa25fc01b097300a440c40098012404a08dc2ff023512c607b900f1fda40042548aa685bf07cc557836105bd117625586c485bf01a425f80cd05be07ba222cfd10b1a3f4a21fc009015110a62ca8591223505d6077802102a605d220dc7e12149089e7e78e291d6a0bfc02b822712550fae14f82ff043245b43e98591176a24f21f4c59121a9047e02f82ff11be1e743cc915b22c6047c80b43d98b22420a1e5c0f501de3ec21dbc59122410e8607288a6872f19b439f900286db1674137855c86ab015c3d7434da1020be62c69088815302a480c42e9982a1c6a172c29f04e90b262b98579093d0b0e4cb84be85430adc3274297805212a45f9428781ee2b2212dc5db0151093600a8928848f456c279415f80be0e82030c42b00c21bac01940cb8c0a1e22054c1d10152010480a80410f2502a606580a8825719dc1b940a982be04ac05481738b7e168c33b885082bf0f940af818d0cda05cc707818f951a39120b9c18f002a05cc5468f96831f017c3d684190182095400f8787031e1c1c1aa8259232e0fdc1128b2501aa091c19f874c848f007c12a818f067e3b420c6c12b0152168c402866110a1057e054812b10c204b60af812c82df0a8c22c415f8d6e15140af816f0315057e054812b049a063442b866d0042005402f85a3084a1c3c3a9815f02a627e4123858d20922144067811907ad091e82080cf07ae120408c8ae9207d057e02f80150e0e1c9c38887870692168c2128287048e054c4fc825b0b1a41244288343076e033c08c815f077614f428485a908c626ca0c6d147015219b40958857049a091c0109147002a017c2d1842500d20d2438884ed050e1e1c0a989f904b6163482488510c460d0c06786df023201fc363864f114a0af4196818c84b73b3c81d9041018e08b421483430bc2057c49c424d8b4606b481285a3035a153211cc2631679072e2418ae8838f015c4fc415983621e2a084c24f023902a60e880a901fe042416480411e7a407c7ff8f8f01e23fbc17f83e10f0a45b414b81b10541042611880a881a33fc4765822d204902a605480cb884604aa054c0a90256034442b80cb09e2116c00181c700de19b42d18159083600440b98613083218d429d848109420e7450e91d104b6057c0b780150212390c7228603137d05be3cd8b2281a302a409581c70cda034442b866d047e13c40ac816f06da383a0b7c85709e224a43d641598602168c13182e915d60f5c1db81cb04720e540b740d1847e1adc42b84f101a20484380834881a3168c42b806f04c6274c21286dd01a2104c278802105f2151a095c1d10b9102b600f818e8153093405481c7100a168c03c80ab084e02b427e812b00fe05641cb40ad884e01e453480ad0b990a961278413031d09360e3806b100902a60e89011038e074480f8e3d20263e3c336806b1e7a2004126850501520a9476440a98152254c21f42a583a23cf4400824d09da17042a5917b054a11ac38684812036292c29b901d087e1a642bf83f7202e174c48e424d94d220d41fb840908263b2402a891d101e198a035c5c1069a019c03541c783a2071c1e582e50922032c22d824d10ae13c41e782ff058618cc240883d07ae05ec0b943d7873628744af80cf09a90f3e7c580151c710f2e33684231f1e3ffc80f90131fde13c417f82c30902120c80d839d07ee18cc8b186b120390e2671c87051e710c5e278870485cb0b942d181c70cda0c5c7f69003201e38ec02f84f100421b8a18bc3e5038e0b94336823f0b460bfc2fc80210d6d0b960e3866d03a23e3c7ff8fef03a2404c80f82c30906406c17f84f10902017c71e8021127a14bc39f41c783a2071c172830c80c30f2c1ff89f100f20182186d0111f22108c00a8e3e85cb0b9421185c885cb116c375824d9f1e005471e41c78cda07440e3824d04f3) (ReplayFast.packedGroup 6 0x1c3e4419b90ae04ac2118333037e066a104c79d0f0e13dc2b641bf8b46260c42880070b46260c3eb419b81f203ac0c7819b037e409c82283010cb63b4a0dfc5a30cee016c105825b04aa12745378173073a1ab416287b905f60c044a285a50d9a2fac33286b2833703ac0c780f9109a0c0412a8837083202b41d8418f9c8e063c71f4177800e1f4a0b9c5a3041214fa098c58d212104ae0b9813102e60f942d185bf025505ce0cd81bf02e63fbc0da817682e705cc1f2423984b6176410c41bf837e0f92118c00f0ee6102433583f2837f06fc0e442278b1a3d8a0dfcbd5037e168c5df87d700f202ac20f83c90b99066e0cd83e502e60ebc25280a8843710dc71f421984b63e620cdc3e50b7e066c2d1867709a507667b881d38b1a3dca0e6c58d1fc906b62c690c283371da42df86770b3a292c30f830103990636831858d20c1053e01280211c29051e825873f1fed04c63b38ffe825b074480c40d18462002201ac0350c310026004877080d71644742400980d6002443080d1102201ac004886101a2168c0d680eb800e2072068c0d100122bfc0a3900881cb3fb40a7900081a300242d1842515fe01ac0d684230316039406880cf06860f5c03f81810902126412d8f990c16409c7fc8e4700be1162072c0090316039412e826b049e03e42d1842315fe109406880cf06860bcc03f80eb030a0e7429c81310e7a011415c885081d7096c7cc90451ff2391c76980210a390346004842300122bfc03585a3035a0342072c06b0012168c0d6842315fe16d429f82c501ca003c321828f019a06bc07d812d1f32409c7fc8e4700be05d2072c0090b46108c8a382df001216d403585a3035a108c32183810a7e10948a386dd150210d45808aff068604a417980e5057e11ec12d8f99204e41347fc8e470c16017c27140e58686188c33b81190d8e1b343278667075a0af2004c06b04720022023c851130a0742004c04700120394035859d13061ec2072c06b0b3a260c43240098012011e035818d008e03862ce898306e5011e0c5806b031a16744c180e1008e18bc7f740478b3a260c0e185c5058a011c80d8b5717f6247a070c06b0b3a260c27c806b01d6011e37985c5058a070c2ce8983006a09bc076800f01f6038455782c3019a0dd4188841306da0394023839b090217fc0c484ed08d61f7c3f287cf0f3e2eac13a89d1043503ae03581c30b3a260c1b6859d0b8a0b141378b01006a1bcc076800f01f603845338aaf058603341ba841301ca011c1cd84810bfe0624276846b0fba1f7c3d287cf175603aa0c6c3e5031610fc0e4818d031610fc076859501f6066c00e84b900be20720cdc0291f8e15547f1418d831606340e4843e831b01ac21f85bd098a16542c884bf1e2105de80c825b02022d5a0afc4150fe5053e8038b612019051e034813792ba096a075d02b204640a4253865881c31674137899680fb140c191406b80d6215c035807d08e200261498008818b03b42f8407d80d6215c03580c50ec204dc0c5806b01f6031403e80e10ede051c2ce80eb0b222caa09bc07d018a062c07d806b01da04dc82d8fb1211a425c853801d082a00a424a4137831601ac07d80c500fa03840a381370ede16840758822826f051c09b907320ce0f5483b413785fe164487d82db21fd03ae17f80ed00521bfc2fc40e181da432c83c8fd721ce42b400e829f00be00a438587070f9e450c29a910f0816171203ec0c5031603ec035807d028e1aa43b0876f0b2a3f4c783801d06a903160c580fb00d603b48098f93207200248018ff304de16742e2803505fe00a41628b2905320e5c02f879d002a00643d9915b1c823b341129167055a1dfa042c17907dd01ae03585a30316003c211808504c6274c575828f05120e2c0bb821c810b03140c5806b0846038404284f1000e03ec24880eb00be17d2075c0ed069216440108e5c810b0384062818b00d6021457f80eb01f602143ed80850ffe0d0c2d18425019e01fc042842301da04dc7e282270b1e0f5c24c8fca826f0bfc41383430b461094067807f01da0a7c1f5821907ae1e7424084990eaa165c365811281d7108c07d87c701d63e8c8368e4f0bca4162075c7db08ba1faa070c0c5031601ac0428aff084603b4629812d204e3fe47cc8e4709e2017c01080150691034606880fb025a40247fc904f1f321fc472340d1a04e03ec0c640c5831601ac0428aff018a20ec00386f6818b03ec12d9050810b168c212842b17b2018419883b509b628d2035c0c501c21d9c07080c501a2062c1f4806b09e202142ca8bc680d70314070806b0f85038606280d108e201ac0c580e10dee1f6c29087f721610386075813709e211c407d80850a4216447ed4085801e0a7c07082fb02ee086456785af0f3a1204209915b010a0e72070c29f003a098c070413784ae00a425480ed001e0a7c09b82fb02ee08642d787970f3a104c8a187e3097a0e8a09bc0290952098c23882230b0a183c16285950cd244f489640eb81f603ac131800f003a0a7c12282fb01c3088c10e8585044a183c4e982c503ea0b943bd81d8818b034423880c481a3034409b835d00d604dc07080d103161f0c3b3805f0b8a0b1407683e905fe13c43d981d304e504de07080d100d6053c0c583d90b8a0b143ff80ed026d053e07080d100d6062c2e282c501da)) (q (ReplayFast.packedGroup 6 0x47c42840438002011c055801b000e0f9402d871301961dc411f80430d49032e811902f2086105c06540ab800e00040e88113000e00040e885b907ce0004023800703a202ac2dc82dd039203d4013859d155e093c038863b07ca016c09e812d0ee104f676b90490a3a3e72096c1d10b721d6434387170426083c17f822b00323b62023c0070002011a089c06310a1007620b80270039032e254853a803b129c0cb8af48037001c000812d03a1000600080cb003a006c0ce87cc8003044c0ce80cb003a000440a411380021ddc06540018226032c003801d0006000440e84170b2a1644269875b1fb1006e00d80ca8227044c065801b031e0f940eb81d5089610a200dc01b0ef9044e0658a7d003610243be40e581ee0f2a065c81101ca032c07f81b10ed503960038113019603fc0d880e48227032c40e850b09a5032e2278007027a04fc20b805d004e032c078859102261ec209fc05d004e03e4058413d889e001c09e82930a32207209ec293000e12e402a877c826f009c36c412d80de066200bc7c10fca005a090c817212d047e07f845482271d6c7e840cb804e032a087c0551db503962c8859701ca1a147ee40e5882e017401380ff01e20a7c38787f5098e266c3a984ed094211e4240813d0225032e02e80b18e0e1c2c8a187cf103502a602e84170ea1019e013841d04aa15dc12c40638b3a16e4339401795de273c23a400d8b0a019a003c0e5000e00347ff901f1e7a02c400b8fef015203ec0658063000a4054090859d01f6244480882ff09e2047c16281f3147a093c136820d037a1e0c0d0892080c70394003800d1e7a005c80f8fef1ffe03d403140cb81f62444808901f1ffe3fbc17f812d04aa05ec20c84f115ee06fc80940a9800e0394006901f1ffe005c7f782ff1e7a016c7c780a901e2167409b878901960b8c808901309e2047c13982c5021e07cc0b4824f05ad04de7ff901f1fde3e3c0788063804a018a090c1592025032e3c480a9019616e411840b1801a001c71e80b1002600547648b57060103063c6873908e502c60728007001a3ffc80f8f3d1c7a200400b8fef01ea018e17f805b0d4e30e4387812d049e45b42ce81b2802f001c006806f03320ebc054400d800e003402080172002400c072900f09e2108c71d85a31e76018c07b870480c738ec2488013033a3b1a00bc007001a0d148048071026d0036211800d000e03942d180170162215c07c819d00c604840cc80c11e723cfc17f805f0411030642b80f90b46030402e84f1028e1e1c3ce84d11c720f3c38240c190ae03e471f830d1fe2007c02d80c08243096c11c8173204d02c6375800c802f001c072823e801b108c003800d002e0d1442b80f9027e087c09080b10006086c009814710aa3b12058c01f01f2168c18b8ecb04323fc200bc0f5001a005c00380e50b4602c431d8857043e04841118ed3204e004c18b41219e72048479f4209828e0822111c2230436004c27885df1d89088e5d48278843f38fc71c81218242051c42a421980aa030617f821f187102c61d78016801b005c020800701ca168c7a590391db2393407c80550026007c38a8711001a1f543c38731018241441a280b12059030602a8041207203e4009801f0e221e1c1d78ffd04aa031c82540178846010400385ad04b603942d1845b002e215c0908173018213c409f81470f0e1e742688388828f13c48ad87e30e820f7a060c0e5000e168c020825b0b5a116c00b885702e604847a58ed91c9a007c0608715001a1e1c3ea8731016304fc7fe80b1028d05ce8288f47062e391a00bc45b0082001c2d680e5002e0d148168f3f1d9638fc02a801f0e221e7409f8ff105fe237c5b78c38802f01042d6825b20a2409c7a382191c8e3b4c00f80170a963fe48b6817311bd07262dc8762837f124c50f419b8cfe05a20ccc5bb04ca2644192862b0332088a0c7c5c10ec5001e00381c882ef13a41e840ab836a09ea035c58d21b9001e0038810802f007c2d180aa800f01ac00b800702ed058e02f8bb8800f001c3e480410ebe058c0c74173858a05ca0b1c0570dd6058a0c7c0f9068a0bfc105842302e60b143d986eb045d05de00b80e50b223e0200bc18f0082001c411806b01ca063c0cd82ff00b603e40bb8017003e15bc4214177831e108c0bb419b800e20ea0c7c06b01ca063c2148423068a06fc1058173058a066a0dfc0ed1221066e17f805b05321ecc3ce82290ade3a3a0c7c3450416168c21482ff07c21e148b6818f07fe05ca0c7c041058a237c07c829280d701ac22741759c32163470d40eb803e01540c7406b81d6010414985a30b2a0ffc07c85a30dd601ac00f859107ca3c44055c0a1054a02aa095c3ab015503960cd8175200e066c0ba812b04163ffc19990010082400c79d80e5151a1e420cdc81102eb05d42e481750391063e06b8a1082eb04ac0cd8333084605d442b818f1e7e383c02f80fb04b63ca47a389f903863d220c7c333037d05d6095819b0666091442b805b084603b42d1820b04ae246c0c78173003e0b1440280fb04720864388800d0e0a054c368817504121d3c2768463035e0bec2b0818884af215c02d842301da03ec13781c308a60a1c2c78f95002a0a8c12b4287a0a627e47cd426f84b603b45cb8239209a182c12bc483099d091619980ea8337066c19987ad037f) (q (ReplayFast.packedGroup 6 0xadc2f641358af21a0c26d8608813b2a8409f8a6f09d20bca01dc32b0076290418386928077108c195809d01ba08042d181b50076159c0bd870323a20abc0c481a9032900ee06e832b040206e41e383c900fe04640c4803b047608f40ca403b801e078410e803b1802098418741198abe156c8e840dd83720f1c1e4861501b902761008237001e098c04e8693026a033411e85ca813b08ec42f40638b72027452a859d130a0adc0fd80630ca210b408c40858b9e0562006c009001a02120accadd04060afa03ec0af04760c52036c5bd02b20704007809d080e1e8456e83ef00da1bd403e81be80db003c2de809d009201b4194409f84760ac2042c00f08121c94345809f08a205c4232402d92c62f3c007861d124a01142c182b703c20ed40c186c10d0612640bf802d006614940424079801e01e40dc816909ea02ec213839d013a04642c482ed0ae90bbe3d0820305de0e8220ec20316350a06349804503ba0a040f5440180422a6c29e43b9881221121aac00903ea080c740801500421c1c393853d07760ef40dc90c885fb008400a893d08020bf41d842f781ea146c25782f6866301040168bf107710aee31185a105a60aea156c3550661005e00b88408243425c09086210559102e00f80130ba1100e1ba836102ad0336034826b01990fd617880e887e70134246432980022b74101892506510fc65e7830e84d3054c579893c813f1034134809e85e318542f54111832226ec3f481108533095414c42ef85e20bbc57e43ef827a000410187a115ba2a8413b8371066a16842ac81ea85d70bac17991d509950aae15588a914d9081e1db86b281bb037410343eb8d0619e44f2818887d33aa402b8f5087cf3ddc7538f5907b23d3a1f0ce1f0a7a3cda1efc4af059a0ba21edc2cd0ff50f6602b801300420a3a1ebc3bd0e590f560118174879f1a2c00042f585e20bd40ef43cb85361012187c9250cfa096a184c203179a077c09e82e704c607aa0e0c237015e0c240e0807286132f5410084670d01039e0738309061d0ca633d88a682c3229c39d816106510ece55080088327064c1d981dc876f249c50481e08337017c07c819a825b05cc09643b5972607821d8c05b16bd0ebe02f805b1ed10eb67e6814d1fd50eae73b814d1d310b0e02f82c2874743ec2c69102872f0d7c559438b9ce20e262c68e72870300541fa437380be111a1b6ce7b0b1a39e21b2c58d21810d7674581c31d0d0d5600a80191bf50a5e14b8e23002a14a21a5c58d1fcd0d262c690d285771b9426e41b7857606dc71541618af2058219bc95308710cc671380131d650cbe10c810704250c963418ac48647015c78241b7857600646ff40cd836e033218ec1cd1fb2164c7ee41cd8b1e073218bc30d1d12164c742430d8b1e163474842fd8ea61c9c42542e589061c8c584418f8032063a171c1e10dda077a16fc779066e065216dc6150a210b5e32486e08587015c778427384e60d2a10bc0151c01063e00a8dfc80db19842de806d14b202740c7821683633b7c07f81b10891085e10b839a857f05b4453401b8036431215ece2d0b1a38ba15dc01500263ada15cc01500263b0a156d08b0db24282152cf270b263c8210cca2704310a7e754858d1d550a6620c80ac81d31ae40748188852f00540098eae852707ec308428f85fe0a1e14386aa851703e44c5428791721b9a13dc4af05d103c60788fa101e6416a078c0f901e23e9213cc1dd0b0605b4025422f80be08ba139c5690a9e154a137c9e1083a443a132c2b5048207820d6c1ad2181097e2118e5884b7040c0ee42578b1a43120b1c4150c59043e0b1810e849703e42354245a39a3bba11fc4971439088e11185930b1a448a11cc5931df5075651281d48427294c109407d8ad201f2119ce7f0b1e39e2118c05f00ae3bfa117c0571e0508ae2c68e7a8453163c72b4223a25e163c88c41a18342074210fc58f21b107de1a18b6503ee01fa067c0cf0b3e0d0c212807e843743ec2c7910a833713c42cc915b0fc6066a10ccf1d0b1e3c42109d0d90b1e43320e2c4090389082602f805b1ed9043e12f810f1e99075e854858f2145075687c858f22090746898858f223507262c9858d22390716254898c820f004c08341bf837e0e641ce849b0bf506fe20384030bf6092a0dec6830d1906ce009865483431634119418f80da123a054c029015103ae00980ea82f715cc35d4173859a0bf20b4c0790769058e02d8162829f00a40a74159898a08c20a3c069104104fe15d831c827b1af400040d181a20002004c009000104b60148824821b166c086411f838a22c2089c0f50cd103861ed8aee81973a4c2c68e8a8157016c40c40638b721f641f8855708060d92023c05b0965010e07b8756803716348634007a1fe16348834001803600040218f3b000e011c80080ff0c71011e00080430036001c0e880630a01006e00080431e76006c7f6805b2006001c0559001082e011c00280cb0f6a403a065c0070002010c79d80ab2002011c002900303a2007421d4047a006032c8078713008d02ae05580430002001c0e885b90ec63b1c00c863b1f1902ae021800100363fb4801800703a216e479d802701560e1400b900d14960dca065c0e103a102ae31d866c8087010c00087ac815312bc4178a86808f009c0544043800202ac0218007100a) (ReplayFast.packedGroup 6 0x1c03183d71cbd03a62c6885d00f203a4246800708c2002449281111cbe2a841018add038207a42ce82251eba0eec06f90b881d3001c2308009006203a42c786db090212344928c1701ff0e7c015839b073a115c1e88571000e1184004892500c6135c1eb81f5064d03a600384a9006200ac1cf84610986002407690bd0b1e11d4240839b073a115c0bb848d124a2614031830507ae054c2d489b680f3216c07f800708c2002409885a3180a0cac06e820102360404414833301b60d1403c80e905be03340c48119080606ea08dc00708c2002419582010b1e1634031c063217503fe098805f000e11840048c050b1a397c0dc83bb000e1184004832b040207d40768401091a018e0888fb48083080c2ea401b80820134109400781fe046c004801b088a001c20d401b80c6006a08dc00923d20754088c0490e51027e3d08125161500f62d0800f033208dc5ea809f03ba07842ee811106ea0adc196821d0442078c2c484dd0b6200f40fe4111846e1684158410f868a29dc03c40818c2e0202086c49b056a0aa2031c06301760752074c32b03fe0b8c0b384ea8177002419581ff040206e41e380dd180a168c2d9809d0c3602140b480e90b8607dc5b28513021a05ec05d82af05be0d040c9818881d3168c468807880c7168c00480ed00c643fc19581d5013a3f54042835520ee043c02b80db1e19018e0ea80090b46027460281b907760cac0fa808500c6037407480c5088903a60048c0506d9031616680ed0042054c00a853d06fa1cac14d87530eba45b40f08149150e04440d7894280c703b472d8fb120b6018c20040858656080403e803a80c7017c02b909701b62c4201bc95b031100b61dd8400800f018c0168037000e1684550808503c2077c0ff809f018a093c0f982c507860a8c2e185b2813f168404f40858b422a8401b839f0e7a01ec04281f3049e03141c781150b120adc1928674818b03a400a830710b200a4076805f051e031488740e9805239f47418e6f1ca2083402f87bf0f0d02162d0807b03ba07fc0fa829b15420b1416882b706fa08ca03dc1db03e2061c0f7400780c600b401b802901da001c3d08add047a0a6c1128085095e10141ed8059877605445854007873e130c031802d006e03b4007807b058a001c0ee81df044a0a6c173816505aa0fb41b18059010b444c872837320ed01660148058800f0b141cf84c30052040410085b705aa0d8c0038059895e01642578153075226f487d86d5220101ee1cf84c3006e040404285b700f502161cf84c303be059403dc00700520b34257897502a6016673e8e8300f639ba01bc10100b22e2401b80e9040616dc04285a117f2079c08784af12ea054c08d408581d2080c02c81d5061e0e7c0b182d30109058e0ea892500b20c3c201861f0b1603a410181f5006e04041888b890052305c08781630536078432586a1031226ec1cc83bb04f6046a0b1c37d0237098c1c5410f81da41dc87f90e500be0d52074c05903aa0c3c0ee81df01d207c41af81ee81d30a6c188861f01da16142d080e903d60d8c1b082a70d721b1c32384ed0a0e0e741cd8267077617ec202910d21ca3dd41268e8081d316842c2829b0c3e093c13583590c8e0e6c1dd840521fe443488383691ee900de02c81d5061e0c4430f892517120b1416680e903ba077c0f881eb044a00dc2c285a1049e1ae483b910d21ca13b40b140e9873e03a42d0800681d3080c07681f304d6021483b90ff075e0d52042c1f306ce0c4430f892501d20e5c33c81710d06150435983d10c810166080800f00b20a245ea80e70b7e0c4c39e8377124a161c16b86f10a59016608082bf010a06dc087805904620e8c01480c5060d043e01480ed1dfe3c243848edc80b300a4833907300b20312019c50702f20cdc01940e98b42139404381f308061b941f58396805b018c1cf8101001a0754492807d05be00b42de861f0a1e292c07482e306160c441298280805b018c087839f001a04040ea892500fa021401480ed005a440487c8f05023639e2016c39f001a04040ea892500fa0214115810f02020e7c00681d5124a01f404281b7005203b41de83df04de0b740168f0d07b2444a137c02901da016c147826e85bb03b41f3410f83aa249403e885880c7075416e82c50b3a04044b681b5154224942e281f3049e09b41878045036e0adc0f0822500c6043c3518787041e41bc2c68b1c80c7249400788d1182e018a16ec1d5001e25b449282f3060e23442dc8c1705ba018c022430789ce2caa179c1d505e616745508985005203b4183858d22121d0c73d430781da44043a18e7885e706d442c42a38052040417981b70546163c3a5832320dd0bce076911120ea39fc1ec8f0a85df3c847c480eb1d290bb678d8e8f01d63e0a15fc38706fe09242ee40e7846e16fc07342898b7e003c0f081df051208040734263971239ec04b8e50847b003c20e8308825306e41e383c9019a0c3c0a3843510c604a2066c1b9078e037419585a301f60b7c36e8331031203342608aae83830bbc042418381f61a6c16f82d7155905a619581ff040206e41e380dd0386060c0b4808703820b4433286c90d6507062d086230a7e09c41b386b30cf21b1c30b41bfa2da45ec5b982c50e3212842a441838656188c5e780cf0d261b1c0bfc499054105a6311871d02b3)))) (q (q (ReplayFast.packedGroup 6 0xc9c10080a100e602cc0c9403f801a41a401ac0fb010900ce0318007059a12ac076804316a61f7491c8031036a2cd438d8e528063018c166800709562e8c38d8e86801b00c4031800708c203b40078033001200fc86a800d21a612ac166806b21a2249401a9061033201f48678b53218100d603180330062001c2308009001a434c01f90d5095603ec7dd817303361b1412890c1219e00d47b1400d806200cc01f90d5000e1184004806301da168401e8aa120c239940cd83d92182003477a406b806200cc031806d000d00fe00380310066018c01f90d100d6434c036c4ab059a247c5e4406b806200cc01f90d1000e118400480630c4616841938aa103ea080473281bd011e0b1407d84771f7500fe0038461006200cc00480ed001e261449290cf219a039c08890611f7600fc86985a1064e29dc55081f503fe4304732805f00420bf42008f6307760fc41cc8ef502b6181c28e8337021100fe0188033000e1184004892502223eec00780e720c243340318097218200340368ef5038e3992019c00708c200242c780310b1a43642c6803f00c600cc16680070956194c01880ed001e187c49280e7182e04447de806b09020e74326829b052a1e5c91c871b1cce0704194406b8062018c1668007095612d41a987dd053648e43d0871b1ccd00fe03a803100d500ce03a803100d600fc01880330b1a435a019c0310152163486d858d00ea00fc018800701da2f1c10980fb0b4200f4492866115420c9c0c690c31cce47d40fa8a4900be00540a9840105fa0eec1df85a70b560f047b2839b138e0fc4019848106a226fc13489c909de050a03ac03f0b1a001c23080090062018c86b80af20c6066c03a8098815f001c23080090062018c11e803d1cce436c2f28bc680eb001c23080090062018c07682ff00ae0f642ea82031ccd00fe2c680a900ea00fa054c00708c2002203ac00708c21674018806301da2a84733807521ba066c1ec8099a186003477b40758062261410f403f836a418c018c007095200a40318461001200c43d0820315ba173c11e898d007e012c17a811715a100fe04c816c806303a400384a900c603b401f839b09021b6c5878adf0fba1f94018841324721e943cf831714de0af406582cd01c204b403a88df0b56017c7468b051ce1027e2c68e9280eb104c0038063095200a429380e1025a06bc05a85ab1ca616bc70c403f8052018c00384a9131a03a42308009073e0eec22b839507a205dc58782e1101215c426485150f7a0e4401f8075082202bc166809f01520bdc202865f0226121c1a383190d2e0c0c3f340af88ae0f443418223069a2e24099829280eb00a4031800709521184004807502260b34111892500fa0d3203ac00708c2002403a892500fa2cd42c68b3680eb001c2308009001e019418e8077015e0aa40ed83ec807f001c1dd880900c60b84587851508c200241cf80290952263422b83d10d061324146817701d2082c03a800d057e00fc07f8111062e041c10c40ff800e0af40838eb90b1a2ef201fc7bd0eba1edc16791430f820e7c0038461098612a4014806301da2ecc089803f059a382203ac00708c2002403183bb10121f043de875d0f6e0b3c1708b0f0a2a0e7c01484a9131a115c1e88683099215a42b8828d02ee0e541fb80e90986104403a80ff061e040401f811307160b3402f87ef0756261474b403f800e12a401480ed02a6005429e89b9136e052c5a5803f04fa1be42268543023d0406003846100122494088802900c612a44c6810103f60eb41e586508203001c2308009124a04440148063095226341fb839f130a187c21c864d028e0a6c2028fcd135e3cda07fc00700c60eec5878029095226341fb83170772088c0a6805f0fde027c1ef81a105662c7a074c00708c200242548029073e018c2d0832703ea263407480310db6300c24087b707360b3c1dd845707a214f4080868301fd040607d831c81ff187409a829281d3001c2308009007a03a42c68e55000e03a42c685a108c200242548029073e03fc0068e03061a015c16c809d1c5d03fe00380e90b1a03fc1c5814d1d2903fe00380e90b1a00a407681c31ce6155474740e9800e0f8c3c18461001200f43298029073e03b472980e91ce2053402f8e8d0b8e0d72074c00708c2002401e8e530b42018c0068a771c023a144298e8c81c31974031409f89020e6c1dd80630c6e1012031c0e100c6001c23080ed20ba002404f908f065606e460281f507763974074840100be015c84c80db1dd103a60318bc0813f001c2308063001203a43ee80312286397440483bb013e0e6a074c00709520e7c031846101da03a400690990af642dc07f8e5d01c2018c82e805f000e12e400a8bc081ff001c23080630012038482e8aa10b4242bc04b90b481d3001c254802908c2018c00480e120ba003c774805701d21e8410182d91f660dac13c40e980c63ba40038141097a018c003802901da038482e80570e910386031800708c2003c0048199216242bc074908f0cae249407390b700fa148484c4063820204c4003846100c6002401e800f047a03b4014858f0b1a123472f90bd124a0ef407080e7182e120407f410180c603a6003846100120cac10080790222123203cc00708c20214004406380f2001c23080090b1a03a42d08aa1064e07d4100848d0c52) (q (ReplayFast.packedGroup 6 0x1c2308009064e080415581e1006208942408043096900de00685a3000e11840048327006606e41dd81f5004203b401b8401069500de006800708c200240198c05013e0082007c00f001a06e41dd8033000e118400485a3064e07d460280ed006e3cdc2008e1e806f001c2308009001a003c602803c806b003c01a805f00ba00da01ac00f000e1184004800d007600cc01a906d00b63dba007c00d0b4600cc0168aaf06ea14fc1ab836101ba06240ca81a7001e04140694035800e1184004800d007606e41dd80dd0b4600cc0168aaf0a7e0d5c19381f5180a0084031858f006a03147d18fcb00b604a47974035800e1184004800d0076168c019802d155e14fc1ab8c051c9e39d402d81291c2d00c626c86510cee1b3a016c00708c2002400685a3064e00b41418033180a037401a803f0a2609ac09480cd0d26036c0d283390062219c0c4403f801a001c2308009006a03742d18327005a0a0c0ff8201180a00fc1a2826d0d260adc0c1403f801a001c2308009006a00cc0108063007e01b416682f880db00340dc83bb000e11840048035005a0a6c2d1832703ea3014010806304ea1e5c2c6872707262cda01fc03f001a06e400384610012168c016807b01f60c9c01c80350506037410081e306f6055c0c482df067e0fdc06d829b0042018c0368073059a1cbc13a81730f3a16347f182471f8d01ce010858d01f600cc00384610012003460280ed22563a4c17e8fe6807f0034003846101f6002401a85a3064e00b414180dd0402078c1bd815703120b7c06d8033180a008401b806d0eea00f6010800700c612ac166858d074d00de00681b90776001c2308009006a037401985a3064e07d460280631e563d540628e10805b001c2308009001a168c19381e103c600dc08a8a830d260d9c135820102ae02e4112824f0066301403180ed0372037406d91d500720624071839d090201cc01f806d008600f425a824b08d2066c17f86911ede04ec016802f050d01ce0038461001200342d183270402078405c81e3006e04543498a8304d6055c06e818901c60e7406d85330d1e00f401f806d80421634104403d800e118400481e1001a168c19381e3006e045410080b902ae03743498367150600f40c480e3073a120460281b923aa0eec06d826b044a093c01981f501da010c25a84690942128c09d91d1082600fc10787810f0e1c9c8cb871107c202fc05e8139028a00bc4b785651cee3a4c1fc83fb03c900fe01f8020808700843ef8783041e00fe2c681f8807b0034003846100121b0c06d80dd0b4602740c080310ace081a01bc00708c2002400685a3064e08040f080b906ea08ec120833b001a0374019800708c2002460280cd031204640dd4033800e118400680bb00123014010830d000e1184004800d0b460c9c10080bb007a00cc01882bb037208d41a183c70c4602040ff871d180a0bac08681a9006e0eec0fa80ed00d6010c01f8401045e421a021c1cd004100c60188845008601ae2c68020808700340dc83bb000e118400480630086066c0324043800e1184004800d0b460c9c0fa9131007e2eb2018c00708c200240068c05061a0082016c00708c200240068c0507120086006803101523014010802d1ce200cc745402d805a00840548031001a018c076804321de0ccc06d912707b23c5a021c021015200342d1832703ea001c23081b901760eec01990ed007e2cc2019c00d0b46043a016c02d004200342d180312102043c834402d804200342d180a9006200f4877812b00f10086054800d0b460c9c1008031000e03b400783d3005a00cc01080432102039c01d80772232449c52082610366303478b4043805a02a4006800708c200f405d8064807f018c003801502a614f424281ca806702a40068c0500623a2c01e8e52805b02a400685a3064e07fc1008c050062001c0318461005a3a2c0dc80dd033602ec1a180fb078e3a147468e89046a0aec7168623010e1a4c0df80810fa21e1439b81a9006e380400c8032806f02a400685a3064e08040078103081e028a016c05f001a02a42d1832703ea00c4076802d037203ec1dd84011fbd00b6006800700c6017c01680370152168c19381ff040207d423080ed001e06e40cd80bb06861b0c1dd823508022e9431182bb01021c74081840f0356028a01bc0a9001a168c19381f501da06e407d83bb08023ae2016c0ed00be0084009870b0f9e1cd43888787000e018c054828705f600342d186e309da0c9c0fa80fb00663f6401681b88067017c00683fd045a031c3f989510116093c20980d5032214fc13f811d006d00c60038461001200c403182cd000e12ac00680ed0b460c9c0fa8033007e010c87881b901b60eec78c846f01d63f846298f80808700c4019803f001a168c19381f500c60b3400384ab008606e41dd846f1661010e199800c807f00346028e8d066639c2019c00d0b460c9c1008c050062001c00780331d1a039c7298b611d0900ce0188033007e00342d183270402003c5d280e7166900fe0188033000e2e945b08b20806700342d1832703ea018c1668007095611bc1dd81b88063001c230800900c6001c16684ab001a03b4602803306de1b1446f8797247200c41a28e7101f61c6c7e24033801a30140318007059a12ac019803f068a010c59a8e53052241f2021c00d0b46) (ReplayFast.packedGroup 6 0xf940328031811e013a016c00b001200b40088069100500b60dc8c05065600441dd81f500a600c4220802d100d011e195820103fe168c52080850a2e0572007c5a30232003c0dd4031865607d40dc83bb180a168c07b809d006203ac11440318b4600e404e8448804b01347fa80071ea203dc01280410b4606e4195805500220eec0fa8053005a03ac7d380391dbd009603380071ea200940268ff5095200c482e898d07ee26bc834840900ca011c76f8111009612e2018c04d1fea2a842d0908100624172033c007009a3fd41bb8925040247a483f81df06563e9c14d804105ca019c09e8e5280cf0c3c032405587fe394a026c1cf07c9011677080551ea5010600580090016011484890c701f200d477b806b2186019c161806d009a0fdc1cc839d033613840cf90dd000e3d9403c90d70532399c1018aa100820f3423385850b420bec1fa40798016011403590c3006a3bdc84890c700ce001c7b2819b21ba03e403c404d8016011484890c701f200d477b806b2186019c0cd90dd000e3d9402690d700f3261413b8e6700fe004c1c28078809b00d477b806b2186019c14c8a0516fa399a022c04500d60d92022c00b04ae001c0228a4f012603e402680908127002c0338aa1012e16841a4409180ce38545468e69130a110a026c045009a0ff4033822d123a089a026c03500ce001c7518a8d1df2261411c40458016293c01a806700d601140358365149e00d40368007009a0fbc048404d80160ff4033822d0126432c0268f608127019c07c819b123a3d9a048c00b00ce398c0cd8e6c811b229c0468adc811f04fc18f8a6f009213a420683d080d70f4c035408b833a013a03fce67003e3d92035c03b0359019e036818c80c7002c004832b037207d41dd802c808f01b4415804707d200dc5db400184da0002030c3c503ea14fc12780ad159603aa02fc00b0765016600580090ad6056c345404f80da1274035404d85fe0302022cef11de6066c77e403f80fe06140d180608073017c19581b9007208fc00891e9154200cc03d803f0636018201fc12701260e72019c1e1012200f2000c5c5000216743498ac300890086033804f01bd002e00583f280370724424400b8042006c3128033009a11b4068800b04ca47a4349825a8017008400d86250066013423685a100c603442c58155042a002c19284890d7e10341cc845f007e0f0c05282d0807f168489c85ef03e50086026801b01a200cc31285a10b16018c02f806d0bee002c28f84890b861afc010840d02aa0e6410a845f04e207b408182c0803700cc02f801b009a202a00dc51f00360344019803f00b2022c25780f5098e0134422408b809a088a02cc03300b20054026819d063901660268316806703440368033009a01d410182bf0f422b742e783ef066a0b1c1bc8c0f0409014602582171d71012e00c80131c5900c606887a1053600c402c8404806700cc07a801b00e62854068806d009a022c025805102462112025c01b01a201340398a150f0e012c036878d05f6023c313838d00160b7c245850d000e06241db86ae811f006c0398a150f0e012c429804d0341022e036804d00c900ce00d80f500e6285402580d100da01340198a2300a2019450a878710a60682028c34f0b320742019c01b009a03d40148707228601b4028884900661f2c20a8625092a4222028c01b005203d438587cf02be0722025c04b00da06c2025c01b01a200a407a807300a2189c026812300960e340058a230902022c04780330fd9023e702816f1d79022e78180331e45014600d8073142a034407a804d0b320a92025c04d04062a8423385a101fa0144005403f8406119c0088add011a012c17a80fd007d021e12e826b0089014610180110f420d6c092805103d500c601484af006102160b380d8810311f415681b7031e148c797407d836e0b2c4204079908a15f41094077882e2b7c0ea40758432004c18b407380a60042037c3bd005901b60378010806710543fa8765094213b40194007800e062a035c007025d018e003827280c3001c0b5405f800e451a021c0070c0900fe00384de807b001c8ee403b800e244201bc0070c3100d600383008067001c23f4011800e0042018c0f507b500b6077840080430ddc15d400f86ee100a006c02305d1001e010800d000e018c23080ed0012168c602832703ea00cc016853f155e0b141b0837503720eec0078333068a036c05080611506078414d82750f2e1e9401884ab0b1a0bbc34a82ec8063001c2308009001a00cc016800f0142036c1998c050042018c076858d069a032c78f83d92265003e07d800e805f03ac10c400f801a06e41dd8033000e118400485a3064e07d460280ed007600d4017800f1cee10047e6400f800e1184004800d007600d4017800f004a168c019802d155e0dd429f835706c203740c48195058a008403180ed006e12041ce809b03c20a6c018899a806f008400384ab00c603b44ff80318b1a05cc7e3402f801e0094006802d0a7e0b14003806301da00dc255802f02e6042c4cd402f801a168c019802d155e0dd429f835706c203740038461031206540d3800f004a00dc035802100c6163c004832703fe1bf41628c0501da3f947d4819b175a1ba47f1841904aa00c414d827513361e5c8cb8b25005e38ba018c00d0b4600cc0168aaf06ea))) (q (ReplayFast.packedGroup 6 0x8c02b87150f821c2c3e785a10b3a0ec448e881b226a0fdc53e90f6802700740058003044a008c00280570e2a1f0438587cf00120a3c00c859d007a1db420980130762206c8878b0521c5004e00581d2800b007400582250046000c00c859d006a007c14580051e120ec40264005803a000c01180190b42167401a8225000e0a7c02d83b10db23c92001c00b004600ac00c85a10b3a00d4112801f000600140db8013002a11f4420802d05963a6c01b8eb48033017c01a800d0072171400c804b053e00742548029003e015c16c81071c19006600e801b0072260c00f805f006a089402d804507c612e43c1862104220bfc15c8e0b003238da022c00b003e039402f8035044a00340db8049008900e600e8035044a003401c804b009e07cc127860d041d013e00e8057000e0a7a025c01d0016007c072805f006a089400681b70096015c026c0071d4d012e014804b0093093c0f9403980da029c01a800d06e207ca018c00b003e3f4c0318e7a805f16742d08e96804b002c86f8fc300de39ba00fc00b0036022c004401b803a002c0068009000e006c21180111542080c56e804100a6167440581eb044a093c010820f0c1a086a00dc01d0036001c4058317063a016c00f8015004a00c40204025803a006c18e80071016016c03183168037002c003880b062e075407b8025108a006c02085a3005d006e005801d062e00e400d801f00b6075401885230df601d201cc00b003a07542568345065d009600581d501ee001c4058025003616740178041032e01da017c00b000e202c00680090072018410c4025801600740ea80f7000e202c02d800905320e0c10c80410b4600e200bc01d074a0eec1cc83f7157642641de8e58801b001c01a800b00da005c004800d01ea003c024832b03ea06e41dd8c050b4600bc04e8024805f00bc18b4049806a01b4005800d0b460024405809d001e009616f8025007f002c0048011008e01c40c482db0a9e15448e84025801606e41e383c90012011c1788188802f003400b8f5b0e66002c0048c051c26004402985a3013a018c79640178016003401d8009065607d40dc83bb006a009400b909700923b9200bc00b003a00940068017006a0954004801100a60cac0fa81b9077610642c0801f01ae1084205402580160024006803b002e00d4602825f1cba37e472f82430039005e01a800b00da0034004832b03c607fc0dc80470b461bf40128eed002e0d043bc8083009900960058025001a00ec004801100a60cac0fa81b90776301401f90b91cc242741fe8088807f002c036800d00120cac0ff85a30dfa078c0dc83c70792011c6028341010610cc01f82df009b003c0c4404981ee03aa012c01d0016002411281e1001a0cac0f181ff03ea06e41e383c9077630142d186fd002e08b472f90a5217203ac1a080f3086600fc7da4017801601b40068009065607fc2d186fd03c606e41e383c9008e30147768341010610cc01f82df03120d840128244801b002c00680090f420b9c00b803300921232019c00b00122b74101803302c100c6005881903a900360278017058a0034406801d00160104014805b1032075a006c01d0016010401480090062010c006805b009a02c438787070f0e1d4c3ae872700ba396c7d8909707ba1c6c11284af0bfa096402c405d81560072006c00b003a00a47ac8e131e5a206425481070ac6003425b8ea080b32344853405580161f1402a858d1eb6428c09b90b480ab002c7ae90a5026e42f2027c04f002e1232027c01700620e043d440338016002400882030119005e01a800b006600c400480f500820b1400b81df05360a543cb879d22861f8c601800b00120774492804f009a05840db404f80160762026c285003900f6005801d1ee20ec487d40178016079c00b800907320eec0088053040607d4019803101ea010401e804d0cc22614027871513c21f040be858d05da18f434f8f6c809b0074005800907320eec0088053040607d402a828f009a3c3c7bb80eb1d05015600580090406013e01383d4809b0e742408ada807b002c1ce848107320eec58781b6802f01b400581e7001203d401982030022005c0f08225007601640ff824917b60fdc02980850062010401e89850c3e056421e82a10cca1204359814f09da01340db847d07060202026c00b003a1c540258a730faa458c7b4825521c500f6036800b001207840ff824906ea26ec04282db1559005e00580090022014c0ff8203006600c407a8041058a0a6c15b82d1029e0a544cd879f002e06da019c0f500820b14019829b009900ce00580330012077c0f087a103ce00f402a839b08ae0f442b8804e80ab002c1648531009f004404a803b082100f6005839d05920f3a019c04101ea013c14d801100da002c00481e103be07fc3d091e9007a00cc542404f858a013614a87970f3a450c3f1800b18060752018c00b00620022025ca5d0039011600e805b1706272a021c00b01c90086010801c805b00743fc866e804b24942f1401d80da002c42c8025000e00b4401858d003a012c022906b00860104013804d21110116025858d003a00b402085a100be013c14b80450971013e835905f0bae0712026d05f1dc201147d480190eb10076025802d008216347a9800b01e2009c02e80b1003a3ea41a680150b42017c72a404b805a) (q (ReplayFast.packedGroup 4 0xec00d80090006078415b8925001a14fc00081dd0d260d9c0dc83c7008e004c24c863f23f6170c35980b70641004e0058009001a000c00d89250022078415b85a302ae011c1ce800500e206e41e3800f806a1042002c39d0c2a14e40c440038016002400d8925001a000c020853f000a021c19e800f019e18740bf400f803a002c0018041001a14fc0048011000a03248e884a100362494043833d00a60894127820f0f0e1f8c00f80430b4601ec60282ab0ca212042348031088a163427f8e78800b002c036801b0012000c0208035003e003c002891b05be00fa002c06d001a000c020853f006a0dc2001c01f0086002c00f80090036249400980a7006600740058013004e005402b80030032167401a8225003e00140178e7d08fa1b62009c003006a0034009800702e900560018035001a005400980071be1004e005806d0026002200ac00b00da00d4004801900061674112801f001a001470280138406173c16381ea800b002c00e802700120ec412c80df0f021c7c2f385a700a2080c0104003803216842ce8035003e00ac0118003000a010c039800b073e007c38587150f9e1f040098121002e105485386d9217d004e00f803700a90016005801f01ca001c005801d000a015c004802300060a3c11280190b42004c36c8847003a) (ReplayFast.packedGroup 3 0x3b00160034000859d0012000c0ee801b03c20adc349826d03e500060058001000a00240018add000e007c021804103ba07d4008803500a6003c01284a90972063c0288e2901863ad2007c00b000200240018add029e007c0218041001e01f423e400f80160074000800900062b740a7801f008601040ee81f50e0e1254393841502fa105c70e829d1e690016036801b0b4218742d985c300160004004800303ba006c0f082b70d26003456e86e50cf219c42a086830c8a467a000c00b001206e41e3804700362494006800303c20adc2d181570002191c002803b001e0e72000c00b00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38142 : (runProg 6 (evenMask 217) (s38142,get4 s38142 0) p38142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h67 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R Z7514 u89 89),(R u1 Z3 1)⟩,⟨(R u83 Z1017 83),Z5153,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R Z1950 u34 34),Z5816,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2839,(R Z6725 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z262,Z4773,(R Z7676 u116 116),Z262⟩,⟨(R u96 Z1229 96),Z5330,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨Z3074,Z6867,Z3074,Z3074⟩⟩,⟨⟨Z459,Z4930,(R Z7822 u116 116),Z459⟩,⟨(R Z1489 u13 13),Z5498,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u77 Z2334 77),Z6206,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7010 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z663 77),Z5002,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),(R Z6580 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R Z7162 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3857,Z7539,(R u11 (R u1 Z90 1) 11)⟩,⟨(R Z1093 u81 81),Z5201,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2007,Z5850,Z2007,Z2007⟩,⟨(R u113 Z2927 113),Z6750,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u66 66),Z4817,(R Z7710 u89 89),(R Z296 u66 66)⟩,⟨Z1316,Z5362,Z1316,Z1316⟩,⟨Z2189,(R Z6078 u116 116),Z2189,Z2189⟩,⟨Z3139,(R Z6890 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z497,Z4946,(R Z7839 u116 116),Z497⟩,⟨(R u32 Z1530 32),Z5538,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),Z6370,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R Z7030 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u77 Z703 77),Z5029,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5711,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6616,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3564,(R Z7227 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3880,(R Z7555 u116 116),Z164⟩,⟨Z1138,Z5241,Z1138,Z1138⟩,⟨(R u48 Z2032 48),Z5871,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,Z6799,Z2984,Z2984⟩⟩,⟨⟨Z329,Z4875,(R Z7770 u116 116),Z329⟩,⟨(R Z1356 u89 89),Z5391,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2238 u75 75),Z6122,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3181,Z6915,Z3181,Z3181⟩⟩,⟨⟨(R u11 Z529 11),Z4968,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨Z1572,Z5574,Z1572,Z1572⟩,⟨(R u48 Z2404 48),(R Z6470 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3388,Z7088,Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5048,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1838,Z5743,Z1838,Z1838⟩,⟨(R u113 Z2726 113),Z6648,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3651,Z7263,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4747,(R Z7654 u116 116),(R u65 Z221 65)⟩,⟨(R u83 Z1185 83),Z5287,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z3028,(R Z6835 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z378,Z4911,(R Z7798 u118 118),Z378⟩,⟨(R u32 Z1430 32),Z5453,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z6158,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3236,(R Z6977 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R Z614 u75 75),Z4984,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1604 96),Z5624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R Z6508 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3430,Z7138,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5074,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1899,Z5784,Z1899,Z1899⟩,⟨Z2797,(R Z6688 u118 118),Z2797,Z2797⟩,⟨Z3703,(R Z7282 u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7518 u89 89),(R u1 Z9 1)⟩,⟨(R Z1041 u116 116),Z5164,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1957 98),Z5826,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2846,Z6729,Z2846,Z2846⟩⟩,⟨⟨Z270,Z4778,(R Z7680 u118 118),Z270⟩,⟨(R u96 Z1238 96),Z5340,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2164 98),Z6035,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3102 u116 116),(R Z6871 u116 116),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z474,Z4934,(R Z7826 u118 118),Z474⟩,⟨Z1501,Z5504,Z1501,Z1501⟩,⟨Z2338,(R Z6216 u118 118),Z2338,Z2338⟩,⟨Z3320,Z7018,Z3320,Z3320⟩⟩,⟨⟨(R u77 Z667 77),Z5010,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1653 96),Z5692,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,(R Z7166 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3862,Z7543,(R u11 (R u1 Z103 1) 11)⟩,⟨Z1102,Z5213,Z1102,Z1102⟩,⟨Z2015,Z5857,Z2015,Z2015⟩,⟨Z2946,Z6756,Z2946,Z2946⟩⟩,⟨⟨Z302,Z4825,(R Z7715 u89 89),Z302⟩,⟨Z1328,Z5367,Z1328,Z1328⟩,⟨(R u11 Z2204 11),Z6086,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3144,(R Z6895 u116 116),Z3144,Z3144⟩⟩,⟨⟨(R Z506 u66 66),Z4950,(R Z7843 u118 118),(R Z506 u66 66)⟩,⟨(R u32 Z1534 32),Z5544,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R Z6382 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3353,Z7039,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z707 77),Z5033,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5723,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 Z2641 50),Z6624,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3613,(R Z7233 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z187,Z3885,(R Z7559 u118 118),Z187⟩,⟨(R Z1145 u118 118),Z5252,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2047 48),Z5926,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2993 u114 114),Z6803,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z342,Z4898,Z7780,Z342⟩,⟨(R u11 Z1370 11),Z5404,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z3191,Z6950,Z3191,Z3191⟩⟩,⟨⟨(R u11 Z533 11),Z4972,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R u32 Z1576 32),Z5582,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R Z6476 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,Z7093,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5052,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1846 98),Z5749,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2747 50),(R (R Z6656 u116 116) u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3660,Z7268,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4752,(R Z7661 u116 116),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1190,Z5300,Z1190,Z1190⟩,⟨(R (R Z2107 u33 33) u57 57),Z6002,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3038,Z6852,Z3038,Z3038⟩⟩,⟨⟨Z404,Z4916,(R (R Z7803 u116 116) u118 118),Z404⟩,⟨(R u96 Z1444 96),Z5467,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z6166,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3252,(R (R Z6986 u89 89) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u77 Z646 77),Z4989,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1608 96),Z5645,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),(R Z6520 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7145,Z3437,Z3437⟩⟩,⟨⟨(R u83 Z980 83),Z5093,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1907,Z5792,Z1907,Z1907⟩,⟨(R (R Z2813 u51 51) u53 53),Z6704,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3708,(R Z7286 u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3828,Z7531,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5192,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1974 u118 118),Z5832,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2866,Z6736,Z2866,Z2866⟩⟩,⟨⟨Z281,Z4801,(R (R Z7700 u89 89) u118 118),Z281⟩,⟨(R u96 Z1245 96),Z5346,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2170 98),Z6054,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3108,(R Z6875 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z481,Z4938,Z7831,Z481⟩,⟨(R u77 Z1508 77),Z5516,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨Z3325,(R (R Z7022 u116 116) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z671,Z5015,Z671,Z671⟩,⟨(R u96 Z1657 96),Z5696,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6598,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3533,Z7207,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z154,Z3869,(R Z7547 u118 118),Z154⟩,⟨Z1116,Z5225,Z1116,Z1116⟩,⟨Z2019,Z5861,Z2019,Z2019⟩,⟨(R u50 Z2961 50),Z6760,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z310,Z4848,(R (R Z7719 u89 89) u116 116),Z310⟩,⟨Z1347,Z5374,Z1347,Z1347⟩,⟨Z2217,Z6094,Z2217,Z2217⟩,⟨Z3153,(R Z6906 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R Z511 u66 66),Z4957,(R Z7847 u118 118),(R Z511 u66 66)⟩,⟨(R u96 Z1548 96),Z5555,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),Z6400,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z7047 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u11 Z741 11),Z5037,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R Z1812 u97 97),Z5728,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2647,(R Z6632 u116 116),Z2647,Z2647⟩,⟨Z3618,(R Z7241 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4736,Z7563,(R (R Z191 u66 66) u67 67)⟩,⟨Z1152,Z5262,Z1152,Z1152⟩,⟨(R u112 Z2061 112),Z5946,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2998 u114 114),Z6822,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4903,(R Z7784 u116 116),(R Z349 u67 67)⟩,⟨(R u83 Z1395 83),Z5416,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u48 Z2254 48),Z6142,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),(R Z6954 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z565,Z4976,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5586,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z6484,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3413,(R Z7112 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u50 Z898 50),Z5056,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1869 u116 116),Z5762,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 Z2751 50),(R Z6666 u116 116),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3666,(R Z7272 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4756,(R Z7668 u118 118),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1198,Z5309,Z1198,Z1198⟩,⟨Z2113,(R Z6010 u118 118),Z2113,Z2113⟩,⟨Z3047,(R Z6857 u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z414 1),Z4922,(R Z7807 u116 116),(R u1 Z414 1)⟩,⟨(R u96 Z1451 96),Z5476,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,Z6186,Z2312,Z2312⟩,⟨Z3262,Z7001,Z3262,Z3262⟩⟩,⟨⟨(R u77 Z651 77),Z4994,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1633 32),Z5657,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),(R Z6528 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,(R Z7152 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5105,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨(R Z1920 u97 97),Z5805,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2829,Z6713,Z2829,Z2829⟩,⟨Z3758,Z7504,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3852,Z7535,(R u1 Z40 1)⟩,⟨Z1077,Z5196,Z1077,Z1077⟩,⟨Z1993,Z5837,Z1993,Z1993⟩,⟨(R Z2891 u116 116),(R Z6742 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z289,Z4810,(R (R Z7706 u89 89) u116 116),Z289⟩,⟨(R (R Z1280 u17 17) u57 57),Z5356,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u98 Z2179 98),Z6066,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6883,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z489,Z4942,(R (R Z7835 u116 116) u118 118),Z489⟩,⟨(R u32 Z1520 32),Z5526,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),Z6232,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,(R Z7026 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z694 u13 13),Z5019,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5705,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2612 113),(R Z6608 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3557,Z7211,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z7551,Z160⟩,⟨Z1124,Z5234,Z1124,Z1124⟩,⟨Z2024,Z5865,Z2024,Z2024⟩,⟨Z2975,Z6794,Z2975,Z2975⟩⟩,⟨⟨Z320,Z4860,(R (R Z7723 u89 89) u118 118),Z320⟩,⟨Z1352,Z5379,Z1352,Z1352⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨Z3157,(R Z6911 u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u11 Z519 11),Z4962,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1558 96),Z5563,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z6460,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩,⟨⟨(R u77 Z765 77),Z5044,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5739,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2719 113),Z6640,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3644,(R Z7245 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4742,(R Z7635 u89 89),(R u1 Z201 1)⟩,⟨(R u83 Z1175 83),Z5281,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2070 112),Z5958,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R Z6831 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z359,Z4907,(R Z7788 u118 118),Z359⟩,⟨(R u32 Z1414 32),Z5427,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),(R Z6150 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3232,Z6958,Z3232,Z3232⟩⟩,⟨⟨(R u11 Z574 11),Z4980,(R u11 Z574 11),(R u11 Z574 11)⟩,⟨(R u96 Z1600 96),Z5605,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),(R Z6498 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3424,(R Z7121 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z904 u17 17),Z5064,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1893 u33 33),Z5776,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2758 u53 53),(R Z6676 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3677,(R (R Z7278 u116 116) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z258,Z4765,Z7672,Z258⟩,⟨(R u32 Z1216 32),Z5319,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2131 u97 97),Z6018,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3051,(R Z6863 u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u1 Z426 1),Z4926,(R (R Z7818 u116 116) u118 118),(R u1 Z426 1)⟩,⟨(R u96 Z1458 96),Z5482,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u77 Z2328 77),Z6198,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7005,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 Z657 77),Z4998,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1645 96),Z5667,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),Z6572,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,(R (R Z7158 u116 116) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1005,Z5128,Z1005,Z1005⟩,⟨Z1927,Z5811,Z1927,Z1927⟩,⟨Z2835,(R Z6720 u89 89),Z2835,Z2835⟩,⟨Z3762,Z7508,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R Z7515 u89 89),(R u1 Z4 1)⟩,⟨(R u83 Z1018 83),Z5154,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u98 Z1951 98),Z5823,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2841,(R Z6726 u118 118),Z2841,Z2841⟩⟩,⟨⟨Z263,Z4774,(R Z7677 u116 116),Z263⟩,⟨(R u96 Z1232 96),Z5332,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2146,Z6030,Z2146,Z2146⟩,⟨Z3075,Z6868,Z3075,Z3075⟩⟩,⟨⟨Z471,Z4931,(R Z7823 u118 118),Z471⟩,⟨(R Z1490 u13 13),Z5499,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2335,Z6208,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7013,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z664 77),Z5004,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1650 96),Z5681,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),(R Z6582 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3521,(R Z7163 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R Z7540 u116 116),(R u1 Z92 1)⟩,⟨(R Z1094 u81 81),Z5202,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2009,Z5852,Z2009,Z2009⟩,⟨(R u113 Z2930 113),Z6752,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4820,(R (R Z7712 u89 89) u116 116),(R Z298 u66 66)⟩,⟨Z1317,Z5363,Z1317,Z1317⟩,⟨(R u11 Z2193 11),(R Z6080 u116 116),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3140,Z6892,Z3140,Z3140⟩⟩,⟨⟨Z498,Z4947,(R Z7840 u116 116),Z498⟩,⟨(R u32 Z1531 32),Z5540,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),Z6374,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩,⟨⟨(R u77 Z704 77),Z5030,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R Z1787 u33 33),Z5712,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6618,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3566,Z7230,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z165,Z3881,(R Z7556 u116 116),Z165⟩,⟨Z1142,Z5247,Z1142,Z1142⟩,⟨(R u48 Z2038 48),Z5872,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R Z6800 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z334,Z4877,(R Z7771 u118 118),Z334⟩,⟨Z1359,Z5394,Z1359,Z1359⟩,⟨(R Z2239 u75 75),Z6124,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3182,Z6916,Z3182,Z3182⟩⟩,⟨⟨(R u11 Z530 11),Z4969,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1573 32),Z5576,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),(R Z6472 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,(R Z7089 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5049,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,Z5744,Z1843,Z1843⟩,⟨(R Z2731 u118 118),Z6650,(R Z2731 u118 118),(R Z2731 u118 118)⟩,⟨Z3654,Z7265,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4749,(R Z7655 u118 118),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u83 Z1186 83),Z5293,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2084,(R Z5986 u89 89),Z2084,Z2084⟩,⟨Z3029,Z6849,Z3029,Z3029⟩⟩,⟨⟨Z379,Z4912,Z7799,Z379⟩,⟨(R u32 Z1431 32),Z5454,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z6160,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,Z6979,Z3249,Z3249⟩⟩,⟨⟨(R Z616 u75 75),Z4985,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1605 96),Z5636,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2463 48),(R (R Z6510 u89 89) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3433,(R Z7139 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u83 Z967 83),Z5078,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1900,Z5785,Z1900,Z1900⟩,⟨Z2807,Z6692,Z2807,Z2807⟩,⟨Z3704,(R Z7283 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z7519 u89 89),(R u1 Z12 1)⟩,⟨Z1042,Z5178,Z1042,Z1042⟩,⟨Z1959,Z5827,Z1959,Z1959⟩,⟨Z2852,Z6730,Z2852,Z2852⟩⟩,⟨⟨Z272,Z4779,(R Z7697 u89 89),Z272⟩,⟨(R u96 Z1241 96),Z5342,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2167 98),Z6036,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3103 u116 116),(R Z6872 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z475,Z4935,Z7827,Z475⟩,⟨(R u77 Z1502 77),Z5505,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2339 77),Z6218,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3321,Z7019,Z3321,Z3321⟩⟩,⟨⟨(R u77 Z668 77),Z5011,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1654 96),Z5693,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6590,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3528,Z7203,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7544,Z141⟩,⟨Z1103,Z5214,Z1103,Z1103⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R u50 Z2957 50),Z6757,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z303,Z4840,(R Z7716 u89 89),Z303⟩,⟨Z1329,Z5368,Z1329,Z1329⟩,⟨(R u11 Z2205 11),Z6088,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3146,(R Z6896 u118 118),Z3146,Z3146⟩⟩,⟨⟨(R Z507 u66 66),Z4951,(R Z7844 u118 118),(R Z507 u66 66)⟩,⟨(R u32 Z1535 32),Z5545,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R Z6384 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3355,Z7041,Z3355,Z3355⟩⟩,⟨⟨Z717,Z5034,Z717,Z717⟩,⟨Z1796,Z5724,Z1796,Z1796⟩,⟨(R u50 Z2642 50),Z6626,(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3614,Z7234,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3886,(R Z7560 u118 118),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1146 u118 118),Z5254,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u48 Z2048 48),(R Z5930 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2994 u114 114),Z6804,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z346,Z4899,Z7781,Z346⟩,⟨(R u11 Z1372 11),Z5405,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u48 Z2243 48),Z6136,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3203,Z6951,Z3203,Z3203⟩⟩,⟨⟨(R u11 Z534 11),Z4973,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R u32 Z1577 32),Z5583,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),Z6478,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,Z7094,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5053,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1848 98),Z5750,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2748,(R Z6658 u116 116),Z2748,Z2748⟩,⟨Z3661,Z7269,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4753,(R Z7662 u118 118),(R u65 Z232 65)⟩,⟨(R u83 Z1191 83),Z5301,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6004,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3041,Z6853,Z3041,Z3041⟩⟩,⟨⟨Z405,Z4917,(R Z7804 u116 116),Z405⟩,⟨(R u96 Z1445 96),Z5470,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z6168,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3255,(R (R Z6987 u89 89) u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u77 Z647 77),Z4991,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1627 32),Z5648,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),(R Z6522 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3451,(R Z7146 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5094,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1911,Z5794,Z1911,Z1911⟩,⟨Z2823,Z6708,Z2823,Z2823⟩,⟨Z3710,Z7292,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,Z7532,(R u1 Z36 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5193,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6737 u89 89),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z282,Z4804,(R Z7702 u89 89),Z282⟩,⟨Z1255,Z5347,Z1255,Z1255⟩,⟨(R u98 Z2171 98),Z6056,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3109,(R Z6876 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z483,Z4939,Z7832,Z483⟩,⟨(R u77 Z1512 77),Z5519,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2348,Z6226,Z2348,Z2348⟩,⟨Z3326,(R Z7023 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z690,Z5016,Z690,Z690⟩,⟨(R u96 Z1658 96),Z5697,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6600,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3543,Z7208,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z156,Z3870,Z7548,Z156⟩,⟨Z1119,Z5229,Z1119,Z1119⟩,⟨Z2020,Z5862,Z2020,Z2020⟩,⟨Z2962,Z6761,Z2962,Z2962⟩⟩,⟨⟨Z314,Z4853,(R (R Z7720 u89 89) u116 116),Z314⟩,⟨Z1348,Z5375,Z1348,Z1348⟩,⟨Z2223,Z6096,Z2223,Z2223⟩,⟨Z3154,Z6908,Z3154,Z3154⟩⟩,⟨⟨(R u11 Z513 11),Z4958,(R Z7848 u118 118),(R u11 Z513 11)⟩,⟨(R u96 Z1549 96),Z5560,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R Z6450 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3373,(R Z7048 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u11 Z742 11),Z5038,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5730,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2648,(R Z6634 u118 118),Z2648,Z2648⟩,⟨Z3619,(R (R Z7242 u89 89) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z4737,Z7564,Z194⟩,⟨Z1162,Z5269,Z1162,Z1162⟩,⟨(R u112 Z2064 112),Z5950,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R Z6823 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u67 67),Z4904,(R Z7785 u116 116),(R Z352 u67 67)⟩,⟨(R u83 Z1404 83),Z5417,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u48 Z2255 48),Z6144,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,Z6955,Z3211,Z3211⟩⟩,⟨⟨(R u11 Z567 11),Z4977,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1581 32),Z5592,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),Z6486,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3417,(R Z7113 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u50 Z901 50),Z5057,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1871,Z5764,Z1871,Z1871⟩,⟨(R u50 Z2752 50),(R Z6668 u116 116),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3668,(R Z7273 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4759,Z7669,(R u65 Z239 65)⟩,⟨(R u32 Z1203 32),Z5310,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2116,(R Z6012 u118 118),Z2116,Z2116⟩,⟨Z3048,(R Z6858 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R u1 Z415 1),Z4923,(R Z7808 u118 118),(R u1 Z415 1)⟩,⟨(R u96 Z1452 96),Z5478,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2318 u13 13),Z6188,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3264,Z7002,Z3264,Z3264⟩⟩,⟨⟨(R u77 Z652 77),Z4995,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1642 32),Z5662,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),(R Z6530 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,(R Z7153 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5106,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨(R Z1922 u97 97),Z5807,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2832,Z6714,Z2832,Z2832⟩,⟨Z3759,Z7505,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3854,Z7536,(R u1 Z41 1)⟩,⟨Z1083,Z5197,Z1083,Z1083⟩,⟨Z1994,Z5840,Z1994,Z1994⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6743 u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z293,Z4812,(R (R Z7707 u89 89) u118 118),Z293⟩,⟨Z1307,Z5357,Z1307,Z1307⟩,⟨(R u98 Z2180 98),Z6070,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6884,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z491,Z4943,(R (R Z7836 u116 116) u118 118),Z491⟩,⟨(R u32 Z1521 32),Z5529,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),Z6356,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R Z7027 u118 118),Z3333,Z3333⟩⟩,⟨⟨(R Z695 u13 13),Z5020,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5706,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2613 113),(R Z6610 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3559,Z7212,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z161,Z3874,(R (R Z7552 u116 116) u118 118),Z161⟩,⟨Z1126,Z5235,Z1126,Z1126⟩,⟨Z2025,Z5868,Z2025,Z2025⟩,⟨Z2976,(R Z6795 u89 89),Z2976,Z2976⟩⟩,⟨⟨Z322,Z4868,(R (R Z7724 u89 89) u118 118),Z322⟩,⟨Z1353,Z5380,Z1353,Z1353⟩,⟨Z2232,Z6104,Z2232,Z2232⟩,⟨Z3158,(R Z6912 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R u11 Z521 11),Z4965,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R u96 Z1559 96),Z5564,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2401,Z6462,Z2401,Z2401⟩,⟨Z3382,(R Z7084 u89 89),Z3382,Z3382⟩⟩,⟨⟨(R Z775 u75 75),Z5045,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1818,Z5740,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z6642,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3645,(R Z7259 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4743,(R Z7636 u89 89),(R u1 Z206 1)⟩,⟨Z1177,Z5283,Z1177,Z1177⟩,⟨(R u112 Z2071 112),Z5962,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,(R Z6832 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z360,Z4908,(R Z7789 u118 118),Z360⟩,⟨(R u32 Z1419 32),Z5429,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),(R Z6152 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3233,Z6974,Z3233,Z3233⟩⟩,⟨⟨Z591,Z4981,Z591,Z591⟩,⟨(R u96 Z1601 96),Z5610,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R Z6500 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3425,(R (R Z7122 u89 89) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z920,Z5065,Z920,Z920⟩,⟨(R (R Z1894 u33 33) u53 53),Z5778,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2787,(R Z6680 u118 118),Z2787,Z2787⟩,⟨Z3697,(R Z7279 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z259,Z4767,(R (R Z7673 u116 116) u118 118),Z259⟩,⟨(R u32 Z1218 32),Z5324,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2133 u97 97),Z6020,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3052,(R Z6864 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4927,(R Z7819 u116 116),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1466,Z5484,Z1466,Z1466⟩,⟨Z2329,Z6200,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7006,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 Z658 77),Z4999,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1646 96),Z5671,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),Z6574,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,(R Z7159 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z1010 u19 19),Z5132,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1932,Z5813,Z1932,Z1932⟩,⟨Z2836,Z6722,Z2836,Z2836⟩,⟨Z3763,Z7509,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R (R Z7516 u89 89) u116 116),(R u1 Z5 1)⟩,⟨(R u83 Z1021 83),Z5156,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1954,Z5824,Z1954,Z1954⟩,⟨Z2843,Z6727,Z2843,Z2843⟩⟩,⟨⟨Z265,Z4775,(R Z7678 u118 118),Z265⟩,⟨(R u96 Z1235 96),Z5334,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2158 u34 34),Z6032,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3077,(R (R Z6869 u116 116) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z472,Z4932,(R Z7824 u118 118),Z472⟩,⟨(R Z1491 u13 13),Z5501,(R Z1491 u13 13),(R Z1491 u13 13)⟩,⟨(R u77 Z2336 77),(R Z6212 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3317,(R Z7016 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u77 Z665 77),Z5006,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1651 96),Z5684,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2511 113),(R Z6584 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3522,(R Z7164 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3860,(R Z7541 u118 118),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1095,Z5203,Z1095,Z1095⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u113 Z2933 113),(R Z6753 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4821,(R (R Z7713 u89 89) u118 118),(R Z299 u66 66)⟩,⟨Z1325,Z5365,Z1325,Z1325⟩,⟨(R u11 Z2202 11),(R Z6082 u118 118),(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3141,Z6893,Z3141,Z3141⟩⟩,⟨⟨Z501,Z4948,(R Z7841 u116 116),Z501⟩,⟨(R u32 Z1532 32),Z5541,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R Z6378 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7032,Z3351,Z3351⟩⟩,⟨⟨(R u77 Z705 77),Z5031,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5714,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u50 Z2639 50),Z6620,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3589,Z7231,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z185,Z3882,(R Z7557 u118 118),Z185⟩,⟨(R Z1143 u118 118),Z5249,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2041 48),Z5879,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,(R Z6801 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z335,Z4878,(R Z7776 u116 116),Z335⟩,⟨Z1360,Z5397,Z1360,Z1360⟩,⟨(R Z2240 u75 75),(R Z6126 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3184,Z6947,Z3184,Z3184⟩⟩,⟨⟨(R u11 Z531 11),Z4970,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1574 32),Z5580,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R Z6474 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,(R Z7090 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5050,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1844 u34 34),Z5746,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 Z2745 50),Z6652,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3656,(R Z7266 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4750,Z7657,(R u65 Z226 65)⟩,⟨(R u83 Z1187 83),Z5298,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5994,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3032,(R Z6850 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z380,Z4913,Z7801,Z380⟩,⟨(R u32 Z1432 32),Z5460,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R Z6984 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z617,Z4986,Z617,Z617⟩,⟨(R u96 Z1606 96),Z5637,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,(R Z7140 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u83 Z969 83),Z5080,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1905,Z5787,Z1905,Z1905⟩,⟨(R (R Z2808 u51 51) u53 53),Z6696,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3706,(R Z7284 u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3825,(R Z7520 u89 89),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1044,Z5182,Z1044,Z1044⟩,⟨(R u98 Z1963 98),Z5830,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2864,Z6731,Z2864,Z2864⟩⟩,⟨⟨Z276,Z4790,(R Z7698 u89 89),Z276⟩,⟨(R u96 Z1242 96),Z5344,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,Z6046,Z2168,Z2168⟩,⟨(R Z3104 u116 116),(R Z6873 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z478,Z4936,Z7828,Z478⟩,⟨(R u77 Z1506 77),Z5506,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u77 Z2340 77),Z6220,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3322,Z7020,Z3322,Z3322⟩⟩,⟨⟨(R u77 Z669 77),Z5013,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1655 96),Z5694,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z6594,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3530,(R Z7204 u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z152,Z3866,Z7545,Z152⟩,⟨Z1105,Z5217,Z1105,Z1105⟩,⟨Z2017,Z5859,Z2017,Z2017⟩,⟨Z2958,(R Z6758 u116 116),Z2958,Z2958⟩⟩,⟨⟨Z308,Z4841,(R Z7717 u89 89),Z308⟩,⟨Z1332,Z5372,Z1332,Z1332⟩,⟨(R u11 Z2208 11),Z6090,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3147,Z6903,Z3147,Z3147⟩⟩,⟨⟨(R Z509 u66 66),Z4952,(R Z7845 u118 118),(R Z509 u66 66)⟩,⟨(R u96 Z1546 96),Z5548,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),Z6390,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,(R Z7042 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z723,Z5035,Z723,Z723⟩,⟨Z1797,Z5726,Z1797,Z1797⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3615,(R Z7239 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4733,Z7561,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1147 u118 118),Z5256,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2050 48),(R Z5934 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2996 u114 114),Z6805,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4900,(R (R Z7782 u116 116) u118 118),(R Z347 u67 67)⟩,⟨(R u11 Z1376 11),Z5407,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u48 Z2248 48),Z6138,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3207,Z6952,Z3207,Z3207⟩⟩,⟨⟨(R u11 Z536 11),Z4974,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u32 Z1578 32),Z5584,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),Z6480,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,Z7110,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5054,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1857 98),Z5751,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2749,(R Z6660 u116 116),Z2749,Z2749⟩,⟨Z3663,Z7270,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4754,Z7665,(R u65 Z233 65)⟩,⟨(R u83 Z1192 83),Z5302,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6006 u116 116),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3044,Z6855,Z3044,Z3044⟩⟩,⟨⟨Z406,Z4920,(R Z7805 u116 116),Z406⟩,⟨(R u96 Z1446 96),Z5473,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z6178,Z2295,Z2295⟩,⟨Z3260,(R Z6988 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u77 Z648 77),Z4992,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1629 32),Z5649,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2475 112),(R Z6524 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R Z7147 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5096,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1913,Z5801,Z1913,Z1913⟩,⟨Z2827,Z6710,Z2827,Z2827⟩,⟨Z3733,(R Z7501 u89 89),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7533 u116 116),(R u1 Z37 1)⟩,⟨Z1070,Z5194,Z1070,Z1070⟩,⟨Z1989,Z5834,Z1989,Z1989⟩,⟨(R (R Z2888 u116 116) u118 118),Z6739,(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z283,Z4805,(R Z7703 u89 89),Z283⟩,⟨(R (R Z1278 u17 17) u57 57),Z5353,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u98 Z2176 98),(R Z6058 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3115,(R Z6877 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z484,Z4940,(R (R Z7833 u116 116) u118 118),Z484⟩,⟨(R Z1514 u89 89),Z5520,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2349 48),Z6228,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,(R Z7024 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u13 13),Z5017,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u98 Z1749 98),Z5702,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6602,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3553,(R Z7209 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3871,Z7549,Z158⟩,⟨Z1121,Z5230,Z1121,Z1121⟩,⟨Z2021,Z5863,Z2021,Z2021⟩,⟨(R u50 Z2964 50),Z6762,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z315,Z4857,(R (R Z7721 u89 89) u116 116),Z315⟩,⟨Z1350,Z5376,Z1350,Z1350⟩,⟨Z2226,Z6098,Z2226,Z2226⟩,⟨Z3155,Z6909,Z3155,Z3155⟩⟩,⟨⟨(R u11 Z516 11),Z4960,Z7851,(R u11 Z516 11)⟩,⟨(R u96 Z1556 96),Z5561,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z6452 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,Z7049,Z3375,Z3375⟩⟩,⟨⟨(R Z748 u13 13),Z5042,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5731,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R Z2653 u51 51),(R Z6636 u118 118),(R Z2653 u51 51),(R Z2653 u51 51)⟩,⟨Z3620,(R (R Z7243 u89 89) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4739,Z7565,(R u1 Z195 1)⟩,⟨Z1164,Z5273,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z5954,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,(R Z6824 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z353,Z4905,(R Z7786 u116 116),Z353⟩,⟨(R (R Z1409 u75 75) u89 89),Z5422,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6146 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,Z6956,Z3222,Z3222⟩⟩,⟨⟨(R u11 Z568 11),Z4978,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u32 Z1582 32),Z5597,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z6488,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3418,Z7116,Z3418,Z3418⟩⟩,⟨⟨(R u50 Z902 50),Z5058,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1873,Z5771,Z1873,Z1873⟩,⟨(R u50 Z2753 50),(R Z6672 u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3670,Z7276,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z4760,Z7670,Z247⟩,⟨(R u32 Z1212 32),Z5312,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2121,Z6014,Z2121,Z2121⟩,⟨Z3049,Z6860,Z3049,Z3049⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4924,(R Z7809 u118 118),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u96 Z1456 96),Z5479,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2319 u13 13),(R Z6190 u89 89),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7003 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z653 77),Z4996,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1643 96),Z5665,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),(R Z6532 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3460,Z7156,Z3460,Z3460⟩⟩,⟨⟨Z989,Z5107,Z989,Z989⟩,⟨(R Z1923 u97 97),Z5809,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2833,Z6717,Z2833,Z2833⟩,⟨Z3760,(R Z7506 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3855,Z7537,(R u1 Z43 1)⟩,⟨(R Z1089 u81 81),Z5198,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1996,Z5842,Z1996,Z1996⟩,⟨(R u113 Z2921 113),Z6744,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4814,(R Z7708 u89 89),(R Z294 u66 66)⟩,⟨Z1313,Z5358,Z1313,Z1313⟩,⟨(R u98 Z2182 98),Z6074,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6887,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z492,Z4944,(R Z7837 u116 116),Z492⟩,⟨(R u32 Z1522 32),Z5534,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R Z6358 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,(R Z7028 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z697,Z5021,Z697,Z697⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5707,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6612 u118 118),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3560,Z7213,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z162,Z3875,(R Z7553 u116 116),Z162⟩,⟨Z1127,Z5236,Z1127,Z1127⟩,⟨Z2027,Z5869,Z2027,Z2027⟩,⟨Z2978,Z6797,Z2978,Z2978⟩⟩,⟨⟨Z323,Z4870,(R (R Z7725 u89 89) u118 118),Z323⟩,⟨(R Z1354 u89 89),Z5389,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨Z3163,Z6913,Z3163,Z3163⟩⟩,⟨⟨(R u11 Z522 11),Z4966,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1560 96),Z5565,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),Z6466,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z7086,Z3384,Z3384⟩⟩,⟨⟨Z777,Z5046,Z777,Z777⟩,⟨Z1828,Z5741,Z1828,Z1828⟩,⟨(R u113 Z2724 113),Z6644,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3647,(R Z7260 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4745,(R (R Z7637 u89 89) u116 116),(R u1 Z207 1)⟩,⟨(R u83 Z1180 83),Z5284,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2073 112),Z5964,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6833 u89 89) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z366,Z4909,(R Z7790 u118 118),Z366⟩,⟨(R u32 Z1420 32),Z5430,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),Z6154,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z6975,Z3234,Z3234⟩⟩,⟨⟨(R Z612 u75 75),Z4982,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1602 96),Z5611,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R Z6502 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,(R (R Z7123 u89 89) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5067,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5779,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2795,(R Z6682 u118 118),Z2795,Z2795⟩,⟨Z3699,(R Z7280 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z260,Z4769,(R Z7674 u116 116),Z260⟩,⟨(R u32 Z1219 32),Z5327,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2134 u97 97),Z6022,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3054,Z6865,Z3054,Z3054⟩⟩,⟨⟨(R u65 Z441 65),Z4928,(R Z7820 u116 116),(R u65 Z441 65)⟩,⟨Z1479,Z5486,Z1479,Z1479⟩,⟨(R u77 Z2330 77),Z6202,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7008,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u77 Z659 77),Z5000,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1647 96),Z5676,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z6576,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3512,(R Z7160 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z1015,Z5137,Z1015,Z1015⟩,⟨Z1934,Z5814,Z1934,Z1934⟩,⟨Z2837,Z6723,Z2837,Z2837⟩,⟨Z3764,Z7511,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3821,(R (R Z7517 u89 89) u118 118),(R u1 Z8 1)⟩,⟨(R u83 Z1023 83),Z5157,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u98 Z1955 98),Z5825,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2844,Z6728,Z2844,Z2844⟩⟩,⟨⟨Z267,Z4776,(R Z7679 u118 118),Z267⟩,⟨(R u96 Z1236 96),Z5337,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u34 34),Z6034,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3078,(R Z6870 u116 116),Z3078,Z3078⟩⟩,⟨⟨Z473,Z4933,(R Z7825 u118 118),Z473⟩,⟨(R u77 Z1500 77),Z5503,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u77 Z2337 77),(R Z6214 u118 118),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3319,(R Z7017 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z666 77),Z5009,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1652 96),Z5686,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3524,(R Z7165 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,Z7542,(R u1 Z101 1)⟩,⟨Z1101,Z5205,Z1101,Z1101⟩,⟨Z2014,Z5856,Z2014,Z2014⟩,⟨(R u113 Z2936 113),Z6755,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z300,Z4822,(R Z7714 u89 89),Z300⟩,⟨Z1327,Z5366,Z1327,Z1327⟩,⟨Z2203,(R Z6084 u118 118),Z2203,Z2203⟩,⟨Z3143,Z6894,Z3143,Z3143⟩⟩,⟨⟨Z504,Z4949,(R Z7842 u116 116),Z504⟩,⟨(R u32 Z1533 32),Z5543,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R Z6380 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z706 77),Z5032,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5721,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 Z2640 50),Z6622,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3595,(R Z7232 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z186,Z3884,(R Z7558 u118 118),Z186⟩,⟨(R Z1144 u118 118),Z5250,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u48 Z2044 48),Z5883,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,Z6802,Z2991,Z2991⟩⟩,⟨⟨Z336,Z4890,(R Z7777 u118 118),Z336⟩,⟨(R u11 Z1363 11),Z5403,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R Z2241 u75 75),(R Z6128 u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3190,(R Z6948 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u11 Z532 11),Z4971,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R u32 Z1575 32),Z5581,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R Z6475 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,Z7091,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5051,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1845 98),Z5748,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2746 50),(R (R Z6654 u116 116) u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3658,(R Z7267 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4751,Z7660,(R u65 Z227 65)⟩,⟨Z1188,Z5299,Z1188,Z1188⟩,⟨(R Z2105 u33 33),Z5998,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3035,(R Z6851 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z403,Z4915,Z7802,Z403⟩,⟨(R u96 Z1440 96),Z5466,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z6164,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3251,(R Z6985 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u77 Z645 77),Z4988,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1607 96),Z5638,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7144,Z3436,Z3436⟩⟩,⟨⟨(R u83 Z971 83),Z5092,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1906,Z5788,Z1906,Z1906⟩,⟨(R (R Z2810 u51 51) u53 53),Z6700,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3707,(R Z7285 u118 118),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7521 u89 89),(R u65 Z28 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5189,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u98 Z1968 98),Z5831,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2865,Z6734,Z2865,Z2865⟩⟩,⟨⟨Z277,Z4799,(R (R Z7699 u89 89) u116 116),Z277⟩,⟨(R u96 Z1244 96),Z5345,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2169,Z6048,Z2169,Z2169⟩,⟨Z3105,(R Z6874 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z479,Z4937,Z7829,Z479⟩,⟨Z1507,Z5508,Z1507,Z1507⟩,⟨(R u77 Z2341 77),Z6222,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3323,Z7021,Z3323,Z3323⟩⟩,⟨⟨(R u77 Z670 77),Z5014,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1656 96),Z5695,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6596,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3531,Z7206,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z153,Z3868,(R Z7546 u116 116),Z153⟩,⟨Z1114,Z5223,Z1114,Z1114⟩,⟨Z2018,Z5860,Z2018,Z2018⟩,⟨Z2959,(R Z6759 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z309,Z4843,(R (R (R Z7718 u89 89) u116 116) u118 118),Z309⟩,⟨Z1333,Z5373,Z1333,Z1333⟩,⟨(R u11 Z2209 11),Z6092,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3152,Z6905,Z3152,Z3152⟩⟩,⟨⟨(R Z510 u66 66),Z4956,(R Z7846 u118 118),(R Z510 u66 66)⟩,⟨(R u96 Z1547 96),Z5549,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),Z6398,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,Z7045,Z3359,Z3359⟩⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨Z1808,Z5727,Z1808,Z1808⟩,⟨Z2646,(R Z6630 u116 116),Z2646,Z2646⟩,⟨Z3616,(R Z7240 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4734,Z7562,(R (R Z190 u66 66) u67 67)⟩,⟨Z1148,Z5257,Z1148,Z1148⟩,⟨(R u112 Z2058 112),Z5938,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2997 u114 114),Z6821,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4901,(R Z7783 u116 116),(R Z348 u67 67)⟩,⟨(R u11 Z1379 11),Z5414,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u48 Z2249 48),Z6140,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u118 118),(R Z6953 u116 116),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u11 Z538 11),Z4975,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u32 Z1579 32),Z5585,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z6482,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,Z7111,Z3412,Z3412⟩⟩,⟨⟨Z883,Z5055,Z883,Z883⟩,⟨(R u98 Z1859 98),Z5760,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2750,(R Z6664 u116 116),Z2750,Z2750⟩,⟨Z3665,Z7271,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4755,(R Z7667 u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u83 Z1193 83),Z5307,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2110,(R Z6008 u116 116),Z2110,Z2110⟩,⟨Z3046,Z6856,Z3046,Z3046⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4921,(R Z7806 u116 116),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u96 Z1450 96),Z5475,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2306,Z6180,Z2306,Z2306⟩,⟨Z3261,(R Z6989 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u77 Z650 77),Z4993,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1632 32),Z5652,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2476 112),(R Z6526 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,Z7150,Z3454,Z3454⟩⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5101,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨(R Z1919 u97 97),Z5803,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2828,Z6712,Z2828,Z2828⟩,⟨Z3756,Z7503,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3831,(R Z7534 u118 118),(R u1 Z38 1)⟩,⟨Z1072,Z5195,Z1072,Z1072⟩,⟨Z1990,Z5836,Z1990,Z1990⟩,⟨(R Z2890 u118 118),Z6740,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z287,Z4807,(R Z7705 u89 89),Z287⟩,⟨(R (R Z1279 u17 17) u57 57),Z5355,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u98 Z2177 98),(R Z6060 u89 89),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3121,Z6879,Z3121,Z3121⟩⟩,⟨⟨Z488,Z4941,(R (R Z7834 u116 116) u118 118),Z488⟩,⟨Z1519,Z5524,Z1519,Z1519⟩,⟨(R u48 Z2350 48),Z6230,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,(R Z7025 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z693 u13 13),Z5018,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5704,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6606 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3555,(R Z7210 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,Z3872,Z7550,Z159⟩,⟨Z1122,Z5231,Z1122,Z1122⟩,⟨Z2022,Z5864,Z2022,Z2022⟩,⟨(R u50 Z2966 50),Z6763,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z316,Z4858,(R (R Z7722 u89 89) u116 116),Z316⟩,⟨Z1351,Z5377,Z1351,Z1351⟩,⟨Z2227,Z6100,Z2227,Z2227⟩,⟨Z3156,Z6910,Z3156,Z3156⟩⟩,⟨⟨(R u11 Z518 11),Z4961,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1557 96),Z5562,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z6458,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3376,Z7051,Z3376,Z3376⟩⟩,⟨⟨(R u77 Z764 77),Z5043,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5738,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2718 113),Z6638,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3642,(R Z7244 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4740,Z7566,(R u1 Z200 1)⟩,⟨(R Z1173 u19 19),Z5277,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2067 112),Z5956,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,Z6826,Z3006,Z3006⟩⟩,⟨⟨Z354,Z4906,(R Z7787 u118 118),Z354⟩,⟨Z1413,Z5423,Z1413,Z1413⟩,⟨(R u48 Z2261 48),(R Z6148 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,Z6957,Z3228,Z3228⟩⟩,⟨⟨(R u11 Z569 11),Z4979,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1599 96),Z5602,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z6492,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3422,(R Z7120 u89 89),Z3422,Z3422⟩⟩,⟨⟨(R u50 Z903 50),Z5061,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5775,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2754,(R Z6674 u118 118),Z2754,Z2754⟩,⟨Z3672,Z7277,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z249,Z4762,Z7671,Z249⟩,⟨(R u32 Z1215 32),Z5317,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2130 u97 97),Z6016,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3050,Z6861,Z3050,Z3050⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4925,Z7813,(R u11 (R u1 Z421 1) 11)⟩,⟨(R u96 Z1457 96),Z5480,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,(R Z6192 u89 89),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7004 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z656 77),Z4997,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1644 96),Z5666,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),Z6570,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3464,Z7157,Z3464,Z3464⟩⟩,⟨⟨Z1001,Z5125,Z1001,Z1001⟩,⟨Z1924,Z5810,Z1924,Z1924⟩,⟨Z2834,Z6719,Z2834,Z2834⟩,⟨Z3761,(R Z7507 u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3856,Z7538,(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),Z5200,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2004,Z5849,Z2004,Z2004⟩,⟨(R u113 Z2924 113),Z6746,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4816,(R Z7709 u89 89),(R Z295 u66 66)⟩,⟨Z1315,Z5360,Z1315,Z1315⟩,⟨Z2185,Z6076,Z2185,Z2185⟩,⟨Z3133,Z6889,Z3133,Z3133⟩⟩,⟨⟨Z495,Z4945,(R Z7838 u116 116),Z495⟩,⟨(R u32 Z1523 32),Z5536,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z6366,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R Z7029 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z702 77),Z5028,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6614,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3561,Z7214,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z163,Z3878,(R Z7554 u116 116),Z163⟩,⟨Z1133,Z5240,Z1133,Z1133⟩,⟨Z2028,Z5870,Z2028,Z2028⟩,⟨Z2982,Z6798,Z2982,Z2982⟩⟩,⟨⟨Z326,Z4873,(R Z7728 u89 89),Z326⟩,⟨(R Z1355 u89 89),Z5390,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2237 u75 75),Z6116,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3180,Z6914,Z3180,Z3180⟩⟩,⟨⟨(R u11 Z525 11),Z4967,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u96 Z1561 96),Z5573,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),Z6468,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z7087,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5047,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1837,Z5742,Z1837,Z1837⟩,⟨(R u113 Z2725 113),Z6646,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3649,Z7262,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4746,(R (R Z7638 u89 89) u118 118),(R u1 Z213 1)⟩,⟨(R u83 Z1181 83),Z5286,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2074 112),Z5974,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6834 u89 89) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4910,(R Z7797 u116 116),Z377⟩,⟨(R u32 Z1426 32),Z5436,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6156,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3235,(R Z6976 u116 116),Z3235,Z3235⟩⟩,⟨⟨(R Z613 u75 75),Z4983,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1603 96),Z5612,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z6506 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3428,(R Z7125 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5068,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5780,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2796,(R Z6684 u118 118),Z2796,Z2796⟩,⟨Z3701,(R Z7281 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z261,Z4770,(R Z7675 u116 116),Z261⟩,⟨(R u32 Z1221 32),Z5328,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2135 u97 97),Z6026,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3067,Z6866,Z3067,Z3067⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4929,(R Z7821 u116 116),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1484,Z5487,Z1484,Z1484⟩,⟨Z2333,Z6204,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7009,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u77 Z660 77),Z5001,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1648 96),Z5678,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),(R Z6578 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3515,(R Z7161 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u83 Z1016 83),Z5138,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z1946 u34 34),Z5815,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2838,Z6724,Z2838,Z2838⟩,⟨Z3799,(R Z7513 u89 89),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38142 ok38142)
