import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s20989 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1107967980832997398) (lf 1204363) (lf 1204363)) (node (lf 134702859460787) (lf 1126015366570393682) (lf 134702859460787) (lf 134702859460787)) (lf 1126020317460381850) (lf 3539313)) (node (node (lf 14161240211) (lf 5682272792713718054926) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 909820590599782442) (lf 105015911211163) (lf 105015911211163)) (lf 15772246187) (lf 918823944650850332)) (node (node (lf 10671579287) (lf 9224065673668950442006) (lf 10671579287) (lf 10671579287)) (lf 1614019) (lf 1144050661371822262) (lf 1144009973803499566)) (node (node (lf 130304007577765) (lf 765696606430642202) (lf 130304007577765) (lf 130304007577765)) (lf 5436416017) (lf 3244315) (lf 1135024766928781398))) (node (node (node (lf 10403029131) (lf 1098969577671262246) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 7748434242956652068902) (lf 135802102669491) (lf 135802102669491)) (lf 1761439) (lf 3416479)) (node (node (lf 47832447000599) (lf 9076491716680959082510) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 9076689894855773044786) (lf 8389107771) (lf 8389107771)) (lf 9298240007367613317292) (lf 927831144039825438)) (node (node (lf 125905692598437) (lf 7453250300183650320406) (lf 125905692598437) (lf 125905692598437)) (lf 1477229061658452038) (lf 1702429936633724986) (lf 963870386754863158)) (node (node (lf 61026049810447) (lf 909811794506760218) (lf 61026049810447) (lf 61026049810447)) (lf 134704470319301) (lf 3309867) (lf 7600770210677578252312))) (node (node (node (lf 774704907479523466) (lf 108860778856518) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639543) (lf 9002902911963730853926) (lf 8120639543) (lf 8120639543)) (lf 1597603) (lf 810737552788455440)) (node (node (lf 101165338640520) (lf 9224119712466432475150) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 7748542346939895201862) (lf 1564735) (lf 1564735)) (lf 16577880275) (lf 927833893154439208)) (node (node (lf 92919941079177) (lf 7748542320551616135190) (lf 92919941079177) (lf 92919941079177)) (lf 8634058123378647646346) (lf 139105067245805) (lf 1116994973108994106)) (node (node (lf 7583703085) (lf 107763549372458) (lf 7583703085) (lf 7583703085)) (lf 135804116164807) (lf 3522881) (lf 9297978755151535980574))) (node (node (node (lf 927828394321764490) (lf 765703205513674790) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9150418326558640242840) (lf 882803394908405802) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 974887) (lf 878304192119652376)) (node (node (lf 8043618171440365453450) (lf 7748542316153569624078) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12819292319) (lf 139104664461525) (lf 810743601377476654)) (node (node (lf 163831125213227) (lf 90170289143834) (lf 163831125213227) (lf 163831125213227)) (lf 61028197556295) (lf 1056895) (lf 963883580894396494)) (node (node (lf 32439284441139) (lf 111063829086282) (lf 32439284441139) (lf 32439284441139)) (lf 51133398212635) (lf 3342675) (lf 108861047504966)))) (node (node (node (node (lf 1597587) (lf 91270472073254) (lf 1597587) (lf 1597587)) (node (lf 846777897163571364) (lf 1126034058268065908) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241820749) (lf 3408249)) (node (node (lf 3557007385) (lf 6567716508253387145230) (lf 3557007385) (lf 3557007385)) (node (lf 138001260109995) (lf 9076743933653255077930) (lf 138001260109995) (lf 138001260109995)) (lf 68727060930605) (lf 963859940924637212)) (node (node (lf 105014031999119) (lf 1062939682080129046) (lf 105014031999119) (lf 105014031999119)) (lf 117111747322053) (lf 113643749955258445950812216) (lf 927840490224205876)) (node (node (lf 130303739076749) (lf 7453286331179692605466) (lf 130303739076749) (lf 130303739076749)) (lf 185823237144659) (lf 3490077) (lf 1144046257687216240))) (node (node (node (lf 11476787339) (lf 891806193835098154) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 9224173768856100552742) (lf 135801968418983) (lf 135801968418983)) (lf 1144034166482518174) (lf 3359103)) (node (node (lf 100615582834835) (lf 107763146539022) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 9076707909254282559538) (lf 8389107757) (lf 8389107757)) (lf 69826438094895) (lf 963877533244899358)) (node (node (lf 1026919682362613922) (lf 7305712376390724501526) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13490495625) (lf 139105067032763) (lf 1116992774085738550)) (node (node (lf 105015105904783) (lf 9076743924857162055706) (lf 105015105904783) (lf 105015105904783)) (lf 134154714497220) (lf 3195187) (lf 7379517368183718068248))) (node (node (node (lf 918828892453732493) (lf 90169484083214) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825541145) (lf 909818391576526886) (lf 3825541145) (lf 3825541145)) (lf 1876165) (lf 927831143100301328)) (node (node (lf 50029859676187) (lf 7748398200965493506062) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 9076743949046417866822) (lf 8523341883) (lf 8523341883)) (lf 16309182643) (lf 1135014319756378152)) (node (node (lf 12416524455) (lf 9076743922658138800150) (lf 12416524455) (lf 12416524455)) (lf 1495254456089575501) (lf 139104597409980) (lf 918844288233209928)) (node (node (lf 11879702701) (lf 1098971778573565994) (lf 11879702701) (lf 11879702701)) (lf 14430036119) (lf 3260747) (lf 9298113888429124780108))) (node (node (node (lf 10035389090458612408334) (lf 91268861247526) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67623924949035) (lf 9076599818465178959914) (lf 67623924949035) (lf 67623924949035)) (lf 16174882985) (lf 954870333587488792)) (node (node (lf 103914386186381) (lf 945833994456023054) (lf 103914386186381) (lf 103914386186381)) (lf 17114325151) (lf 9150688575524852891828) (lf 918829992434565166)) (node (node (lf 8633859947400709554314) (lf 6567788572444494970906) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12322920481182758518798) (lf 3285391) (lf 1117005968225271886)) (node (node (lf 102816619602099) (lf 135253084897398) (lf 102816619602099) (lf 102816619602099)) (lf 67626072629275) (lf 3318163) (lf 765690011105705998)))) (node (node (node (node (lf 110512261177481) (lf 11006967918) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675319574692) (lf 7305676356389798494246) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6241755165) (lf 3187075)) (node (node (lf 5704687641) (lf 9076473702282449567758) (lf 5704687641) (lf 5704687641)) (node (lf 9224227824150620029098) (lf 9076897056040585953322) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139104396091565) (lf 774708756708950046)) (node (node (lf 270365) (lf 882796796496363542) (lf 270365) (lf 270365)) (lf 1630279) (lf 16712130745) (lf 1116991674574110772)) (node (node (lf 8707655931444491223180) (lf 107762475188250) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8929206034056162730178) (lf 3473695) (lf 1144052856904466556))) (node (node (node (lf 13624500363) (lf 108864805601350) (lf 13624500363) (lf 13624500363)) (node (lf 7010591510958326464662) (lf 107763280494630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990885) (lf 3473791)) (node (node (lf 819742003801809042) (lf 1107975677817045006) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107357) (lf 9076861031641613434930) (lf 12685107357) (lf 12685107357)) (lf 13577380161132188794928) (lf 1134996726899245086)) (node (node (lf 100617059377319) (lf 9002812831175090257942) (lf 100617059377319) (lf 100617059377319)) (lf 181424653697099) (lf 9372081034555501002938) (lf 900822190994817082)) (node (node (lf 855780697969082510) (lf 9224480007033692536858) (lf 855780697969082510) (lf 855780697969082510)) (lf 47834326425623) (lf 3326259) (lf 9371765728147973521432))) (node (node (node (lf 43433863553039) (lf 1107963583054921742) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 9076743931454231822374) (lf 12416639129) (lf 12416639129)) (lf 15906676901) (lf 1144003925214478352)) (node (node (lf 1270064576834289691) (lf 7453286324582622838798) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228243487) (lf 945866979804856394) (lf 4228243487) (lf 4228243487)) (lf 66528305913909) (lf 819749701120606252)) (node (node (lf 101716168319113) (lf 9076897045045469675542) (lf 101716168319113) (lf 101716168319113)) (lf 130305886822541) (lf 14093889002893577470014) (lf 963880282359513160)) (node (node (lf 11879686313) (lf 891810593760657458) (lf 11879686313) (lf 11879686313)) (lf 5973401685) (lf 3457357) (lf 13154680865))) (node (node (node (lf 79724123619464) (lf 891806194103533610) (lf 79724123619464) (lf 79724123619464)) (node (lf 94905178124558541550600218) (lf 1098986072627380266) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131956697792680) (lf 1135014318682636312)) (node (node (lf 12617752716) (lf 1125977980356378638) (lf 12617752716) (lf 12617752716)) (lf 96718788214909369626001440) (lf 69827109511223) (lf 954870335063883822)) (node (node (lf 1351139265865973805) (lf 7748380193164053757978) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 13893165199) (lf 3547567) (lf 1117009266760155220)) (node (node (lf 8929043885775664726162) (lf 1107994370991112262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14698569883) (lf 3473761) (lf 78074453278734)))) (node (node (node (node (lf 109962438246537) (lf 107763280707622) (lf 109962438246537) (lf 109962438246537)) (node (lf 65424633258007) (lf 9076563787469136674854) (lf 65424633258007) (lf 65424633258007)) (lf 2089179) (lf 3309947)) (node (node (lf 696373) (lf 7305604285601620901902) (lf 696373) (lf 696373)) (node (lf 1548349) (lf 1126007670928523314) (lf 1548349) (lf 1548349)) (lf 9298240007368016167084) (lf 837759151492251678)) (node (node (lf 1368227) (lf 747680008897871894) (lf 1368227) (lf 1368227)) (lf 113263121064130) (lf 69827377979483) (lf 900819991971561526)) (node (node (lf 26941189349415) (lf 7748524308352129875994) (lf 26941189349415) (lf 26941189349415)) (lf 1744981) (lf 3522857) (lf 5829873772398985314328))) (node (node (node (lf 95118293082253) (lf 137452107923578) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653868811560468630) (lf 7453376409769309945894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925315) (lf 734173610343907344)) (node (node (lf 963870386419851410) (lf 7453232281387094294542) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 9224480020227832070194) (lf 16980091061) (lf 16980091061)) (lf 16846332147) (lf 810740302842593320)) (node (node (lf 1333096279248805926) (lf 1098986071285202966) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 129207314800843) (lf 68727732084845) (lf 954870335869190202)) (node (node (lf 3288719405) (lf 891803996690890790) (lf 3288719405) (lf 3288719405)) (lf 12618104419557713690646) (lf 3375425) (lf 9298113862040845713436))) (node (node (node (lf 113809185431691) (lf 13154680972) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622837) (lf 1107976775717994534) (lf 16711622837) (lf 16711622837)) (lf 974959) (lf 783715955561054232)) (node (node (lf 120409073885339) (lf 1107993270003089422) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 1108000964973805650) (lf 12819325103) (lf 12819325103)) (lf 139104664576213) (lf 963864889196724268)) (node (node (lf 12416524425) (lf 801730903960600602) (lf 12416524425) (lf 12416524425)) (lf 129756131000460) (lf 140204578889919) (lf 963882481382768716)) (node (node (lf 16174686377) (lf 1098976176620077106) (lf 16174686377) (lf 16174686377)) (lf 5973385289) (lf 3195219) (lf 108859033698337))) (node (node (node (lf 10403111059) (lf 108861047291974) (lf 10403111059) (lf 10403111059)) (node (lf 138001394393243) (lf 891806192090267690) (lf 138001394393243) (lf 138001394393243)) (lf 15906726091) (lf 819744752848519196)) (node (node (lf 10551816850933027127318) (lf 7305604289999667413014) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1548473) (lf 140204444672183) (lf 1080959579020197934)) (node (node (lf 95119232770189) (lf 882798995788087322) (lf 95119232770189) (lf 95119232770189)) (lf 7583965263) (lf 3490065) (lf 981902379597906006)) (node (node (lf 7852171315) (lf 1126010968523882570) (lf 7852171315) (lf 7852171315)) (lf 138003407855819) (lf 3441009) (lf 747680010642702358))))) (node (node (node (node (node (lf 1335435) (lf 90170289356826) (lf 1335435) (lf 1335435)) (node (lf 134702322573477) (lf 134151425392750) (lf 134702322573477) (lf 134702322573477)) (lf 6241869909) (lf 3178869)) (node (node (lf 14161436819) (lf 738672811790483470) (lf 14161436819) (lf 14161436819)) (node (lf 138001528610987) (lf 9076707904856236048426) (lf 138001528610987) (lf 138001528610987)) (lf 1126029664986939562) (lf 927831143905607708)) (node (node (lf 105014032031887) (lf 747687708163620886) (lf 105014032031887) (lf 105014032031887)) (lf 1630403) (lf 1117028513516011702) (lf 819754099167117364)) (node (node (lf 130304007577741) (lf 9224137733462011756570) (lf 130304007577741) (lf 130304007577741)) (lf 7583965201) (lf 3277083) (lf 1144031964036055126))) (node (node (node (lf 11476770955) (lf 1107976776926019622) (lf 11476770955) (lf 11476770955)) (node (lf 105015642841255) (lf 801732000519438374) (lf 105015642841255) (lf 105015642841255)) (lf 2089167) (lf 3441021)) (node (node (lf 47832447049751) (lf 9224065669270903930894) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 9224263847445717893170) (lf 4094074925) (lf 4094074925)) (lf 69826572574799) (lf 954852741804097566)) (node (node (lf 810742502202319010) (lf 765694407407386646) (lf 810742502202319010) (lf 810742502202319010)) (lf 13490512069) (lf 140204713140443) (lf 963877534855512118)) (node (node (lf 61026049777679) (lf 9076707896060143026202) (lf 61026049777679) (lf 61026049777679)) (lf 134154714497220) (lf 3326251) (lf 9297870665461944008728))) (node (node (node (lf 918820095555379338) (lf 1098987169857306694) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825639465) (lf 9076689888258703278118) (lf 3825639465) (lf 3825639465)) (lf 1089999767986520226) (lf 819744752043212816)) (node (node (lf 12349284488) (lf 6567806580245934718990) (lf 12349284488) (lf 12349284488)) (node (lf 4228341815) (lf 909835983762571334) (lf 4228341815) (lf 4228341815)) (lf 16577880243) (lf 963862690173468712)) (node (node (lf 11342766245) (lf 9076707893861119770646) (lf 11342766245) (lf 11342766245)) (lf 8634058124478159274122) (lf 139105067245757) (lf 1135009371618508858)) (node (node (lf 3288670225) (lf 891806195714146346) (lf 3288670225) (lf 3288670225)) (lf 118211661586583) (lf 3547567) (lf 7527109346167288709164))) (node (node (node (lf 927837190414786698) (lf 801732002532704294) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 7305712387385840779306) (lf 1531963) (lf 1531963)) (lf 581671) (lf 900827138058944536)) (node (node (lf 8043618172539877081226) (lf 909805197436993550) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 17114325175) (lf 139104664330421) (lf 819750800632234030)) (node (node (lf 163831125229611) (lf 1098968479367594010) (lf 163831125229611) (lf 163831125229611)) (lf 43435743043599) (lf 1056893) (lf 963883583041880142)) (node (node (lf 168228903354419) (lf 115461875597394) (lf 168228903354419) (lf 168228903354419)) (lf 67626072694859) (lf 3359063) (lf 9396355182)))) (node (node (node (node (lf 106663500726410) (lf 97867541839922) (lf 106663500726410) (lf 106663500726410)) (node (lf 9002857885867424759972) (lf 1126035157779693686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389369941) (lf 3424633)) (node (node (lf 5704491033) (lf 7305586271203111387150) (lf 5704491033) (lf 5704491033)) (node (lf 138001260109979) (lf 9224317886243199926314) (lf 138001260109979) (lf 138001260109979)) (lf 62129722466349) (lf 1144003926019784732)) (node (node (lf 10671546511) (lf 90170020708374) (lf 10671546511) (lf 10671546511)) (lf 1026932878649893058) (lf 13872528070710259286072) (lf 954862087988478004)) (node (node (lf 130304812884109) (lf 7748434236359582302234) (lf 130304812884109) (lf 130304812884109)) (lf 185823505580115) (lf 3359007) (lf 1135043456478969976))) (node (node (node (lf 13624270987) (lf 107764086014002) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 891820489499525158) (lf 135801968418967) (lf 135801968418967)) (lf 663585) (lf 3383707)) (node (node (lf 118207768879251) (lf 891802895702867982) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 9224281861844227407922) (lf 8389107741) (lf 8389107741)) (lf 13577380161132323242032) (lf 981874339568369694)) (node (node (lf 1026919682631049378) (lf 7453286328980669349910) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 110514207752328) (lf 140204578660539) (lf 1135007172595253302)) (node (node (lf 7010555477762724118670) (lf 9224317877447106904090) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16376307908) (lf 3227955) (lf 7600878297068635340824))) (node (node (node (lf 1171471) (lf 747675612864626702) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 9076707902657212792870) (lf 8120639513) (lf 8120639513)) (lf 1876133) (lf 963859940119330832)) (node (node (lf 50031738724379) (lf 765690009360875534) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 9224317901636362715206) (lf 4228309039) (lf 4228309039)) (lf 2007157) (lf 1144006675268616232)) (node (node (lf 11342766217) (lf 9224317875248083648534) (lf 11342766217) (lf 11342766217)) (lf 130305886871749) (lf 2089087) (lf 927851485340483656)) (node (node (lf 11879702697) (lf 1107978977828323370) (lf 11879702697) (lf 11879702697)) (lf 16577650839) (lf 3293515) (lf 747675612126429198))) (node (node (node (lf 79724190736521) (lf 1098969577939697702) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949019) (lf 891820489767960618) (lf 67623924949019) (lf 67623924949019)) (lf 16711753897) (lf 963859940656201752)) (node (node (lf 10537353356) (lf 9224317870850037137422) (lf 10537353356) (lf 10537353356)) (lf 9371806279240076607646) (lf 9298262528114529304756) (lf 927837191689322542)) (node (node (lf 8633913990596238000266) (lf 882796796764799002) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13893198023) (lf 3350935) (lf 1135020366734786638)) (node (node (lf 100617462112403) (lf 137452108152954) (lf 100617462112403) (lf 100617462112403)) (lf 12765696388745191374874) (lf 3375457) (lf 107761670094862)))) (node (node (node (node (lf 110512261243017) (lf 134151425556596) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 7453250308979743342630) (lf 1499191) (lf 1499191)) (lf 8389369885) (lf 3219847)) (node (node (lf 434205) (lf 6125012664882062114830) (lf 434205) (lf 434205)) (node (lf 9224227824150620029082) (lf 891820490304831538) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132507057627309) (lf 783715955963707422)) (node (node (lf 270361) (lf 7305658333195195957270) (lf 270361) (lf 270361)) (lf 47834058006599) (lf 16712114361) (lf 1135006073083625524)) (node (node (lf 8707709976289488486540) (lf 1107993270808395802) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8929188018558074372242) (lf 3490079) (lf 5829855753602429288464))) (node (node (node (lf 95117487743115) (lf 115461875368018) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925158) (lf 1098986072358944806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876163) (lf 3506559)) (node (node (lf 963857191877664914) (lf 6567788565847425204238) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091067) (lf 1107983372787761202) (lf 16980091067) (lf 16980091067)) (lf 16175177905) (lf 1144003926154002462)) (node (node (lf 95668787273890) (lf 9076599807470062682134) (lf 95668787273890) (lf 95668787273890)) (lf 181425459003467) (lf 9372081034554964132026) (lf 918836589504331834)) (node (node (lf 855780697969049742) (lf 765703207124287526) (lf 855780697969049742) (lf 855780697969049742)) (lf 65426781003799) (lf 3359031) (lf 6715326497336932417564))) (node (node (node (lf 43433863667727) (lf 747680010911137814) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 9224317884044176670758) (lf 16711622839) (lf 16711622839)) (lf 16443547845) (lf 734172511369134104)) (node (node (lf 102815008792731) (lf 801718806379905038) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 9076743951245441122378) (lf 8523341871) (lf 8523341871)) (lf 68727329169461) (lf 900814494413422636)) (node (node (lf 12416524453) (lf 9224480004834669281302) (lf 12416524453) (lf 12416524453)) (lf 129756131049668) (lf 14093889002893577404478) (lf 1080973872671359048)) (node (node (lf 11879686289) (lf 909824992270172210) (lf 11879686289) (lf 11879686289)) (lf 5973401673) (lf 3490125) (lf 135250937036833))) (node (node (node (lf 96766755192972) (lf 1107978976217710634) (lf 96766755192972) (lf 96766755192972)) (node (lf 103916399648939) (lf 1107993271882137642) (lf 103916399648939) (lf 103916399648939)) (lf 136354744303784) (lf 734173611149213724)) (node (node (lf 1302559) (lf 6125012669280108625942) (lf 1302559) (lf 1302559)) (lf 1564861) (lf 66528440148023) (lf 963865988708352046)) (node (node (lf 97318390292645) (lf 747682207921127450) (lf 97318390292645) (lf 97318390292645)) (lf 113813011087502) (lf 3211535) (lf 1135023665269669972)) (node (node (lf 8929061900174174208146) (lf 945866983428735050) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 16846119115) (lf 3514795) (lf 1098956383531728910)))) (node (node (node (node (lf 109962438312073) (lf 891803994811842598) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424633159703) (lf 882803394639970342) (lf 65424633159703) (lf 65424633159703)) (lf 1794207) (lf 3342715)) (node (node (lf 1237015) (lf 7453178238191565750286) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 7453376416366379712562) (lf 4094124085) (lf 4094124085)) (lf 8855504637150434525356) (lf 878304192522305566)) (node (node (lf 1400995) (lf 9076545764274534137878) (lf 1400995) (lf 1400995)) (lf 117661167575234) (lf 69827377979451) (lf 918834390481076278)) (node (node (lf 26941189349391) (lf 891797395997245466) (lf 26941189349391) (lf 26941189349391)) (lf 7852433491) (lf 3195179) (lf 6715317487938654404632))) (node (node (node (lf 112710479126669) (lf 909835985507401798) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515577) (lf 7748524314949199642662) (lf 1515577) (lf 1515577)) (lf 1925283) (lf 756694357259911184)) (node (node (lf 10330573028833030774806) (lf 7748380186566983991310) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12684992669) (lf 108864805388358) (lf 12684992669) (lf 12684992669)) (lf 16443662547) (lf 819747502097350696)) (node (node (lf 162731479400489) (lf 1107993270539960342) (lf 162731479400489) (lf 162731479400489)) (lf 8634058124478226456770) (lf 114852675792889672658419804) (lf 963872585778118714)) (node (node (lf 3288719401) (lf 91270471860262) (lf 3288719401) (lf 3288719401)) (lf 14430134471) (lf 3440961) (lf 6715398556030482104350))) (node (node (node (lf 113811198713999) (lf 108862658150470) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416524441) (lf 1125991174495911974) (lf 12416524441) (lf 12416524441)) (lf 909383) (lf 810737553325326360)) (node (node (lf 120409073901723) (lf 7748524301755060109326) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9224480037820018114642) (lf 12819325087) (lf 12819325087)) (lf 139104933028053) (lf 1080958479508570156)) (node (node (lf 6789194545579406164104) (lf 107763146637338) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1695823) (lf 17114816703) (lf 1135019267223158860)) (node (node (lf 16174686353) (lf 1107983375874834482) (lf 16174686353) (lf 16174686353)) (lf 8120901717) (lf 3227987) (lf 82472768438294))) (node (node (node (lf 12013723795) (lf 1107994369380499526) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 9076689890457726533674) (lf 105015911276715) (lf 105015911276715)) (lf 15906726059) (lf 837759151358033948)) (node (node (lf 10551816850933027127310) (lf 7453178242589612261398) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 1548465) (lf 136905775308983) (lf 1116988376039227438)) (node (node (lf 130303739125925) (lf 7305676349792728727578) (lf 130303739125925) (lf 130303739125925)) (lf 5436465169) (lf 3211543) (lf 1080981569252753494)) (node (node (lf 101716973740197) (lf 115459727671378) (lf 101716973740197) (lf 101716973740197)) (lf 120410684874907) (lf 3457393) (lf 801723206171246614))))) (node (node (node (node (node (lf 1597579) (lf 107762475401242) (lf 1597579) (lf 1597579)) (node (lf 134702591025317) (lf 135250937036910) (lf 134702591025317) (lf 134702591025317)) (lf 6241869901) (lf 3309941)) (node (node (lf 945853788618670227) (lf 6124994650483552600078) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001528610971) (lf 9224281857446180896810) (lf 138001528610971) (lf 138001528610971)) (lf 1941613) (lf 954852741669879836)) (node (node (lf 10671579279) (lf 107763146604566) (lf 10671579279) (lf 10671579279)) (lf 1663171) (lf 1144050111280234678) (lf 837768497676632116)) (node (node (lf 103915460010125) (lf 882803393834663962) (lf 103915460010125) (lf 103915460010125)) (lf 1728595) (lf 3293467) (lf 1144034163059310682))) (node (node (node (lf 13624254603) (lf 1125991175435534374) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841239) (lf 9002812839971183280166) (lf 105015642841239) (lf 105015642841239)) (lf 1695903) (lf 3506557)) (node (node (lf 1252047979033067543) (lf 747687707626749966) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 7748542335944778924082) (lf 4094074909) (lf 4094074909)) (lf 69826572574767) (lf 954870333990141982)) (node (node (lf 8412526040113757855906) (lf 9076563778673043652630) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 110514274869385) (lf 140204713140411) (lf 981884785264377910)) (node (node (lf 97318524510351) (lf 9224281848650087874586) (lf 97318524510351) (lf 97318524510351)) (lf 14295908548) (lf 3506477) (lf 9371657641756916432920))) (node (node (node (lf 918828891648401546) (lf 1107994369112064070) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639449) (lf 9224263840848648126502) (lf 3825639449) (lf 3825639449)) (lf 1941733) (lf 837759150552727568)) (node (node (lf 1269787) (lf 882798994982780942) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9224281872839343685702) (lf 4228341807) (lf 4228341807)) (lf 16846315731) (lf 981877088682983464)) (node (node (lf 97318121824393) (lf 9224281846451064619030) (lf 97318121824393) (lf 97318121824393)) (lf 1679437) (lf 139105000128700) (lf 1144016570873266234)) (node (node (lf 7583703081) (lf 945849391242690602) (lf 7583703081) (lf 7583703081)) (lf 135804116164759) (lf 3424585) (lf 8855355991966666555450))) (node (node (node (lf 927837191354318991) (lf 107763280740390) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638576115755) (lf 7453286339975785627690) (lf 34638576115755) (lf 34638576115755)) (lf 16712081609) (lf 927831143637172248)) (node (node (lf 1286173) (lf 9076707889463073259534) (lf 1286173) (lf 1286173)) (lf 12819226783) (lf 9298276040563618513108) (lf 837765199141748782)) (node (node (lf 6862972516324592599178) (lf 1107975678622351386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 61028197556239) (lf 1056889) (lf 981897979403911246)) (node (node (lf 168229171789875) (lf 13154680942) (lf 168229171789875) (lf 168229171789875)) (lf 50033349713947) (lf 3424599) (lf 90169484050446)))) (node (node (node (node (lf 92919001391241) (lf 13154680968) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098981675520925874) (lf 6567806593440074252326) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 6241820701) (lf 3449251)) (node (node (lf 434201) (lf 7453160223793056235534) (lf 434201) (lf 434201)) (node (lf 138001260044443) (lf 1107978974741250090) (lf 138001260044443) (lf 138001260044443)) (lf 68726792233005) (lf 756694358199435294)) (node (node (lf 855771350710796430) (lf 1107975678353915926) (lf 855771350710796430) (lf 855771350710796430)) (lf 1026937276696404162) (lf 13872528070710125068344) (lf 963869287243235380)) (node (node (lf 6936768500368374268044) (lf 9076599809669085937690) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 185823505596499) (lf 3408159) (lf 1144050655733727352))) (node (node (node (lf 11476885643) (lf 891810591881609266) (lf 11476885643) (lf 11476885643)) (node (lf 135802505322647) (lf 909834888009039910) (lf 135802505322647) (lf 135802505322647)) (lf 12987084339227268874272) (lf 3408255)) (node (node (lf 100615985504407) (lf 909817294212382734) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 9076743938051301589042) (lf 12685107381) (lf 12685107381)) (lf 111225898279995991998988336) (lf 1080953531370700830)) (node (node (lf 1368103) (lf 7748434234160559046678) (lf 1368103) (lf 1368103)) (lf 1663051) (lf 9372081034555501134042) (lf 1135014320695902262)) (node (node (lf 855780697969082534) (lf 1107970178648227866) (lf 855780697969082534) (lf 855780697969082534)) (lf 1761367) (lf 3277107) (lf 7896026202248525037592))) (node (node (node (lf 25840603766799) (lf 801718808393170958) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 9224281855247157641254) (lf 12416639157) (lf 12416639157)) (lf 16443613413) (lf 963877532305375248)) (node (node (lf 50031738740763) (lf 9224137726864941989902) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 1107994367904038982) (lf 4228309023) (lf 4228309023)) (lf 68727597867093) (lf 783720904101576748)) (node (node (lf 97318121808009) (lf 1107967979624972310) (lf 97318121808009) (lf 97318121808009)) (lf 112713566560397) (lf 69827243729007) (lf 954873083104755784)) (node (node (lf 11879702673) (lf 1125993376337838122) (lf 11879702673) (lf 11879702673)) (lf 135804116066455) (lf 3342667) (lf 78072707817486))) (node (node (node (lf 97316511015049) (lf 1107976777194455078) (lf 97316511015049) (lf 97316511015049)) (node (lf 67623924883483) (lf 945863685296504874) (lf 67623924883483) (lf 67623924883483)) (lf 136355549839560) (lf 963877532842246168)) (node (node (lf 12617752730) (lf 1098956382189502478) (lf 12617752730) (lf 12617752730)) (lf 516129) (lf 2023543) (lf 927848737299611694)) (node (node (lf 8633913991695749628042) (lf 7305658335394219212826) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 113813078204559) (lf 3449251) (lf 1144027565989544014)) (node (node (lf 102816619585683) (lf 108862657904710) (lf 102816619585683) (lf 102816619585683)) (lf 14698569931) (lf 3408225) (lf 891790800672309262)))) (node (node (node (node (lf 92369178460297) (lf 765703205245239334) (lf 92369178460297) (lf 92369178460297)) (node (lf 30239992635415) (lf 7748398214159633039398) (lf 30239992635415) (lf 30239992635415)) (lf 1794263) (lf 3244411)) (node (node (lf 696349) (lf 6272586617472006963214) (lf 696349) (lf 696349)) (node (lf 9224218816401005428890) (lf 107764085801010) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 139104127393965) (lf 810737553727979550)) (node (node (lf 270353) (lf 7453232285785140805654) (lf 270353) (lf 270353)) (lf 5839118407) (lf 136905708437688) (lf 1144013272338382900)) (node (node (lf 8707709974640019669132) (lf 1126007669317910554) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8929206032956583854226) (lf 3522847) (lf 6420151563962208682000))) (node (node (node (lf 112709673787531) (lf 13154451566) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 1107993271613702182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876131) (lf 3539327)) (node (node (lf 963870386017198226) (lf 882796795959492622) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058221) (lf 1125997771565678642) (lf 12685058221) (lf 12685058221)) (lf 16175169712) (lf 783718705078321192)) (node (node (lf 100066833784994) (lf 945863683954327574) (lf 100066833784994) (lf 100066833784994)) (lf 181425459019851) (lf 9298289549712696230074) (lf 927843788759089210)) (node (node (lf 855780147877691534) (lf 801732004143317030) (lf 855780147877691534) (lf 855780147877691534)) (lf 65426780905495) (lf 3391803) (lf 7822338307344378200092))) (node (node (node (lf 1216014783430770703) (lf 91270472106022) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 1062940778907402278) (lf 12416622761) (lf 12416622761)) (lf 16443547813) (lf 734173610880778264)) (node (node (lf 120407194837147) (lf 9076599803072016171022) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 1107996566927294538) (lf 8523341855) (lf 8523341855)) (lf 1675407238955171892) (lf 918828892922937388)) (node (node (lf 11342749833) (lf 747687708432056346) (lf 11342749833) (lf 11342749833)) (lf 112713499443340) (lf 14093889002893308969022) (lf 1135017068199903304)) (node (node (lf 16174686381) (lf 945853789289201714) (lf 16174686381) (lf 16174686381)) (lf 8120901719) (lf 3359055) (lf 91266847391777))) (node (node (node (lf 96766755192968) (lf 1107983374264221746) (lf 96766755192968) (lf 96766755192968)) (node (lf 103916399648923) (lf 1126007670391652394) (lf 103916399648923) (lf 103916399648923)) (lf 136355549610152) (lf 783715955829489692)) (node (node (lf 17044242358287) (lf 6272586621870053474326) (lf 17044242358287) (lf 17044242358287)) (lf 1564857) (lf 69826975031351) (lf 963877534318641198)) (node (node (lf 130304007577771) (lf 9076545766473557393434) (lf 130304007577771) (lf 130304007577771)) (lf 5436465229) (lf 3293455) (lf 1144030864524427348)) (node (node (lf 8929061901273685835922) (lf 111061681160266) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14698504347) (lf 3285391) (lf 1125977981296001038)))) (node (node (node (node (lf 900812294652559497) (lf 1062940780652232742) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93696104730989123407757334) (lf 7305712385186817523750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1761487) (lf 3375485)) (node (node (lf 30238650343447) (lf 7748326143371455447054) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 7748524321546269409330) (lf 4094124077) (lf 4094124077)) (lf 9298240007368015970476) (lf 900809546275553310)) (node (node (lf 1466531) (lf 9224119716864478986262) (lf 1466531) (lf 1466531)) (lf 117661570228418) (lf 69827243499579) (lf 927841589735833654)) (node (node (lf 25841409253391) (lf 9076689881661633511450) (lf 25841409253391) (lf 25841409253391)) (lf 7852466261) (lf 3244331) (lf 6420178589958019465240))) (node (node (node (lf 112711552868493) (lf 945864782526431302) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 8707755006783841157158) (lf 3825655861) (lf 3825655861)) (lf 1990851) (lf 878294295977984016)) (node (node (lf 10268885128) (lf 747675610851360782) (lf 10268885128) (lf 10268885128)) (node (lf 16980091053) (lf 115461875155026) (lf 16980091053) (lf 16980091053)) (lf 16443662515) (lf 837761900606865448)) (node (node (lf 97318121824421) (lf 891795196973989910) (lf 97318121824421) (lf 97318121824421)) (lf 8043708269824413548682) (lf 114852675792889672658288700) (lf 981886984287633466)) (node (node (lf 7583703087) (lf 1107976778805067814) (lf 7583703087) (lf 7583703087)) (lf 16577650899) (lf 3473729) (lf 7379517371482252951582))) (node (node (node (lf 113810124955787) (lf 129753379078252) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622825) (lf 9076897053841562697766) (lf 16711622825) (lf 16711622825)) (lf 909351) (lf 819744752580083736)) (node (node (lf 6862900449933387776138) (lf 891790798927478798) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 1126035154961088622) (lf 17114325179) (lf 17114325179)) (lf 139104933028021) (lf 1135001675037114412)) (node (node (lf 1400875) (lf 909817295017689114) (lf 1400875) (lf 1400875)) (lf 44535523139655) (lf 17114783935) (lf 1144026466477916236)) (node (node (lf 8855234388183685070992) (lf 1125997774384349234) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8120901657) (lf 3277139) (lf 91268861460518))) (node (node (node (lf 14161207443) (lf 1107996568403755082) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 9224263843047671382058) (lf 105015911276699) (lf 105015911276699)) (lf 16846250187) (lf 900809546141335580)) (node (node (lf 10551816850933027094542) (lf 7748326147769501958166) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 1515697) (lf 140204310192311) (lf 1135002774548742190)) (node (node (lf 130303739125901) (lf 7453250302382673575962) (lf 130303739125901) (lf 130303739125901)) (lf 5436448841) (lf 3375385) (lf 1117010366271782998)) (node (node (lf 134702591025331) (lf 1098993768806121554) (lf 134702591025331) (lf 134702591025331)) (lf 138003407855771) (lf 3482023) (lf 107762206965782))))) (node (node (node (node (node (lf 1335443) (lf 891797397742075930) (lf 1335443) (lf 1335443)) (node (lf 134702859460773) (lf 137449960325230) (lf 134702859460773) (lf 134702859460773)) (lf 8389369947) (lf 3252619)) (node (node (lf 237593) (lf 6272568603073497448462) (lf 237593) (lf 237593)) (node (lf 102816351084699) (lf 945849387618811946) (lf 102816351084699) (lf 102816351084699)) (lf 68727060930637) (lf 954870333855924252)) (node (node (lf 12819095707) (lf 909817294749253654) (lf 12819095707) (lf 12819095707)) (lf 1728707) (lf 2039929) (lf 918833290969448500)) (node (node (lf 130304812884133) (lf 7305712378589747757082) (lf 130304812884133) (lf 130304812884133)) (lf 50033618231379) (lf 3326235) (lf 1135039058432458864))) (node (node (node (lf 10403045515) (lf 107763549143082) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322675) (lf 9076599816266155704358) (lf 135802505322675) (lf 135802505322675)) (lf 2089119) (lf 3539325)) (node (node (lf 1252047979033116695) (lf 765702106136264718) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107765) (lf 909824988646293554) (lf 8389107765) (lf 8389107765)) (lf 62129856700463) (lf 963859941058854942)) (node (node (lf 1026915284316102818) (lf 9224137731262988501014) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13490512009) (lf 139105067163835) (lf 1080963977066709046)) (node (node (lf 96218744414351) (lf 945840591525789722) (lf 96218744414351) (lf 96218744414351)) (lf 16376307922) (lf 3162419) (lf 7600842268271616311320))) (node (node (node (lf 918828892453707914) (lf 1126008767621578822) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639541) (lf 7748542329347709157414) (lf 8120639541) (lf 8120639541)) (lf 2007269) (lf 900809545336029200)) (node (node (lf 32437673631771) (lf 7453250295785603809294) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 945864780781600838) (lf 4228341791) (lf 4228341791)) (lf 16846315699) (lf 1080956280485314600)) (node (node (lf 11879653543) (lf 945838392502534166) (lf 11879653543) (lf 11879653543)) (lf 12249124504285802504266) (lf 139105000063164) (lf 918844286085726280)) (node (node (lf 7583703057) (lf 93469495115818) (lf 7583703057) (lf 7583703057)) (lf 16577650887) (lf 3244363) (lf 9298077849736501100602))) (node (node (node (lf 927837191354310794) (lf 891803995080278054) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 32439015923739) (lf 801734199542693930) (lf 32439015923739) (lf 32439015923739)) (lf 16712081577) (lf 954852741401444376)) (node (node (lf 10478164998020239958042) (lf 9224281842053018107918) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 17114325167) (lf 9298276040563618513076) (lf 900815593925050414)) (node (node (lf 8633913991695816810658) (lf 1125990077131866138) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 61028197523471) (lf 1056881) (lf 1080977171206242382)) (node (node (lf 168229171806259) (lf 134153573269620) (lf 168229171806259) (lf 168229171806259)) (lf 67626072694811) (lf 3440987) (lf 747675612596191246)))) (node (node (node (node (lf 110511187435657) (lf 108862658117702) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098979476296319140) (lf 882798996593393702) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8389369933) (lf 3539321)) (node (node (lf 696345) (lf 675618016813301774) (lf 696345) (lf 696345)) (node (lf 7010609527555859234970) (lf 1125993373519167530) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 139104396091597) (lf 878294296917508126)) (node (node (lf 270367) (lf 6567788570245471715350) (lf 270367) (lf 270367)) (lf 1026937276964839618) (lf 16712130805) (lf 1080962877555081268)) (node (node (lf 8707709976289488486564) (lf 909834887203733530) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410953392339) (lf 3440927) (lf 1144052854756982908))) (node (node (node (lf 13624369291) (lf 1107983373995786290) (lf 13624369291) (lf 13624369291)) (node (lf 135801968320663) (lf 945863685028069414) (lf 135801968320663) (lf 135801968320663)) (lf 1925349) (lf 3441023)) (node (node (lf 118208171548823) (lf 90169483837454) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 9224317890641246437426) (lf 12685107373) (lf 12685107373)) (lf 13577380161132323012656) (lf 1116982328389730334)) (node (node (lf 30239724216359) (lf 801723204426416150) (lf 30239724216359) (lf 30239724216359)) (lf 50033081294923) (lf 9372081034555501134010) (lf 1144014371850010678)) (node (node (lf 792729753094504590) (lf 1125984577426145306) (lf 792729753094504590) (lf 792729753094504590)) (lf 65426781003847) (lf 3309875) (lf 9297978751853001097240))) (node (node (node (lf 43432789811215) (lf 78074721714190) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 945847188595556390) (lf 12416639145) (lf 12416639145)) (lf 15906676933) (lf 1080953530431176720)) (node (node (lf 1270064576834273307) (lf 7305712371992677990414) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341879) (lf 1126008766681956422) (lf 8523341879) (lf 8523341879)) (lf 68727597867061) (lf 810742501865848876)) (node (node (lf 11879653541) (lf 1125982378402889750) (lf 11879653541) (lf 11879653541)) (lf 130305886871693) (lf 115457138711704186634747966) (lf 954873085252239432)) (node (node (lf 16174686383) (lf 107764086243378) (lf 16174686383) (lf 16174686383)) (lf 1108003719927611542) (lf 3391821) (lf 78073983516686))) (node (node (node (lf 97316510998665) (lf 1125991175703969830) (lf 97316510998665) (lf 97316510998665)) (node (lf 94905178124558541550665754) (lf 107763548930090) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136355549839528) (lf 981874339165716504)) (node (node (lf 103364630364300) (lf 1107963581578461198) (lf 103364630364300) (lf 103364630364300)) (lf 401441) (lf 69827109511255) (lf 954858789453594670)) (node (node (lf 1417261) (lf 7453232287984164061210) (lf 1417261) (lf 1417261)) (lf 13893197967) (lf 3482023) (lf 963886879429279828)) (node (node (lf 8929061901273753084066) (lf 1098987171736354886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16846119123) (lf 3440993) (lf 909805199181824014)))) (node (node (node (node (lf 109961364504713) (lf 801732002264268838) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633258023) (lf 765703203500408870) (lf 65424633258023) (lf 65424633258023)) (lf 1794255) (lf 3277179)) (node (node (lf 5704687645) (lf 882790198889627662) (lf 5704687645) (lf 5704687645)) (node (lf 9224227823600260169882) (lf 1107993272419008562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9298240007368016167116) (lf 819744752982736926)) (node (node (lf 1351843) (lf 7748380190965030502422) (lf 1351843) (lf 1351843)) (lf 118211393167559) (lf 2056315) (lf 837769597188259894)) (node (node (lf 1433647) (lf 7453376403172240179226) (lf 1433647) (lf 1433647)) (lf 8929206034056095482002) (lf 3424553) (lf 7600743184681767469072))) (node (node (node (lf 112711552835723) (lf 135253084668022) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076626847213796245654) (lf 1126007670123216934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990891) (lf 734170311808974864)) (node (node (lf 963870386419859607) (lf 7305658328797149446158) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058205) (lf 9076897060438632464434) (lf 12685058205) (lf 12685058205)) (lf 16577896691) (lf 878297596123529256)) (node (node (lf 100067236438178) (lf 107762206752790) (lf 100067236438178) (lf 100067236438178)) (lf 120410416455883) (lf 9372076526007534436538) (lf 954865386523361338)) (node (node (lf 1450033) (lf 107763280936998) (lf 1450033) (lf 1450033)) (lf 12618104419557713788950) (lf 3350935) (lf 9298077833243826683932))) (node (node (node (lf 96216999387275) (lf 97867541872690) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622745) (lf 1098969576329035814) (lf 12416622745) (lf 12416622745)) (lf 15369543845) (lf 756694357796782104)) (node (node (lf 120407060603027) (lf 107761669881870) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 9224480033421971603530) (lf 12819325111) (lf 12819325111)) (lf 136905641320629) (lf 954870334929666092)) (node (node (lf 11879653513) (lf 765702106941571098) (lf 11879653513) (lf 11879653513)) (lf 129756131049612) (lf 17114816759) (lf 1144024267454660680)) (node (node (lf 11879653521) (lf 97867541626930) (lf 11879653521) (lf 11879653521)) (lf 5973401625) (lf 3162451) (lf 93465870680097))) (node (node (node (lf 96766755176584) (lf 108864805634118) (lf 96766755176584) (lf 96766755176584)) (node (lf 138001394393267) (lf 7748524317148222898218) (lf 138001394393267) (lf 138001394393267)) (lf 16846266603) (lf 810737553593761820)) (node (node (lf 10551681742394114621454) (lf 6567734527049943171094) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 1564849) (lf 140204444672215) (lf 981880387217866798)) (node (node (lf 103915460059301) (lf 9224119719063502241818) (lf 103915460059301) (lf 103915460059301)) (lf 5436465225) (lf 3457297) (lf 981902377450422358)) (node (node (lf 1482805) (lf 1107996570014367818) (lf 1482805) (lf 1482805)) (lf 16846119067) (lf 3375473) (lf 90170020921366)))) (node (node (node (node (lf 9597722763) (lf 91268592812070) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 7453286337776762372134) (lf 101717107957927) (lf 101717107957927)) (lf 2089175) (lf 3391869)) (node (node (lf 47830836387863) (lf 693632415322816526) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 891810590136778802) (lf 4094124061) (lf 4094124061)) (lf 9298226494919463764140) (lf 918823944785068062)) (node (node (lf 99517413531813) (lf 7305676347593705472022) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 1702428837122097210) (lf 954863187500105782)) (node (node (lf 61026049810471) (lf 9224263834251578359834) (lf 61026049810471) (lf 61026049810471)) (lf 7852499029) (lf 3260715) (lf 7379409281792660979736))) (node (node (node (lf 112711552966797) (lf 1062958372838277190) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 891803993067012134) (lf 3825655849) (lf 3825655849)) (lf 1990819) (lf 783715955024183312)) (node (node (lf 12349284502) (lf 9076545759876487626766) (lf 12349284502) (lf 12349284502)) (node (lf 16980091037) (lf 135253084520558) (lf 16980091037) (lf 16980091037)) (lf 16846348531) (lf 918826693899681832)) (node (node (lf 101716168335525) (lf 9076689879462610255894) (lf 101716168335525) (lf 101716168335525)) (lf 8634004080183119200394) (lf 114852675792889672121417788) (lf 1080966176089964602)) (node (node (lf 3288703017) (lf 801734203166572586) (lf 3288703017) (lf 3288703017)) (lf 14430134423) (lf 3506497) (lf 7600878300367170224158))) (node (node (node (lf 783713206245908618) (lf 11007000686) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16711622809) (lf 9224480013630762303526) (lf 16711622809) (lf 16711622809)) (lf 974919) (lf 837759151089598488)) (node (node (lf 8043492070650799079562) (lf 9076689875064563744782) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 9224480056511715786868) (lf 12819292335) (lf 12819292335)) (lf 136905641074869) (lf 1144008874291871788)) (node (node (lf 32438747504683) (lf 945846092036718618) (lf 32438747504683) (lf 32438747504683)) (lf 61028331806795) (lf 140204511772862) (lf 954876381639639118)) (node (node (lf 1466419) (lf 108864805830726) (lf 1466419) (lf 1466419)) (lf 1794139) (lf 3293523) (lf 13154484360))) (node (node (node (lf 12013756563) (lf 1108019658147938420) (lf 12013756563) (lf 12013756563)) (node (lf 138001528610995) (lf 7748542331546732412970) (lf 138001528610995) (lf 138001528610995)) (lf 16846250155) (lf 900827138327379996)) (node (node (lf 87421577519247) (lf 9076491721079005593622) (lf 87421577519247) (lf 87421577519247)) (lf 104466222612656) (lf 1144050661371822294) (lf 1135014320159031342)) (node (node (lf 97318390243469) (lf 7748398207562563272730) (lf 97318390243469) (lf 97318390243469)) (lf 7583965257) (lf 3424537) (lf 1135024764781297750)) (node (node (lf 103915996995749) (lf 1108000968060878930) (lf 103915996995749) (lf 103915996995749)) (lf 138003407790235) (lf 3506545) (lf 891795198718820374))))))
set_option maxRecDepth 524288 in
private def p20989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c0938129175f04d40e482b5175b09345b14277898e07fc13b4bab83aa12d25d4c24f025127fe4ff8552974f080c0f84ba582a608161028b3e96d32da45d1c5a10b5e18aa5d0c44b02aa0c9c2384b9f828604ca5cec345061d2e6e04181f49733099c2d64b9788e22e560e784b497270f0c5c8c3ef17052e3e16f81b0971b14d45c5c4190a5d2e2629b852d056615225c3c2530a292e1604181f28b3f05842cf81e484730c9418d423784720bd411b445388a62e123fdc2170ff52de62308b78970b0e841874b83898a0e5a0a4c14902652c7622c89e508b22c725c0c33516ff171c1c54b1d963a2df61918b7316f7107418c4b1d88be27b22fac3e50be915d62ba85a08a670ca458e45318a6610dc2984b7988be116451f4b77842e16b25bac4c703e92c1608e8b0496e70c8c18d4b71860211242214b6f84662db612880b296d701ac00c4b698bbe172c5b3c3e506660e2c2f1c3450732178a5b1c2df05fd09de13b81f284f309e45b14b6588ae04aa5b1c28505fd2d8615f80f08c13182430f853c8b4f17bc2d34b51875a2c361ad831c8beb0cd42e385f48f4f0f942fa85c706651e761cd81f91681165618084b90b2918ae13381e502c207dc0b7812a8c430abc0c945e388ae0c3a2bdc1170972178a047c099011e078c2bd80a48c230c0c315460d83ce180e2d885cc8bfb131c03d81f48beb0f941c644ad895a128421645f3801e01d22f8c79d0f4d0d2620483488bd3158c5a845b784aa2c32286c5650a19039e08880e68aa315842a845538ac2154a2a7c5610a9d14262b285088957159c25544b18ace12c205dc113017514f62b1853c8a77158c29d453f8ac614fa256c5670959164e2f985928b6316dc2d845878b6e161a2c2c5e90b0917462fe85d08bcb18342f245c58c1a17122e7c6210b9d16d631085b48b0717d42c145ef8c22180a216c5f1085917b62f7842c8bd717b421645bf8bd610b2178c5bf05e116f62de82f096bf0c0457140f7821e03da07cc10f01f103ee08780fa80d3045403440fd821e03f25a6c30516990df6180837c963b0c0458e430b86020c2a19fc305067d059e08d816682cb046c0b2430f86020c3a1c9c30707250e46183839086370c0c18d431986060c621cac30707290e5e183839686770c1419d4343860a0d0a099c11902650cf6182833c86830c141a041f5823a07d209ac1190269049e08b81268253045c0944123822e048a092c117024904ae08b812a83e304740f841ef823a07ba0f9c11d03e505ae08d816a82db046c0b64169823605a257fc02316bd17ee18085fa8b8700c457f45978c1a165a2dcc5b905e1170617885c30b8116b60f381630b3f167c2d640ff81fe0182599c01f00d601120dac07901fe2cca0d7c1af05ee06d25a5c11b00522d2a5afc11b08f605f40b541378236069c09b45758bd215d230bc5f50c2d2d761f4833496b7148457c838c89c301e407f80b889b31364270844296b3074c0394b5783b601d25aac2bf0a8d12be2b384ae89c7138c2a24b5383a6064a5a8c2ab0a7d17ee22485fa969f094405f437d889e0c3a1a4c37d06912d36012833c9697069c0b645798be615e259ec02116792d2625b84470885189618183250615162631285f30b112d1e192801a8b2b114c22145718ae216525a2c26d02c12d0e1928016852707a41494b3b8062002a186c45706192c960138b3a8c5701e4592457f8c1a15fa2ddc5bb05e116ce31585b28aef00ac005456f8ade15da2c5c62b0b152d061c48aeb95d6078a59fc11708aa04a22fdc329061512862b785fa893b1284217849c967b020400540338066002a2ccc5710b312cee03c800a96730c241d54b37804a002a59ac02f0015187e310861e85170474263828b00fe07d2599c02701c52cc614880e2965f16742ed4b2d87860c72595c081004e002a305c3e3071516ee2e985ba81af0adc06b80ec8adb0b7c282450b85e216ec2b6860b0a152ca61588b2785ae0bfa570c2fd05ea2b823cec051009e1e72592c02100152c8e18483548f4f1e8402687a696430c0418649ff96420bc24f8c1170232056a2d4c4bf09fd15ee2d4857a8ba715b430545a593e20ec44ff41718552103c2468171069216942f985d2964316e4314c62b0c51184e309857a9403046409b49f994020f944fc460781a2176c2c0c6070b012c7e011800a94c309ac5304b1d88920c3258dc477093d2c6623b849a962f074415a811f03192c5623584e4962712fc2214037806e002a588c2b504152c3e23b844508852c3615a81d105fd2c2e23b8442961306845114b0785ae0a3a2ecc5d90af5167e2fa859e95cf2b9c0b04b05898e110a2e3c5c70bb51866068851f0b0a17a430c4b0388fe110a580c48108852bfe182848106852bf608e847f051205b22aac5610aa92bee2b384af05e217ec2fe85bc8ad303442c185690b920cd257cc5db0c2b181c30a45f7804605e402045e388aa110a2eac62b0bc5168e2fb862b0ba90c76181831c8ad715ac2d14af7866a2b9c0b145738c2615ca57ac3c30171176630985d88b8f181c2e34af3860a0d341874af1842e0ebc5764aef83ca2bac1c545df8bd2177a2eec5f50bb92bb61c681e715d7177c2f485ae8b53184c2d44ae98bea16b2573c5a10b9717a42e54ae5803e01ac0314ae3803e002a2cec6070b392b8608c811b0355) (ReplayFast.packedGroup 6 0x32de63c8018996b02fc00a4cb3839a0bfa658c449195f116c4f24cad81da01020c5c4d7029604cc09a84fb031532ae5bf833299530f0c18d4ca7882a0d0a652c0750081328e193801a85170ab4105422b84560a2a650c2df1769035e06b804697c70bdc17e814717c5327e1738500993b0d4c023418586d6061264dc14b0269325616b8c9499330ac40764c97883a0d0a64ac2d91401226644d889f06c22262444c889110e099c4404c9387560e4a0c5c31703160c5c25a84748317073c23a41838316060c17f45a78106324a26ac5a709a917661f28332814b17640524c93845207c2648c14b0035323e23088ee991b22f422d88b69913322445e4c8b810607c2643cc87114923260cf88c89913118c46e4c8788ba22ba642c3e50669320e193831a9903084c282452183ce1484109854b0a0930be0e781aa8b7b30bc1a142c381ca05bc02341c7822a071a125c113049508fe16185bc843b08fc10e4c7f804a2faa59fc455167d308e16c8c228b6706f42d94c3d849e30f25e8c34b17a101c662a807081cf0aa40734b0182362c020b3c47b02cd310e2098c4298a711e46294be189922f8261cc3dd18712fde03e8bf6844312f4110433d804a0cf2625c4c118952e1e23e8b86980b112c60245e9882617a2638c45118e130fe2288c3e852b113c14a428d805a0a325f9c08317e531f612f80be97db12045f64b9b89922e6a63dc45706152e162648b8496030c145804c7984b602fa63bc2bd0a8d31d617b82fd046131ce0e481aa98e306240934c6f837a12ba2dec29b047a16f22d9c4a7095d04c60e582df026206aa10ec2d307ae028427a812f017608742d9857c98db18042cc813a8a1b132c2864c6b8ade01a2634c4c50885059e0bd8166895b13041e08396838f071c1c184ac98cf11e4012834f068131960aa812698c7111c287846c98c3111c287846e8a1711fc08d85948497092c1ee850a8c1318242864c5f8bda31762f283b697d70d346188bea98b7118c45249e78736279a5c0c39b170109d603f827503e531660d3813298af006c03a4c5583a601da629c34b0681314615a82088c0f12fc23b85368aeb15d40b1438d871a0f9c303453588ee12e42a08534989f10dc1cb41a58352069417f433d869a0cf25c4c47d17112cfe16b812b18122cfa626c3c106390c36180830c989709fc1138b9a95f30e2c57c851e97a330c45e84221844207f40f7454d87661532624c203167d1e761d882150f392bb61d8821515d9311e28784e6988b0b5407d4c43855614f2620c255049a04d261fc18902550e361f3838c89af0c9c18c419588de096426b8515098608320c8c19105f6065261ec2fd05f20934094812308a2064a61dc04d05a203f261cc24b0a11061e1f3838a830b0eec18e4181830e060417f417f82fe061417f44e38572138a589c47d16252ebe1d88388973f05042258b9f02522ebc5f24aa788ae04a2467c8cf154e0d941b38a9a954f2a9c1b18a9e91a3133c49848cf91a6233c1b088d0986f050c1298134986b05e40b4816b014e308a619c48105be0b5c5f64c2788ae00c42408c210256049c0b582ad184d305e0188481182e30c620b8340985f105418e4c2382f22fa42e68c23025530b629c84d498570f8c5c04c2982d605a40938c25825630841568c2498470ab46114c2789022fbc0b48c2585b2308e0e582fe984304ac12a8126983f05440934c1d82a204a22e6c17917d2095409545878b0e173260dc1411833049c15a8128982f00c419f4c15855a04aa2fbc1770bee0adc0954c13801a030a605c417083a0e5a5a5cc0b16952e0e1fc8b829823052c0994c0f88f6110a606c3550935302e099816905ae30261278c0697df12045f74c0783a20abc17f4c05828611ca5f9c4c907252e1e1fc834080e301dc03881cd17e513ee27d8b868b1301f41e284c10725039e209848d01ce162429f4bd186962f42601c2bd092a151a5a8c25f0185184e06185fb075515ce1e6831c852f10d4237429586a20c2a053c02302d20b640b540558ae6184c02a8b51014d084614a82f3052d083e10882f9041d300615b820d00fe03b25ffc03d003118162ef860497fb2f642574bfb869a17ea58fc11b163d1ece16a855283db07b4583479b8f66027c3cd47c78c52154a3e2c7c70f892fe60358016851b11fc146816a81ff009c07f4bdb88fe2f6a5fbc3c3072d2fd6011804497e700a40b44b5b87ca0e2a573cae7066515362a68b5a97e300bc1fd83408aeb15d402a4bef806205aa5f6c03102d92fae012834d067d1f1e24584890f8d2fa60bc81269607046c5814be781f601a42b7859097cb05040934be3846a04d20bec47b02fa008c0b44be181060e5a5efc70109461be22f5c61f0bd52f761f1838c97b700b4146816c97b312843184bd7828204ca5eac4770af52f4e23c8025069e0cfa5e8c479067d2f3e039807103ae006a5e6c2bb03252f2e0d781b1039604d25e4c01304b6030a5e3c2df178b09441194bc3824e04a45e0c16f03ee167a5bbc26716ed2efe22c8bac977b050c09a4bb382862e7c09a8197042616b25d6cb1d08be11845d98b7d089628c40a18bac97770b6c1474bb98896110a1fec3fd01022e0a5dbc21b11112cf61838b3c96570c1c5954bb5856a072417f4bad824e04a415a8a31173e04d40e48bac9767112c51f8bb18286)) (q (ReplayFast.packedGroup 6 0x47408d8d5a9b6f335437b4db589661262690cd21151525fe4be83e312fd36ce0038003023a046c1568d5a9b63076c25a4daf823a045c59f47c5823a046c3e2897e9b5b004c4f84dab886a11c26d4c4350876045c08d8191092e07540c64da785f60bf41064da581be0ac41484da3850e07d2409c2bf01d9202e40581f91025368620b83969b3f12ec6cec3a11aa900ce1818117166a112c0aa80ab006626ae1938018932725ac23089928f8b26ac134898a8f871f143e14d559aaa0e4a3a4c7470e92110a6cdc2ad05fd36665fb83c31923105c18e40a9993632440548b4e98ab00f462a4d979a62112c63d849308e136560598251018532a61928ca89b270f041fe433186c60cc26c8c1f716c9363e26283909b1b0f8c1994d8b8c8604bc31f4d8987822dca6c2c3071b092c6e2268b1a9afb05ec6be4d87898e0a240fa4b0d87822c32573c34515cd36162628d349b07130c0f84ba7897a2e9a6c0c44908e535fe09a81cb1401319e12b8c8a98cb075c03b48b7917222f41b088b68243047c09084ea97b309b41348958966b112c6324ac184ae02fa4ccc42b132e319c560442b88562b2c1f4899888570f941f1899e86430c1459a42ef86260c82176c42b05de0bb425184af895e2f642a947d5833a1f526bec451024d35ee08e81190461198632f8661001532ce16f8cb29af3074c0c646a58d4a1a8c0054d3188ae049a34dc6990d36002a65cc03916b1328601d80ee979b008c0bc8164971705cc0a6c14d024d2cfe15b8208964f12f41018b3e95fb07445e647d788b61f5a529c44b1a61293615b80f0948f093459349f9849a32e46508afc93e7150423b8b8b0a69257e44e88e107d223aa4aec9f312ce257c1f1895c93e727e41f483e713e525c652d897307d229224b7c96f14a625c41f48a4692df29341f383e312dd293652689769aef13240418394806300c424081689aeb28bc1cd8a329ae705dc0ff816b085e04aa6b8c05f084a018a6b7c29b1ad9322e2648c8a9adb090c2dc4d6b83b601ca59fcb3f03e535a625d83949acf0b7c0e782fe95d7084c5754d6588b628426b1c4731ac311b40ec89f09abf0b841194d5d88460d0a6adc21105220b6c06f4d59855a08226abc41f0a6d355620a83949aa710d412a825908e526ce08c81171365286608c8a189aa30d341854d4f94de068c5074d4d833a068452744898df21b3424486fc9a9704640054a67833a068c5334281804e0a020e3c567038d0656218819497a7008c5e94c69860a31a2589c3051625311e2238c469a47118c6914d27888e349a585c4511615169e26085a6997311fc65c45b386f216ca5e8c47917a12a660178a989a93118443d4d4787ea0d0a6a2c30315c5350e0ce85ac96770c1459d4b4b80522d2a6a0c2af051d34fe2a0852c9a7b045c0054cc184ce07942d5859d198134ee22d89ba9763112c5d84d3989ae10746414b99832e084c5cc4d3787ca2b5a61ac02318692cee08d8b3a981f046c6074d35822e2c3a699c19d173134c60aa81289a5f00a40b54577883a14121b6c3050aed00ae015836c988f12dc6234b1b8a822c6a06bc00101ad2f4e23f8c34953311f454c4ab195522ac45e988749a5b28fc22c8a429a1f116c6874d2b875e0e22694c45b14b52b3e22e8ace94af116c52b4a7994f211745084d27896e143c2724d2596f2290c691c45d08c22b32690c3e515092b0e561845d1471347e1d783610be9319e1f38ac493af150424b434f88b2275a06bcc67069e062406b8c3e9a3b075c03a4d15896e345268dc203187d328e127823297af11645054b7f8a8213aa02ac0f500a902ae5eb8c8302aa02ac6514b0b88f62c2a2ecc3e516fe176268cc25b0181345e1f1826915ed17562ea83b89a2b143c6764c2988d63432585c00102f630a2546c009000e12fc5854a4d87ca2932525ca4b08ba118456a4a4b9496292250cca1908ba11845464a19942e116450c4d1388ba2b624bac21912e9344610a821914a1343e48c807912e5343621184fe9a17143c63184731a13076425a4d0789ca0ae41044d0588b222c2681c459139533f625b8cfc9a03155467fc0fd0ae315c431a4cfd8a1e13a267dc18719cf176c67385e099f305e40954cf7896e33d628784fe99e711fc0b64bd782aa0c9c5eb8ca299e30fa419941eb828604d40f5812898ef143c0958c1b98ee139a140c2ff034a0a040b24be5898e2c0a5ebcc7d08e5050660d8bd702822f9409a812903920b7c620cc4105fd33be1348976985b07e46164a4b88b2292a676c4ff19d7108c18e4ce9840e04aa673c59d0c5716c4315497591fe08544ba49cd84ce09ac4e64c6988fa31a2672c45d158d27be0fc89ee99c70ab41064ce181ea099c2ba4cdf85f202fa2c3c1a102c50346199858701a1331e66381e6956b28a422e8ab499bb117443c418b8316320a66dc45d153d336654f845d1439335e1b5834299ab0b7c0d5499b933611744b6496188ba2582669c45912c916f61358a7c86db0db42de4cd193c601f44824b33868a2cca667c095019d333613481629963112c6584ccb88b62a52664c1d700e52ebe1cd8bae998f03442c285ae998b099c0fc81e495330ffc1a14a7588c626ea4caca75132a099c54c4cc380d60102660c26702c12d2e0d38b4b026d32fe2318cbd88b628c265dc9ed08ba26e265cc28902d5) (ReplayFast.packedGroup 6 0x1a9612f851489ef13dc28a46578ace0b24251851b13fd190626083bd072d144e45d8d4d142914460d1819f11990f8615682d905fd0f5e20a833c84bb0d840cf8af682770bec17981b302c9016e28982530276108c21f841d0a0a001c20b839704be241c21283d704ba0f8400a801b0652016c23283a30a221974392872f0e421b8c393871f178a12941c389468a2310fc2828117125e04bc32b87010de62f146f343e18232045c1f085f910110f8608b865d178a1fda09dc513023a045c12e825904a6097c288890707c204ec232801b0bf2202c38145f9823a20bc3fd88008277094c28983d707c208ec17c82fd05ea04ea2cbc1c5037e1b6a09dc119022e046c0d686c50c8204bc37c81c506f204ec2cb85f9096212142a4818f0911190639386e3038a31b42d943e187ae046408b811b04ba094c12f823b05fa0bd41f0871d1012006c2328727038a04e42cb85f90b6606b437143e187c214441eb8513000e0974129825f05fa0bd4320801b06520c9c35289a90756373a566c6eb0ece12943b646a58232046c0d68acd087e001c3528419192624be08c892e8d4b000c033843f000e046421d8343072e0e8c6ba875f0dde1a9402988b6959b10fc003811902361084213841b072e06b4497c3a31aea199c3ba86ef043a1dba483c0070162108405a4641800e046408e8075102e208c3fc810b01610f8608c811704ba097c00a88090c820f82417c119023a208c10d882e87c30f5c1298ae11b16094c1eb8ae10d8a097c12e80150a26045c12c83e10dc601443f243e1823a045c40583e08d8b1c7409786ea8caf2b3432e46418232000c08d82fd05ea06b403145ed878e0c722bec29b054e1d0a1f0c6410e12046400186e100c604bc02887e687af09746f486c10a22144c12f86570226096435c82530d76001c001843b022e08ec6f684650d8e159c1bc892f016a1b0c65183d7121a02ec27a857d0afe1b2c2c585ed0832109c1a186c50d1a241c1f082cd01f124be36386c10cae1aec0038119023a045c20f84210d9602c434684a3013a24bc48c8217121937b608e81170036202a6f4c25d04a6097c6f4463b8d8e18ec36081190006045c08d86cb094606b435a806300a222ba496c217125324a41d7892c9bd7085c48c4de9887e108c2bb86570d76001c08b8423084a107436580b1178a1b0c6f3c4f51219208e10c8215104521761a28435000610ec08b816f091a011424f885c9b77107c29646778cee36ec3854de58232046c4d982691049374606388f699471aec05086c2978b2f14390809d0d4d2f1604f80a10d2d1a1633e868906261a0a044c09101121a1202dc05b15c12b66489891b075e245a566c657025e196233cc6d1007219e24d4c42101620f3a132c265135126c608c811d194526a613382690ae303e42b885508a13159c0e285b889a31344123850891df047408b82088aeb26a456c89a9082e108c212841d0aea2b3450c800711de26c405c8dc6936310fc0038119000610ec08e823701662f1c128823305ae1b94071853704ce09a44d84acd800e046408e8acd126602e405988d585ae2f122bac9a9083a1094211841706b6286408c811d0236026c11b8dd111de379446a8acd04c606bc2ba86f301461b8a477c19d033e23ba6e8c9a915b30dc469149a9887e001c08c811d11be26a418e8de71ba2106c0858105072e08dc6f482150e421c743928ad9133a0f945644ad987620d8456c4de991be374408589a9063a374a6e8c9a9063a237c0018067178e374408c811d1352000c46f8067178e08dc0cb8061039a379c0258a190236085434b85ad058e099c13480fb0b2618cc2a8872f05ce06b26f3c9a9063a04746f049a991be0464001811b082a108420f806100ce07340cb89a91bca3774566c43f000e000c21d853701c62b326f2c119023a026c11b8a19087e001c001843b042a1c9434b872f0b5a098c28e80cd0a6e038c4d849a98006237c210806700c2073420f8415087e046421d811b1352377429b4dd19ba224fa6f0c463154126a621084151432001c0018da501c626a4566895313620efc1338adb07ca1cf26d2c0070006047408d821105b236924d4c421082a2864003800301c6370456688ff04d20efc39e83e31351237e08c811b035e237a566ca19023a2ae46e0898c91bf37842318a190232047456688df11aa23bc1e4819f1bc92b366f084631432046408e819d0dd60d945668ab3079237966e382371bc708543714de188c6286418e88df033a377c37583651599377e08c811b035d377616c81ac9bb715c42aa4a19823628626ecc46314f5375e39083130e3137560e581aa978f001c08c811d01662f1c05c4dd388c624fa6e8c11908c6246a6e7c43f000e35526e6c43f000e372e1dd8dc99b420c726e3c119123611744a64653812e024432947738f161dcc26887129a0f10fc21a811d022e083c12b8d069b8b001c001873d01921a6a6e1c1d113e12f660038003023a046c08280df00ce03741fb82d913cf0acc14849e38e8a12a4372496383f2258a4b3c11d022e2f644b349dd93ce278a4b3c11d022e046c4ee89cd12cd36fe0018117023606441578dbe9b830fa4136873c9b7f010c0e9818e94db0e6c5364dbd8b4216140674dbb8116196a6dcc11702360abc0c64491857a045c08d849103aa063a6adc0070006))) (q (q (ReplayFast.packedGroup 6 0xa2e366885d0df90a0e08e81170515071e21a81c7061e0e9c0fec43f19e9071e21f8cf50a2e16a421d843f0a5e141416b805b1af6026c2968285063e07f421a849f000e02cc08c811b07460da414182fb05320ab415881ad16a2071c238800f05521a4442e86b0838f016c2358c13038d0aa60878b51074613b421a851708e20ba400782d5082e174431d82430b2e0f62141c11d02360d520fec05b087e10d421d811d022e1d2434f86d50eb60aa414184cb08d60a2c0fe44098d221ac40738672863f10d418f830b022e27921b4c11d023612d417d835587ee0a3a174c11713ba1dd2142c11d0236350415780d91b52060c6df4283823a046c3ae875b05aa1ecc31686330c3e164c62180f90d02031412ec2b1051d07f634f875d0d7e1c1c36a810f05aa090c0df83d88197371406580c70d55071e3a386d30e9a191c33e87510ea610341e8848b038d07a6001843b18620dca045c541089a12e4272808b16fe07a40fe425986f212c20f4c2b504b207a210ec31306d105d616b8232828f222412e412181e60eb45e280a30cb903be3458675085a1a0a05dccff0a9d022e25c854116fe1134272825903fa0ad409081d505fe022c05d827f18a102ee25c89f2811712e42a08477171a07f409084930a820a145bf82b509721134272846718e203bc2048bb104b2075417f8465000a05d400484850996145c13182dd05b624bc16c8d3f07be105420b80b90d1e1e5462b81470a761874311858b0afe022c35486f50e461934336809d1875022e05d874f0cfe022c33140bb86060c141e985a704ba17c431e82490175051e3c886ff0d921cb43c0821d0ce1048625c854116fe1134272825903fa00140ba8301060a11dc24b8147024231c41aa4175856a11dc0ba82ff050614bc3d48cf2828f150423b844d092e12e42728301060a07f45bf82590f4212e4226854109ca11dc24b8b7f04b207f417481470f2e002415a82f7031a00f400a85350ab614bc497868e828f07f42a08477089a125c25c84e500122dfc12c846b03a22c5c01e8797002e14d40a3868e85d311dc17484710b6e07440ad8c950f350ba6180830306550a16180830516fe07f415a84b9089a1504272825908ee1e7c24b82850f522f6c3d582e90f461e823d5c2b50b6e047c3d147a985ce2ed2174c009000a060463880f105ba0ba406e47a38012001417b82dd05d2063401f80dc850b0c0418284770a8212e429782850f43060c1aa479f88ee150425c81d504f20bfc3cdc55b0a5d1e5e20a841f1a7d1e56002806700c207341f041fd88ee11342a08499097213945bf8259096614d420c87950a5e09fc0fe479588ee11342a08499097213945bf825908ce12cc09385350832356429745359a7e14d42ad8d9a8f270ecc10d87208be317c43cb879300a61e5212ec88d111e2214445825d110d1e6608c8a5111be2b4a347cc7d083602e22f4c93f12860d8c44845a78bd2028c05087a10f3e1e642d387a28bd31e6c3de809f0d1e1ea43d587af0ac20ddc2f447bd8f7e1ef43e085a786ee158c2f441e988ee113425c8bd508860474104414788ee11342a084b9028e0fdc20c852f03d224bc1568b0702ea36d20a3c259089a34fc29a82e30aae07a449782330966051c23844d589aa0792114c415083a170a100c5a7045237b20fec1fd04020bfa49cc4c1072d24d65a2826d1b7900762fd8329166a294c0aa803d158200723e4c5fb06522cd40aa8bfe8f731ee448c40d7804a045c06b800a8f73116c019891282fb114457f8c2302f91ede22d89188f6b007c0358d708f630fd419e47a582aa0ca46cb46b793fa07e44ea468f8f62028c3d2441192720e6c49a440f8c5e17941dc440b86c6345a204c409081e102c20687b6881f10243da84130f911026204840f08221ee231ec68f0c7a013435b44dd857213724ffc48f06a5174638a87090d2a168e370842d85a2168a1ecc56113fd0d2620483d9085a17441a44a71833e068c44341259b4e0492536ca6d14e11f1e2b082c90f8e35ba26ec25909ba082a6fac2d50aa137ce03f85ea9be3118c4d9844296ff12e42268b7e9bdf105c20d80669a7f12e423b8d3e9bdb31045cd4d69874235a26bfc503083e1402620c2ad192a35fc620409384d60fa419a85c90b062ba4067809303c92ee60008c9c96f72dec18d4b9995e60d34012842f067d04d608b8bb8826704d45cc81328bef17dc6564de9810617aa59bc305166d379e17f817f1a97053c0934a7f87ce0fa453f40578296015a1ebc3d70639342e1e08dc898130c74523c4230a090bc60df82a305e124be1568a46862f143c22384b71a1a0c5c685459585ae04ac6048128815311f42ca405782660c0419485fb015200646a58057006a24ba633c0bf169e319a6c5c3510bf534d617982fb03550e3607a83b1071934060e5815b05ea06aa651c24d17da2fbc6198bb498db093411982f30415309605f801a82d310e4219816b184a05a25d3c2fb05fa082a593c43107f60e5c21783fb005e325a0ecc1d9049e0bfa149c2ad05ae0a4a50ac1931a6a06324d4c00f0181168e02984a91a010da61bc84a70b66168c1b4492f839a01ca45dc46312ed20be15982fe8bd72c9c5d345e98222104c2f585e890170b1c07d4801891e12d23fdc4ef0aa1134626d851487b70f6c26847f7870e317a12fc25f0181) (ReplayFast.packedGroup 6 0x24e41d3403f81b2105c276843f0a0a16a402d809701b200fc00382df1af604c407b809b0876047408d85170a6e24e4159828f018a0d54077413185be35ec04d843f0876047408d8517082e14dc159828f1966359c06283550f120e0c32840f7887e14142d4805b007e0b7c6bd809b021e025c276843b023a046c28b80f70a6e0acc1478d67018a0d543c187850f120f4420185670fed03de20b80d8807f036404b843f087600fc15980f6807f16a402d843f0a0a13b408e811b0a2e00fc09882d7051e35ec17f80c5013606dc1aa87010d960b440ec81d701f21e243288591009a0e0c635413181b210fc21d80f6807f03642d4805b087e141408c843b023a00fc04d823105ae03de20b8536807f10fc67a80d9000604c42d48097007e017c025811d022e137402d843f0a0a13b428b8549038a070c087811d02360b5c14782ff018a074c1aa80f70e2a1c043c486df0b26090c168856705e107160ed82ff05ae070e20b86068263036404b85a9087e1414276843b023a046c28b83111b9a105c29b82d7051e03141aa87830e020b4407c858f0bca0ee41e880ef8eea136c1d3403f8b52025c06c80ef000610ec1b9803f07e60d0201fc10f01b2047408b85a9012e137421f850509da001c001843b0236145c19b853705ae0a3c06280df06aa1c54380878904860b442b380f90b260bc436f8495007e0642077c50f08ca152418d848f03d1036606c842881cf0aa445740d9863a047408b85a9012e137421f850509da001c08c80030236145c29480d905820b7c03380e70d361acc35086950d2615442548631094203bc34681bb0f8e1f643eb87d50f9903be23385b30d59039e073846b08ce0aa40988df50c5e18c431985c50942164c07786eb0e961d9c1bf8c6e81df03bc37986e707a60ddc17740ef81de16cc39f41318f061db438087570f12014c10e40e7821e047408b84dd01ce1d143b687150d961c040dd8053026235bc2c5880b018a031c409868a826304643e5845d0f9d039e08781170ac237d431480e70222014c25488ae82231b8435a81c3038a06fc37c84910d9903be08e811b00a612a440588cb04ce234a073c7350e121b0437581bb1add036604b8529023a045c2d484dd00b610fc28284ed0232046c28b8d7b01360364073810f022204c42b082d51bea18cc314859301fa012c0d780ef0ba20afc17f81b7038610b439a8d6f0d81070e3728d6f0d6904c6001811702361d143b687150d161b2c163829b057e090c09884911ace1b7c380806700a6057c45341318eda043c08c811b0f1214242c580fd0096014c0d787008223039c04b85a900b610fc28280030236145c09887450eda1a2c15f82ff03b207440e582a90dbe1c040338053022104c621f850500b635ec04d84ed02360b546fa86310c6612842c980fd009604c407782bf05fe07640db81d70552143c2a484850956193c027876681cf047408b85a9012e137402d843f0a0a13b400380030236145c34d86b30ce61a8434a82c9057e154417f862901ce1a340ec81d10396075c348806705521a4c31c80510223057c46540e7836e15841648d6f022a0bb431c81db0d590366003843f0a0a16a402d8d7b0166026c04b852909da000c28b80d901ce070c08884ed0232046c28b82d51bea031c31987350b2610b407e86e5009606ba0e1c51709da026c06c8007016616a4001835502231a6c16485510c6215bc35081190006046c5a88bc9001e1a3431c806106f6070c0d7806900a21a4a073c4ed012e14a421f85050b52016c6bd809b0a2e0364003800301ca0374359876d0a521d1406382c70a2e0a7c21f85050b52016c6bd809b01f216342da826f0b2212842d4805b087e039c17f81b719ea1524232848504b21e22073c1170a860ae44b1871481b303643c186b30e8a1db43ab82c7018e0c4c1e980f9077217942c740d98222036439880e70d390446353873b01cf031c1aa40d9800e000c1e980d90d361a841648313081e154206cc3d306aa37d4063862f0e6a179418983b8812f16a402d843f0a0a13b421d85170a5e14b416b8d7b0136039c20b809701b20a140e381110eaa1dfc358876b07a60c4c2078df4838f19cc34486850cfa37d41e9840e81b3047408d80d904b904462d4843b087e14bc296850505ae001c02d8d7b0166039c20b80e5050a104c1558111012e158404d84ed023a046c28b81c706aa0b546fa862d0c66187c2c9853f01fa03141478d4105f6012c24284350232045c08d8cd5096a1224238842d009a056c0068648838f1a9c35081c70d390a1620b811d02360fdc1f9828f1a820bec21a8119000610ec08d8465093206b41ab835300ce0c242998ca4812f10ec21f852d0b52141402d852f05ae35ec0738417013613b408e811b0f061acc3c7876d021e158c1fb828f055a0ac438a868b0826071c3ab83ef012e1dd41848cf50745071e1e9831306ee17542df40e7887e14142d4805b087614bc16b8d7b013614b4276811d0236145c14281c705f60a3c06280d906d210241aa86df0d16039c3c743698d3e1d741aac2d50ae1071e0e38435087616a402d843f0a5e14b428282d7050a127c08c811b035a12d420b82a8863f122c246878685170a2c37442a9959a07f65ef84a9094e1e220e3c43b0b52016c21f852f0a0a0b5c0038d7b0166071c2c481fd0c25)) (q (ReplayFast.packedGroup 6 0x5d4291877f09ce133c498819b944a086c55b41758e761a9c0038119000604743bb80e3019a263447b821b12d1032601f85250efe05d406481e7178a19ac0cd805b04ae078a0cdc175007e14943bf80c903ce2f1405f866a81930874353803f05ba14ac3bb80c90a4a1dfc203851703b21df402d8d7b0e420b3412c870d054e08f40cd4259855a23ba120c0df051d076610e81750d4e00fc16e852b0eee0324292877f080e145c12c8721178a0b34120866b04ba066c14c82a711de1c320cdc563021e046408d853d0c3a189c2c585c101f606dc025819b03b109762b1810f0232046c12b825b0e1a1b0c153853d0c3a189c2c585c101f606ec0df804b0de631cc36c42598a4a1dfc2b182dd021e046408e811b046e31d4118824f09da24bc0d6823b04a21b0c38686f30cd60a9c16881bb0b7630e210ec175007e0b7429587770a4a1dfc2038119023a145c10e82590efa09743908c75046224bc11d82510e1a19ac15383dd0c11097608d89b3087e047410982150436140c534425980b635ec123cbc518fa19aa10ec11b136605d401f85250efe04740f38721042a086c2ab8a6883cf046408e823718ea13e449781e38efa133c38640c9823a046c06280c9051e0ac43444175822e05d422e890a83b30bfc69a86f2838f085c481418f8e8a13bc3a04175822e04644814111823a045c35b403f977e00fa07bc4ef09e61cba077c78d09ea1ca204bc119023a2edc459403f807e046408e8097144e03bc6f040bb823a3244550811908c6289a04bc097007e001c08880bb031e05d41318007087e0e4c08c811d0236145c11b80f70e5e1c7c3908df50c66164c0e38c4503b20ec41c38725192229ec6a18a4283b3046408d8a891a8629420e3c11d023208dc390871f000e10fc1c981c71a2629420e3c263070e079c2d78585199d07162ba89428387046c05182150e76099c4d940bb807e001c08880970176084c05c81c503861cea0e2c1e11b8e0274051866b0e1a31f468340bb807e045c05d89f7007e046408b8575137902ee0e2843b087e14dc04b803f0a2e0ffc08c811d022e071c13387170e8a08dc16a809b178e02ec4de41c7822e25920e2c03f1431044604b803f087e001c21d8517031e071429781c701721cbc3908df50c6618d4314859314321c5c08d81d902422b04381829b05aa15840878267188a012c05f823b04b62b842e0819b022107661328924838f10ec21f81c50a6e0f7c297818f0732025c01f80070232047408d8517046e026c5e380b304a208cc2688c91058207640e38dd90177099c3a286e5033e067405d41d9821e046408b835501f21e0c38087450f1a16342c7858b0aca0f542da85e5076e0e2c2f085b103c60a6c12385b904e206644de41c5807e001c0e2817582ea02e20e2c263031e025c01f8119023a145c11b872f1bea18cc2c980f7038a31140e38d431431071e08c8117137907160c7803f023a046411b80970e4204845608703022e28644de809701ea00fc08e8119046e1c84090872f05aa043c28b845d0b5a065c0cc811d023208dc0018117038a1aec12d80c1001a017c45841c58006045c08d824307b222c414c82a50546017c36886791af103de08e8119046e1cbc6fa86330b260b5408d891b124a0d5407e80c50096067407b86e2831f00fc00382130172063a0e1c0a31b8d063e08b890d0232063a07bc119023a046c16c8d35051d025e01f86b3012e03dc353811d023208dc34b84f51b8e1a9c08e8119046e1a5c27a818f822e08544de40f78d4e047408c82370d2e13d4003893301de2a841d88b9101ed03be08c811d144e0c742ba836b1551025e04b86a30d661584353803f087e001c08c80030876047408d851701362f1c05c80b30d26084c12882d3026214bc29b869b09a20f7c35784ef07aa1fec31786350bca0edc0778a2714d2067c55940ef8232045c08d838b0bc216c40f1824705361f4c2e089bd0332272a04bc6b30d4e00fc21f8007023210ec08e8399072603bc04b85370d560e1c07b823702eb2db409840f78d4e001c08c811d01721a5c27a8aad14a208544a440ef8d661a9c01f843f000e10ec29786b101de016c09880b90d2e13d407b84cb09a60a0c34a40f7873210fc21a811d022e03dc6ac84ea8263046408e817481df1ac41cc86a7087e001c21a8119023a139435784cd09de03bc07b88d5017103de08e8ab70232297411b8951042a1a5a077c007023204740598655046e2f144a84097800e10fc1cc83930d4e1acc01f81190006047428b85290d360b2404b86af09de1fec31785d307b61a5407780b30caa08dc5e28c3907362522077c3991a0d025e3598007000614a434d843f07320e4c353803f0232047408b811b00b6025c27a8697046e08cc5e380b305e60bdc34986a50a82063c348815f16a227141d78399190614cc5354097823a045c26e8695000e000c294869b087e0e641c986a7007e025c05c869703c224cc5568bc50762195455080d99906097a04bc6b3000e000c294869b023a045c02d803f0232046c11b8233178e02cc17982f70d261a942a08417031e1a8434884a902be271a01fc43f09da14142d4805b012e036401f86a701de1a8c20b83d1087e10ec08e811b0a2e14dc35582b305ae0a3c20183871af603141f5809b18ba179a077c0d9012e16a400384db082e) (q (ReplayFast.packedGroup 6 0x1b8a12fc11d04bd073e0c883f7039e00f421a830b007200fc21f843b023a045c204847108da003420a841f07d614dc26e8dbf0a820eac044425f919e032437541cf84be10346e183d505ea073a206c43508e2102624883ea84bf0fdc12f83d1007e101e001841d00cd097e21a8b5704bd0f5621a83d51b85100e0cf88c487ff1fc408c811b0fd2067c3f34175914e067c45240c9819205d21fbc03f083a0fac24883d10232000c08b811b00c206bc02780e7083e00fa163cc8f117907563d9854f0d5e13c434b419183aa046c08b8191092a0faa12fc2c704bd0fae01f843f087610546dd41d5887e10ec1f5849103aa36e45c643eb8236045c0c883d1007e110421f8007086a000c21d811d092e0af450a82f7082a107c29b828f16c2037a027c04f0d42192402686ea87bb001c058800300be045c13888af009e17c4350809d0e390f6e13086ea87ab016c23643d3842a104438581e10e6d0f46210803e876f10d46a98d6286ff046408e884b109a085c4284377800612442478044858f016c163436989b6022219bc119022e2022168c4351ac10b2638e86e309521cba155c115022618da130c11b034606844d94111822202443324111823a045c467811113de06ac1cd83b88357045c1b383611159035608c811d1abd00fe06a803f087e0464001843b023a046c212841b084e0cdc18e83430a5a0b6c159828f01a60bfc0828101046214140d581d982322de20d5c119023606ac0d782a9063d06ae00181db0922010408c886d11be21f206ac03f087e0464001811b05ea0bf402d826104a2095c28182ab07fa0b242128427020a040418e8a9905a2035407781ab1b8e1e6418f82a9096a12441db8369194a21ec4288873076207621b4c11900060474007804110ea21ec43f879d10d90c7e08c8a5911be2b52164c26104b60da2130c261055700fc17c82c884c30aac01f82610a820dfa130c11d022e083c1bb805b007e0c7c1304089811219da1dcc11714050ede21f84350a82139a1bbc3fd0556016c01f824f04aa0ddc16880d501de15041d380b5800e02d421f850307a20edc044865a876f0ee408b83b687a31dbc329870c87731c0c048871e876f0284486437f884e0b42164c2c9066d0dde213803e86d3016c1aac43508e50cde21f843b0836109c29b40898ca60224333431f887e046408e842705e30404177c4ff046d0aae155805b05fa12d414b42ab807e109417c82fd023600fc127805b05ea10fc08c843b023a106c2138537051e04140d584b505550bb608c811d0e1a1c0c06381e2855710fc28180ef05520aaa169c3f306850b4617c82f5087e10ec08e811b0a5e14b406d828e8593047408d8bba858f370c23840f7886a10ec4eb40d5887e10ec06a80d30a6d03be07b80ef0ef90aae08b8a0481ef03dc3c184f10e410a9e17089b0854b190c0f08644853f0dcc08e87670e4e1cfc38781e1119d08fe36386bb0d7a1ae42b3823e853b0c7c14e41cf8232046c0e781ac853b1b6c24386dc85331b8c0518692850b046408d8887110a067c447404f809e1a4c0288638809f014c027863e84e3045c485425f886a11b212cc6bb01461a32123cd0709d1078e56c81e314860ec452841e387660ed451d40c7842e086c494403f800e078c05c80c7007e0464001843b048e33ac21185570832156c6ae824b00ce097c34b871d0dc6014c45b825904de1e4c1da88da84df15d4472425f8232047412f80a30d42233c10a82191a220ec4521425f8232047456c892d1b8d09766e9891a84b3108c38e86970006046c2ad824b0dc6019c0298a71111d092e08c8003023606b40d781cd00c1091e0038b90824304845e2865483c700fc0038119023a078c12880b30aae08da10ec693013e19620f1c03f05c6046408e81e2818f00fc0038119023a031c05c80b305c609440f1c557046503260f18119023a032445941e3823204740ce8b0882eb047408d81751365076608c811b009606840d786f2818f00fc2ab80c6833725cc22d896c82eb299c46140c9833e234a063c1d901921cec00381190006047408b82370e42031c3be81750336078438681e304ce079c59f80dc83c7046c4d982171249066e063877d02ea047408c893308c2243a0bac11d023208dc12340c7823a046411b872101921cec353803f000e000c063819b0a461ddc0718175019a25d20cdc507023a046411b87210e7610fc21a877f03c61c3427381e1099e066a0f1c6a7023a046411b8721013a2b0433540c783b2032439d86a7007e001c001811d043a148c06381e31b5e03746e8868883c71dfc283843f086a04740f1870c818f047408c82370e421cec3538007000607843868daf01ba1a2406381e6843b047408c82370e421cec353800700061ddc0718175019a079e479821711fd076635380c90e760b1c087843505ea0bf411d805b0efa076433581e70e1a0954361824b043a0a7415086d90efe1244237424b8232046c0dd81ad0de508761ee8565023a045c2e0860f0a1a083a0f3c1d90cd6016c3be856505fa0bd435380c90e760b1c08c811d02360a6c0f38237049e13b436181ad0de606ec12541e783ee0764335805b0efa032439d803f087e10d408e8721178a140c0f081750a461dfc0f1c4e711a1076602d877d01921cec01f843f086a046408e825104ae1c84281870d03c2) (ReplayFast.packedGroup 6 0x7360e681f0892f0b64417403d807a2d62013c02700cd010e020804302de2b9a24ac36503422bda02ac1a10b0e01542cd43d7884e10640714339869a0ce41b58b4c867331fc19c83d68827112420944938842109418e448b89162abc1f48aa489170f941f38aaa891306846704403998a099c20185aa890f117455e446988ba24da226c45914e508f610a823c8827112c4068447089632c44ef84450316103e4db845d13c910361a285d8880716742c343f788b227a21f5c4731a1211b20bac3eb02ea22d21f5cd4f033a068451843d9883233da0e6cc4103e907260e481cd19590f46134853909a90f2e0f985951b050a86150865683ab11240ea425f86e6097a0f3c1e7013625d20f0c39903c105a600281688547115c151437f85aa03f206bc30501ad0df603f8da284e709cc6b940ab889602aa0f5c44b03d50dee2238cfc86f301f45c942e981022c9a169c50f096e111c27282b919f90b3603c80b285470a541a8818918e230fc2348b19054500460088d1c8597045c585800a854734c41be8c7b09c611a424e429785fe05fc0a78d3084f3318c2878d091b0108f610c8a348477116c4d041cf88421412088c45b12e5029e0d781cd014e06ca07bcb2106a5039e231804988c229ea01fc04901ee00fc58d81110476039c02583d1039e06fc6d8804e837f046408d8278807f044411d80e7009606fc02483d1007e10d408c80030876046c20a8c9707d6073c4ff81d516ae09e402741d58a660ca411e41118476039c02581d5037e03dc1e8803f0232046c28b841f035e1ad434986eb0df20aa4380859706f22ff43d940e7807e10741e8803f0006044420f81cf01ce019c147c2d90495039e08c8117023606bc073411183aa01241e8803f023a046c20a841f039e044469f8b95096a1a4c375870105ee06dc0ed82d5051e18fc062837b17cd09e616c8c2e83ab000c1e881970476075211ec4db08e508ee20e803e837f0f4401f8003037e065c20e81d580ce05640e0c2610232045c08d81d4837f0f440df869301ee1b34024803f0a2e107420a841f0dd634fc38082d51a121be415481c106f212ba0dfc1190236072c0df81ac83c307843b984cd0e2107f608c811b05b237520f0c4d30ee504461f582b3039d01260fe82fd0236046417a81ad0092094417c803f083e07841e88003087608ec11e841d00ce0cfc03a85fb09ae0eac6e782e904f20af408886ef0d46014c3af427984be046408b88d70482316c4f742418e1212a4370423d823604640d683d1007e001c001811d083a019c039803b082a09040e7423b87a207f417e811b02320bd40d6800300be01241278251002a00fc20e804f02321fc422e87e683fb00fc0248119023a08ec17b81fd18e908ee11d804905fe0b5c0e7423b809200fc08c811d05e635ec0fec3cb0465078601f843f023210ec08e8117174e0934636892f041613f415c852e809300fc20e804883ab271c0ce89ba80930f44024824b037f0b640e741758806235a024c00307a2019c0248119022e321a0acc119022e046c0ba88ae8093012454c800307a2019c07b803f009e0f540df80c904be1a4c37582cd083e0fac0e785ed056615240ac82a3090a07541418279057a076c11e81fd052d075600183d100ce032401f841f0e021a4c16686eb023a08ec02d82970df60d942788ab0837f0f441ea811d022e06fc0f082ca837f0f441ea804f0092000c03380f703aa1a4c37282cd05a605641518297047608f414182bc82b303dc36681b7037e070413c86b50df205645ab42d38dd61b941b383eb07a2013c0018067023a045c29282a916ae135c10789ef05790a8e366811d022e0a8c165c20f05790a5e1e88693021e00fc28b83d9083e1c020eac3d107aa012407b8119022e098416582d3052e1a440dc81d507ee1a320eac0f707a21a44027803f0a2e075c13c823b00b6096c12a86af0caa0af42b28113054616e431481d5083e1aca14bc26107a20f5402780490006019c029837f081a09e402d829702b201d2206c261009e046408b81d70d820fde09789ba86ff0f44003843502322d5c0ed827900b6056423986c1001e04bc0588665013a2462169c2d30d31012602481ce85a7014c39a41cf807e10fc21d84151aad01261fb81cf05a60f4407b803f023a046c20f83eb05520b24159828f05ea0bdc1bf84650a2a119c1e58c7d0006019c18c825f081a006c62b821501da01243ed437f85520b2421f850119320dfa206c119081a098422d86930cb20274489440d8006019c08c88b70006019c37586a10cca0274142437f8006019c0238d6b009e0dfa1fbc1cf007e107c1f582a90566123c2a442d3800610ec16942c7809e22ba0e7c1cf0632045c08c89bb08c627b215ec6e10e12014c34a41cf839e0acc1f541cf807e0f4407b811d02360a3c17a82f70506073a0e9cb79063d073e0018067075a10ec07681cf068a105459c8c971b9e074c0278075001e02220e9c89f11c61e9c47441cf8006019c0238073009e213a0c8c2151a8503de1e8803f087e001c001843b023a045c08d819107ee074c01e8039039e107420a841f07d614dc06f8491057a36fc1478b0701ee0bd416c8b1100ce0aa403a800f0022022400380b10006019c21d833f02320eac1d38b470c82097c18f82c707aa102610b821912310f5634b871d00a6))))) (q (q (q (ReplayFast.packedGroup 6 0xcfe21f8007083610841cb42d1849e00fc20083150322124c210810d05c20b9419f8337071a19bc392877701420b4219fc315007e100408d811d0422001c001873d0cc21cec38b86e5071a02840ce828483230c5401f84010176046c08e8211000e000c19f873d0d360e340c883a307d20f9c4a0850711c10e8e1d183e511d603d44a543a391ce03d44a24191807e046c08e821108021cf41c6831501760e8c480819111450e8e1d1889d0a0e23f21d1c3e311f6064444d438d807e046c1c6897f13050e3608d8a7f007e046c690433f807e100405d811b066e0cfc1358a851516249c46683e501ea1aaa19fc337062a00fc20080bb0232047408d87c5130623d44be889507c608543b286ab0e4a014c63a8db6866f00fc4b34315807e100405d811b023a084408c896f13661cf41338cee849f02ec01f811b023a084421f80070232000c21d8343062a329c20c841b063a02cc1278505066e26cc0f1873b0e42099c0f34337849e000c21d8315194e001c1a1841b016602ec1db8336849f093c001843b062a329c0038343083602cc18e841907be0cfc05d843f0232047408b811b046e31d427f8cd500b611946bd82a905e611b40278ca100e60d341ec83a2866f000c21d8ca7063a0d0c1ef811b023206bc168c03f0236047410882d114e21bac372851706ce2222168c0bb007e046c08e821108da253c4918269033a1b92127c00308760c5465380070686106c059831d08320f7c19f80bb087e046408d833705a2005c0eb8073069a00ec1e981af055211b41c6824f0a0a0f541db82171299093e003841b0166046408e8117046e093c6bd83d905e60e8e1d1820b01110e3605d803f0232046c52d89b312e628fc527891904d20e321e9c00308760cfc168801706860cdc0eb8073069a329c003841b01660c7420c843f0232047423384ff046e03bc51a80070166046408e82370176374c1dbcbc5042a04843d642d1866e00fc001843b062a329c0038343083602cc18e841907be0cfc05d811b023a084421f84350232045c6808d1d009e11b415484671a120edc16883eb17a2093c27388b505920e941e9446d807e046408d88dd11e223a444788cb117a09a45764337886a006c19b8b5708e10cde00d800308760c5465380070686106c059831d08320f7c21a811708e611c402d846d1aa2212408d8117063a10fc08c804f1a6a359c42d83370a0a17e410d446d817600fc08c811d0236142441888190ffa2bb441943158876000c1f683428437375c38e418f800637ba048c73701221c1205dc315082a0c5420b803f02360474108859b031e1d1405d821b000610ec19f873508da122c232873f09462a52245c11d022e0d3442b446d8b3600fc08d811d04221cd439d83151922045c398831313a1063e20c831481770c5420c803f02360474108859b0e760c5421f84ff031e02ea220c78306261d5a1f5c43508da123c1f543c78dd61bcc18986e6862b00fc08d811d04220c542cd873c862b04742c3821b09160f1c18a811908821642245c43b0006335a220c119023a0f9c2318a20878f086c18a8587007e046c08e8211130e145c54e83e70e790c5621f8007000610ec64b839684a71c0437b851d0dc9086e10d84170b1d086e01f821b08020c54220846304a50c5601f840102360474108898909de122c39e42538b0e00fc08d811d042211042cb873d0a2e0c741e384610ae9086e2c3803f023604741088253062a086c2d3873d07d237344c345a7807e047408d851b9b9a145a220c587007e046c08e8211023225a46e089b2843700fc08d811d042210fc0038119143e2a6c2778bf7095a24ac11b8aa904361c5a18ac253087e0c542778441086a10ec08d8df10b0e00fc08d811d042204646e0859089df161c08e811b131209b4532431584a600fc08d811d04221cf423185870232047450f83e912d1094e08e81190832106c20a8dcd1b9e094c50f84631535094e2c3803f0236047410882530f061cec28b851b0efe13bc67b845f0b4d094e1298cf709de00fc08d811d0422161c2d88119062a33622d8c7350eda146c3b544ef807e0464001811b0a8a0bcc17d81ad00ce097a129c587007e046c08e82110b4e16c439a876d0a3613d4277876b0e3a1da412984d08b63046408e831508c228722d3c119023a15d4513459b807e047408b811b12ce26fa2cbc3e307d2262a2c8c46312d1163e2c3803f02360474108811712b226fc6e089d28b130b7c1254587823a00fc08c8ab48aff05ec6974571868a0e6419985c70c1515be1e1807d0a5d159e0408c4f17e1159613581e48ab70fb45f0854f883a0cf22a4c5490346068450945499172067c46345138a26068c464453f8992020c6e4453d80fa2bd21e8c1f907a10cee1f68341067600041cb453b9a9a23a229ac4c119d914be6ca80b88a5b115c5f4452b87de363a294c41b0b86084215ccc030a8e0ae45b245178a2e298c2de897a8a2f14a428b826d154514a64c38269133d064e6d382b5032514961d084bb0721148e5b28c2119c5145e135826714f907460e886208677105420e833a839f109c0e7450d88c22362284c9950a1209b413489848a1329844bc450784d2064227ecd4b05fd138e10382fe899b11ec5a544b1874e2c82257c4af08c63522257c86d08be219a253c2171a65127626083d9072d) (ReplayFast.packedGroup 6 0x1084203419d807e046c0c88a19033e2b741f489ac83232a0c0cf8ad481d710fc0038d9c819b2f14090866a816711741db40538166014c08d80cd1bbe03ac44a803f0236260c4d9811d0422000c21d84171aba26040d1825281d702cc0758337007e046c08e821102321b940ce826112e503ae05980bb007e046c08e82110232228c449826903861b92066c0b3007e046c08e82110232377c06686e501d6064444981c3833e227a0c8c0eb1bbe00fc08d811d042203343728053033a02bc18a40eb807e046c08e821100a6105c066873d015e0e32066cddf0166032c0298417023602bc1db8337112a0e340d186f6819702ec01f8119023633bc4d940b3817602cc1338053007e046c08e82110232000c21d841d082e1094057873b0e7a032c33d80cd068206bc37280f3070e1cdc1d2834d01d503ce08c811b0a2614ea066c03f0236047410880bb04ce014c20b873d015e108c20e843f062a03346e083e711c2129c6a18c8115a5033602980af062a001c001803f0236047410880bb04ce109434d84170e7a10741d180b90426350c47383e512bd02ce05d8053082e02cc135811b007e23340298119084a06bc1db8261019a1a4a059c0530166105c08d89b3007e047410881190e7a06bc37280f307ce144454740f38232046c2898a868167014c057c43f000e302a029c0bb007e045c08d8053139a02bc08d811712ad02be08d8053023a00fc05785170176046413488ba815f02bc6e6831d08420f240c840af815e10ec001834300a602ec01f8119023a046c1f68419083610543b686a1063a1d8428b8ddf0dd60edc289826107620ebc13284ef119902be21d80030686014c059803f087e046408e811b082a0c741f684190836145c05782511bbe0edc15480f308ca13fc11982f7096a2f4428440f3888212a41e340af817600fc08d811d042210fc00381190a0a02e41ed80af0e42079c0e186a6815f02ec01f811b07620ed43e282671511014e01f811b023a084439a80af000610ec1a18ddf0dca105439d831d07be02ec00383ed0832106c3a289e30d36014c46e846d11d2026c1d7842c815f377c079803f0832105464880070006046c08e8211015e1a6c39a81190dca278c0298c8881e703cc20f803f023604741088007000602bc34d8119035e0b420a3c03f02360474108873d017610fc00381190aa6155428c84ed042e13c43a1896f0e8213441ca40f3823604640d7803f023604741088007087e0e5c39e838d062a1b940cf848a815f00fc08d811d04221cd405d843f067e0c5405784930842043439d82e10e2e073c10a80c70bd102be01f811b023a084420d873d01660cfc1c684270e8a1cd421f80af015a0c7439d85050e2e266427a814701e634dc56d414791420d8c4d140f39b820f9c56940b3807e046c08e8211000e0464001824f028e03cc0598ddf07d61cd434d86e513c6106c39e897109162a3c54083e91301122e01f811b023a08440ce889f11c6370447843eb849e0fac1db40b3800e109c20f80b287d702ec01f811b091626cc256826b150a233428883ea895b046c25640f3828e093c05d8007023603cc0598415083e377c16883b70916033413584ad92fa225413083ea819b046c4d9803f1306144406686f6891702ec01f811904ce09a44d289771146067c1f5c3650dd50ede05d803f0916099c13489ae85a300fc08d811d04221cd437289e300a6227c47188f11b82232a0a3c24f007e046c08e8211000e046400182d1067e0edc33087350d360fac39e84151b9a1cec04f8ddf0dca014c0a34401910e247c1b1892087d7001c001803f02360474108833f0d361cd41f586e500a61004466889507d2231a200c03f023604741088735000e000c19f869b07d61b9402983df080212b438b809d0a36370444644ad807e046c08e82110e6a001c001833f0d361b94029843f072e046411b841f095a278c44c8dc111c5100639a86e500a600fc08c88c1033e23c21f5c3df000e000c01f811b023a084419f869b023234d41f58717013a100428dc0bb000e046447d81e711020d8c25688f88803032c076867a876f0b4419f824f017600fc08e811b076e0f6c20083eb0b0e26cc10a871d0d2e03344be851b1129161e05d803f0232047408d826704d226944518977042a1c7428dc3630a350fae08c811d02360faa200c3db07be0cfc05d803f000e046408e811b0b0e099c13489a5114625dc10a819d07aa1bac20082368b0f001c21f83df072e02ec08d858704d6147444a841f0e0209844c0458787b602ec08d89b3042a0f7c19f803f000e046408e8a85119a260c1ea80cd046e1a84200c4ad06c6145a1edc0bb007e046c1ed826704d6249a1edc0bb007e046c47a826912010ede168833f023a046c1db888907b610543b286ab1bbe014c37b43db8236047444480bb007e046418e8517035e0f4c1b383da87a700fc08d894f04d2248a1dbc2d1067e02ec01f8119023a046c1e98dcd082a145c20089b3076e31d466a821d091614440d184ef84d62252245c0bb007e046c4c0826b151d087610e86f288030b4419f824f017600fc08c811d0236099c13489a5114625dc0ce8363076e1bac1f5cc7519a90f4e168833f049e02ec21f80070232047408d83970eca19bc355809d0e4a08dc63a841f095a33543c286f700a612a444c82671195)) (q (ReplayFast.packedGroup 6 0x55c0cb82ff020e06bc02788af0552070e16e83d6831b10d421d81170236063460641bb802600ac001843b1a8d067e5a8812f80260c6401f80f90a8e048426d811d022e137402d802b000e04bc078819d1b9e067c0a3846703b6006c17f8075020e063c05883cf034703340098319021e086c3ff419f807e151c21a8119023a045c08d801706ee065c2388d0113e20bdc0db82910466157c48381c3034506762878120832f004c0158003020a01820a3c435087600ec01c849a825f047408b84dd06d2048207cc02b000e000c07c4121805600fc00380030a8a03e615f82b301ba106c07040f382020b32009c41d028e03cc15880130056001c0018101082e037a079c013005600fc003811d023604040a380b905ae0a42048c1e101221c2a06cc11b0e161c1437086cf02be29b2060c2f705f60a42057c03f023a046c1568290812307843b984cf0ee1014e048865e809b00fc08e811b156e2b7c1348a908027065c20e843f148e014c026819d083a00fc001811b084603bc20b8425015e051c02d8da500260ed41d981210532030400780d900be03cc53b4013833a108c20e805301de11940a38425007e105c6d28013009a03e4393872f0dc6129413840f9828e109401f84171b4a02bc08c811b09ea1c043c2812f03c6247448b891906d60dc41f1854880a7051c02980d3814602fa05ac02b007e036c0698db30169014e20e8425019a371a009c19d083a014c35d846b084603bc6e38425028e033405180130181014e212804d033a1074015803f000e000c08e811b082e108c0a380df05620a4417b80531b8e03bc27a846b0d95014e066805304b1013620e804d08461e0a026c19d083a1c8401f8119023a152c20b819f0d8601340778465084a051c3bd8da50de604bc25289190432288a026c19d083a067c3618417087e152c2828721007e046400181bb01f2051c21280a31b4a1a9c4d486f30c96017c097804d117d06ee3bb802b007e001c001811701c2356c159877f0a32282a0cfc417033a10742a581bb08d603bc07c80131a3103e63bb843f0a961414390803f0232047407c873b0a3a2ae452f821512a503e621f854b0a0a1c84167802b018a00fc08c811b01a603346d286a7124a246c07c86f3033e376a0ddc02b000e000c21280de833b067463c81ba83cf08dc63e84fe83770d5463e819c8323047408d8575155206446f1419d828e045c08c819d0376079c0eb815b0056001c0018417084a037c15881e917f203c20e2c119038907a620e8425082e000c015800701be079c0ce831b199200ec0f441c5838a246a0f3c1bb033a00fc08e811b002e27c417b82fb0522051a0e1c017021e0aac37187190cba1c5c39786430e4e0e0412282c50536129457d41bb8146051a0d1c017021e1c0a0cec01b083a0c6c08c8197084a03343ff84630ff1065e05d81478056001c0018417084a038a087c119023a17e440b81190bf2208c3fc40cb819600fc6f240cb8232047440b40bb81460b5c6bd40b388b6207a051c03f023a046c17a82f90521014e12d8dac8097090438a402b809602cc015404b805602ec08d89b304ce032a015c10f009600ac01f811b023a08440a3873b00a602ec21f80070232028c38b81970e8a13d40ce841b02160e5c39e81e712a60f9c4a4419d807e046c08e8211028e1cec02580a30e2e014c08781970e8a13d418e802b000e046405c825c832f00fc00184270abe0b9c033410f8096051c029843f0006028c28284270aba092c03340a380a6063c08581968097051c21f804b148e00fc08d811d0422012c38b802b028e1cec029800708461d1427a836f084a02bc18a80b90389012e212802b007e046c08e8211028e014c025843f000e000c34d80a308461d1416a837f0b2618cc07e84ed0aaa0dbc6d0845d062903f60038119023a2dbc11b40a3807e046c08e8211028e1cec00380030d3600ac029804b087e0b0417982f505c60b7c07e87450dca162c2c986330146105c1cb873d00a600fc1b78371062a0e344cc819d033e0ebc2a989a707d22b42051c7450ac2043c01f843f023a045c2768d0d0aaa129439f846719ee1af4105854503761c142be8d6c805700fc08d811d0422051c02980bb087e001c08b809b0056085438b80a3032e063c20b8da112ba1cf20cbc119023a08dc21f842705c213fc02d8230831f000c2c48066814700fc08d811d042202ec01582150e2e014c001843b01460d0c20d8589031d028e1b780528057026c01f811b023a08440a3873b00a6028c21d802b087e0464001836f06860fb420d8419031e078c2b6824a814700fc08d811d0422051c39d8053087e001c00183151b420e5c20d818f0d36092c05182df0e2d051e01f811b023a08440038003032e1b9420e84210d36092c17a82df0e2e051c04d809d017e197a0a3c03f0236047410884150e7a10ec0018c970232051c18a83bf11e624741f48914828f00fc08d811d0422107c3a280530096001c00184210d360dfc2c986330b1a173c20e81970dca092c17b8735028e128c39f84b5090a0b7c38b82d5082a1cf405d82170aa214643a188010e660dd41978405068d051e01f811b023a08440cb86e5083a108412582df0e2e0bd420f8745000e000c34d82d5082a1cf421d8c9700a6012c05d8119028e25c431982150b260dfa0cbc19700a6) (ReplayFast.packedGroup 6 0x6bc12f82a9063e102438e865d0e561cbc38b86bb0e4e1b8c0898249037a0a8205ac41b016a01a420a802b059a016c6bd80cd087e06ec20c8505018a0712063c01302361c7437187170da2057c20040c580560b34034805b1af6004c125831d0006019c12f80cd0232045c0e3812e816b00ac20a82cd0006001c06e8013063a003421f84350876047417982f7016a018401380b105be0b9c28280cd03760fc40e280f1007601ac24f84b5018a0a743e187590e36031c06540c5822e242205ac419082a004c18e8119023606bc17b8003000e00ac06e805300d200340098435023210ec08e82eb016a013c65c80730076127c25a82a907721054166850f046d02d601580b507ea097a05ac02b07ea0bac16083df0056031401f80070232000c08e811b016a232c45e88f111ba09a434d874501f6164c319855509da2bc411b88e9059a0e3c6e740b5802601a4006803f0552119c232801b0fea1fb43f783610b61027e0098117115e056445688ab06c21baa04ec02b087e04040838d7b039d014e2658069023a045c107809700a6199c046870a80a701a426580971b9e003408b811d041e014c04f839f07360e7435b80691b9e016c28a800d0e26158c32d8069087e241c04e841501431064282409d89da004c384805b005600fc00380030142108427b80e30d2a1c546d2809d0b45028600987090876000c1a184ed02261c340508c5f12820d7c4a34053899601a401584fb01e6014a04fc7030e56134c38f409780b6001c04b83a70c821452029c11709960474107806900b6004c015843f000e046400184fb017608dc118831d09f20bcc17082df01ba038c03380f1012e014c1c9809f04be03245cc821d08221bba04fc013022e132c08e820f03f21a54386804b0cb6027c1e9409780560fc41d34069812e01a405a80f8824300fc08e8117023627645048269139103e608c811d046e10fc210842709fd02d609c809680d3025c0158101012e106c034404d8e1a133c0264069812e02d4015843f020e109c6bf80af00d102d604b800d087e001c21a84e7084e10846bf839701de01a41d380b48163045c08d82bb007235e204bc02b007e10fc0038003023a046c07c80df01c63694158829105ba0b5c28080b1022a004c0018067024204bc0e0809681f3105420c80f880ef001c00183d680d3046408e8237000e00ac00180e30876004c1a1842101de06740e2400d801a01a4213841900ed04e6080802a801b060c0158101031a00340c1842101de10fc2808dc7031a00340c1842101de10fc280806902720676015803f087e001c08e811b0376106c0828397033a09bc2ba8aa91506141c56b419d80260c7401f8119023a046c4d981e3144e297c134873a8323046408e893f14860854550418d83060034015843f0232047421082f0830700fc0018007005601a409c80dd057e15145aa8077001a10fc21a841507e213fc07c80fd017203bc56084e9017a2d8405f83a5052a003c0cb8ae1022904e601f811d0236279a03bc02b007e001c001811d0236037c07182bf052101a6006806900ee051c09c40978242025c10c828481f300ac21f8119023a0b3427f823701f1051e01580070006106416e80e282730bdc17a802b087e001c08c8003023a04e416b80e3082a0b341774139802600ac21f80070232000c08b89071afe03e420a80e3092e019c08a8121019204bc10b8219120504be009800300ce045c16483d5115d048638086fb09e21b8a08ac1bb0232045c0e28191137903e621f8d7f120e06ec06680ef038901de083802a80d300ac083803f05e6151c006802b000e000c034807701f2037407180f107e2362c1d240f985ea01dc05f803f05e6151c015800700060b5c05c83bf082a0e9406f8d8b01e101de01f82f30a8a10fc21a824680d30bd4061400d80d2003401f80f90a8e048426d80130056001c21a8003023a046c03b841b0842041c18e829106560384187835101e101de08e80f9007e151c006846b08ca016c009802b000e000c08d807705220bfc06e80f10496060c0a381dc80ef00340ce81bb08ca004c08c811b05ee070c03b8197035e013c15488bd08c20c7a03bc069001a119401f80f90a8e004c015807500ee051c5ec4069801a016c0ce811d022e137409084db01f200fc2a3846b037611940ea8069002a04bc08a82f7031a051c0444115805600fc0038003023a046c14882ff022a0372097c02b007e001c001811d0236106c083829105fe038408ac06f01e101a602d832708d606ec6e78485002600ac01f8119023a046c0078197025e108421380d50202041c14882ff035e0a7c0db825f055212ac18f85ff0c02128417685790b320a9408a838300d208fc1218139042e1b1402886e2825f065c02d802b007e001c08c8003023a046c63e812f052208cc0718415017104be0098119022e046c0e181af014f0aa4163400d8242143c097812109b610d4009803f01f2151c242805b0056067c006801908e2076c248848f05fe070c0538d6b01e22f62053c0190376004c18c811908762dac05381e103a507a601f8117023627d40e089ed140e27ec20589c683c310d45908013022e078413087010dce1ba437786eb0ac21f441ba834883c310d459081171151070e01580070006070a006c05b002600ac00381190006045c08d800d08ce))) (q (q (ReplayFast.packedGroup 6 0x14fa015cb7d131d009e64585951709006e2608d0a802f111425f85410a1e318c4f98c4708e612cc49782ad04aa14042ac82fe8027000c59b400f996e005a006c4c506b20d5c1d0847d1aba2e22003c06f028a0052001c02b000e00ec0068003020202e2001c01b001e109c66f8002801f003c01d843f001a006c63e850301de0452007c01b004e2b8405f4003805600fc0038003023a046c0a384191661003601d801b087e046408e805303ce004c02980271bbe006c128804d00760c74006802b087e001c21a8003023a045c056842903760fc412f800f05e60bdc16b822d04120374078804f0552012c25a8d8b074a13ac35289ef012206ac0908734809f006c056802b0026009c0298ddf00760c740dd825f08520fc40f4805a801f004c01380531bbe00ec18e804d003606ec12f802b015a10a41f88251001a10fc00384350232000c08e8117046613fc02880dd00d2013c6d784eb0a66003c06c806300b5013e0018007003602b4015805101ba00ec00980271bbe0c740dd8cb9009d01a600d80ad005600ec21f8053023a0464128823309fe004c21483f100d9014601d843f00a6047408c801b04a208cc27f8013005602b421483f100a224bc034806d8a1e0e9a034c03b087e014c27f8013004e377c18e801b0376097c01580ad08520fc40068435022e13ac007805b057a018e0f489ef04c20f1a02dc1bb0026009c6ef803b063a027a007c013004e014c6ef804d003602b408b8465001e029a029c01b04a200ac0038119000604741718231015a106407180df00a22ca2026c03b003600ac00380bd020214ba01dc0270026013418c8415084200fc003802b0006038c6d281bb0076013e027809e8077006c0dd8027082a108401f80070056000c0718da5002610ec20f804d0632097c05180df00a2003421a811700e602c401d80bf093e0efc25a82a903d222ba026c01b082a108401f80070056000c0718da500a2009c009804d0be6013a026c027009a0f2420a8421007e001c015800301c636940dd809e809b006c003802b0842000c20a80d301c5009e009802b007e001c001804d084210540138da501c5013600d802b000e01340828197001e14bc05e404d8036004c0158007000602d4026810501c6009c20c8053178e31f2029c013087e063c282404d816a006c015843f02320474026850309fe09441718231083206d2026c0130056000c029804d0206019a026c05305be0b9c0264053816a006c029804d04a2035407e404d81de0132029c07700550136006802b09c2014c05a801b00b61cec560877d087e10d4273804c80b700ac27080b500260c740038003022e06ec08281c501c60fc42d2405380260c743b5877f0eaa1cac3c5831309e6064200dc063016a045c08c806900b6006c031805102b6004c26b846700a600ac0038003087607f403684150686108420f825f01be0aa45948907018d01b600d806908d601b4009831d00d2006c233806305ae0312036c06300a2045c08c806900b6006c0ad801700e6004c18e8467087607f4006802b007e10d4001811d02360a4460382b10932011c03680db068603dc04b850f02020a9c0ec811480db004c18e802b087e001c08c8003059a037c05d8419019a14141548b791299014601f811d0236030200dc06d0036004c031806900b610d403a8131120e11c404481bf16ae043c38e86430dc601441ff408980c601a402d80750262241c036801b002600ac01f8105004e369420a81a280eb018c05a806900b60274036801b00c6014c0098075037e2d5c027850f0fe501d66d5806d80c6014c034805b002600fc08c811d023601b423280b5015e143c04e81af01120ac414882f705ba01d4154804f11d90226034805b00c60a0c04b8088816b004c0158105051e009a057c0c900d2018c02d8131120e01b4195851501d60f3c23281bb001a004c01f843f086a0464001811d022e046c0628291015e02d469a82b1055e13ac0208b230abe0a2c15481c1115d0316031801305ba0b6c16c82a9018a10a2064c06900da11940318013005600fc00381190006047408d831d0bda0f242108415083e08dc6d280df0552019c158829105ee01d41ee406d80da005205ac03f087e10d4001811d02360a4405782fb05620abc27580730612011a036c063002600ac08c811b09ae0ca405a8105004e01b46ee40b580d211940dd806300a6004c01f8119023a046c05a829105ba0b6c16b82d90552241c12f80c7825e102418f850f077103160dd825f120e004c015843f02320f7c20a83f108da141406683d51bd60c7a05ac00d086a000c21d82fb05620abc03984991939018e034805b001a004c0158007000610ec05a834301c6018c0638107020a109c210809d1af60c74064801b08ca0312064c069016a018c02d80070056000c0718105020e03842358157002e0bfc0748072818f001c0158003016a04040714063800e00ac00180b501c6004c034805b019211ac23389f11b86072c0eb80630202004c21d800306860c6412f80070056038c01f843f0232047463a84270552108404e831f072e102439787250e2e1c8410d80c70a3a0ecc56540c9800e00ac00180b501c610ec009834300d2016c006803f0202041c0828427084202746bd831d018a1194087872f0e4a1c5c10d851d108d031600981190236) (ReplayFast.packedGroup 6 0x361fc80cd001904ce1808b1e820b0d341fd854f020904c60008bea825f0fa4678834502350486599833280bb104c0f28aef0b5e0e642e5805c823700041368b450586033a08ac187165e2d12020c041056e32b2086c06b196904061f3826d0a99036e2c285df01b6033a062c07d018903de07b8d3901f702bc07cc9df015e03e407bc80d16fa03da07cc057197503de057880e81e7349c169854681e302bc65d40df86c2024a06dc095030d02be0578cae818b0f1449c40af88b6031405740c787320f42062c057102103061a58479098a0cea05ec39b185902be22d8a74814b112419480df0961028e2878d7e811f00045e8405d973a0cca02ac47f02d5001e047805500fa0c0c00580550786001c18e805d0add023e07d80558182015404184c91b95015604780a500a90226014817900d617da02ac08f000e015405780890145023e230800700aa02bc044808f01f102be0478055000e26dc26680c5101902265a5842f0052069c62c81370282052411a8c9505c22f34632805e80ab022402a808f01b502965be80da8113118402ac0550112023c51a40a396fa28d2044c05516fa2c74039c033103101565be8055152a001c02a8089132229bc1338bb313c9015602a8089000d015602a8bb1017901565be83f7089a116454b8143026500fe1d58d76800f0614003403b88d2244200dc427021a0b842824007800e006c5d880c11495006e047801a801b00345c1401b807e006c041801310b1006e207801b139d00d628a846e803700d400d88af110601f402a401b93ca00d41c28cd1006a00fc01d801b167602bc5eb8cd304d6340c0d085ad042628045e582e50a7a03ca01ac0351151015600d8d04806b00fc01d89e5006a104c040895b08b227a42608c4d16020d6c24489c0806b006c59d80af13d214244e0803512b500fe00389e08077001c05189e0806b086402a4007811e001a007c45d0fc5001e003800f00661f7a007c859000f023c007803b006a001c0988818806b001c5d8880c800f003c04180071952104c6338034800f003c01f8033000d01be1d58bf2800f003c041801b13d201bc0078083099207345a78007001e132404181cd04460c0c58f81b1182101be23089b6801f02940078b7d0fbd003e0528073078201bc2628413001e0c741f7852b0846216408a83ab1812137c26d85950a610296196806f00e602945be880d1762206405fc45d106902966c983c1098a04bc11c801b063a04041f7852b084604541d58c0909b614c40f682b1055e2ee2039cb7d0149003e1bc8325001e0de403982fd03ae02fc5a340a5814a03c401989ce814b03c4052803310b1029603780f1014a2e7c063809101ee0de408d893a81ef026c5cf8237035e05d424980f70241029620780f100de13141bc80a5025f0c0c2098b028243236444b88c502ea2ddc45a40f781ee264a08dc461122103de11e80f50f7503c6037880d0fbe1fac41583790ffa024440280c7104e20dc133821900aa2eb2063c41317a501be03783c1190601bc6c484c1078220e441580c7100a2c3408d406f81e201bc07b803300de2ec4097881881f70f0c641406f81e203dc078885900de02f4181807d0016008c1e18509139e0c74212835b0a7a27ac10980fa81e32df40908033024203c45d8850d0fcd04860908139064a0eec18d413981e222a2090c7e501e303c401981210263023c097c461106d04865be80f1006603c45d8881881e303c45be890481e303c404789eb10b2024405e80f504d60fa4090856904320d94502412181ea09ac1f48cc6806b0c0c19286251686002c01a8bce823b04a457e812a8183362406040f781ee2cb208dc3e916ba09ac2e48ae90c2e148208cc5af0b4209a40b081e502de3642055c48300b500ce05583030066002a08bc4570a4503f625b80fc822b0f0429a411385f60722087c4c30795041e23d857e820b0fec2b3410188262a3207ec44b18ed03ee3068b5c818f13040408d0a8183130462680c1082e031a07cc459146103de65484250add03ce22c890c81e30d3c4ed40a597c6326c5c78c10811f0eec5b9408d811e2d041c4808d0149005e194801701bd03be2318cda81d72eac63040e9825a118c56140df865209e206ec45d08c62aea06dc45d157d03661f7864081ab17ec29983990819025e1818096801b13141fc847d00022e1c1a1800d083a0e42069c46319c9028e20980a2801b13141a583f901a6000400640d387f235a45c180cd883e2e22065c45d08c22afa064c45d1575031e1de83ab072102f64ad80bd00ae200a062c14b1822062c1938447172d025e2638096809f0f1402740c18782345205ec96112a902ee2ab85a8816b14cc2b885fa81630ca425840a98a1e12dc2b983cd1a19000e00180a8806f000c01b40af80060c82056c0031a89029e001836c8147000c634409f80062c4a04ec00315c5025e0018b0e8123000c59e408980062caa03bc00316e101d60018b2480df000c308406d80061362034c0031691018e0018b5e8017000c005405b8006110a028c0511b0d01661e2807d0939014e180844f181d0146028800917c901462638051000a2f92028c28913f207ca019c15509ae00cc5d089ab00b235aa027c4c100fa08bc0508938809b17ec3d2801d06ad012e1ec8524805700ac11d8996807f13246cc403b8782)) (q (ReplayFast.packedGroup 6 0xbdc01280d708aa12dc28780490116027c0c7831701fa02a408f8045194a2d541d28d26808b001c056806702060212008cd230036062c05182f30056035c182845500d2012423e80fd023e037405d8025069a35440088044817700941a6804706de1ec40764099820e11540bf8ce9029902361f380da80cb309c0bb8173174a0bfc60b81a501322fb462a82db06de0192015c02b1a7202fc5be802a81170b7c64f404b877a012a015c02b01d1012622a80eb024d00ae00d815d009200ac151808b1b0a0e92015c0dd08c600ac024815d1a46006c05180990972143c05d8559075a1404109822d077a339404687fe81472e9422a817f030204ac0a784e281332cd40aa8a530a660ca45d5810e8093118c06480a308c600ac0ae804902f22cd4567801b08aa33e4103817900462fa4230812d0546059a024c15d0f92118c0ae82a30056006c0078115013229f453b80f30091026642381190bbe026441e411588aa12ec6cf84530742020415c8b2109ca145c275846b03ee049c0b7859f1051028e231802b02ba006c22a817b01b233e42e68be9040e06945e68115022e24bc0518d22822b006c22a8cf9040e17340d28bcd04c607dc06c811503ca16bc2e585df02ae0a4c051846115922d9c4ce417b82ba006c0bd8b3502aa06240758d2282f7118c418815d00360c04151848300d2348a0b3c83d01e62112096cd9f0742020459080111959045e0bc817d03ae0d4c5fa411588aa2fa406c817d08a60e8415c8b15164103ce25b850f01fa03cc0fb83990c162bac6bf410f89be11d2083c151040900c65c5803117de307c1f0812a81b310dc2188c34812f0ca40aa8b350bf600f400c405b860e016a00dc01b01ba34e405f403f84ce0632015c46308ba00fa00dc4570056006c0588b7d012d006e01b801a812f118c036c45d1081016e03e809c80a3007c6614037860e007459a85fb00fa00da01fc00f153d00ae0ae8b7d1a721f7a00dc45d08c6001c420400f825a003c00d845100560a240bd8b0b020e059c5ba812705be072c0d9402b803600ac61f81fb03fe003c23b8451012e058469184c7026a00240c1402b8036003c04b8d2308ee11442638135001200ac13b818302c100ae0fd8c3d03e1006e007801b0896131c581800900a1006e007801b007e01b408a401b821e00cc691800f021e00fc0608a5303fe112c06c8033003600ac0a6805a8037003c08b803f0182294c0ff844b01b20554263812d032204340a681af003609fc113855905d50646019805a822f294c0ff844b01b201fc1158183029a0472087c45d007e112c41a846308ba12c4191884080db080c2258c4706f6043c08b854300da149c11083a505fe053c553418384fe089c5ba4117898e09fc11381ee821f0024087402b84fe08942fe400f801e080c22a802b022e05ec0954117801e080c22a84bd189204ac07e8c1b022e348a007c00f0056060c0bc8b348307060c00741159a462df4065400f8056008400740e788c611745638b7d15790086209802304e605e461a8cf90b9a2fa421b8021195a075c17f827b179a06a416f8ca5180207d2015c02b01ce12f422a82030316346c0958c1b1892115407e846b1aa2032a073c02b0322062c07381148323062c01580dd01cf00fc073418b801e060e019815d88ba118c43c411788d62dea073c457074e2bca015c0e70056045622e80331069039e01580dc81b307ec60e40ab889607ec0a981288057118c01580ab04062df42308a7b10e20a8c07e40ab81ce00ac231803f029220a2015c463007e03640558df304062d940b7811716fa00ac5628999012b045404a8934822f31240aa8b7d040631246f984bd007e10ac08b82a30fc1045e5b28457183611ac590830b07320d1465540ab807e05245be80ab08c620ea055c0ab007e0522055c0d908c62df405587e081cf115c01f80e681571184151884707c6210c41f8845073614e40558af904da201a073c32309610366231803f08ba2df456340ab80fe115c261810f015607ec0ae8296815707fc13a403f88c600fc0038cdc80e3115c08b405b88c621da010c02108260a1c13985cd06fa2f340388b62807f020c01f81330156001c02d40ab807e02ac04180d88157156c055403f9bd200fa02dc05b01cd0576113818280df112c01381fb1bcd00fe01f841500dd02ae15184570155053617f817f0299016e225818b00b6009c0fd81ff000e348c625829680b7112c0c584c9060e016c2ad815d0546120a0c5c00701b9060e13e81f48157132418380aa822f1e9408b411d82aa294c560818a822f055459a832918322d4c00c40c18f4a029204cc18307c602641c5400d898a030400640e1805e0fec08e8193149a045c070418f864609e20c6cb351782294a0c5c12718322d4c00a4187860e130409a416586c60d9455d407182e6049c0e581648053069417f8109005201c402f4185873233ea0c1c3e304d207942cf85af0b56172c2ce86151b1a0cd4666851f06ea06640b8416982f635f40b482ca830305fc093416b88fa2faa0b0c18109f9056e67886030ac904760958aa7023a0744070415982aa0ca4612415797d205e40a782808297172c2ef83330bc6182a0a4c4570161051e22b8b68816b0f8c05a401b8842006a0a2cd39102104e61b18c2a81f3001c07c413781ea1862066c00701f5) (q (ReplayFast.packedGroup 6 0xa6057805480330154057808d0006021400c8815141e2fec0388a0e8033023402a80850052019465e84130062305c01e815506520062032c055010a02340008169007601e42098481004232f41148c2702ee05cc5d5806505ea022c0688ba502a606cc05b812902da109c212819500d214a2032c2ff1866030c05b82db05ca2fb2014c055010a019465f803b0826120461a8229184e05dc0b980290116034408580b681a3104c07e8ba880cb023402a8085197a00ec03e800102d201940a44009811a000c0428021143628340048015012a218a004c021011a021450d8009002d02562408130811b118c02a401780aa118c02a80851a1d002606a88168007015400b80af00aa118c0428d0f012a118c0428001011a000c0b5800902de2cd440c400988fa002466081f90af6010a001c08510ca03440b78cc103f2000c02140d1810a2cd43ee408d812a104c1338bc319ce118c042808d146e03741ef80d107320e2469583ad14be21bc0988d51067a10dc61440d18826034206ec38b07320346579886e811b104c5d18267011902562318085007601e40108413143625a404a8a2901a20e64579886281a30f9c010838b0bb6218c2c0859d069a046a04ac02108c6021450d800102d6218a00bc05508c6021401080af012a205c042803b00f2008402a8463012a25a450d801501a2010c06e8a291446347c00b8a2681bb02140108463016a286a068c085007601e4010846312d20f945c083611445025602a8463010a0054687841304ce0f945d18ce70b0a333c1c540558022034402a80850042336404a8a391456051c4dc40d180aa021404a80fb001e219c0078a2b00423364209800102d62bcc0c28a4480ab021401d807900aa266a04ac03b00f202144cd4055810a015403fc0dd14550156042805501f6003c508807f184d020e074801480ab03ec0428021082600040078015143a284407985af010604ac0fb81e50aca098c02a8a448107003c03fc17910cd0126209856b0c5500ee024846308ba24f45be8085007501ee5d880fa8093021404a402181ee009401080850092104c1018cf914a61f72010c0250042021407f402181ee009404280490106052401087dc809302140128049142e012401281051ac9012603f8105004a066c08081070092023c098802500f6104c3ee811d10a902560878852809304340808107020a0124012807b122603445228095002a04c443340d18202104c0048b04812b025451e80ed10cd025613683e510ce206c00d80a301ea04dc068848d0129040601281050202041c03d881b10ce00744dc410f8ff21ee4481410180f600943db8101020e0094086845b17f6207a086c45b0092009400a810701aa207a080c107009200940808015021303543ee4101804a041c0248083011e11f4434886f020221b405287dc820f009407f41059a7200945be8818809300940428083149e0124041810396fa28ba015c007005503fe015807380e626da07ec92f194503ce2e585df16ce28aa076ca2b1b16206a075c9b9017f008c04183071a7902464dc802302f20244515845716ca2f4c2e681f7148a083405f82b7068a011a072c13d0249038e1b08a3081c30c4400f40db86c6028a022c4c100ee115c04181ff05fe05840a7812702e6011432083ef0905035e03e845b01ad0036025800c81af001c196881f009a03ea067c04d103d033661b846e8197001c01940bf943a056c4b640b9856a0ab409d40ad9a522912025c0cd1762012c04cc007003d021e003801080c3017c5be8a3a80bf116c527401f9a46007a028c45b10d1010e0218b7d1465010e52b8a40807320845fd886a802b28b4524845b16fa28e2002c09d08660c0418380ad0196003c00281510116307c083801500720ea46ba8687010e19a2002c0cb001e0c1c0568303060a02e403083cf03c60014051837306060c1405d8762800b0c0c05c8307015a032c007806103c60f3c0288009087a001421c830500be0b9c17282d90086105c06b877880bf017c572406180c21ed4030806b00a202fc21e82e70aee010a030c0ad0196003c0674051886610e40658c35001e0c1c0568301013205fc0a6806100a234d41d48d750de21ce436b815f141d02e621980cb017205540c040b98196003c05680b9019f10cc21c8c35019d035e29b80e312dd02e60358109017e02e2028c0cb086605fc0a680510255010e2198439019630d40214061819610cc0bf8c150299017e181830506e601ac002842500bd010e056800500d62b9403082e5035a044c07f80428177035c05d8a3881af0d9c1b18a48819f06bc181830506e6028c1808a2d02ea059437640b980120014030841d0171032e01280ca80a30adc02840bf800a02fa065c0ad0606032605789b8817f0b7c170805e81770d9451f40ad8866050407b40a983d617aa051cc8d1a721f9a017c3fb005e02046cf8c53020a038204fc085013d003623e8c7f0019027e01280071919022e12b825b025102165d880f680d30fcc5c4406782320f8c0a5404988b628ea022c3ed0c81010e17e81cb021900ce511845b143900ae65f8a2a803f007c51f845f14b1007e22d8d24803701ac00f83e904da006a012c011001e11740a2401b8086039406789350b0605bc2e48120802303ec007c01b0056062c0088339001e032c01980070146) (ReplayFast.packedGroup 6 0x85020a004407f800316fa26e40008b7d003e000c060881a80070214231831100360214001845b08c6000451885fb014a03041a8885e800702140704001800a000c5cd8c8b1882001c00f8003000a132400040038006021400c4005800602bc04280070896001400480ab004e002c022801e80170214002822701310026042800f005500160078085002e000e0028003177a03da002c003000e0014100804f001a2a4c100804f001a001c02b882c800b000c0098009000a012c003800301ee2e7c418400581ee050c225800501ca048c126800a8013000c10f800901ed002e25a80348013004c0038b9f028602a428a8005180a34c419540038006001c53c80070012009451f4009800e007c00a800b0012003406284c10026000c00e807707da120a00ec00b0012003426083c500b200ba00ac00b0012003406283df078a001c1fe83f90106008402d8015001e0072010c007013e009424a826712d9002e012800710ce03dc00984c100060c1c2258135004e07fc0378c4b0906156c00540138046004c15180f6802700a40098025040232f40104023802600a41008025004621a2014c099176202bc010402388b60086012802901ee001c43382a30015007600380f080270214009801d0015004e0098ccb003b0214003801d0042008c3d289b88047008400780f8804300743d280ae803b001c00c881b000e01b200cc463002f032c009c0af010a00340018307001e004c59a8a5302de07dc00b803300ea01c44b58cc1141d005e00780971979004e042800f016500360148087001a014400b400d8026003200bc0f7001a005c006800712da001c0018a11145600c402580390146100c51f4017800e000c0ef8017145500560038866801b003400380871372206c0268a2a801b118c0578cbf08b6033a005c00700fd00260038cd88007021c00180f6800300041de80a080072ec40014005800a112c0a18bab006900162258bab0041000e00180f708aa002400c8bd300090026016800b197e002400e80b50029002e059802c8007000c004c00b006e293a001c02d0622032400181790009000e001802d0622066c01683110192002400280d90046007400680150bea32141d685c90bba2d6c1cc8cbd08ae14b45b2830d0b9a02e400f846b052e157427f40098012001201bc45b0059002601680091979000e001800580a200b2001c043073600b400e8015000600dc0bc828d0032001409c80a2800b001440c40379a7600b60168b7d00e500b643380031455002e00e8015000e002c016804b10ce03ac048402d8016001c515400b997a002c22d8d3b017e21a2005c45b0132002c00380c880171304029804b00860c1c22b8b03006e006452a8a23073214e40fc84d504d625cc016800a80030004320403780023552019c001013900c600080a6805f0004649400580020012005c0010015008609f80cc803b000459d4019946e34a45be8a4480270004009401785d200ba006c0bb116d00260008062800704cc000c001002e2df401280851036000401280850165000607b8001002e00241c280030136104c0a4801d0f4a142c08e4001802e2df4012808500120e1401080011372052440d40018042005c0048385082602c40048017004a02140008015011e00840218019001a000c40e8baf0c0a02f2000c00300120ec404280250042010c00c800d17ba175c2f78001006202f440e40318032005c05a80088003006400b8009016a006400b8025010a002400680011012019c0b488148043005c5be8025010a032400b8b7d004a0214001809b174a056400dc0b310350066042801716fa00940564017810a041a006c021001a117454a800d00422df4077400d801a021401089b4801b0214010800f14362df401940098012021c04280170012001c07d80190042104c020800d002a00c401b82670036012c02181f9198a2e8c024859f0b5616142e5861b02de16740958c2102c608340dc82b7007621bc04983e902b60d740b8851e80770004097803d008e209403583450662028a00dc81910ca28dc049801b01b500de0188015008200dc51b80e3012500de001809b006e01343ee4037809600c400a8003013600dc0268814806f010401d882501be207a018c413006200dc06b8014806f283c5e988648063010400a803f01ae2062006c0190062104c00088190fba012c5e8800d012a2bcc01c881d104a031c40a40318082104c01f8037141e21940bc8030806f00dc4308481030e001c25740418102044201ec0810002010200bc009010a005a01dc0810042104c000808919f2173405c820c8033001c0108019143a2ec44e84019800e03ec5d88019000e26e4040800712da099c2098bc302aa206a00cc007003200a45158d2d000e26e4001809b098201dc240804d103500a6003807a8033001c5088bb11385005e01080ca8013005c0428009020628ea00bc463010a017a004c08701cd000e01d807d000600242438085007601f40018a2f00132df4001803b00fa034c0018085007601f4030400380062df4012808500e6000e04680170006021400c80150012283c06a8814801302340428055197a00a400b808d010a006400a83e500120154209803d17a633e40fb805d04d634a201ec08d010a006400a8109002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20989 : (runProg 6 (evenMask 217) (s20989,get4 s20989 0) p20989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h110 h111 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s20989 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6777 u4 4),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1340,(R Z7551 u18 18),Z1340,Z1340⟩,(R Z2346 u110 110),Z3832⟩,⟨⟨(R u65 Z450 65),Z7053,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1506,(R Z7663 u119 119),Z1506,Z1506⟩,(R u113 Z2726 113),Z4154⟩,⟨⟨(R u111 Z763 111),Z7306,(R u111 Z763 111),(R u111 Z763 111)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3047 u115 115),Z4418⟩,⟨⟨Z1134,(R Z7430 u119 119),Z1134,Z1134⟩,(R u48 Z2048 48),Z3445,Z4688⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6815 u4 4),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1390,Z7581,Z1390,Z1390⟩,(R u112 (R u111 Z2434 111) 112),Z3875⟩,⟨⟨Z522,Z7080,Z522,Z522⟩,⟨(R u32 Z1523 32),Z7703,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2786,Z4222⟩,⟨⟨Z922,Z7335,Z922,Z922⟩,(R (R Z1843 u4 4) u52 52),(R (R Z3131 u53 53) u57 57),Z4490⟩,⟨⟨Z1164,(R Z7464 u119 119),Z1164,Z1164⟩,Z2170,Z3524,Z4929⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z6852 u4 4) u119 119),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1420 32),Z7602,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2520 113),Z3998⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7106,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1572,Z7769,Z1572,Z1572⟩,(R u113 Z2933 113),Z4282⟩,⟨⟨Z1018,Z7370,Z1018,Z1018⟩,Z1922,Z3189,Z4542⟩,⟨⟨(R u32 Z1216 32),(R (R Z7502 u18 18) u34 34),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2229,Z3619,Z5256⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6959 u6 6),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1463,(R Z7633 u34 34),Z1463,Z1463⟩,(R u51 (R u49 Z2590 49) 51),Z4080⟩,⟨⟨Z669,Z7145,Z669,Z669⟩,(R u96 Z1604 96),Z2989,Z4370⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7407 u18 18) u119 119),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1989,(R u48 (R u32 Z3274 32) 48),Z4626⟩,⟨⟨Z1255,(R (R Z7523 u18 18) u34 34),Z1255,Z1255⟩,Z2304,Z3706,(R (R Z6722 u4 4) u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6793 u4 4) u18 18),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1354 u74 74),(R Z7565 u18 18),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u48 Z2359 48),Z3859⟩,⟨⟨(R u10 Z471 10),Z7057,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1510,Z7671,Z1510,Z1510⟩,Z2749,Z4166⟩,⟨⟨Z767,(R Z7315 u18 18),Z767,Z767⟩,Z1749,Z3075,Z4438⟩,⟨⟨Z1140,Z7436,Z1140,Z1140⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3456,Z4718⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6820 u4 4),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,Z7587,Z1401,Z1401⟩,(R u111 Z2453 111),Z3880⟩,⟨⟨Z541,(R (R Z7085 u18 18) u34 34),Z541,Z541⟩,⟨(R u32 Z1534 32),Z7710,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2807,Z4232⟩,⟨⟨(R Z933 u66 66),Z7344,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u116 Z1860 116),Z3141,Z4502⟩,⟨⟨Z1188,Z7472,Z1188,Z1188⟩,(R (R Z2187 u74 74) u110 110),Z3555,Z4992⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6887 u6 6) u18 18),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1430 32),(R Z7608 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u116 (R u113 Z2551 113) 116),Z4018⟩,⟨⟨Z622,Z7111,Z622,Z622⟩,⟨(R u32 Z1576 32),Z7780,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2939 113),Z4308⟩,⟨⟨(R u116 Z1024 116),Z7381,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R (R Z1950 u6 6) u34 34),(R (R Z3210 u110 110) u128 128),Z4556⟩,⟨⟨(R u96 Z1229 96),(R Z7509 u18 18),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u111 Z2233 111),Z3666,Z5800⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R Z6967 u6 6) u119 119),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1484,Z7641,Z1484,Z1484⟩,(R u116 Z2673 116),Z4096⟩,⟨⟨Z705,(R Z7154 u119 119),Z705,Z705⟩,(R u96 Z1608 96),Z2996,Z4386⟩,⟨⟨Z1091,Z7412,Z1091,Z1091⟩,(R Z2002 u47 47),Z3324,Z4638⟩,⟨⟨Z1281,(R (R Z7529 u18 18) u34 34),Z1281,Z1281⟩,Z2315,Z3756,(R Z6736 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R (R Z6802 u4 4) u18 18) u119 119),Z186,Z186⟩,⟨(R Z1358 u74 74),Z7569,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u48 Z2363 48),Z3866⟩,⟨⟨(R u10 Z475 10),Z7066,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1514,Z7685,Z1514,Z1514⟩,Z2775,Z4194⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7322 u34 34),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1765,(R u116 Z3087 116),Z4458⟩,⟨⟨Z1144,(R (R Z7449 u34 34) u119 119),Z1144,Z1144⟩,Z2130,Z3464,Z4732⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6839 u4 4) u34 34),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1407,(R (R Z7593 u34 34) u119 119),Z1407,Z1407⟩,(R u113 Z2508 113),Z3884⟩,⟨⟨(R Z559 u67 67),(R Z7093 u18 18),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1548 96),Z7725,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2866 u52 52),Z4246⟩,⟨⟨Z967,Z7350,Z967,Z967⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3154,Z4514⟩,⟨⟨(R Z1198 u119 119),Z7488,(R Z1198 u119 119),(R Z1198 u119 119)⟩,Z2204,Z3561,Z5001⟩⟩,⟨⟨⟨Z310,(R Z6899 u6 6),Z310,Z310⟩,⟨(R u96 Z1445 96),Z7616,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2555 113),Z4046⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7120,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),(R Z7799 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2962,Z4322⟩,⟨⟨Z1029,Z7395,Z1029,Z1029⟩,Z1969,(R Z3234 u47 47),Z4566⟩,⟨⟨(R u96 Z1238 96),(R Z7513 u18 18),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2243 48),Z3675,(R (R Z6361 u18 18) u34 34)⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),(R Z6973 u6 6),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1490,(R Z7649 u34 34),Z1490,Z1490⟩,(R u116 (R Z2677 u115 115) 116),Z4116⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z7169 u119 119),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,(R u32 Z1642 32),Z3006,Z4396⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z7416,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,(R u111 Z2021 111),Z3339,Z4662⟩,⟨⟨Z1304,(R Z7537 u18 18),Z1304,Z1304⟩,(R u111 Z2334 111),Z3761,(R (R Z6744 u4 4) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6808 u4 4) u34 34),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1376,Z7576,Z1376,Z1376⟩,(R u112 (R u111 Z2430 111) 112),Z3871⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z7073,(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨Z1519,(R Z7696 u34 34),Z1519,Z1519⟩,Z2782,Z4210⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7328 u119 119),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1814 u67 67) u115 115),Z3108,Z4474⟩,⟨⟨Z1149,Z7454,Z1149,Z1149⟩,Z2136,Z3515,Z4904⟩⟩,⟨⟨⟨Z287,(R (R Z6847 u4 4) u34 34),Z287,Z287⟩,⟨Z1412,Z7597,Z1412,Z1412⟩,(R u113 Z2516 113),Z3982⟩,⟨⟨(R Z564 u67 67),Z7099,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1558 96),Z7732,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2924 113),Z4262⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R Z7359 u34 34),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,Z1911,Z3163,Z4528⟩,⟨⟨(R u32 Z1203 32),(R Z7492 u18 18),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R Z2214 u47 47),Z3614,Z5176⟩⟩,⟨⟨⟨Z330,(R (R (R Z6949 u6 6) u18 18) u34 34),Z330,Z330⟩,⟨(R u96 Z1452 96),(R Z7628 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u51 (R u49 Z2586 49) 51),Z4066⟩,⟨⟨Z654,(R Z7135 u34 34),Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z7828 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2978,Z4346⟩,⟨⟨(R u116 Z1035 116),(R Z7400 u18 18),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R Z1976 u104 104) u110 110),Z3250,Z4598⟩,⟨⟨(R u96 Z1245 96),(R Z7519 u18 18),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2253 48),Z3699,(R Z6585 u119 119)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7005 u6 6) u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1502,(R Z7656 u119 119),Z1502,Z1502⟩,(R u113 Z2713 113),Z4142⟩,⟨⟨(R Z747 u47 47),Z7298,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u96 Z1648 96),Z3032,Z4406⟩,⟨⟨Z1127,(R Z7424 u34 34),Z1127,Z1127⟩,(R u48 Z2038 48),Z3397,Z4676⟩,⟨⟨(R u10 Z1317 10),(R Z7545 u18 18),(R u10 Z1317 10),(R u10 Z1317 10)⟩,Z2338,Z3828,(R Z6766 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6779 u4 4) u18 18),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,(R (R Z7561 u18 18) u119 119),Z1342,Z1342⟩,(R u48 Z2349 48),Z3842⟩,⟨⟨(R u65 Z452 65),(R Z7054 u18 18),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1507,Z7665,Z1507,Z1507⟩,(R Z2731 u119 119),Z4158⟩,⟨⟨Z764,(R Z7307 u18 18),Z764,Z764⟩,(R u113 (R u65 Z1701 65) 113),(R Z3049 u115 115),Z4422⟩,⟨⟨Z1137,Z7433,Z1137,Z1137⟩,(R u48 Z2050 48),Z3446,Z4690⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6816 u4 4),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1397,(R Z7584 u119 119),Z1397,Z1397⟩,(R u112 (R u111 Z2435 111) 112),Z3876⟩,⟨⟨Z531,Z7081,Z531,Z531⟩,⟨(R u32 Z1530 32),Z7704,(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2795,Z4226⟩,⟨⟨(R Z930 u66 66),(R Z7339 u119 119),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u116 Z1847 116),Z3134,Z4492⟩,⟨⟨Z1167,Z7466,Z1167,Z1167⟩,(R (R Z2183 u108 108) u110 110),Z3525,Z4935⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6853 u4 4),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1424 32),Z7603,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R (R u113 Z2521 113) u115 115),Z4002⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z7107,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1573 32),(R Z7772 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2934 113),Z4290⟩,⟨⟨(R u116 Z1019 116),Z7375,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1923,Z3191,Z4546⟩,⟨⟨(R u32 Z1218 32),(R Z7503 u18 18),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2230,Z3620,Z5455⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6960 u6 6),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,Z7634,Z1466,Z1466⟩,(R u51 (R u49 Z2591 49) 51),Z4084⟩,⟨⟨Z670,(R Z7148 u119 119),Z670,Z670⟩,(R u96 Z1605 96),Z2991,Z4374⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7408 u18 18),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1990,(R u48 (R u32 Z3280 32) 48),Z4628⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7524 u18 18) u34 34),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2312,Z3716,(R (R (R Z6727 u4 4) u6 6) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z6795 u4 4) u18 18),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1355,(R Z7566 u18 18),Z1355,Z1355⟩,(R u48 Z2360 48),Z3860⟩,⟨⟨(R u10 Z472 10),Z7059,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1511,Z7672,Z1511,Z1511⟩,Z2750,Z4186⟩,⟨⟨(R u111 Z768 111),(R (R Z7316 u18 18) u119 119),(R u111 Z768 111),(R u111 Z768 111)⟩,(R Z1761 u66 66),(R Z3077 u52 52),Z4442⟩,⟨⟨Z1141,Z7437,Z1141,Z1141⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3460,Z4722⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6829 u4 4) u34 34),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1402,(R Z7588 u34 34),Z1402,Z1402⟩,(R u48 Z2469 48),Z3881⟩,⟨⟨Z542,(R Z7086 u18 18),Z542,Z542⟩,⟨(R u32 Z1535 32),Z7711,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2862 u52 52),Z4234⟩,⟨⟨(R Z934 u66 66),Z7345,(R Z934 u66 66),(R Z934 u66 66)⟩,(R (R Z1866 u104 104) u108 108),Z3147,Z4506⟩,⟨⟨Z1195,Z7473,Z1195,Z1195⟩,(R (R (R Z2188 u74 74) u108 108) u110 110),Z3557,Z4994⟩⟩,⟨⟨⟨Z300,(R Z6888 u6 6),Z300,Z300⟩,⟨(R u32 Z1432 32),Z7610,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R u113 Z2552 113) 116),Z4026⟩,⟨⟨Z628,(R Z7114 u119 119),Z628,Z628⟩,⟨(R u32 Z1577 32),Z7781,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2946,Z4310⟩,⟨⟨(R u116 Z1025 116),Z7382,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1956,Z3211,Z4558⟩,⟨⟨(R u96 Z1232 96),(R Z7510 u18 18),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u111 Z2234 111),Z3668,Z6119⟩⟩,⟨⟨⟨Z380,(R Z6968 u6 6),Z380,Z380⟩,⟨Z1485,(R Z7643 u34 34),Z1485,Z1485⟩,(R u116 Z2674 116),Z4098⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z7157,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,Z1624,Z2997,Z4390⟩,⟨⟨Z1093,(R Z7413 u34 34),Z1093,Z1093⟩,(R u111 Z2014 111),Z3328,Z4642⟩,⟨⟨Z1283,(R (R Z7530 u18 18) u34 34),Z1283,Z1283⟩,(R Z2318 u47 47),Z3758,(R (R Z6738 u4 4) u34 34)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6803 u4 4) u18 18),Z187,Z187⟩,⟨Z1360,Z7570,Z1360,Z1360⟩,(R u48 Z2364 48),Z3868⟩,⟨⟨(R u10 (R u2 Z476 2) 10),Z7069,(R u10 (R u2 Z476 2) 10),(R u10 (R u2 Z476 2) 10)⟩,⟨Z1515,(R Z7688 u34 34),Z1515,Z1515⟩,Z2776,Z4198⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7323,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1770,(R u116 Z3093 116),Z4462⟩,⟨⟨Z1145,(R Z7451 u34 34),Z1145,Z1145⟩,Z2133,Z3465,Z4734⟩⟩,⟨⟨⟨Z276,(R (R Z6841 u4 4) u34 34),Z276,Z276⟩,⟨Z1408,(R Z7594 u34 34),Z1408,Z1408⟩,(R u113 Z2509 113),Z3885⟩,⟨⟨(R Z560 u67 67),Z7096,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1549 96),(R Z7728 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u116 Z2879 116),Z4250⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7351,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3155,Z4518⟩,⟨⟨(R Z1199 u119 119),(R Z7489 u18 18),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2205,Z3572,Z5061⟩⟩,⟨⟨⟨Z320,(R Z6919 u6 6),Z320,Z320⟩,⟨(R u96 Z1446 96),Z7617,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2556 113),Z4050⟩,⟨⟨Z647,(R Z7124 u119 119),Z647,Z647⟩,⟨(R u32 Z1581 32),Z7801,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2965,Z4330⟩,⟨⟨(R u116 Z1030 116),Z7397,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R Z1971 u104 104) u110 110),(R Z3235 u47 47),Z4574⟩,⟨⟨(R u96 Z1241 96),(R Z7514 u18 18),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2247 48),Z3677,(R Z6393 u18 18)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z6980 u6 6),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1497,(R Z7650 u34 34),Z1497,Z1497⟩,(R u116 (R Z2678 u115 115) 116),Z4122⟩,⟨⟨Z724,Z7294,Z724,Z724⟩,(R u96 Z1643 96),Z3009,Z4398⟩,⟨⟨Z1122,(R Z7419 u119 119),Z1122,Z1122⟩,(R (R Z2026 u104 104) u119 119),Z3384,Z4666⟩,⟨⟨Z1305,(R Z7539 u18 18),Z1305,Z1305⟩,(R u111 Z2335 111),Z3763,(R Z6745 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6809 u4 4),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1380,(R Z7578 u34 34),Z1380,Z1380⟩,(R u112 (R u111 Z2431 111) 112),Z3872⟩,⟨⟨Z512,Z7074,Z512,Z512⟩,⟨(R u32 Z1520 32),Z7697,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2783,Z4212⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7330,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1815 u67 67) u115 115),Z3109,Z4478⟩,⟨⟨Z1151,(R Z7457 u119 119),Z1151,Z1151⟩,(R u10 Z2146 10),Z3519,Z4909⟩⟩,⟨⟨⟨Z288,(R Z6848 u4 4),Z288,Z288⟩,⟨Z1413,Z7598,Z1413,Z1413⟩,(R u113 Z2517 113),Z3986⟩,⟨⟨(R Z590 u4 4),Z7100,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1559 96),(R (R Z7737 u34 34) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2927 113),Z4266⟩,⟨⟨(R (R (R Z1015 u4 4) u18 18) u52 52),(R Z7360 u34 34),(R (R (R Z1015 u4 4) u18 18) u52 52),(R (R (R Z1015 u4 4) u18 18) u52 52)⟩,Z1918,Z3179,Z4530⟩,⟨⟨(R u32 Z1206 32),(R (R Z7497 u18 18) u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u111 Z2226 111),Z3616,Z5223⟩⟩,⟨⟨⟨Z336,(R (R Z6950 u6 6) u18 18),Z336,Z336⟩,⟨(R u96 Z1456 96),(R Z7629 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u51 (R u49 Z2587 49) 51),Z4070⟩,⟨⟨Z660,Z7138,Z660,Z660⟩,⟨(R u96 Z1601 96),Z7832,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2984,Z4354⟩,⟨⟨Z1036,(R (R Z7401 u18 18) u34 34),Z1036,Z1036⟩,Z1977,(R u111 Z3253 111),Z4614⟩,⟨⟨(R u96 Z1247 96),(R Z7520 u18 18),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2254 48),Z3701,(R (R Z6715 u4 4) u6 6)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z7007 u6 6),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z7658,Z1503,Z1503⟩,(R u113 Z2714 113),Z4146⟩,⟨⟨(R Z748 u47 47),Z7299,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u96 Z1649 96),Z3035,Z4410⟩,⟨⟨Z1128,Z7425,Z1128,Z1128⟩,(R u48 Z2039 48),Z3424,Z4678⟩,⟨⟨Z1335,(R (R Z7548 u18 18) u119 119),Z1335,Z1335⟩,Z2339,Z3829,(R Z6768 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6783 u4 4) u34 34),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1348,(R (R Z7562 u18 18) u119 119),Z1348,Z1348⟩,(R u48 Z2350 48),Z3848⟩,⟨⟨(R Z455 u74 74),Z7055,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1508,Z7666,Z1508,Z1508⟩,Z2734,Z4162⟩,⟨⟨(R u111 Z765 111),(R (R Z7310 u18 18) u34 34),(R u111 Z765 111),(R u111 Z765 111)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3051 u115 115),Z4426⟩,⟨⟨Z1138,(R Z7434 u34 34),Z1138,Z1138⟩,Z2083,Z3447,Z4706⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6817 u4 4),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1398,Z7585,Z1398,Z1398⟩,(R u112 (R u111 Z2436 111) 112),Z3878⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7082 u18 18),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z7705,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2796,Z4228⟩,⟨⟨Z931,Z7341,Z931,Z931⟩,Z1848,Z3135,Z4494⟩,⟨⟨Z1177,Z7467,Z1177,Z1177⟩,(R (R (R Z2184 u74 74) u108 108) u110 110),Z3533,Z4936⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6854 u4 4),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1425 32),Z7604,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u116 (R u113 Z2549 113) 116),Z4006⟩,⟨⟨Z618,(R Z7108 u34 34),Z618,Z618⟩,⟨(R u32 Z1574 32),Z7775,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2936 113),Z4294⟩,⟨⟨Z1021,Z7376,Z1021,Z1021⟩,Z1924,(R (R Z3207 u110 110) u128 128),Z4550⟩,⟨⟨(R u32 Z1219 32),(R Z7505 u18 18),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2231,Z3654,Z5721⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6961 u6 6) u34 34),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1477,Z7635,Z1477,Z1477⟩,(R u116 Z2671 116),Z4090⟩,⟨⟨Z671,Z7150,Z671,Z671⟩,(R u96 Z1606 96),Z2993,Z4378⟩,⟨⟨Z1089,(R Z7409 u18 18),Z1089,Z1089⟩,Z1993,(R u48 (R u32 Z3283 32) 48),Z4630⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7527 u18 18) u34 34) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2313,Z3719,(R (R Z6734 u4 4) u18 18)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R (R Z6796 u4 4) u18 18) u34 34),Z184,Z184⟩,⟨(R Z1356 u74 74),Z7567,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u48 Z2361 48),Z3861⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z7060,(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨Z1512,(R Z7683 u119 119),Z1512,Z1512⟩,Z2754,Z4190⟩,⟨⟨(R Z771 u80 80),(R Z7318 u18 18),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1762 u66 66),(R Z3078 u52 52),Z4446⟩,⟨⟨Z1142,Z7442,Z1142,Z1142⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3462,Z4726⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6830 u4 4),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1405,(R Z7589 u34 34),Z1405,Z1405⟩,(R u48 (R Z2471 u47 47) 48),Z3882⟩,⟨⟨Z544,(R Z7087 u18 18),Z544,Z544⟩,⟨(R u96 Z1546 96),Z7716,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2864,Z4238⟩,⟨⟨Z936,Z7346,Z936,Z936⟩,Z1871,Z3152,Z4508⟩,⟨⟨(R Z1196 u119 119),(R Z7484 u119 119),(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2189,Z3559,Z4996⟩⟩,⟨⟨⟨Z308,(R Z6890 u6 6),Z308,Z308⟩,⟨(R u96 Z1440 96),Z7611,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2553 113),Z4028⟩,⟨⟨Z634,Z7117,Z634,Z634⟩,⟨(R u32 Z1578 32),(R Z7792 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2958,Z4314⟩,⟨⟨Z1027,(R Z7393 u119 119),Z1027,Z1027⟩,Z1957,Z3222,Z4562⟩,⟨⟨(R u96 Z1235 96),(R Z7511 u18 18),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2235,Z3670,(R Z6153 u119 119)⟩⟩,⟨⟨⟨Z385,(R Z6969 u6 6),Z385,Z385⟩,⟨Z1486,(R Z7645 u34 34),Z1486,Z1486⟩,(R u116 (R Z2675 u115 115) 116),Z4100⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z7167 u119 119),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,(R u32 Z1630 32),Z2999,Z4392⟩,⟨⟨Z1094,Z7414,Z1094,Z1094⟩,Z2016,Z3333,Z4646⟩,⟨⟨Z1292,(R (R Z7535 u18 18) u119 119),Z1292,Z1292⟩,(R u111 Z2332 111),Z3759,(R Z6739 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6806 u4 4),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1374,Z7571,Z1374,Z1374⟩,(R u112 (R u111 Z2428 111) 112),Z3869⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z7070,(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨Z1517,(R (R Z7693 u34 34) u119 119),Z1517,Z1517⟩,Z2780,Z4202⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7324,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u51 Z1782 51),(R (R Z3101 u108 108) u128 128),Z4466⟩,⟨⟨Z1146,(R Z7452 u34 34),Z1146,Z1146⟩,Z2134,Z3467,Z4737⟩⟩,⟨⟨⟨Z277,(R (R (R Z6844 u4 4) u34 34) u119 119),Z277,Z277⟩,⟨Z1409,(R Z7595 u34 34),Z1409,Z1409⟩,(R u113 Z2510 113),Z3886⟩,⟨⟨(R Z562 u67 67),(R Z7097 u34 34),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1556 96),(R Z7729 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4258⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7355 u34 34),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3156,Z4522⟩,⟨⟨(R Z1200 u119 119),(R Z7490 u18 18),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2209,Z3591,Z5158⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6946 u6 6) u18 18),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R Z7623 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2557 113),Z4054⟩,⟨⟨Z648,Z7126,Z648,Z648⟩,⟨(R u32 Z1582 32),(R Z7813 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2971 u50 50) u57 57),Z4334⟩,⟨⟨(R u116 Z1031 116),(R Z7398 u18 18),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z1972 u104 104) u110 110),(R Z3236 u47 47),Z4582⟩,⟨⟨(R u96 Z1242 96),(R Z7515 u18 18),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2248 48),Z3680,(R Z6433 u119 119)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z6990 u6 6),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1498,(R Z7651 u34 34),Z1498,Z1498⟩,(R u116 (R Z2679 u115 115) 116),Z4134⟩,⟨⟨Z735,Z7295,Z735,Z735⟩,(R u96 Z1644 96),Z3018,Z4400⟩,⟨⟨Z1125,Z7421,Z1125,Z1125⟩,(R u48 Z2032 48),Z3388,Z4670⟩,⟨⟨Z1306,(R (R Z7542 u18 18) u119 119),Z1306,Z1306⟩,(R u111 Z2336 111),Z3823,(R Z6747 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),(R Z6813 u4 4),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1385,Z7579,Z1385,Z1385⟩,(R u112 (R u111 Z2432 111) 112),Z3873⟩,⟨⟨Z518,Z7075,Z518,Z518⟩,⟨(R u32 Z1521 32),Z7698,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2784,Z4214⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7331,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1817 u67 67) u115 115),Z3121,Z4482⟩,⟨⟨Z1160,Z7459,Z1160,Z1160⟩,(R u10 Z2152 10),Z3521,Z4923⟩⟩,⟨⟨⟨Z289,(R Z6849 u4 4),Z289,Z289⟩,⟨(R u32 Z1414 32),Z7600,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2518 113),Z3988⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z7103 u119 119),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1560 96),(R (R Z7750 u34 34) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2928 113),Z4270⟩,⟨⟨Z1016,(R Z7366 u119 119),Z1016,Z1016⟩,Z1919,Z3181,Z4534⟩,⟨⟨(R u32 Z1210 32),(R Z7499 u18 18),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u111 Z2227 111),Z3617,Z5248⟩⟩,⟨⟨⟨Z341,(R (R Z6954 u6 6) u18 18),Z341,Z341⟩,⟨(R u96 Z1457 96),Z7630,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u51 (R u49 Z2588 49) 51),Z4074⟩,⟨⟨Z665,(R Z7141 u119 119),Z665,Z665⟩,⟨(R u96 Z1602 96),(R Z7851 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2985,Z4362⟩,⟨⟨Z1042,(R Z7403 u18 18),Z1042,Z1042⟩,Z1978,(R u111 Z3256 111),Z4618⟩,⟨⟨Z1250,(R Z7521 u18 18),Z1250,Z1250⟩,(R u48 Z2261 48),Z3703,(R (R Z6718 u4 4) u6 6)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z7014 u6 6),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1504,Z7659,Z1504,Z1504⟩,(R u113 Z2724 113),Z4150⟩,⟨⟨(R Z749 u47 47),Z7300,(R Z749 u47 47),(R Z749 u47 47)⟩,(R u96 Z1652 96),Z3044,Z4414⟩,⟨⟨Z1131,Z7426,Z1131,Z1131⟩,(R u48 Z2041 48),Z3432,Z4682⟩,⟨⟨Z1337,(R Z7549 u18 18),Z1337,Z1337⟩,Z2340,Z3830,(R (R Z6769 u4 4) u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z6784 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1351,(R (R Z7563 u18 18) u119 119),Z1351,Z1351⟩,(R u48 Z2351 48),Z3854⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z7056,(R u10 (R u2 Z470 2) 10),(R u10 (R u2 Z470 2) 10)⟩,⟨Z1509,(R Z7669 u119 119),Z1509,Z1509⟩,Z2748,Z4164⟩,⟨⟨(R u111 Z766 111),(R Z7312 u18 18),(R u111 Z766 111),(R u111 Z766 111)⟩,(R u113 (R u65 Z1705 65) 113),Z3052,Z4434⟩,⟨⟨Z1139,Z7435,Z1139,Z1139⟩,Z2084,Z3449,Z4714⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6819 u4 4) u34 34),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1399,Z7586,Z1399,Z1399⟩,(R u112 (R u111 Z2437 111) 112),Z3879⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7083 u18 18),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z7708 u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2797,Z4230⟩,⟨⟨(R Z932 u66 66),Z7342,(R Z932 u66 66),(R Z932 u66 66)⟩,(R u116 Z1854 116),Z3140,Z4498⟩,⟨⟨Z1186,(R Z7470 u119 119),Z1186,Z1186⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z3553,Z4971⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6855 u4 4),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1426 32),Z7605,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R u113 Z2550 113) 116),Z4010⟩,⟨⟨Z621,Z7110,Z621,Z621⟩,⟨(R u32 Z1575 32),(R Z7778 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2937 113),Z4298⟩,⟨⟨(R u116 Z1022 116),(R Z7379 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z1945 u34 34),(R (R Z3208 u110 110) u128 128),Z4554⟩,⟨⟨(R u32 Z1221 32),(R (R Z7508 u18 18) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u111 Z2232 111),Z3665,Z5723⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6962 u6 6),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1483,(R Z7639 u119 119),Z1483,Z1483⟩,(R u116 Z2672 116),Z4094⟩,⟨⟨(R Z695 u6 6),Z7151,(R Z695 u6 6),(R Z695 u6 6)⟩,(R u96 Z1607 96),Z2994,Z4382⟩,⟨⟨Z1090,(R Z7410 u18 18),Z1090,Z1090⟩,Z1996,(R u48 (R u32 Z3284 32) 48),Z4634⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7528 u18 18) u34 34),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2314,Z3737,(R Z6735 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z6797 u4 4) u18 18),Z185,Z185⟩,⟨(R Z1357 u74 74),(R Z7568 u34 34),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u48 Z2362 48),Z3864⟩,⟨⟨(R u10 (R u2 Z474 2) 10),(R Z7064 u119 119),(R u10 (R u2 Z474 2) 10),(R u10 (R u2 Z474 2) 10)⟩,⟨Z1513,(R Z7684 u119 119),Z1513,Z1513⟩,Z2774,Z4192⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7321,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z1763 u66 66),(R u116 Z3080 116),Z4454⟩,⟨⟨Z1143,(R Z7445 u34 34),Z1143,Z1143⟩,Z2110,Z3463,Z4730⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6837 u4 4),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1406,(R Z7590 u34 34),Z1406,Z1406⟩,(R u113 Z2507 113),Z3883⟩,⟨⟨Z545,(R (R Z7091 u18 18) u119 119),Z545,Z545⟩,⟨(R u96 Z1547 96),Z7717,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2865 u52 52),Z4242⟩,⟨⟨Z941,(R Z7349 u119 119),Z941,Z941⟩,Z1873,Z3153,Z4510⟩,⟨⟨(R Z1197 u119 119),(R Z7485 u119 119),(R Z1197 u119 119),(R Z1197 u119 119)⟩,Z2203,Z3560,Z5000⟩⟩,⟨⟨⟨Z309,(R (R Z6897 u6 6) u119 119),Z309,Z309⟩,⟨(R u96 Z1444 96),(R Z7614 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2554 113),Z4034⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7119,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),(R Z7793 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2959,Z4318⟩,⟨⟨(R u116 Z1028 116),(R Z7394 u119 119),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1960,Z3233,Z4564⟩,⟨⟨(R u96 Z1236 96),(R (R Z7512 u18 18) u34 34),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2239 u108 108),Z3672,(R Z6155 u119 119)⟩⟩,⟨⟨⟨Z391,(R Z6970 u6 6),Z391,Z391⟩,⟨Z1489,(R (R Z7648 u34 34) u119 119),Z1489,Z1489⟩,(R u116 (R Z2676 u115 115) 116),Z4102⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7168 u119 119),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u32 Z1639 32),Z3005,Z4394⟩,⟨⟨Z1095,Z7415,Z1095,Z1095⟩,(R u111 Z2018 111),Z3335,Z4650⟩,⟨⟨Z1302,(R Z7536 u18 18),Z1302,Z1302⟩,(R u111 Z2333 111),Z3760,(R Z6740 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6807 u4 4),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1375,(R Z7574 u119 119),Z1375,Z1375⟩,(R u112 (R u111 Z2429 111) 112),Z3870⟩,⟨⟨(R u10 Z478 10),(R Z7072 u34 34),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1518,(R Z7695 u34 34),Z1518,Z1518⟩,Z2781,Z4206⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7325,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1796,Z3105,Z4470⟩,⟨⟨Z1148,Z7453,Z1148,Z1148⟩,Z2135,Z3510,Z4743⟩⟩,⟨⟨⟨Z283,(R (R Z6846 u4 4) u34 34),Z283,Z283⟩,⟨Z1410,(R Z7596 u34 34),Z1410,Z1410⟩,(R u113 Z2515 113),Z3974⟩,⟨⟨(R Z563 u67 67),Z7098,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1557 96),Z7730,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2921 113),Z4260⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7358 u34 34) u119 119),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,Z1899,Z3157,Z4526⟩,⟨⟨Z1201,(R (R Z7491 u18 18) u34 34),Z1201,Z1201⟩,(R Z2212 u47 47),Z3613,Z5163⟩⟩,⟨⟨⟨Z329,(R (R Z6948 u6 6) u18 18),Z329,Z329⟩,⟨(R u96 Z1451 96),(R Z7627 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2558 113),Z4058⟩,⟨⟨Z651,(R (R Z7133 u34 34) u119 119),Z651,Z651⟩,⟨(R u96 Z1599 96),Z7817,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2976,Z4344⟩,⟨⟨(R u116 Z1034 116),(R Z7399 u18 18),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R Z1974 u104 104) u110 110),(R u111 Z3249 111),Z4586⟩,⟨⟨(R u96 Z1244 96),(R (R Z7518 u18 18) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2249 48),Z3697,(R Z6477 u119 119)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6992 u6 6) u34 34),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1499,Z7653,Z1499,Z1499⟩,(R u113 Z2712 113),Z4138⟩,⟨⟨(R Z746 u47 47),Z7296,(R Z746 u47 47),(R Z746 u47 47)⟩,(R u96 Z1645 96),Z3031,Z4402⟩,⟨⟨Z1126,Z7422,Z1126,Z1126⟩,(R u48 Z2035 48),Z3395,Z4674⟩,⟨⟨Z1307,(R Z7544 u18 18),Z1307,Z1307⟩,(R u111 Z2337 111),Z3826,(R (R Z6765 u4 4) u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R (R Z6814 u4 4) u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1388,Z7580,Z1388,Z1388⟩,(R u112 (R u111 Z2433 111) 112),Z3874⟩,⟨⟨Z519,(R Z7078 u119 119),Z519,Z519⟩,⟨(R u32 Z1522 32),(R Z7701 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2785,Z4218⟩,⟨⟨Z920,Z7334,Z920,Z920⟩,Z1818,(R (R Z3130 u53 53) u57 57),Z4486⟩,⟨⟨Z1161,Z7460,Z1161,Z1161⟩,(R u10 Z2155 10),Z3522,Z4927⟩⟩,⟨⟨⟨Z293,(R Z6851 u4 4),Z293,Z293⟩,⟨(R u32 Z1418 32),(R Z7601 u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2519 113),Z3994⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z7105,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1561 96),(R (R Z7764 u34 34) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2930 113),Z4278⟩,⟨⟨Z1017,Z7368,Z1017,Z1017⟩,Z1920,Z3182,Z4538⟩,⟨⟨(R u32 Z1212 32),(R Z7501 u18 18),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u111 Z2228 111),Z3618,Z5250⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R (R Z6955 u6 6) u18 18) u119 119),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1458 96),Z7632,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u51 (R u49 Z2589 49) 51),Z4078⟩,⟨⟨Z666,Z7143,Z666,Z666⟩,⟨(R u96 Z1603 96),Z7852,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2988,Z4366⟩,⟨⟨Z1044,(R Z7404 u18 18),Z1044,Z1044⟩,Z1980,(R (R Z3259 u119 119) u128 128),Z4622⟩,⟨⟨Z1254,(R (R Z7522 u18 18) u34 34),Z1254,Z1254⟩,Z2295,Z3704,(R (R (R Z6721 u4 4) u6 6) u34 34)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z7034 u6 6),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1505,Z7660,Z1505,Z1505⟩,(R u113 Z2725 113),Z4152⟩,⟨⟨Z761,Z7305,Z761,Z761⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3046 u115 115),Z4416⟩,⟨⟨Z1133,Z7427,Z1133,Z1133⟩,(R u48 Z2047 48),Z3434,Z4686⟩,⟨⟨Z1338,(R Z7550 u18 18),Z1338,Z1338⟩,Z2341,Z3831,(R Z6770 u4 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20989 ok20989)
