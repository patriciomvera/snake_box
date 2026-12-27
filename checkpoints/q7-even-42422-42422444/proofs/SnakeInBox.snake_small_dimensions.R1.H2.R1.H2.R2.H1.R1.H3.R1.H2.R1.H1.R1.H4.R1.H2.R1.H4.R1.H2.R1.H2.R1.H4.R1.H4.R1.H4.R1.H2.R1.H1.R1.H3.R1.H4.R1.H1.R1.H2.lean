import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s27398 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 8043537107742221467678) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 7305550239107557474312) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491847) (lf 135253084110868) (lf 131406606491847) (lf 131406606491847)) (node (lf 9445818464107209818288) (lf 8781695123058330501190) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46181367611413) (lf 7896134300734210031662) (lf 46181367611413) (lf 46181367611413)) (node (lf 16711622825) (lf 137455463366664) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 1062960569982205974) (lf 14564270233) (lf 14564270233)) (lf 2105597)) (node (node (lf 1351717) (lf 747686058359308302) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 130851279847436) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 8560054952304818077732) (lf 1826977) (lf 1826977)) (lf 3408249)) (node (node (lf 102816082665643) (lf 909820594022334506) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 1126010967047094286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250187) (lf 7305793452179133595690) (lf 16846250187) (lf 16846250187)) (lf 7896134288639582126104))) (node (node (node (lf 42333143965709) (lf 9371765731446508404766) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 135249057202184) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 135255768793108) (lf 14027448465) (lf 14027448465)) (node (lf 1144050110474928310) (lf 1126027463748288586) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 84626873552489231146975240) (lf 9371909859828724056118) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124061) (lf 1044912086343401484) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 2015254) (lf 8389369947) (lf 8389369947)) (lf 3490073)) (node (node (lf 3087335463) (lf 108862456250388) (lf 3087335463) (lf 3087335463)) (node (lf 5637767237) (lf 135249459855374) (lf 5637767237) (lf 5637767237)) (node (lf 15638241477) (lf 8781541981979301953572) (lf 15638241477) (lf 15638241477)) (lf 3506559)) (node (node (lf 97318390292645) (lf 1062958374515998790) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 90162369576980) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 8781559999676346351658) (lf 132507057823949) (lf 132507057823949)) (lf 7895918118056491204636))) (node (node (node (lf 25840603766799) (lf 8855364983772758523934) (lf 25840603766799) (lf 25840603766799)) (node (lf 1387141674337476628) (lf 8560054936911655288840) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 120960776315076) (lf 1044925280483049494) (lf 120960776315076) (lf 120960776315076)) (node (lf 2072701) (lf 1108016365787005032) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 725157614459142152) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091053) (lf 1107975677682155532) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 11408850970) (lf 14832738461) (lf 14832738461)) (lf 3473719)) (node (node (lf 57728185999399) (lf 93469293232154) (lf 57728185999399) (lf 57728185999399)) (node (lf 127007486189767) (lf 91268994875406) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 130852890460196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 8043618164838932889616)) (node (node (lf 8707709976289488486564) (lf 135253487263818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 127550328356884) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 137455463645226) (lf 69826572574799) (lf 69826572574799)) (lf 7600842270470639566876))) (node (node (node (lf 26939175854089) (lf 7896026211044618059816) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 111059801817096) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 137450362322966) (lf 5973401673) (lf 5973401673)) (lf 140204578889951)) (node (node (lf 52231030431771) (lf 738678858970333196) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292335) (lf 8781541968785162420236) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 137454523580442) (lf 17114587351) (lf 17114587351)) (lf 3457359)) (node (node (lf 128105521160357) (lf 11007172644) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 8781532962685419290638) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 7453376409769309945894) (lf 136905372803273) (lf 136905372803273)) (lf 8855148807692109463576)) (node (node (lf 91277957943850287122169870) (lf 17248927854) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 11140382740) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773255855) (lf 1126027463345635396) (lf 140203773255855) (lf 140203773255855)) (lf 8043681221830785957916)))) (node (node (node (node (lf 40134926082057) (lf 8043555122140730982430) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651726) (lf 1107963582785634312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8191291231262545068174) (lf 13288128532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672215) (lf 129755660517446) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836387863) (lf 9298086850338686091310) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576050203) (lf 7305550241306580729868) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087579) (lf 137452510068758) (lf 6376087579) (lf 6376087579)) (lf 3482023)) (node (node (lf 3489988645) (lf 891801246435426318) (lf 3489988645) (lf 3489988645)) (node (lf 1548465) (lf 16778362892) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1125993376337182756) (lf 1810593) (lf 1810593)) (lf 3539321)) (node (node (lf 102266259734699) (lf 17248370730) (lf 102266259734699) (lf 102266259734699)) (node (lf 6040436811) (lf 1108013061212274702) (lf 6040436811) (lf 6040436811)) (node (lf 1941613) (lf 107763548586026) (lf 1941613) (lf 1941613)) (lf 8855419023669752184856))) (node (node (node (lf 41783321034765) (lf 7822257243650597011486) (lf 41783321034765) (lf 41783321034765)) (node (lf 16174686381) (lf 137448080490504) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 2015252) (lf 16174948553) (lf 16174948553)) (node (lf 136905775456473) (lf 1126029662771576906) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101165808427144) (lf 8043735281518988918842) (lf 101165808427144) (lf 101165808427144)) (node (lf 8389107765) (lf 1044912086343434252) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 882795691481792538) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 127005338443943) (lf 16510099476) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276964864197) (lf 137448483143694) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15369543845) (lf 8560199067492894195748) (lf 15369543845) (lf 15369543845)) (lf 6420169578360718196752)) (node (node (lf 130303739125925) (lf 13288611910) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 111055640641556) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 8707908131370195288106) (lf 132507057627309) (lf 132507057627309)) (lf 9297870667660967264284))) (node (node (node (lf 25290780835855) (lf 8043744273325080887326) (lf 25290780835855) (lf 25290780835855)) (node (lf 1499191) (lf 7305793433487435923464) (lf 1499191) (lf 1499191)) (node (lf 120960776315076) (lf 135250936365078) (lf 120960776315076) (lf 120960776315076)) (node (lf 139105067180253) (lf 137455464153192) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069837) (lf 747686057956655112) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 7305676342096147333132) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 1071964470836232218) (lf 8523604059) (lf 8523604059)) (lf 3408193)) (node (node (lf 89464347826477860678582280) (lf 127554154201114) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 126458200129735) (lf 7305676343195658960910) (lf 126458200129735) (lf 126458200129735)) (node (lf 62129453998121) (lf 16778559524) (lf 62129453998121) (lf 62129453998121)) (lf 5829873772398985314328)) (node (node (lf 8707709976289488437388) (lf 1071984265468428392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 747687700647411732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61580100878382) (lf 108864805060676) (lf 61580100878382) (lf 61580100878382)) (lf 6863008536317934354460))) (node (node (node (lf 82209907429036952849072136) (lf 9150666016837537234984) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 8781695088973470040072) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 1062957271447273494) (lf 5973385241) (lf 5973385241)) (lf 140204310388959)) (node (node (lf 122058542678175) (lf 882794047046451212) (lf 122058542678175) (lf 122058542678175)) (node (lf 17114325167) (lf 8781559983183671934988) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 15972810778) (lf 17114587295) (lf 17114587295)) (lf 3440993)) (node (node (lf 6789194545579406164104) (lf 891803996489564198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906183) (lf 7453376396575170412558) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 1107996570148225062) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 7895963151853741735960)) (node (node (lf 131403519221931) (lf 141304023335022) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 909820588183601172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762365821102) (lf 1126029662368923716) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 8855392004271011168284)))) (node (node (node (node (lf 110512261177481) (lf 7895990176750040891422) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 747672307484491784) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 13556596756) (lf 5436465169) (lf 5436465169)) (node (lf 140204310323415) (lf 1126030762014785606) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47281013456919) (lf 8855419035764380090414) (lf 47281013456919) (lf 47281013456919)) (node (lf 138001394393259) (lf 738667307118788620) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356811) (lf 137454523580438) (lf 138003676356811) (lf 138003676356811)) (lf 3440913)) (node (node (lf 125906229469349) (lf 10805690382) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 9529622542) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 8707745998485074772004) (lf 2105553) (lf 2105553)) (lf 3441021)) (node (node (lf 1417261) (lf 909834887673495620) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1108015260235563022) (lf 129207314800843) (lf 129207314800843)) (node (lf 68177238007852) (lf 8560181056392919564330) (lf 68177238007852) (lf 68177238007852)) (lf 6420178592157042720796))) (node (node (node (lf 112711552868493) (lf 9150422816960100646942) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856885) (lf 8781388844198808289288) (lf 12550856885) (lf 12550856885)) (node (lf 745557) (lf 107756703137814) (lf 745557) (lf 745557)) (node (lf 140204713140411) (lf 16510435402) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 50029859676187) (lf 9371927876426256826426) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 135249325670412) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 11006148634) (lf 14832853205) (lf 14832853205)) (lf 3522857)) (node (node (lf 126455515512999) (lf 111061479538710) (lf 126455515512999) (lf 126455515512999)) (node (lf 125358554316997) (lf 7453223274187839537166) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638257863) (lf 8781695104366632828964) (lf 15638257863) (lf 15638257863)) (lf 6862900443329807499280)) (node (node (lf 97318390243469) (lf 141304023007302) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 180244) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 1126027461600804906) (lf 139104127393965) (lf 139104127393965)) (lf 8855193845887406506012))) (node (node (node (lf 113811198713999) (lf 9150566932148176764958) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 107761266884616) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415303) (lf 135251070599190) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606779068) (lf 16510713964) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120958896832669) (lf 909801900177178632) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309023) (lf 7305793435686459179020) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 1062958370958917658) (lf 8523604047) (lf 8523604047)) (lf 3522881)) (node (node (lf 92919941079177) (lf 16510099482) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 8781415869095107444750) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 93469628776486) (lf 132506789404873) (lf 132506789404873)) (lf 8855139800492854706200)) (node (node (lf 61026184060967) (lf 141303754850408) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 1044925280483049492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735759) (lf 8707773037675025088580) (lf 140203907735759) (lf 140203907735759)) (lf 7600896313666168111132))) (node (node (node (lf 114908697059465) (lf 8855401020266358947884) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639157) (lf 129751499767816) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 137452107366422) (lf 14564384981) (lf 14564384981)) (lf 9445881521099733975230)) (node (node (lf 270367) (lf 1071945231396356108) (lf 270367) (lf 270367)) (node (lf 516153) (lf 8707908114877520871436) (lf 516153) (lf 516153)) (node (lf 761937) (lf 16779231258) (lf 761937) (lf 761937)) (lf 3539297)) (node (node (lf 8560118009301034123400) (lf 1071947981584711718) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 108861181181966) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052578913616040) (lf 1108013062822887462) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 7822194189957278826520)) (node (node (lf 105015105904807) (lf 17249026294) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 11408850964) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 16510386244) (lf 62129856946281) (lf 62129856946281)) (lf 9150566931048665137180)))) (node (node (node (node (lf 109962438312073) (lf 6863008537417445982238) (lf 109962438312073) (lf 109962438312073)) (node (lf 3288670225) (lf 738665108095549448) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 1071984262045827092) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371723990) (lf 8707908148962381332554) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 13745439023113) (lf 7896107283534492270646) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845856939) (lf 9395404812) (lf 16845856939) (lf 16845856939)) (node (lf 137453719216330) (lf 137454792048662) (lf 137453719216330) (lf 137453719216330)) (lf 3375385)) (node (node (lf 125356406571173) (lf 141304022548494) (lf 125356406571173) (lf 125356406571173)) (node (lf 1613893) (lf 1044913185855029262) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1126007669988556836) (lf 1925349) (lf 1925349)) (lf 3359103)) (node (node (lf 59927477723179) (lf 141303754555460) (lf 59927477723179) (lf 59927477723179)) (node (lf 128657491869899) (lf 1126030758256689166) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104127639757) (lf 1107994371393372202) (lf 139104127639757) (lf 139104127639757)) (lf 7379409283991684235292))) (node (node (node (lf 112161729937549) (lf 8043681222930297585694) (lf 112161729937549) (lf 112161729937549)) (node (lf 12483739828) (lf 91268592222216) (lf 12483739828) (lf 12483739828)) (node (lf 6241820741) (lf 16508993558) (lf 6241820741) (lf 6241820741)) (node (lf 1144052860663447738) (lf 129757942218856) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 49480036745243) (lf 88520082333708) (lf 49480036745243) (lf 49480036745243)) (node (lf 12685058221) (lf 7453223273088327909388) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 137450093854746) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 31338833174565) (lf 17248993302) (lf 31338833174565) (lf 31338833174565)) (node (lf 5235081287) (lf 90169483231246) (lf 5235081287) (lf 5235081287)) (node (lf 16040911015) (lf 8781713118765142343716) (lf 16040911015) (lf 16040911015)) (lf 7527055287578597376016)) (node (node (lf 130304812884133) (lf 13557309514) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 93461307146260) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368015970476) (lf 1108016361626255402) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 7895981168451274506268))) (node (node (node (lf 927837191354318991) (lf 7600842277067709333544) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577454263) (lf 108860778528776) (lf 16577454263) (lf 16577454263)) (node (lf 135254427492550) (lf 1044928579017981974) (lf 135254427492550) (lf 135254427492550)) (node (lf 1720445434923434046) (lf 16779165806) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 34636696870935) (lf 137449759113224) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325111) (lf 1126007668377944076) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 135253486813210) (lf 14967070927) (lf 14967070927)) (lf 3457357)) (node (node (lf 128104447402121) (lf 882795697723179044) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 7305793436785970806798) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 7453367402570055188518) (lf 132506789388489) (lf 132506789388489)) (lf 7379409281792660979736)) (node (node (lf 61026049810447) (lf 135255769227372) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 135250936365076) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407411798191) (lf 1126010970670972996) (lf 131407411798191) (lf 131407411798191)) (lf 8855274910680699322396))) (node (node (node (lf 29139004497941) (lf 7896107279136445759534) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 1108016359344553992) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 13288128534) (lf 14564368585) (lf 14564368585)) (lf 1056893)) (node (node (lf 1319071) (lf 88520215658510) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 8781713105571002810380) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 31888924573739) (lf 137450094862374) (lf 31888924573739) (lf 31888924573739)) (node (lf 128107668906121) (lf 8707773007988211138574) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 1126030759867301926) (lf 15906726059) (lf 15906726059)) (lf 8855256894083166552088)) (node (node (lf 131404458746027) (lf 639585915353808904) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 909834881834975252) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 8781560015069509140550) (lf 132507192107241) (lf 132507192107241)) (lf 6715371534432717832222))))) (node (node (node (node (node (lf 22541666230281) (lf 6862963501421172195358) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010555477762724118670) (lf 7453124191697502322696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 137452107366420) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464106941382832) (lf 127556637229126) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46182978224149) (lf 8043708253324154880046) (lf 46182978224149) (lf 46182978224149)) (node (lf 16711622809) (lf 6051171644292049518604) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1071967769371164694) (lf 16711884953) (lf 16711884953)) (lf 2105593)) (node (node (lf 29140078370853) (lf 765700456868823054) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 1108016359612989452) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 8707628904894762926116) (lf 1810649) (lf 1810649)) (lf 3424633)) (node (node (lf 129204361732267) (lf 1071950180607967274) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 8707908115977032499214) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 7453367404769078444074) (lf 16846250155) (lf 16846250155)) (lf 8043744270026546003992))) (node (node (node (lf 42334217707533) (lf 7379535385880762466334) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 882780298318921736) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 15972810772) (lf 14027432137) (lf 14027432137)) (node (lf 1693423836756377656) (lf 8781713139655863271498) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 84628054252200188107210772) (lf 8043681238323460374586) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 9395421196) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 2048022) (lf 6241869853) (lf 6241869853)) (lf 3522841)) (node (node (lf 3624206375) (lf 270356) (lf 3624206375) (lf 3624206375)) (node (lf 117111747322053) (lf 137448483110926) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 108862657576996) (lf 15638241445) (lf 15638241445)) (lf 3539327)) (node (node (lf 130304007577771) (lf 1071965573770756166) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 91262015422484) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823917) (lf 111062083518506) (lf 132507057823917) (lf 132507057823917)) (lf 8043492070646436053020))) (node (node (node (lf 43432789811215) (lf 9298086841542593069086) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 93467615510536) (lf 12416622757) (lf 12416622757)) (node (lf 14765719765) (lf 1062939679260966934) (lf 14765719765) (lf 14765719765)) (node (lf 1711438235534327868) (lf 1126030764296487016) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 33537051025429) (lf 88519813021704) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 1125990076191637516) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 137450362322970) (lf 16980353181) (lf 16980353181)) (lf 3506487)) (node (node (lf 57727112241161) (lf 107762944606234) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575865450695) (lf 1107976777328017422) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1908841) (lf 1108016361223602212) (lf 1908841) (lf 1908841)) (lf 7896107262643771342864)) (node (node (lf 8707655931444491223180) (lf 141303754604618) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 130849265893396) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 7453376426261984362564) (lf 69826572574767) (lf 69826572574767)) (lf 8043564128240474112028))) (node (node (node (lf 26939175837705) (lf 8043618178033072422952) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 1107996568134959112) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 891820483057057814) (lf 5973401625) (lf 5973401625)) (lf 140204578889919)) (node (node (lf 86441664369572614550765582) (lf 738667313360044044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 108861046964236) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1071986461069115418) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 128104447385737) (lf 765703206922960934) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 107761669537806) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 108862791794726) (lf 136905372803241) (lf 136905372803241)) (lf 9371657641756916432920)) (node (node (lf 91277957943850287122137102) (lf 135255903445102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 135251070599188) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 8781713136357328388164) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 8043699236229295472668)))) (node (node (node (node (lf 21991843299337) (lf 6715398556030482104350) (lf 21991843299337) (lf 21991843299337)) (node (lf 8781505959783715618958) (lf 1125977981295116296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 135253218344980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204444672183) (lf 1126029662503141446) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447000599) (lf 8855401021365870575662) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371881812010) (lf 8781289767206029213708) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 52232909840411) (lf 1071984262045827094) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 3490021413) (lf 909815644944941070) (lf 3490021413) (lf 3490021413)) (node (lf 1548449) (lf 137455463399436) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 7305793448880598712356) (lf 1777873) (lf 1777873)) (lf 3375485)) (node (node (lf 128654538801323) (lf 135251340042282) (lf 128654538801323) (lf 128654538801323)) (node (lf 120410416455883) (lf 1126027459721756686) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 1107993271881728042) (lf 68727060930637) (lf 68727060930637)) (lf 9371927857734559154200))) (node (node (node (lf 41784394776589) (lf 7896044219945569435678) (lf 41784394776589) (lf 41784394776589)) (node (lf 11879653521) (lf 6272631650169745866760) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 2048020) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315055288) (lf 130855440597066) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118757994471560) (lf 8855419042361449857082) (lf 118757994471560) (lf 118757994471560)) (node (lf 4094009373) (lf 1062926485121351692) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 891802890870751258) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 127005875364007) (lf 90170758299670) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561924391109) (lf 6272631653468280750094) (lf 116561924391109) (lf 116561924391109)) (node (lf 1062977070777794724) (lf 8781559996377811468324) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 6862891436130552741904)) (node (node (lf 103915460059277) (lf 17248600134) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 127550328324116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 8781695107665167712298) (lf 139104127590605) (lf 139104127590605)) (lf 9371657643955939688476))) (node (node (node (lf 42882966880271) (lf 8855401012569777553438) (lf 42882966880271) (lf 42882966880271)) (node (lf 31339772698647) (lf 7453367386077380771848) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 137449959620630) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 130857722298476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736230924) (lf 765700456466169864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 8781415867995595816972) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 13153894426) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 89464347826477860678565896) (lf 129753177489434) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 126458200178887) (lf 7453250295785603809294) (lf 126458200178887) (lf 126458200178887)) (node (lf 66527500509225) (lf 137455463596068) (lf 66527500509225) (lf 66527500509225)) (lf 6346382606463792283672)) (node (node (lf 1433647) (lf 1157555961688080488) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 765702099425329172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 567515133149560878) (lf 1107994373138202692) (lf 567515133149560878) (lf 567515133149560878)) (lf 8043600157037493141532))) (node (node (node (lf 82209907429036952849055752) (lf 9298239969427482083368) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 127552476479496) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 1071964470836232214) (lf 8120901705) (lf 8120901705)) (lf 140204310388927)) (node (node (lf 999903581619609742) (lf 891801246301208588) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325151) (lf 111060070252556) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 135255903027226) (lf 778333) (lf 778333)) (lf 3473761)) (node (node (lf 8560118009301034123428) (lf 1157533967026012198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125705) (lf 8560181040999756775438) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 1126010968657707046) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 8043537104443686584344)) (node (node (lf 97318524477583) (lf 2105590) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 1044928579017981972) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762097385646) (lf 130855037943876) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 8043744272225569259548)))) (node (node (node (node (lf 92369178460297) (lf 8043564129339985739806) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288719377) (lf 909801896485748744) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 135253486813204) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323383) (lf 16510402630) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47282624069655) (lf 9150666020136072118318) (lf 47282624069655) (lf 47282624069655)) (node (lf 12819325099) (lf 765688905285664780) (lf 12819325099) (lf 12819325099)) (node (lf 122060556427466) (lf 1071986461069115414) (lf 122060556427466) (lf 122060556427466)) (lf 3457297)) (node (node (lf 98967590600869) (lf 9530515470) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 137448483094542) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 8781532974780047196196) (lf 1712289) (lf 1712289)) (lf 3473789)) (node (node (lf 59926672416811) (lf 1044942876494856260) (lf 59926672416811) (lf 59926672416811)) (node (lf 119860593524939) (lf 1126029658745045006) (lf 119860593524939) (lf 119860593524939)) (node (lf 61579966644268) (lf 8707755008982864412714) (lf 61579966644268) (lf 61579966644268)) (lf 6641539521041959993372))) (node (node (node (lf 112711552966797) (lf 9297996769550045495326) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499317) (lf 90169080578056) (lf 1499317) (lf 1499317)) (node (lf 745559) (lf 127550328356886) (lf 745559) (lf 745559)) (node (lf 140204578791611) (lf 16778870858) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 50031738724379) (lf 8855392030659290234956) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 6272631652368769122316) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 137449959620634) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 126456052383911) (lf 129753177489430) (lf 126456052383911) (lf 126456052383911)) (node (lf 1630279) (lf 8560027918612425900046) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831)) (lf 7526983229984559317008)) (node (node (lf 130304007577765) (lf 1044946175029739594) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849541) (lf 16508960788) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298240007368016167116) (lf 129753781469226) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 6641602571436743295004))) (node (node (node (lf 95668115996815) (lf 9298140884738121613342) (lf 95668115996815) (lf 95668115996815)) (node (lf 16577405111) (lf 1107993269600026632) (lf 16577405111) (lf 16577405111)) (node (lf 135804653068487) (lf 882798990016725014) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 16779149420) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853224588) (lf 1044923633363648520) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228243487) (lf 8707745985290935238668) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 13288128538) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 128104447402149) (lf 16778534938) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 93468018163726) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404841) (lf 1107978977961918502) (lf 132506789404841) (lf 132506789404841)) (lf 6198817661073102192664)) (node (node (lf 25841409253391) (lf 137454524047464) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1062939679260966932) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 8781560013969997512772) (lf 140203907735727) (lf 140203907735727)) (lf 7822257242551085383708))) (node (node (node (lf 7674638256168252850316) (lf 7600878309163263246382) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 1108015259832909832) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 909835981346619414) (lf 14564384969) (lf 14564384969)) (lf 9445881521099197104318)) (node (node (lf 270365) (lf 10805673996) (lf 270365) (lf 270365)) (node (lf 516145) (lf 8781695091172493295628) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 7231871364596804927524) (lf 1056857) (lf 1056857)) (lf 3375473)) (node (node (lf 8560118009301034107016) (lf 1157555957258895398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 1107994369514323982) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 129753513033766) (lf 16040960235) (lf 16040960235)) (lf 7600842268271616311320)) (node (node (lf 96218744414351) (lf 5239505895649074839560) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 135251339067412) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 16778821700) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9298140883638609985564)))) (node (node (node (node (lf 900812294652559497) (lf 7379517371482252951582) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 909801896485765128) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 15570108436) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371723958) (lf 8781695125257353756746) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 48929945346069) (lf 8043744286519220420662) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126004373065261226) (lf 738667307118805004) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 137453853434058) (lf 15972810774) (lf 137453853434058) (lf 137453853434058)) (lf 3408153)) (node (node (lf 1368103) (lf 10804707348) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1062927584632946702) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 7453376408669798318116) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 59926403964941) (lf 137452108128324) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 16509943822) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1126008769902854186) (lf 139104127639725) (lf 139104127639725)) (lf 7526983236581629083676))) (node (node (node (lf 112161730035853) (lf 7600977379558972555294) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 1107976776925364232) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 882795691481792534) (lf 5704818709) (lf 5704818709)) (node (lf 1144052860663316666) (lf 1108015266275360872) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 49481915793435) (lf 88520216551438) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058205) (lf 8707601870102859120652) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 882798990016725018) (lf 16980353237) (lf 16980353237)) (lf 3506479)) (node (node (lf 22542605918217) (lf 16778534934) (lf 22542605918217) (lf 22542605918217)) (node (lf 5771952199) (lf 1107975677816373262) (lf 5771952199) (lf 5771952199)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959)) (lf 7600842263873569800208)) (node (node (lf 130303739076749) (lf 13557047370) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 107756703137812) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1126030760135737386) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 8043555121041219354652))) (node (node (node (lf 113261375897743) (lf 7895990182247599030312) (lf 113261375897743) (lf 113261375897743)) (node (lf 16577388711) (lf 1126008767621152776) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568621101254) (lf 1071950177184858134) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1720445434923302974) (lf 137455464202350) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 52228882915351) (lf 725157614727577612) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 7453376395475658784780) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 1071984262045827098) (lf 17114587355) (lf 17114587355)) (lf 3490125)) (node (node (lf 97318121808009) (lf 891802896977936420) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 7453367389375915655182) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899593) (lf 8560172046994641551398) (lf 136904835899593) (lf 136904835899593)) (lf 7822131139562495524888)) (node (node (lf 34637770711055) (lf 137454792482924) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 137449959620628) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773452495) (lf 8781695121958818873412) (lf 140203773452495) (lf 140203773452495)) (lf 9150422815860589019164))) (node (node (node (lf 46731190542357) (lf 8855337970971087274030) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 1126030757854035976) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 135253218344982) (lf 16711885013) (lf 16711885013)) (lf 1056889)) (node (node (lf 1319069) (lf 88520215674894) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 129751768203276) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1125991177313894436) (lf 1827033) (lf 1827033)) (lf 3506545)) (node (node (lf 3087368235) (lf 141304022745126) (lf 3087368235) (lf 3087368235)) (node (lf 8560262142083443769540) (lf 8781559984283183562766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 16510140454) (lf 16846282987) (lf 16846282987)) (lf 9150404799263056248856)) (node (node (lf 131403384971407) (lf 6051171642093026263048) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491851) (lf 1044942872669356052) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191877809) (lf 111063962566726) (lf 132507191877809) (lf 132507191877809)) (lf 6862945487022662680606))))) (node (node (node (node (node (lf 40133852274697) (lf 7527046288075924013086) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959783715651750) (lf 8781289765007005958152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 909835981346619412) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818463007429755056) (lf 1108013064970371142) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46182978256917) (lf 8855364992568851546158) (lf 46182978256917) (lf 46182978256917)) (node (lf 1531963) (lf 6272532573176966791180) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 13556596758) (lf 1794139) (lf 1794139)) (lf 2105585)) (node (node (lf 28590255439909) (lf 882794047180668942) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105535) (lf 1126030758122471436) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 8781415881189735350308) (lf 1810641) (lf 1810641)) (lf 3449251)) (node (node (lf 129205167038635) (lf 1157555957527330858) (lf 129205167038635) (lf 129205167038635)) (node (lf 5235114059) (lf 8781695092272004923406) (lf 5235114059) (lf 5235114059)) (node (lf 15772246187) (lf 8560172049193664806954) (lf 15772246187) (lf 15772246187)) (lf 8855401009271242670104))) (node (node (node (lf 42334217805837) (lf 7527109338470707314718) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 1044909887320178696) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 135255903027220) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070709319761976) (lf 129755928952906) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 84628054252200188107210760) (lf 8043699252721969889338) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 738667307118837772) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 16779231254) (lf 6241820749) (lf 6241820749)) (lf 3391773)) (node (node (lf 3624255527) (lf 1318932) (lf 3624255527) (lf 3624255527)) (node (lf 125907840344261) (lf 882783596853805070) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1107994370990719012) (lf 15906676933) (lf 15906676933)) (lf 7895891089861657165840)) (node (node (lf 103915460059301) (lf 13288128545) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 93461307113492) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1107996570416660522) (lf 139104396091597) (lf 139104396091597)) (lf 8855148809891132719132))) (node (node (node (lf 43433863553039) (lf 8043735266125826129950) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 1107978975948652552) (lf 12685058213) (lf 12685058213)) (node (lf 14497259716) (lf 1071946878649925654) (lf 14497259716) (lf 14497259716)) (node (lf 14020102025498287898684) (lf 16510681192) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 51129237069845) (lf 88519813054472) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298010295745849426076) (lf 91268860657676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087639) (lf 891820483057057818) (lf 6376087639) (lf 6376087639)) (lf 3359035)) (node (node (lf 26940786647049) (lf 108862456250394) (lf 26940786647049) (lf 26940786647049)) (node (lf 117661570236615) (lf 1125991175837499406) (lf 117661570236615) (lf 117661570236615)) (node (lf 66528037642313) (lf 1126030759733084196) (lf 66528037642313) (lf 66528037642313)) (lf 7600977371862391160848)) (node (node (lf 8707709976289488486540) (lf 137452510781514) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 213012) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 8560181070686570725444) (lf 62129856700463) (lf 62129856700463)) (lf 8855220867485170778140))) (node (node (node (lf 82208726765350394861289480) (lf 7896107275837910876200) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 1126010966644441096) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 909834881834975254) (lf 5973385289) (lf 5973385289)) (lf 140204578824415)) (node (node (lf 104464343359630) (lf 1157515273583230988) (lf 104464343359630) (lf 104464343359630)) (node (lf 17114325175) (lf 1107994369380106252) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 15838576666) (lf 17114587343) (lf 17114587343)) (lf 3375457)) (node (node (lf 128104984289417) (lf 1157518573862993958) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 1107993270002679822) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 8560199068592405823526) (lf 132506789159081) (lf 132506789159081)) (lf 6715371531134182948888)) (node (node (lf 97318524510375) (lf 141303754899566) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330831) (lf 137450093854740) (lf 61029271330831) (lf 61029271330831)) (node (lf 9372026984762366017710) (lf 129755526299716) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 8043708243428550230044)))) (node (node (node (node (lf 39585103085577) (lf 6862972508620426952734) (lf 39585103085577) (lf 39585103085577)) (node (lf 8781505959233624260750) (lf 74768535683080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 1044946171204288532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775440055) (lf 130855172161606) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 9150548926545760272430) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107371) (lf 78074720927756) (lf 12685107371) (lf 12685107371)) (node (lf 6107521051) (lf 15570108438) (lf 6107521051) (lf 6107521051)) (lf 3547567)) (node (node (lf 99517413531813) (lf 1071945231530573838) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 882783596853755918) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 7453367401470543560740) (lf 2105561) (lf 2105561)) (lf 3391869)) (node (node (lf 128655344107691) (lf 141304022777898) (lf 128655344107691) (lf 128655344107691)) (node (lf 129206509478091) (lf 8781713106670514438158) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 1126007670391210026) (lf 68727060930605) (lf 68727060930605)) (lf 6198817663272125448220))) (node (node (node (lf 41784394874893) (lf 8043618172535514284062) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686377) (lf 7231862342004387381256) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 16779231252) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302006923448) (lf 1108016363773739082) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118759605141657) (lf 9150566947541339553850) (lf 118759605141657) (lf 118759605141657)) (node (lf 8389107757) (lf 1071933684510310412) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1062939679260966938) (lf 6241755165) (lf 6241755165)) (lf 3424553)) (node (node (lf 100067236446375) (lf 141298384551958) (lf 100067236446375) (lf 100067236446375)) (node (lf 125358017413317) (lf 7231862345302922264590) (lf 125358017413317) (lf 125358017413317)) (node (lf 16040927463) (lf 111061680865316) (lf 16040927463) (lf 16040927463)) (lf 8043483056850111528976)) (node (node (lf 130304812884139) (lf 135253219090502) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114897932) (lf 129749620015124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 127554758180906) (lf 139104127590573) (lf 139104127590573)) (lf 6862945485923151052828))) (node (node (node (lf 42884040622095) (lf 9371909846634584522782) (lf 42884040622095) (lf 42884040622095)) (node (lf 1396149973103861798) (lf 8560172030501967134728) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 6376054807) (lf 909818389160312854) (lf 6376054807) (lf 6376054807)) (node (lf 139105067049149) (lf 1108016366055440492) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103364831715468) (lf 882794046778015752) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341883) (lf 93467883945996) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 135253084110874) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 97318121824421) (lf 130852689133594) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 8560054940210190172174) (lf 1646665) (lf 1646665)) (node (lf 65978214719528) (lf 7231889380094826070054) (lf 65978214719528) (lf 65978214719528)) (lf 6862891440528599253016)) (node (node (lf 26941189349415) (lf 15570575464) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 882795691481792532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 1126008771647684676) (lf 132507192090799) (lf 132507192090799)) (lf 7379535384781250838556))) (node (node (node (lf 79724190736521) (lf 7822230229749414133804) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 1108013060809621512) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 13153894422) (lf 5973286937) (lf 5973286937)) (lf 9445881521099734106334)) (node (node (lf 999903581619609742) (lf 909815644810723340) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9371806279240076607646) (lf 1107996568403394572) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778329) (lf 2015258) (lf 778329) (lf 778329)) (lf 3490145)) (node (node (lf 8560081976655523119240) (lf 909818394999078950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 8707754993589701623822) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 8781695105466144456742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 8855193843688383250456)) (node (node (lf 131403519221927) (lf 2048161) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 1062942977795899412) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372022478413690945710) (lf 1108016363371085892) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 8855401011470265925660)))) (node (node (node (node (lf 109961364504713) (lf 8855220868584682405918) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288702993) (lf 1044909887320129544) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 137452510068756) (lf 5436448785) (lf 5436448785)) (node (lf 140204310192311) (lf 16778838086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47282624118807) (lf 8043618184630142189620) (lf 47282624118807) (lf 47282624118807)) (node (lf 16845889723) (lf 1044912086343385100) (lf 16845889723) (lf 16845889723)) (node (lf 137453853442267) (lf 15838576662) (lf 137453853442267) (lf 137453853442267)) (lf 3490065)) (node (node (lf 125355869667493) (lf 135250735906830) (lf 125355869667493) (lf 125355869667493)) (node (lf 2105505) (lf 765690004797308942) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 107763145932836) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506557)) (node (node (lf 24741897609229) (lf 1062957275004371012) (lf 24741897609229) (lf 24741897609229)) (node (lf 128656686547147) (lf 130851414065166) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507057873101) (lf 8781541985277836836906) (lf 132507057873101) (lf 132507057873101)) (lf 6715326497336932417564))) (node (node (node (lf 94568470151309) (lf 9371783745845017919518) (lf 94568470151309) (lf 94568470151309)) (node (lf 1532085) (lf 7231871349203642138632) (lf 1532085) (lf 1532085)) (node (lf 6040502356) (lf 129749620047894) (lf 6040502356) (lf 6040502356)) (node (lf 140204578660539) (lf 137455463907402) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738740763) (lf 8043744299713359953998) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 7231862344203410636812) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 11140382746) (lf 16980353243) (lf 16980353243)) (lf 3506477)) (node (node (lf 126456052433063) (lf 1318934) (lf 126456052433063) (lf 126456052433063)) (node (lf 47834058006599) (lf 8707601871202370748430) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 1108013062688669732) (lf 16577847527) (lf 16577847527)) (lf 8043492064049366286352)) (node (node (lf 130304007577741) (lf 1071967772794011722) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 16777396244) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 1108015262114611242) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 6862963500321660567580))) (node (node (node (lf 113260302041231) (lf 9371927861033094037534) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802102669479) (lf 7453376393276635529224) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060287959238) (lf 891806189405683734) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153060608667254972) (lf 137455464185964) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1302559) (lf 10805641224) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 8781532961585907662860) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 137452241600538) (lf 8523603999) (lf 8523603999)) (lf 3424585)) (node (node (lf 101716168335497) (lf 17249026074) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 1107978976351305742) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 1125993376471400486) (lf 128108608430249) (lf 128108608430249)) (lf 6420178589958019465240)) (node (node (lf 61026049810471) (lf 141304023285864) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534087) (lf 1071946878649925652) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191861423) (lf 111063828348996) (lf 132507191861423) (lf 132507191861423)) (lf 7896044218846057807900))) (node (node (node (lf 7674638256168252850312) (lf 7896026214343152943150) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 1126029658342391816) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 1044943972181000214) (lf 16711885015) (lf 16711885015)) (lf 9445881518900173848766)) (node (node (lf 270361) (lf 135250735890444) (lf 270361) (lf 270361)) (node (lf 499769) (lf 127552744914956) (lf 499769) (lf 499769)) (node (lf 1056849) (lf 7305658340891777351716) (lf 1056849) (lf 1056849)) (lf 3408241)) (node (node (lf 1400875) (lf 17248337958) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1126008768023805966) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 130853024677926) (lf 16846266603) (lf 16846266603)) (lf 7895990173451506008088)) (node (node (lf 131403384971431) (lf 7231754255613330292744) (lf 131403384971431) (lf 131403384971431)) (node (lf 122609439695047) (lf 137450362322964) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991730552880) (lf 137455463858244) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371927859933582409756)))) (node (node (node (node (lf 1155085) (lf 8043600158137004769310) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 1071931485487022088) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 135255500324884) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371592886) (lf 127556905664586) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 31337759301641) (lf 8855401025763917086774) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124085) (lf 882782497342144524) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 135255903027222) (lf 6241869909) (lf 6241869909)) (lf 3424537)) (node (node (lf 30239724216359) (lf 90170758299668) (lf 30239724216359) (lf 30239724216359)) (node (lf 5100863557) (lf 1071934784021905422) (lf 5100863557) (lf 5100863557)) (node (lf 15705358564) (lf 8560181053094384680996) (lf 15705358564) (lf 15705358564)) (lf 3441023)) (node (node (lf 59926403915789) (lf 909835987185123398) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688581) (lf 16778379278) (lf 51132458688581) (lf 51132458688581)) (node (lf 130307900154029) (lf 8560199070791429079082) (lf 130307900154029) (lf 130307900154029)) (lf 7600770212876601507868))) (node (node (node (lf 918828892453732493) (lf 8043699237328807100446) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339638464533) (lf 7231889363602151653384) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672429617172) (lf 891802890870751254) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1135045110511911098) (lf 1126029664784842856) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 49481915809819) (lf 1319041) (lf 49481915809819) (lf 49481915809819)) (node (lf 16980091061) (lf 8781388846397831544844) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 891806189405683738) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 57727112241189) (lf 90170758299674) (lf 57727112241189) (lf 57727112241189)) (node (lf 5772001351) (lf 1125990076325855246) (lf 5772001351) (lf 5772001351)) (node (lf 16577781927) (lf 1108015261711958052) (lf 16577781927) (lf 16577781927)) (lf 7895990169053459496976)) (node (node (lf 130304812884109) (lf 135253486813217) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 108856348983316) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 16510173226) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 9297933718055750565916))) (node (node (node (lf 1187857) (lf 8855220874082240544808) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 8560199052099731406856) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145734) (lf 11408850966) (lf 135254830145734) (lf 135254830145734)) (node (lf 14093889002892771967038) (lf 2048246) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 34636696870927) (lf 88520081489932) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 8560181039900245147660) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 15570108442) (lf 14967070879) (lf 14967070879)) (lf 3539277)) (node (node (lf 128104984289445) (lf 1044925284308811812) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614661) (lf 8560172033800502018062) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 8781532975879558823974) (lf 136904835899561) (lf 136904835899561)) (lf 7895918115857467949080)) (node (node (lf 61027123585063) (lf 141304023318636) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197556239) (lf 909818389160312852) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 127556503011396) (lf 140203773452463) (lf 140203773452463)) (lf 9297996768450533867548))) (node (node (node (lf 46732801155093) (lf 9150485876150976970798) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 16509894664) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 137452241600534) (lf 14564368537) (lf 14564368537)) (lf 1056881)) (node (node (lf 1319065) (lf 88520215707662) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 1108015260101345292) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 7231889378995314442276) (lf 1827025) (lf 1827025)) (lf 3539313)) (node (node (lf 3892674603) (lf 882798996258062378) (lf 3892674603) (lf 3892674603)) (node (lf 7969930299079227113608) (lf 111060204470286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 16778575910) (lf 16040943819) (lf 16040943819)) (lf 8043618169236979400728)) (node (node (lf 105015105872015) (lf 6272532570977943535624) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 1071964470836232212) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818464107210014928) (lf 1107996572295708742) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 7379454321087469649950))))) (node (node (node (node (node (lf 40134926016521) (lf 7600833264370896437278) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781442908838841073806) (lf 78074452492296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 1071965570347876372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204444672231) (lf 1126027463479853126) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30238650343447) (lf 9150512897748741242926) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064422427) (lf 7231763265011608305676) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869851) (lf 135253486813206) (lf 6241869851) (lf 6241869851)) (lf 3449251)) (node (node (lf 2953117733) (lf 882783600947789838) (lf 2953117733) (lf 2953117733)) (node (lf 1548473) (lf 16509927436) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 93469494558756) (lf 2105565) (lf 2105565)) (lf 3506553)) (node (node (lf 129205167055019) (lf 11409825834) (lf 129205167055019) (lf 129205167055019)) (node (lf 6040420427) (lf 127552879132686) (lf 6040420427) (lf 6040420427)) (node (lf 9224444023324234301610) (lf 8781532978078582079530) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 9371909843336049639448))) (node (node (node (lf 24191134990349) (lf 7600896314765679738910) (lf 24191134990349) (lf 24191134990349)) (node (lf 11879686289) (lf 9127018504) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 137454926282772) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070709319761976) (lf 1108015264262094922) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 84628054252200188107194376) (lf 8043708259921224646714) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 765688905285713932) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 765702099425329178) (lf 8389369941) (lf 8389369941)) (lf 3473693)) (node (node (lf 100617059377319) (lf 1056788) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377215173) (lf 9529671694) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 1126008769500200996) (lf 15906676901) (lf 15906676901)) (lf 5829873768000938803216)) (node (node (lf 95119232770189) (lf 13288874054) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468997) (lf 108856348950548) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091565) (lf 1126010968926142506) (lf 139104396091565) (lf 139104396091565)) (lf 9150296715071022415900))) (node (node (node (lf 43433863667727) (lf 8855392005370522796062) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 1125993374458134536) (lf 103366442524836) (lf 103366442524836)) (node (lf 14765695172) (lf 11006148630) (lf 14765695172) (lf 14765695172)) (node (lf 14020102025498287898684) (lf 16779116648) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 33537051025421) (lf 738678858701897736) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341815) (lf 1107976777193799692) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 909834881834975258) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 57727112224777) (lf 111061479538714) (lf 57727112224777) (lf 57727112224777)) (node (lf 126457663258823) (lf 7231889366900686536718) (lf 126457663258823) (lf 126457663258823)) (node (lf 66528037642281) (lf 16510124068) (lf 66528037642281) (lf 66528037642281)) (lf 8043708236831480463376)) (node (node (lf 8707709974640019669132) (lf 141304023040074) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 16777429012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69276749652014) (lf 8781541999571487998020) (lf 69276749652014) (lf 69276749652014)) (lf 6862999529118679597084))) (node (node (node (lf 82209907429036952849072140) (lf 8855401018067335692328) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 8707908112678497615880) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 1044942872669356054) (lf 8120901717) (lf 8120901717)) (lf 140204578824383)) (node (node (lf 122056529404046) (lf 765700456734605324) (lf 122056529404046) (lf 122056529404046)) (node (lf 12819226783) (lf 8707773006888699510796) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 137454792048666) (lf 14966972575) (lf 14966972575)) (lf 3408225)) (node (node (lf 128105521160329) (lf 882796797234806822) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 1126007668512161806) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 111061815083046) (lf 136904835670185) (lf 136904835670185)) (lf 7379454317788934766616)) (node (node (lf 97318524510351) (lf 137454926700654) (lf 97318524510351) (lf 97318524510351)) (node (lf 100948774286038799349235726) (lf 882798990016725012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855513644349823500462) (lf 1108015263859441732) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 8043735265026314502172)))) (node (node (node (node (lf 39585103151113) (lf 7600842271570151194654) (lf 39585103151113) (lf 39585103151113)) (node (lf 3288719405) (lf 738665108095533064) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 1071967769371164692) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 1108016363505303622) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29688827412503) (lf 9371909855430677545006) (lf 29688827412503) (lf 29688827412503)) (node (lf 16845873339) (lf 1107963583054069772) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139083) (lf 135255500324886) (lf 138003542139083) (lf 138003542139083)) (lf 3375377)) (node (node (lf 125905692598437) (lf 9529729038) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 1044913185855012878) (lf 1515681) (lf 1515681)) (node (lf 1777825) (lf 8560172045895129923620) (lf 1777825) (lf 1777825)) (lf 3416479)) (node (node (lf 128655344124075) (lf 891820489163980868) (lf 128655344124075) (lf 128655344124075)) (node (lf 129207314784459) (lf 129751902421006) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 7453376411968333201450) (lf 62129722466349) (lf 62129722466349)) (lf 6346391615862070296604))) (node (node (node (lf 112710479126669) (lf 8855274911780210950174) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 7305649318299359805448) (lf 16174686353) (lf 16174686353)) (node (lf 712789) (lf 90162369609750) (lf 712789) (lf 712789)) (node (lf 1153058409375531192) (lf 1126030762283221066) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 32437673631771) (lf 9298140900131284402234) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 9395453964) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1071946878649925658) (lf 8389369885) (lf 8389369885)) (lf 3457321)) (node (node (lf 1035927981531660455) (lf 108862456250390) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125358554284229) (lf 7305649321597894688782) (lf 125358554284229) (lf 125358554284229)) (node (lf 16577798375) (lf 1126010968523489316) (lf 16577798375) (lf 16577798375)) (lf 6346391609265000529936)) (node (node (lf 130303739125901) (lf 137452242346054) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 130849265860628) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 1108013063091322922) (lf 130307497500845) (lf 130307497500845)) (lf 8043537106642709839900))) (node (node (node (lf 42884040736783) (lf 8855419026968287068190) (lf 42884040736783) (lf 42884040736783)) (node (lf 1396149973103861782) (lf 8781532959386884407304) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 5839052823) (lf 11140382742) (lf 5839052823) (lf 5839052823)) (node (lf 1153060609606910140) (lf 1126030764564922476) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120957017759884) (lf 891801246032773128) (lf 120957017759884) (lf 120957017759884)) (node (lf 4228309039) (lf 1107978976217088012) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 137452107366426) (lf 8523604055) (lf 8523604055)) (lf 3506497)) (node (node (lf 101716168335525) (lf 1318938) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 8707628892800135020558) (lf 44535120453701) (lf 44535120453701)) (node (lf 61579698176040) (lf 7453250308979743342630) (lf 61579698176040) (lf 61579698176040)) (lf 8043483061248158040088)) (node (node (lf 26941189316623) (lf 135255500791912) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 891802890870751252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 8560199085085080240196) (lf 132507192058031) (lf 132507192058031)) (lf 7527109337371195686940))) (node (node (node (lf 97316511015053) (lf 8043618180232095678508) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 8781713103371979554824) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 135253084110870) (lf 8120901657) (lf 8120901657)) (lf 9445881521099734106302)) (node (node (lf 1318945) (lf 1062926485121409036) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 1126010966912876556) (lf 516157) (lf 516157)) (node (lf 778321) (lf 2048026) (lf 778321) (lf 778321)) (lf 3514795)) (node (node (lf 8560118005452542083208) (lf 1044926383820439590) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 8781541969884674048014) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 127554489745446) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 6641602569237720039448)) (node (node (lf 131403519221903) (lf 2105594) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 1071950177184858132) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1126030761880567876) (lf 1974385) (lf 1974385)) (lf 8855419025868775440412)))) (node (node (node (node (lf 109962438246537) (lf 8043591150937750011934) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703085) (lf 9126969352) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 1062977062656868372) (lf 5436416017) (lf 5436416017)) (node (lf 135805189939383) (lf 137455463874630) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 8043618185729653817398) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 1062926485121302540) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967399051466) (lf 135255768793110) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3522833)) (node (node (lf 125356406538405) (lf 137449759162382) (lf 125356406538405) (lf 125356406538405)) (node (lf 9445588753034933305504) (lf 882783596853772302) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892581) (lf 1107993271479074852) (lf 1892581) (lf 1892581)) (lf 3539325)) (node (node (lf 59926403964965) (lf 1071964474259128388) (lf 59926403964965) (lf 59926403964965)) (node (lf 128657491853515) (lf 1108016359747207182) (lf 128657491853515) (lf 128657491853515)) (node (lf 132507057873069) (lf 108863060230186) (lf 132507057873069) (lf 132507057873069)) (lf 6862900449926877265948))) (node (node (node (lf 112160656195725) (lf 7896107270340352737310) (lf 112160656195725) (lf 112160656195725)) (node (lf 1532087) (lf 8781397851398063046664) (lf 1532087) (lf 1532087)) (node (lf 1744981) (lf 213014) (lf 1744981) (lf 1744981)) (node (lf 1144052860663447770) (lf 8781713156148537688168) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 31887850700827) (lf 88519813898248) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091067) (lf 7305649320498383061004) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 135251070599194) (lf 14832853149) (lf 14832853149)) (lf 3522861)) (node (node (lf 1384489) (lf 16510099478) (lf 1384489) (lf 1384489)) (node (lf 47284235075655) (lf 8781388847497343172622) (lf 47284235075655) (lf 47284235075655)) (node (lf 16040911047) (lf 1126027461198151716) (lf 16040911047) (lf 16040911047)) (lf 7895963147455695224848)) (node (node (lf 103915460010125) (lf 13556596769) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 90162369609748) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 130853293113386) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7822194192156302082076))) (node (node (node (lf 113261375783055) (lf 7379481348182792060968) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819292327) (lf 8781541966586139164680) (lf 12819292327) (lf 12819292327)) (node (lf 135254830153943) (lf 909820588183601174) (lf 135254830153943) (lf 135254830153943)) (node (lf 2089087) (lf 16510730350) (lf 2089087) (lf 2089087))) (node (node (lf 17044242358287) (lf 135250735857672) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 107761535320076) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 13556596762) (lf 14967070935) (lf 14967070935)) (lf 3490121)) (node (node (lf 128105521160359) (lf 747687708901818404) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1125993374860787726) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 7305793449980110340134) (lf 136905372803301) (lf 136905372803301)) (lf 6862900447727854010392)) (node (node (lf 61027123585067) (lf 15839010924) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556295) (lf 11006148628) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485231) (lf 1107996572161491012) (lf 140203773485231) (lf 140203773485231)) (lf 8043618171436002656284))) (node (node (node (lf 7674638256168252833928) (lf 8043618181331607306286) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 130851011411976) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 1062958370958917654) (lf 14564384921) (lf 14564384921)) (lf 1056895)) (node (node (lf 270353) (lf 137449759145996) (lf 270353) (lf 270353)) (node (lf 499761) (lf 1108013061078056972) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 8781397866791225835556) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457393)) (node (node (lf 32438747504683) (lf 141303754309670) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 8560199055398266290190) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1108016361357819942) (lf 15906726091) (lf 15906726091)) (lf 7379517368183718068248)) (node (node (lf 105015105904783) (lf 1107962483273990152) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 891820483057057812) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279994892218925104) (lf 8560199086184591867974) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6420223629252828135454)))) (node (node (node (node (lf 24740957921293) (lf 8855256897381701435422) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 9126985736) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 15838576660) (lf 16174948559) (lf 16174948559)) (node (lf 1117028512710705334) (lf 1108013065238806602) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48929945346057) (lf 9150548930943806783542) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124077) (lf 891789696731103244) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 137454926282774) (lf 6241869901) (lf 6241869901)) (lf 3473689)) (node (node (lf 29689901285415) (lf 107762944606228) (lf 29689901285415) (lf 29689901285415)) (node (lf 5637734469) (lf 9529638926) (lf 5637734469) (lf 5637734469)) (node (lf 15906709733) (lf 8707755005684329529380) (lf 15906709733) (lf 15906709733)) (lf 3473791)) (node (node (lf 90673421238059478307651596) (lf 1044943976006484038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 137455463415822) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 8707773023381373927466) (lf 139104396091621) (lf 139104396091621)) (lf 7822131141761518780444))) (node (node (node (lf 1171471) (lf 8043708244528061857822) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 7453250292487068925960) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776315076) (lf 909817289648668694) (lf 120960776315076) (lf 120960776315076)) (node (lf 1144052309766652090) (lf 130857453863016) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1286173) (lf 16778535041) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 90169349013516) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1062942977795899418) (lf 16980353229) (lf 16980353229)) (lf 3359031)) (node (node (lf 57727649128487) (lf 91270269943834) (lf 57727649128487) (lf 57727649128487)) (node (lf 118211393167559) (lf 7231871352502177021966) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 1126029660221440036) (lf 15503777959) (lf 15503777959)) (lf 8043564121643404345360)) (node (node (lf 6936768500368374268044) (lf 135253487525962) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 111055640674324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 16778608682) (lf 1957999) (lf 1957999)) (lf 6862972507520915324956))) (node (node (node (lf 9346855575561) (lf 9150368779262130241576) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287311014) (lf 8781559980984648679432) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777753) (lf 135251339067414) (lf 1777753) (lf 1777753)) (lf 140204578889967)) (node (node (lf 52228882915343) (lf 738667307118895116) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 8707754992490189996044) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 135255500324890) (lf 14967038159) (lf 14967038159)) (lf 3359055)) (node (node (lf 101716168319113) (lf 1062939679260966945) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125765) (lf 8707745986390446866446) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 107763280150566) (lf 128108474212521) (lf 128108474212521)) (lf 8043492068447412797464)) (node (node (lf 61026049777679) (lf 15973228654) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 1044926379994693652) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407143362735) (lf 1108013064836153412) (lf 131407143362735) (lf 131407143362735)) (lf 9371783744745506291740))) (node (node (node (lf 46732801187861) (lf 7600977388355065577518) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 16778330120) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 1044946171204288534) (lf 16711885001) (lf 16711885001)) (lf 2105599)) (node (node (lf 1319057) (lf 738678859104550926) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 1126029658610827276) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 7305676355290286866468) (lf 2105567) (lf 2105567)) (lf 3375481)) (node (node (lf 3892690987) (lf 891806195512819754) (lf 3892690987) (lf 3892690987)) (node (lf 8560262142083443769480) (lf 1107996568537612302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 137455463612454) (lf 16040943787) (lf 16040943787)) (lf 7896107267041817853976)) (node (node (lf 131403384938639) (lf 7231763262812585050120) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 13153894420) (lf 131405532717199) (lf 131405532717199)) (node (lf 9445818464107210014896) (lf 1126010970805190726) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 7895963155152276619294))))))
set_option maxRecDepth 524288 in
private def p27398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc14189820b09fe1444206852f0d0619fc18a861d049203b439e812510f625aa39ec03f0d0a1a0c33f83150a220c4c440888b111e223440885c10086272c39e885b0a8a01d4008887890bb24b44f7485792ee24e44f8454b8a96217442f854510ad1c6e38d81d303be261238dc71b12c924b628d86810cfe3cfa283c507123314f44f545078a0e146c340867f1e7e246429d89f09233141c28d86810cfe3cfc28384ff13e2146c341867f0a1a115430e8249046e063c0e5812512f5224e09b856e8a971a14341854a9123030405b45078cfe146c34085070c721a0c28684ff13d614ec11b889090fb113c19e45078a0e263243dc44f1259216e342868310b521762a3854910f9152e449885d0a9621ea283c9190a0d216e446885b0a8e222a48cc53d13e1141e4e3850712f626c473e853b0d0619fc28684ff1123115430e4507938e3d142a188910a82246428d850709fe0fe424a8398938f224448c851b07fe26264c48398936327a40ea897a92ab112c19e48919e1226344e3851b0a2e1a14340889113ba16d40c8817a912305fc7a189e912aa141c27f84970d0a0c541898305136214c429f89d5040a17c444880b501d220524d8c9e9136217242f88f4593aa14bc4f84f099e1226327a0c51706593c267a181cb123227a40ea897b1e823c2402d4f438a6a27c27a0c51109fe14e429f84068e8b0d4c18e473982a20452023c7390e8a011c3994f3f853218e239fcf3d0e6a011c39f4f3d808601144094f3b81ae013a79cc0f300f609ac0534f37844e01ca79ac4db0ce93cce216822f00e93cc621184b30a2917d633e85f4897712ec32840d381f6034a772c1811dc93cbe11381c49e5b0abc32246978a421a5a795c2751e313ca6292832c9e4f14941984f2589f213f41e64f2388e6137c20e85149e430c3417f8f1f8a7e14dc105470f89ee1c3c0714f1d81ee008425680ca9e3703cc155801f01951a4e137846f09ee1a4c0514f1988ee02b278bc32b065e14941e648b183e6063a136c26d029521561db80368b7b01ec25485bc8d2b1bbc34a48358436106403347f586c60cb23efc5850a391eae41a87f50fbe02d43d5483590aa20d405888b09e2b0c8c1e84e899d1217da789c363002d215605980af10a91c0615784af0c861c043114f118a463c3e297851c9e1b14a41984f0b8a520cba357c6f90d5d16f607a85bc8d3b1c1434e4f0989fe0c5418280e89e0f1b2c17d4f05822a04dc0904ef19de20bea781c0f5014e01ac4b9c69d0e0a1a4238dc1d912e51afe38d86be8d431bbc350470f8d521b9237bc4f70d271a7438286e88d131a2434946a98e361aa22dec0a70b7a032a352c20b031d1a5e1bb832c8d1b1a3434b45bd8d4a1c3c34d45b98d121bda2b8c5bd0a3216e22b7c5710a2e15ba77fceff06b53c0608082469dff0c6422446b18d1a1ac277ec16302291c3610d84190bed191e15486468c4f0abc25786270c8e1c0638086a38e1e1c322f5c68d0d4517a62f5851b0bd126c64d883d713d13bee29a85e29df314dc1a54ef78132003a77ac67f09ca1452779c5630c5d1ef677982a3053e1ef2779c7b5055a1f72778c6870d953b8e2118ee29ddf16ac28e46e3821a091a21ec4f70dc610f2776c4f70cb61c643724eeb85760342770c0fb096e3b8275fc6831d7d3ba615a80d181f60342773c529022d3b9610e81c49dc70c8c1be4ee189b2145276fc47908853b760e981209d9b107426c8ed31d9a14541c58edb88f20cc2302c6850852181276cc4ff0a020c5a76bc32309720f222aac5550abe147276ac6850c093b4e25884b306611b2636482fa9da317c42e44ecd883a3b3428a4ecf8a6604d2764cec905f5039e07c80e69d9b0d7c20447038d1a1bc2343c6870e051ace38786b28ddb15f428e46e38dce1c3c371468b8d161bb427b4ecb8a522ffa36dc6ef0db53b2636387198e361c62763c38b09251af638786bc9d8b14841974ec3852a095c11c4ec18a7e147275fc5670c5d3af62ba85b691cb14a408c48e191ca238418b443f864610fa75dc5830a393ae628f851c815303f40544eb786460e0275ac5750a391d4e07c80fd0ea53ace4b18965062d3ac62bd8ea29d5f1a0425f86549d5b14fc09a4eab864a1472754c57b0a721472753c53f0695039607c82dd01c93a962bd8e9e9d4714dc28e4ea18afe3a7e29a851c9d3b14a428e4e9b8b0a0e6274cc58107313a5e32f85350c413a4e2c18e928d8b1c6c3624e958afa0e62749c299031d3a462bd851c9d1f14dc29d8db89d1b1c3c3524e8b8cfa17d4744c2fb0dee1be43664e8783760462742c6790cfa1642741c1a700691b7e38d86de9313141c27f84949273046c34286810cfe141c27f8313060a26242bd86370c720a6449c85e30bca080c1ff84929357074c0bf49399356262429685350a2e24e24ccc0d5017924e64e889990676113c49c49998a1a141c1a6835313323a06221832e9357262429b89aa9cff0d3419c4e7d849204924f0c3b7066126264f086810cfe18e414c89889cf7030405d4e7983aa05ea73bc1df024939d61a983389ce703040424e7180da015a4f0c6810cfe16044f0863b0a0e13fc24949e18b06262614289891cce2782737c19d074639b6060802c9cd70e7c1904e6987ae0cf2733c1d502fd39961eb83889cc7112c21a4e618a7a186a72fc12702d5) (q (ReplayFast.packedGroup 6 0x79411681309e6311cc7984ff1879216da7f7c2770c5d06b60d68291852206327f6c3b306be14527f5c5851fd314fc0c78fe78262062c16c82731fbd3f961ee83889fc7139c27485ec9fc316140c64fdf844a0acc18b412d826204b428d8fdd85b2063a7edc14d034204c428d818a9fb303fc07e815100253f5e07f80f91fab07cc0294fd387360c823c0c75d013224a23aec0ff01f203f43c0872500861d727e8c2bd0b4a12ec7864fcf8b6a16dc15e84bf0ca13f3620f85d50446180a7e5c53f068d3f2621286029f8f10a42fe4fc589c6039a30cc5350cbe18627e1c2dd09ba03a27e0c06d041a00dc7dfc2bf01a13ef62c083968c1b09dc7a4862f0c1a3ae210bc58d042d3afe1408ebe9f7712bc7dcc6a30c8909a61348622842f085c2f94f8789c20b9430a86708d7b16140c7818b0566089c0e44559876a3e1a241c483015915462ac85cd0a3a15442e786028b9b165c2e686008ab3168c2ac8ed484831af41204fb787860cb27dac18b05b606327d9c03b006e089c03a4977809e25dc04a4eb98aea3ae27b5c15704aa04ca076c0ed1ed53cc60768f309e4703b47914ecd81da3b32770c0ed1dc114560768514862f03b418b41a38c0617f411181a303153ec61e983989f5f0e6c7d6c3d307291b0e35586c29f573e7c4294fa981621f727d3c15102653e961fc83989f47135416b8eec90131f8c41e80af1149200e3c788090166200a7d0c06d00291fe63fc886101121d927cfc8af015e1fca7cec44306553e6e34386e69f33150c2954f399e720c7a7cbc3b70729157e009855f002927be0d3811493d7054400c4975821a070249cc13d024106be0d783c88d0715cc28e467f8af21472076c0ed0d0619fc4f789eb0c3624e412d89749f2b04f40914f9383be04827c8c579035e062a40fc6a30dc91de63bc8089103d3e3e0a881309f1b15dc1dd83949f17149c28e4f898ae6178a7c3c57707293e162f086749f070afc0e24f81840e082410f81329eff0d342b54f7d80b601547bdc22100ed3de6119811292f7072c4bd4f7787ae0e127bac2e700a93dce35186c89ee314b428e49dd832227727b7c22503893db6074805a9ed70ae410e83169ed314dc1a34f4b8c7e18e425a8f4a9ecf109476a4f6588fa02b27b1c2290c013d6e2998f5a9ec30d5c19c4f5f883e0d1a7aec4e308ad3d6e0a981309eb33b2432e4f5784f205c242cc42710b13d561bb8ec49ea7072c0bf485f90be0c721f8c3f11e653d4612480929e9f18f431c82e50d010ade31f8637056e19527a6c49d06413d2e15e86549e9309dc315485d87b2217419c4f47806e087415f81c09e8b02d40274f438a420d84196485f869a217a79fc34d06593ce61a683469e6f17c42a74f3586c60cba799c35d068d3cb62988361068d3cae09d81069e3307640bd4ee58a623b92784c6ab05f53bce0e981249dcb0d841a44ee38a42147276bc34d086e0cba4f8c23b050a08e24f4c1d302f527961ab833a93bb04dc08a49d5869a153a4e8c3d90709024e04c80929397109c03a49c78cca178a4e1c1971309217e42f834693630e7c4c6c43b0641262609b8106930b051c083497b849204d24bbc44b12d70f4c1a5496583fe04c2496c2c10ca9246609a81cb02f5223e1a683d3068d22362f785e6911710dc195488782f6220609b81cb026121ee15981c490f31a2c390485f87a60e1242ec385069a0e6c196485b86c60052382c3d906791c062f986f98b721ba2378c6790e011a4e07a86928c4f19e431345bd88d216f2377c4691e711bae33c8f2c8c8f19ec32346d38d063bca312c67b0c49032e07980ca8cb719dc32d465d8cee197232cc6770cb1019607b80648c4719ec311406b81ee01aa033c0f700cd17de33e85f6814f03d405340a381ea028a050c0f50141029607a80a48c8719e432146458cf219122f9c67d0be51ade36986b68daf1bbc36b46ab8dde1aaa370c6f90dc11b6637c86d88d731be435c46d58e0a1b5227bc6f109ed1ba637584f68dcf1ba427b46e58dce13da367c6e509ed0bee36782fa8d9b1b3417d406981ee01a2071c0f101c51a0633f8f3489771a0425d485981fe3cda42bc0fd1e3120d61598ee48e7b03dc41a470d8cfa1c3238dc4791dc51a162118ed680ef03fc03b407581fe01d2039c0ff00e5033e07d80ce819b03ec06640e981f203a2301c6850c05180634286008bff1a142ff45fd8d0a17f2055c0fd015502b607e80ac8cab1a0432a462f8d0618ba33ac67f0ce918b6341862c8c571a0c31540eb81f203aa339c67f0ce519c633f86708cdf19fc337466d8cfe19b2329c6810ca5194634086508c9f1a04327470381fe3cca368c0fd1e551b2e0a482fb0d961ab638286ac8d8f0bec27b87030da1152e36382fa8a230bec36986d08a1b14dc202834a841b01b401c4207840e0c04106450787c63cea27fc579035e063218ac1f302690c4e09e8106860b050c09140ed8a0e03b429b853f0a76217438d8305026e04844bb430581da14fc29d897712720c5427f850701da14fc29b885d0e3600fc1828313041614ec298851b13a214341ee898913851436342868310b2221c2a38884862b141c076853f0a6e217438d803f060a0c4c105853b0a620d0418a89d089ff03b429b853b13c903b648c80ec862b1a0c2a540ed8a1a13fc22a850710ae14d442e871b007e) (ReplayFast.packedGroup 6 0x204c40e87ab024e438442990790bae439c874c501060618f433850e781f2182c3788850a0f31404188830320f1438618585090ca941e6339820520d3160c31e48798a260c442e986008b9b10fc057865901fe03e439a80ef01f60c2c2898509062241a410a82130436200c409884f0b9a18047b185bf0baa174c41c883f0f5618fc20b84d10ca6197486a8878a0d310fc05780ef0cb20a8428887170616142432a843f054202bc07c90d50c86214a7b1c5130622159476a47f3800a105c3f8c0a70dff0304035465981f219f433d884f219e2142320c5810a3910fe07d830b0a1210fc32a87f288cf000c10c9079014d10fe07c80fb0f460b2c07f872d21a6144c32082a321c21fc4137846f087e18ec32c854308ce0854109821b0f761f0c3f785d31ec5119e237826f0cf203bc233465984de19e407d80ff0e5a03bc28983111daa1fbc10d85110e1211bc83444678a221c24312443f8cf203ec07f872d01f203bc289843f0a86189437f87090e32144410a821304361eec3e187ef1ec6174c2df86590f5510fe4ed867901f603fc396850f01f203bc289850906223b544e987ef043615142c585110fc220243848467087e1f9a870c64121a6143c18790e10c7618bc07d80ff0e5a439446c800500061f842b387aea1cb03fc07e884b0ace004a871c01b00062362870c6410a020c0c87086750ce215ec31e50e1854619e407c80fb0f460b2c07f872d21a603bc28983110c161f2c04382631276197c30087ef0436152c35f824ea1bf03fc07c8731043620ba86ec0f901f620c405887da9f5303e407d8fa8a1b703fc07c87310832104441785d1104d1d3607c80fb01fa1d340588756a1b31cf406080a2a1af1fc40578850a1ab02bc2578852a1a703e407d80fd0ebe02bc3a750d18cf63e6e137846f1f361892867c5130622158c76a50cd80d21a243664f09810e098c78480e29f533ea4419455d84b614e432f861b02660a0429c825b0cbe186c74b84750c5e15ec2ae851ca1970edc7cb839720c23b3419650c9a0ce1452863c2e90bba082c29e8674a18b08740e450c397ae10ec68a4fbf896e3efa860c4e701d20bf417f82e305ba42fe1238238a17b0a340c650bb832a041a824d0a9209142e626b845481eb03d4078844f012142de07980f1017142d60ec85c888cf119c31144cd89c603a2230c461099a13da859c585072942c613e862ea15f0ed41cb50ad8afe07ec0c750ab9df23cc47b450a9869210741a550a78aea18fa852c39708360e62851c41f0c053f460dd85271d0e0f0c2db8fd10b7542861b1834883cf07dc0f38316a13f0edc1c9509d83220a140c642b78b020ada84dc583031e18fc0fb81fb0ce9426628d83950bbe063a84bc55909b20e5a84ac52f1dc5424e29883610a4215aa848c5130a120f1c83e508f840a014a77dc19d020d228612d8f4e913b197c77d484d8a7207d42f3484b81fe03f400a478581f203f444e884b010e1e123c3c0f901fa228442680870f0d42362278936a1170c2c18881c12101422628985091dc6147428f83d08ffb03fc07c80548ecf1d9c04487fca10f03fc07e8012a10b03fc07c908387f2015283fc0ff01f203ec83f8036a10303fc07d8034a0ff0e2c02a507d81fe03ec01b507b81fe03e402950798d3a3c1a83bc2af0c8541d6099850f0a0214f429f845aa0e701ec18f5071851e18e281ec275026509e6210903c84e309e41388132a0df0d6418f41c786da0d1a0e1c1c30612071a7b8c51f1ee125ce10d84190be91176137846f014a25cc034445988ba13ec22c506d80820b4c071506b84e6087c0938170a0d309bc3114f41876e3d02833c47908e20d22832c6210c36114431741b989f2141420541b3837206cc18b41b1836206dc18b42e585ca138430a8674a0c70af425d506187f20e5282fc33f1e460cb425c8f0aa0bb0d2c2f385e90af63e1a7afd00b1ebe180a82dc6051ebe3b5282cc53f1f960d2c2398380a0af088c7e6900b1f95259629c8964a0ab14f428e50538afa0ffc1ca50518a6604ca827c41f0bf9413609982e104e203b2825c1a70319193e327865509f212d433a863ea0930e041a440eb85d613a4075504783e20c5a81fc1a7207d411620f8fcd031606840d48ed4a08706a429385b6a083148c2978ebaa07f062c0c68fb5202940f6110805100e540ee0d381a907a140e62c2903785d20b7c0c7503588fe11ec7854fdd8b0a0b847ee4ff785d23fda80cc5290b0a403c08c8115031a0ac480c50338b0a40a68148394a063178c817c5ed205b088c76a502b89ae145423984711e153c8e79184df1e1611c428a50298a523c341cb832d08f21364258841d0a29409e2c283951d3640961a3834b1e63135c79850238be2164a80ac1a713de403480a8118a043072c0c55017831a062c08a8119201e0ac480b50158562405280fc57f0315407629b85e6a0370e8419050198b0a3f840c5901785b6405610f8316a02713040695011897a034a807c11904f204520afc15f022d40360d389ef04f20462805c4290c0540260a89002a00f14e40ff8134a00b12e428a5003822a0ae408b43cf82a604521e5c3cf0a0a0f2a800c1a51d060aec08c4fff8c36188423a862e9ffb13943394ffb856a00d27fcc2810aba05ca7fbc4e51f093f9e0f9857f0a7222c67f388b09feb063c159818a9fe7))) (q (q (ReplayFast.packedGroup 6 0x1e9c166821304de3d6208fc0e101fe03e407780fb0616144c28483110e9a047c3cb873103c6052486e826f0dfe13bc20c8411105e209c300826d0baa19542df87ab101a3ea416a8213055e3d6237fc0e10e9a052486e846f04de078c07c80fb023e1e5c25180ef0d5a1a2c38386228d7700040b98e9d07011abe2f5868d0fe11ab624480e084db144c18885d10c0105260f180f9023e038407d86af029209b426284c9105618243d541e381f2047c18585090cf2078a0a4c0f9023e03ec070874d0a1e0c3c234846308da20a441588230c121eac35d862f0d52437c07c882f0c121abc07f87310a02144c188830301fa150c2b387fb000609ac03586910d2a1ab437d81490bea046c2df85c30b8220344138205067e101c2c2863f0026236235dc0f901fe1cc407d87970a26142400e80211e2a2092354c51306221aa2357c0f901fe1cc428983110832105c41788230d53158476a426d81c203e407d811f0f2e128c077868b0e2a038407c80fb023e1e5c25180f901f61e5c185850920ee078e32a8832823f0c2c2848655023e03fc07d80e101621cac13687d9083203e40f187ab0cee132c3a680ef1f5218ec25089db13ce17c44e986a91f364372354c0ff01f61cac87288d9000a000c3e685670f59047e07f80fb01c202c4395826d0fb2106410d80f903c61eac33b811f09961d34287830f01de0c2c28485bf0cba1c7c39085b90bea150c21f86531f521284345846f0c5e437221fc57b0c7d09b607c80fb03c61eac08f80ff01c202c439584cb0e9a144c18880fd0c023b542df854321c2197431d871d0d0e09b486e90cf0ac2438c3d6426d84de11bc31241e381fe03ec07080b10e5603e4289831103c61f6430088790ba21efc02c8041122e197c48a41e3823e03ec07080b10e9a143c187826d087e078c86e860b0f92021c49d865f0c55078e2df80ff01f602c439587bf0082106410d867d09961d34077846f0d5e1a2c36786bb0df61aa40f185f520da151c0438122887f038405880fb0a020c2c2848303087d09b608f80e10162140407d830b0a120c0c136843f8ce61bfc86e843f01c21d34237826f01fe03ec058872b0832086c33e811f099603bc18585090622434436385470f5a19547d4863d0f7a0aa42c189750f8d1bfe07d80b10e9a182c3e48087126909b607f80fb01621cac20c867d09961d3407785bf0bc21f4402186af04da437430586090f921f5404384630e1d09b6237826c8d5f03ec1858509087f128432a87dc84db03fc07d872b0832086c33e850f01de144c34586cf09ee1bec36f868d0bea0fa403485430a8a0ccc000837f0f99047e07f80fb01c202c4395874d01f20bcc16b80dd01b20b4c16887ab0f7e1f2443c860b0fb2437420c845d00061eb48708127023e41e44bc85d70cbe43a2070c0f901f609b441680e1115610fc16b82d30f5621e443b443f81f609b43eb80f9105a144c18880e1115618048708f9f055e12bc2df80fd0efa10fc456846f04de1abc07f874101de1bfc3d584d50cba1c84391868b0a22104410988a70baa21da37fc5130622180407f874101f220b407788790ba221dc453821309a6104436340e181fa09b43be843f115a1abc07d87d701fe1d0407c882d01de0c2c28486930dfd028e070841904361b1c17d80c501921a54350873d01ae028a070c21b01c11a4e10d846f04de0abc34980e181c2037c06d82fb0d2a1a8486c4693855e12bc20c821b08de09bc36384f701ba0364346873d01821a4a21fc6af04da03f43be80fb0fae03fc3a080f9105a143c077830b0a1210fc135826310c6225c867860b11561eac20c86551d7e3e7c45184af08da3e8a357c26d01f220b407d830b0a1219e437f443f84da214440b843f01fa1df407d87d701fe1d0407c882d0a1e0c3c077830b0a120c4417d86c91e0e1a5427986a30d5a228c3578863000619543178f9f0a86158425786eb029622ac08084190b1a01ac437801d03911abe1368851102e10fc357485181f220b407d82d705a21eac3058896902f03ec13687d701f220b41858509055e1bfe32a8f9e8d5f03f43be80fb0fae03fc3a0850f01de0bec2798ebf114513ce350869508da1fca21fc0ff0e82086410d8863219e22aa136c0ff01f203bc07d90d3087e02bc150873504da13b4279846308da11bc424883910a2173430487ab0cb21a7c2888219043620047b1884e8d3f143c07c826b1d7e200232cc7230cb51826287830f0c1218aa2e6c0f901f60b1c166881d08cf182c3d5426d81f210fc05780ff0e6a0a84869830f01de03ec18585cd1002000c10c826b0cb21eac45d884f0cfa106423382c7103a182c42885470d3e3c0c03580790d22205c3568f0104d91a7e1358219000603e407d830b0622007400f80c11006029c0e4869f02021abc136446784d6086400182fb08ce1a5437f48bb81fe03e439a80ef0a260c4430085d110f220fc02c881308223cf416488bb21991966869826b01fe03e405787350432000c15080ef0a260c4433b82cd08ce144417d80c10e461a5403584ef0832197442785bf0c01173607c843f015e03fc39a90d301de03ec18585090cb21734178826304de207442890cf109e106430587ab1e92183c42484cf0cb61c84345865521a93d262878f488c17143c3058f488b9b10fc05780f901f6173416482c7059a) (ReplayFast.packedGroup 6 0x28c05780ff0e6a03842c4850101f6144c18185bf07ca20fc205840d070615dc19f83411092133c3d586730c7a163441e80210755030e07780a305421b2406385110e2e1b3434480ff01f2253c057873501c2162407d80c300ce13ac00f8021100620242d880c98c8a1a1a063c0ff01f2253c05180af0e6a0a84070858901f6105420c88090dce16947dd868681871b3436386890192019a051c0fd0efa0bd4329846f0cf6032c06180ff0e8203e4416894f01c203bc1858509018e22ac349821b0832028c45780dd01b20b4c168865108ba21dc2fa85750002000c00288631146155483540c781f220b44a780e10a0203ec28983110606031c16b82d30f5621dc2e986030ce60a9e33a852f1d71031e07e877d05ea194c237867b0196030c07f874101c2162407780fb0a260c442ea85430c06031c28882a70e2e21bc00f88f3007a169434384af0c89031e07e877d05ea194c237867b018603fc3a080f9105a253c070858901de03ec10a821310de21dc06385a90ba61a1c45287ab095e191420a84d5103d175633d85890c4e189445787090b4e144410a886e85eb032c06180ff0e8203f43be894f01c21624287830f01de214445e862f0a861c0445586d30ac2218c00d800311a9032e07e877d04de194c13185f504d6218c17c80e10a1e0c3c18585090da61834455865101961a1a153c0c70d0e12bc07f874101f220b407085890a02144c06588ab0b52229420a8021054e1a2436c8067075600fc0208043070621dc45385d508150a9e07f874101c2031c34380cb115616a445280c301fa1df428785090d4e3c7403d84431151032e2578679018603fc3a080fd0efa03e4416894f01c21624287830f01de03ec34984190ca618bc42885430e1a1bec37e85b90d2a144435d826310c617d475f860b11461eac23684d50dd1031e06180ff0e8203f43be80e10b4e16c445588a5004212b406386a7019601ec45485090a1e110a063c0ff0e82106410d80e10b12140428986890db216e439e83ab0be600fc1ee83830b7e102c45340c3929e038417a82f70556031c15380c3055e21bc44a88af0b4e22ac38380ff0e82106407e877d01c21624287806b1e061a5423786fb0ca617dc2a190b08e0f21bc070859b112a03fc3a080fd0efa0c3c18880010006001443188a3021a15540b947018436106474446ff81f603fc39687d7129e038410a821b0f76169c37346f988321be4386424184821b22373c0f901f61fbc057884e8d77000c135806b018e1442356c5731d3d194e4a7865311591a1e4a780f901f63eaa32ec2cd0cb5194e07c80fb21ad17d64a780f901f6225c40c80b10f91173e07085750c7a18fc28083030b1a14f429c86748b1b15d4777458b8a5a3b8a2adc0ff01f220fc3a38041110511a62b98f70887f0ffc74a4269861e0c2c12d82391f16091a133c51306220c0c2e786030a66081210bc21b0be5078e10d84190e010386070894e82930f741c2411f8ffa23f2070c50f061e03fc07c80ef01f60c2c28480fd01c2047c05a80b30e921c9c0a487a50cfa086c20c86ad04ce16fc0f187ab087e0b34329865d0f521c7c38c84a10b721b3c2fa846f0a8618bc3d341e384ce16fc35680fb01c2047c05a80ff01f202cc39381490f4a106433e80ef06161424354821712e61bec0f1868a842f038408f80b501661aa413386ad01f603fc07c872702921e9420c821b0cfa03f43a4850f061e03bc18585090622150c10b865f0ca6276c3d484a105461634373868b10061a1c31787a704de151c13482fb0f1a1e4c163810d0f2a096c0b542178a8611a407d80f90a1e1404187830b0a120c0c338862d0af61e9c2a285470f321e342ad821703c712840f142178d5216fc07d80ff01f21c9c20c821b0cfa03bc18585090dd21a242dc806b0be6078c10b858b0059156e287830f0a260c4435d446981f603fc07c87270a6a17742ed879100b21e74022891484cf11a428d86ad01f6038408f80b501fe03e4059872702921e9420c867d01fa1d24287830f0616142432a82670f5218f43d584a113b6279c16685f10dca274c237852f0c561e9a234c6ad01f6038408f80b501fe03e4059872702921e9420c867d01fa1d2418585130a1219543d484a104ce1eac31d82cd13b6279c2c585c10be21e6c3ce89d30dca11a4236846f0f3e1e643d383230ab60f1c1c6851c8dcb03bc776426d8e32196a133c0fb01c2047c05a80f90166099c3c98509061619543d482a309421ab407f872702921e9420c821b0cfa03f43a4850101de144c18883030ce61aa431e86e50dd216042c186a30d1219142c5858d0f36200c1e681c1003a043403580030f19099e08f80f901c202d405980fb0a120c2c32a87a90546128435680ff0e4e05243d28419043619f407e874901de099c13686a90dce1b1c34382c704d21e5430587a68d5303ec07c80fd0e92118c23787a10c121e9a136c5090616195431d89ec83c719543d4414981c2047c05980b501f203ec28983110c02052426484c70f5617443ce414981c2047c05a80b303c6052407c80fb21c21ea415184a10cf203bc34587150c85078e07c80fd01f61d24236846f0f321aa43d34149823e03e407080b5016603ec28983110c0243843d482a30cf216fc07f872701fa1d2407784ef0822105c3ce879904da175435487ab0f22)) (q (ReplayFast.packedGroup 6 0x6c46a40df823603e407d8311060600fc0ef820b0f21031e07c80fd01f6253c03080b50e9203fc3938003043209ac070858901de19f420c870d0de61bec37e87190d2a1ac4035814b018e1aa432e87aa818f1a84135868b014e127c24e8e73020600b2032c94f00c2019c187850f0c5e150c070858900ca3afc06f80ff01f203bc07d874d0e561e5c3ec87cd099619f420c870d08da001437d86d70d16031c1ad40df861e143c030862f0a86253c070858901fe03e407780fb01fa02d439387490f4a1e6433e84190e1a11b400286fb0b721b5c1ad80a30dd2031e24f8f4c814701844a780f901f6132426287ab0c121e82033c0f901f6437405a87a680cb143c18780fb00ca1b4c3ed406580c2253c287830f01f203ec05a86d30f4d01864a7850f061e03fc07d80650fae1cb4033821904361ebc37380610da6194a030c0e100ca019c4a780fb0fae03fc396821b0dce018410a87bb0b46165c10c87af04261f0c17c80f90f4603f43a7830f060611bc05180a5010e02243e587eb024e097c30b851c8147019403386ff0d0e03ec07f872d042a1eec070894f0fae086c37385a90fc612ac17b85891f721a6a031c0d701be1bdc052406181f603fc39682190f5e084c3e182150f7603f43a7830f0a260c44000800500c601843f0856502e605c430181bb03fe236a033c0e101f6019403380a3007e03e43d180ff0e5a01043e180430fca031c06dc5010a260c4418185e1218e19cc205858d0aea0e5a051c0fd01f601943a7806701fe1cb405180030f5e00143f0800101c2143c18785130622030c2ba855501970dfc0b881730a7e3e2a061c30b0a121942051c50f061e030c17880fb01fe019439680a301f21e8c07e874f0a1e140422e808908ae1faa061c0fb01fe019439680a300d21a3c38c86950fae03e43d182cb01fa1d3c4a780c30ca61174043808901b61f2c3f5865b0c2a1eaa061c06701f601943eb80f90f460b2c07080ef018609b417d829f0f76166c2d680cb018d09b607d80650fae253c07080f90cfa19dc45f86e70f5615d42cf80cb8c0e1472061c0fd01f601943a782630f96182c0634067814603ec03287d7129e03e43d182cb01fe1cb434380c309d612ac25388090fce019c3d5863b01960bd4034826d0d1d0bd607e80fb0e9e03fc39680050fc20c74191899a85e318ac32940cb80ce18ec07c80fb129e01943d180d71275019e07d80f9129e1a1c06184ab101201943d180ff0e5a140418180670fca032c02087c30bc241e42e786728197019407d80670fca1a1c06184a70fce03e44a784ab101213ac3eb82a30cf2028c3d182cb01fa1d3c07f872d01de3c243e5860b0ca609bc36682fb0d121aac03480e30002001404487e10fd60cfc38d406781f6019434380c3094e1f9c07c894f0956202427587d7054619e405187a3059603f43a780ff0e5a03bc0218f090f96182c329826f0d9a1a24370806900ce0004002801d0fc21a1438d838306660f9a061c68701f601943eb82a30cf203e43d182cb01fa1d3c4a780e10b1203bc322870b0e2e1c64288826304de1f2c329860b0f56135432d40a381f601943eb80f90f460b2c07e874f01fe1cb44a780e10b12143c07784f509e2105420c88090dce16a42d286870f7a191438b851104d6098c13787af0f96194c2b18fee80cb253c070858901fe03e405190d3015e1cd406582f501860bc416485cd0ca611bc1ed868721aa1bac38887130e2e1a7434483e5014e1abc05280c108223cec03243e5929e028c05780f901fe1cd486980cb05ea030c17880e10b120f6c86a86870dd61c5427988390e2616e41648813058e20740008003100241ac2a185650e1a1b9a1edc94f0146434c05780cb05ea030c2e6865308de03e407d82cd0f560b2440982c7103a0a2407f8735054203842c4850101de144c1f286e70832118c40185b10b5a20f401084ad099e1bec34a86db0d16019c1d583db007e0e0c41f85e10815133e07f80f90e6a10642808311060617dc10b85470b7e2004254c6730cea049c3098ebb0409118e20c801f033e1ad435986950dea01ac2fb80010006150c835880087cb03e407f87350a0203ec2898311060616942cf85d30b4e20f401e86030ce619d4010852f1d76239a17ac0ff01f2253c05180af0e6a038407d867d0cf21b9c42985a50b4e20f401e80211171032e07f80f9129e028c057873501c2140407d8303042a084c10d880310261b9c2cb85a70196099e2e9863d0ce5032e07f80f9129e028c057873504361b9c07080fb042a200c2d4883d0042169c2d185970426204c31d88f709fe099c28e40c381f2253c05180af0542434c07780fb018613b4231846f08da212432988390c121a7c3d580c98a221962061c0f9129e028c05790d301c2162407d80c304c609bc40e86530c161eac063868721aa1bac38587190cb6133c424860f1e91031e070830b0a1203168538650818703fc07c894f014602bc39a82a121a603842c4850f01de03ec28986cd0a221b2417d86d90b721c5c74686a109e620e406380c301921b1c86a84ad018a12a440480a7108a169400083230dce0e042a187008193253c05180af01f220e415080e10b1213ac06585f30dce032407f80f9129e028c057873521a603842c480fb0b4e1694401883d003e3c6c83983ac819713ac01f80f9129e) (ReplayFast.packedGroup 6 0x200a034c063059a01842648065129e02cc07c80fd01f602d43a4826f01fe1c9c33d80e101de01a424f879b0b4a16c43d2880304360a7c064406981c2253c0308063016602d403382cd0992019407c80fd01f61d24237867b0dc9019e07d80ff01f21c9c20a84190f3616943d2406380ca253c030874d04de11bc33d80e101fe03bc07d8067099602c439580a10fb2086c20c80630f6a01a406384a1093e3ea42d887ce80d303ec030894f00ce02c403187b501fe1cac05087d9099601943a6846f0cf603842c4850f061e03bc28983110002000c00287ad0f9a01a47d4859b0b621f3c24f86f90a86032a034c061129e019c05880fb0e9a03fc39580030f5a000403187b501421f6420c821b09960194137846f0cf603842c4830f01de0c4425086f909ee03142a1851102e60aa408687c680c703fc07d8061129e019c058872b0e9a038403184a1093e12747d487cf0fa616640348003014a1eb2034c0e1129e018403184a11f52019c05880fb093e1f3c2cc830b0a12194424e87d301fe1cac05087d900ca1624034803f0082010c3df87d101b618fa052c0fb0f9e03fc3958005014a15543e6406981fe03ec39584190436143c28480690d2a1bec386854508920c8c3e640a581fe03ec395850f0a2600040028eb70f99018e07f80fb00c2253c03380b10e5602843ec84190436132c032874d04de11bc33d80e10b12143c18780ef0616144c284831102061be427b87ad0a86151434687cd014a3ea4328857500c60004065406380c601a2062c065129e01843a6846f01fe03ec03380b10e5602843ec84190cf6132c07784f70d1a03842c486f90a8609bc08187ad0436037416982d100d21efc2fa800120d50296032846f01de0184265867b0d161c540708589055a1912050c0fb00c2253c03380b1099601943a6846f0cf603842c480ef029602943d680a109ee1ba4345868d0db21c5410c87b501b203143e74219829603ec2c4830f0616169c7d486470dc61f1a06cc0ff01f61cac2878513042a008c03583ad0002001418c87cd0aca0e02062c14b0b1203ec2d485a50f7a19147d440a180c2253c03380b101f602943d680ff0e5601943a6826f0cf6038407c84150822105c3e787d10f9a16a42b287b5014208543d582d701890296070894f00c201943a6826f08de19ec05880fb01fe1cac077874d0996052c08184150f9e16947d485a90f7a000c10c8589018a191406c87110d3a02920a5c0fb0942127c7d485a50f9d040e0018219018f018c27b868d00d1031607f80fb0e56162407784f1082a1f3c2d485a50f7a3ea428887170c89019e032894f00c21d3413780e10a1e03fc07c80fb0a121cc43cb80670ff6000c06380c5082a1064412882f0b521694401863b0556007c47b85bd0786112441440c781f2019c3fd80ff0e620194030894f01c2140418180c7082a106486d8825105e19cc2ca85a50c79031e3a680f901fe1cc4001821901f61e5c251826f08de19ec2c4850101de0c2c28483030d5e1c5c37e84f7098e1bac4138fa90ca2028c41780a10ba20a9a051c5470e19019e07c80ff0e62253c07080fb0a260c4405190df042a084c401880d0b52209420a80c500ce174c30140a380c203e407d8797094603fc3988065129e1d34137846f0cf603842c480ef01461eac26480c71046040c062841508321044412882f104e16a42d28fcd10063ea440682ab0c8a0b547b940c5929e018407c80fb0f5613243cb84a300ca1d34237867b01c21624077830b0a121a2c38a86eb018a3ea2081c0f901fe1cc407785430aca040a063c005082e1abc27b40a380c203e407d8797094603fc3988065129e1d34137846f0cf603842c480ef0146031c2a1806702071be441740678a020c0c03340c781f203ec3cb80ff0e62143c07785130622031c4178603014216fc86d85d3104e1b3c27b880d0dbe1a342f586af008a0fa43f9800106660dfc41140c78b12140418780ef06220c0c20c81e309ee16fc35786750ce600042ba817102e614f47c540a3929e122403040a18a260c442e8860280cf17e42a98eb90ce50196030894f01c21624287830f01fe03e407780fb01fa019405884a301661cc43ab883101423afc31786d31046150c033882f21be11b433e870d0df613cc34582630992119c2fa40a180c2253c03280b101f202cc3fd894f00c2019405980fd01f202c43ab80ff0e62000c10c883101c21624287830f01f618ac317852f00ce0284035801d003e008440188250b3a4222050c0f901fe1cc4187850f0c5e019c2a180fd0eae000c10c85090d221a5434e86d50df61bbc2fb8829105e1584411846d1dfd019e20c8417105e1584411406580c2253c07085890a1e0c3c07f80fb00ce18bc03280a30e9a1cac05080c70832105c3ec85610f99031e07f80fb0e561eb40018219018e01a2050c0ff01f61cac3d68003043209ac07c8797061e143c31785430b1203bc18580d701ba040c3ec867d0e1a1c0437d86fd0d421ac4050814b020208fc12387c6820703fc07e85610036230a063c0ff01f61cac3d68003043203e43cb84cb061e143c317854301de142407e86910d2a1a3436a86fb0bee1f642b0801b0f9a22dc236835b09ee0c6424e84490fa5028e187850f00c218bc2a1894f01fe03e407d80fd016a1c9c3a480a30f1a000c06387a50ac2)))) (q (q (ReplayFast.packedGroup 6 0x5640b2861f04b2081406483168b9b3f4c1ca45bd85323a4c0fb818d01d200c402a45b984b604d22d3c06d1ce20154173c2e701d1155e28c8d23188e113c2ab85991f2d155e623844f0a32430c2ab85a3988e167e227859987a60cf22a8c5990aa22d8c5be8b71163e2c9c2cdc48d089e0cec1f2834d0736222c21a45998aa22df417c8b71163e2c9c2278597891a10d22cac25b1231163621d83ce8ac3158419e4563889e0cea2a9c2510269154628c85530aa23e5a2a9c55316c515861e985578732121421a455385f23f4c28c83950aa30f4c5b8887d163d15160fa81348067034401984b7072d144605480ad0902005a27ac4f90a061152279c0350072130406844f188aa42e426f839889df0c5c76c84ed8a1e1152275c3ad0a2a0fac1ca44d5873e217a267c41b078d132e14682b9031913261fa83ac898f00d44e5803a898b15c43818038895b065c08544ab832e24621fdc3fb0ce112a628c8517046a09c40c682b9048d129e15c82b11fc1128e0c88fe088c3145c23043b1873e0f921d6c3b1075912861aa833a893f0564099436786ce005224ec2d905b63ab224dc2db0269126618b82550905122e32f863689070554099446f8a32145c2f1859f0c6d11b626e80e688cf146428b85e30b3e18e2097c249025d118e1748672837b07d47fa41b5837a06d418b41578a32145c0a6818b026204d40ab8fdd1fbd118632f861a88bb056400c444987ee0e648558394888f0a0431744458442082a20cc1d51271105e09d800e882b39f411c4411896212e41cb440f89b6178a1f6c35306750fa61f683b107290f9e0c8902086db0db41a443e5891a0e1a1edc4470a06111219ac33507110f3e1a9831e87730a140e5818e8357146428b85e30aae186a064c1ab01910eb61dc851486b73cc41cc432388ee0d0a17dcf8d0a550be621d8b1085ef0e6c1a6831c85eb146432f82990c723f8427f863f096a24b2179c0f70e010bc629d906485df088c2a840ef8a4e03ba134c53d04d10b5e207846085ab14dc82e42d38a52417a165c2db20290b261ae8fec855b3fa475640c78836031a06fc5bf01bd0aae1da9096825b07c409642a99fd63ab2153c1e51fb5032e29280ca842f106410b416f8aee42ba0b6c16f061a05b2151c57f10990a7e2bd889c853b3f9c80342918a5e3daa0d6c58303590a0e29183ce84df066c0bd426d85d23e12135c585072d02c629380b080d30b7c03441c78a62071a133c5271d0d086e29f8348843311fc75f42158a4a3eda0f1c283090505362c2818e829714a4196410387360e52077c1a9023103860998135029e053482340dd851a036e122823881b309fc05640cb876a1fd2064c5830521031e282850b083a3e72062c49b09f21262061c3070612397a05ac4b50ca102ce10e8202816306ec08a40a596d62e141eb8b7681471afc34c40a18a36145c1d7832d083a0e52034c63509b619ca033c6551d721942032c53b0695018e29e861e80c3140407c80fb060603842c4894f00c2018c05980b500d21eac03384eb09de131c3ce80650f520a8c32287130b72028433985750c79028607d80ff01f21c9c2df85d1042e1e92032c0f901f6253c03487ab00c2018c05a80b301c2019c263879d098a1e84050848b09de13ac03280fd0e9209bc07f87270cf6162407780c30aea163428e879b0b5a200c01e802311da0eac7f086dd11ce0a2405240a18a020c0c2ed86110ce9019e07c80fb129e01a43d5806500c2018c05980fd016a1d2423780ff0e4e19ec07085890a0203bc18180a105de0b1c16487950f22031c03387a90c8a1c54345841508321e6c3d2859504cd019e07080650cf6253c0308063016602d407c80fd01f61d2423780a105de01a43d582c70f2a0b243c880c7018a1adc14482f301fe1c9c2c4850101de0c4418180670dd216e4058879b0192200c2d385ad0f4a078c05185bf09521e32064c023033d02c6033858901f203ec2d285990b6202c43d240c781f203ec18585090942127c3d4879b018e17742c68650818f140418186730cea184c2c640b181f603fc07c872706220c0c05185f30f1a16fc093818d0409028607c80fb129e01a43d5806500c2018c05980fd016a1d24137846f01fe1c9c33d80e10b12143c28080ef0a260c0c05086fd0162200c14f8215018a13c4250849f093a1ea43cd879f0b4a1e9438085f30a8615142df87990ce619d4191858d0a760dea062c7170b1203e407780fb09ee191403387a8816303ec07f80f90e4e03bc05884f7082a10643cd85a90f4902c607c80fb01610286032894f00c2018c05980f901fa03ec05a874904de03fc393867b01c203bc0528803014202c6250849f0f5216c43cd40a1929e03ec07c806100c602d407780650cf602cc07f872701fa1d2413780a5100601a43d5846f01c21624280830f06220c0c05087a900ce1ba42dc859b0b4e16b43d2821b03c61be405186c70b7e150c3c6829d0cea1e4c086851d0a7a05aa052c29f042a1442050c065129e018403180b301f203f407d80b50e9209bc23780ff0e4e19ec070858901de0a8c32285110e2a086c10a868b0f4a200c20a85a90f3501a6032894f00c2018c05980f901fa03ec05a874904de11bc07f87270cf603842c480ef09920b3403487a909420a8c32287150e2e1a2c2888415083208543cd87a50b52) (q (ReplayFast.packedGroup 6 0x18460cd8e6c8ba306742e845cd8b9a148c28f86a90c222ec421d86ab1929184622786110d5214641f086a10d360ea40ce831d069a0d543538a168d53029c55180a70d2a14641f045cd8d522ec421d8c8d06a6146419c83d30b991aae1d483208d53113c354861188761842354c5af18351a9e015865d020d1a8618c90c28d3f033415a82bf0319118628c84608d3b10ec5f8469b8876307a34cc43b18351a5621d8a988c6f18dc699469397c20c54588464588f211f47d040338736035c1ca803307a61912348c3ff0d1f17cc1cc468b850a02f2344c3e303be3cea343c0490cbb04dc02e801687d3065c19bc887020d0bd618e839b1f5a0ce20b2c35306723ebc3a240a78666146405385291f2e14941db83d3072e051426c803f018e10340b2887d188e328464a8c5d194615740cb89e9189d059643e8ca105ea328a053c0a70a3231b422783e91bd60cdc2918ddd0ba629440b283d307c60e642f98b6282cb029c0b2433786661a1419b43e9814e31b432e8d891be637c428c83e90cbe15746af859f1f1a15446f285230666345433c83368d0b0f8c19e4679832e27a233bc3e32169197605383330a3237c46f98e9305ea0a646368ccb039637ac8258507066d19666f2851f1bb911160d39081046e0a3427980e10889194e09e851909e3041c1f3893888c33a5c230847509e1133e26783988c8f08ac250464580ba012a31bc5291bb9155e06b85568c6b31b42908c8c8ac32ffc2908c1a814f158421d83cf0ac210ec0538523191a113c308c5190c130c847d7833c8bd7096c7d34561976216bc05384398a46306a053c519014e0e5c1ca84d907a60ccc0a2803f067200cc1a980ff0842103421c833d0896328c6508c8d091e1864314851488731464053859f0729029e19981450736263405343e1889e1582053cbb10a32113c18e856106a20d541a78439124e248c5e280d7067a0f8427b8091012a17ac05345f784760422053c263014d155e027897b0129154628c851720610c567eb85190a2e07cc4588314899f42b40fd8fc300b51286098813504e605ca226c48f0a2900ce01c8037057e00ca0a2c551066e05120dac147021105160a281b5094214846918dfb14b2302463c8cd3013212347018147070e2614005839b089912866fd8a59181237242ea89b11c06147c70441b5828a06d42fb43378aa2051419b85f70c1218942508bb10c4a287c26785210a4a30dc6468c95028e0d5c4c2854f0b1e0f92267c61118d912862678a170942166c5e244a1889e12845ff44cf899e18d4290859b0aae337231ac611089e332c30b809307ae09246f585571be637746f881ab8cbe06aa267c4cf0b36289a313c597086e0f9419d839b05f518966428c1114c218446ea85210aae3872308c35508760c7a304ca331a5a311c658844f0c12148422789e51a65182686185968bef169c27c84fd09f63f042d1832506f6147c1e345a380da18420f7c299031906d6860814503de14940da433787a605142d185f70a4a147c86081b5066e18246428617186639d461846098c4e18245fc861717750cde50f844f0c4a185c5118a2506a60cda312ca5d1cea292a2fbc5a307a6051486081ef0bee14843128635190a185c61b46358c4e18d430b8bc48c6b3044313c5571c3a185c66e462594c2185c51345f7899e18942fb8c6c8c4b18246ea8ccb0c2f12341c44609889e0d5419b44cf943e29445138a17089e10ec2cb8a6083df01b402984cf0c1a106c0f78521064a3e8400b827f043e05ac05681ff09f6101a0f7c1ef0a55133e0368053099e07ec0638609080e3f0427d83250c233e8406cc0d9002d16be1a98562836b147c0a2806d00a606d42d783c509e600d418382bb1dd208e40618606836b01b41068fc10a061414284860906f608047d0801704fe06d20f7c06d00a6183420d83c70a06182426081ef006a070418380ad0abd18360368f470419133e036805303f618242678fc08c1313e428284068c0f144400945f786aa0ce22fac0990ed917ce03685a709ba0152110c221062d176e12d83148bab10ec83745d386ae158a2e8c5930a92041a2e7c25b0c3d16f628c85170cbe40bc14f455786ae117e0a38ef683af145c2ca415980aa080407441458aae14640ac814503ae0e5c70a8c0918f2380c2478fc114b2051c04c8985001611360c8805d00710bee1a6832a83af0edc1dd852a828b05642ab85211b92147c28c81e31c2a38242e681e30a3205147e98396828b0ffc70683fd07de26a463c8c09134e26940f184850716123c7e0851514b2117c17d8d97032e10d4190810b020e05ec22683a5074e08f411f814503ae1b1a17dc0c91d260344028803683c710ec60441598aae056417d83ff07a6078c28c81650a4a0edc1cb8599089e323464a8c9b1946123c7e08a1f06ae051c79b42fb8a323e5c17d41e382b20c642958f8d07a60ce419e8353089e32320acc5190a3e14840ac81e307320e5483f839b1be237cc6f28c6d09220eb42de86291b12065c2b18593020e0d342f7889283c714841e9816590fa31b20acc51f0a3205641cc839507363f4c21d842f183e30a4615849102ca308c2de8bf1032e0cf42c985c502f5059617a829f17e217bc0cb859282b30f4c1ff90c10a2e0ce41a68355067a112c22789351946328450f806d1f42014c00b81e302ce) (ReplayFast.packedGroup 6 0x13de37d84f70a2e135460844f78df6145c3728b1102ae1bec5e285170dca146418c85890db611141ed852301ae1bfc3808c2b124a308c74984f7204e17c47e688468e07077c76847018d562a52222c5190a2e069c825818b1f6a111237fc5190a2e1a644928c23204e0f4c76881cb03be1bf61568be089d7143420284530b4d13460cb8f18859b065c18941998992124424784ea832707542f88e790326066476885c71cce048426882cd0cb60504764415782ae0e7c1f28bc482af055c37d851918522fc45eb89251822065c2248c231cf2075c5f041578b120c6437d852b0a32145c4928c11178a112481383f918460f4c5888f3b0396077c0ab8be08df700a46044647880a07fc4b286fb0c8e015a37dc40503fe259402b8011068d1be61e9804e8def0e64812839489930e64264839686d711441b583488de70fe434746058a46146428b83f708921bcc1a383030622421430282030bcd174683083f9210a1742379c3f70892144c7ec90588dcb0fe484290268db70fdc22483950a12144c07d80ff1d060f42366c3990d9a0e52266c405215a14340fd805b05ba1332369c3f708920e54284851321160f42267c3ff099d197628c85170cb91b361c58fcb1e623a9a1b4c3690d7711441a4465d88224322312d06107f2174681283988207146428b841120ce1102061d06107f23f2c1ad8ea6805300a4061810302021aa20acc143024100a608180c30a52148c29381010052146428b80e11baa123443e86e707a60f5c5b18deb1be205646f941038186149c08085d10206307a2e8c0c30a4600a42e889b10d7517465e2846787623042081c58d0d99030e08180c30db6030c0818bb108760c7c1a986d28207040c06180290666113c2e885430c4a197438281450dbe123430b83d307ae166c3728deb15ae37cc6f88e7b0cbe0a1423346e58a322b4c6f18de91bce39ec2de865f050a141427e84930c7d1b7e665868d8a4a339232ec62501861b7a312c5af0ba3040c061846d089e029c2cb843b0d7d040e0618029020630442c68dd50a4a3892081c0290d7a030e01483330186174461f8c2f091a0e241c383d9073e0e8c0a281028ba3030c2e886250666123437381450b3619744d8862715691976548862787460f92312c0c31961174606180291a5906ae2ff8fc7045e08b400b40c381860ccc61b85d10356123437381451cde2a8a0d5c0c3035517465d880c38ba2030c2cd86270ba200a4199868d0dca05140148aeb0c4a06740608563069a041c32e80268dcb113c06b8563069a0d5c048809714c238cc00a801900ba04dc02481070396065c7498da28d1b00a46084627889e174406185210c4e00a470e45d1818614840148333089e337466b8705028a2abc1d185d10ac513de28c80e480d701ac34684f682b3197c2de829f0bda13f421681588187030c63681ab076230da0d5c0291909030e2c486e50356113c7cc83330e0a051406186eb87460f9466546e787b20e22372c1ab073e0f944d88bc4835700a46ea8029182210ec22786e50b120ccc190833d075206ac0a28aea83570f4c227802907c6035c04a82491c5614ac71881ab1c651b960148cd68dc7149c6f246e1853e16f42fd86048dbf2ffc36ec525183d1b6e63685251929196633e867b0a9911b632c85210a4a38e2075c06d0c0d039623680e501d618fa36bcd2d0a4e3892366c6cd0a4e147c69946d59a5a148c70e46d3992a147c64646cf9ff613ca366cd3b0a4638e235fcc1f0a3e306a35ece1d0a3e389220bc099082d1aee608858d1c391ad669d85251a291ace0ca810a8d631af402990c100ad1abe27380e88b9b0f4c4aa40c395ea148456b40a799ba147c67240298b9a00a435480c3005217340538aa3032a328431a81d70626313a061c0290b9a030c354cc6d0a52311a265c65f0c7d040e54d85291539030e01485cd014e14640808aa318da14842928ca11946317431a8bb1186e3254749829903de1a7c06090c5043a0b0426590710472197c12d80c3193617fc62785f1027a1ec2014c5cd0052148c2908d15005214842a1844f0b9a029c28c86a90cb22b5c0cb8bff0206332a354c0290a42113c2e680a70a321ad456b40298b9a029c35480290b12149c29286591a2a2b5c6f8819503ae357c353c13d217500a6354844f0b9a029c28c86af0d4e1acc07080c1067a0f4c1cc8395090a0e6c05c802d0052035406b819b00ba01545c746af8d52113c05385190d5e065419e810b07a6158c1cc8395090a0e6c21a802d00fe1ac2357cafb15ea2c1c0cb81d706262b12354c44f0b9a029c28c86af0d761aa429286b599961ad45ff46bb8a32038435986b581820cf41e98399072a12141cd8e7b005a02e401482850322035406b805d031a01545a946b39d962f5a354c0a70b9a113c35785190d5236cc6608bf1033a040e060833d07a6040c01646a9814e173422786af0a321aa419e83d30ac60e641ca848507361ac40608e7b213a00b2358cc1f0ba2306a354c1010a3233946768cef19ba3a4c14c81ef218a087416084cb20e208e432f825b0c2a030c67485ff0d5232d2357c5190d4e2c1c5848ad7159a2bd40808e93053207bc29290c5043a0b0457d84cb20e208e432f825b0c2a030c58085ff158a1aa62f8813d10cd038665885291995037612d80dd01c11a9e56b8529157d))) (q (q (ReplayFast.packedGroup 6 0x41bc18a825b144e3304099891906d605540ca80ad0c5e0bc45578fa10c3e198419f85a6849b075c0ab8033070601ac28b803f063e040c1a68ced19de029c1a3834904b6157483784df08a204cc513840b02aa1084056836683af03dc29380330052334c24681d7070e084e1d0814515c5075e24683891c2638541ee855d1c19055e12681570876046c07b851f178a30a4615821304b6075c2ae8ead0322065482b869504c60e6c2b8803b0c961924068426387ca00ca126c431087600cc1c483dd185230ac2ae8c22842710ec349869c835b18341068fc100da13e401b8053057e03a418081c0820712342cb844b12d60e2207bc06b006600a428b80f7020612342cb844b07120f4c1a58e08820701ac67240f780d61a6a051c45308020d2a027c3dd1e7500ce035803302021b5c293806b009e132460f404f8a4e040a019c03300d6013c05186d70066013c051806b0d7a150c07b8c110baa2df47128e311c6629840d68da30426359c1898321032206541cd820d15d5084e4dc85190a2e075c12d8191032a04cc7568aeb043e05540fe820d062e0bc42d583c5051e1984249863c835b146418a81ef1ace064418940a389ee2ce427b806b0a32145c0d680a3171e2e6c5ce8b531222147c5c3906f140e0dac0cc8a8d032a075c1898b40835b13dc03585190a2e084c28f8b9b173a2c445c3891103de3a4c0d685d503220874503831307a22d02109c4f7171d028e21d82f88137195c2e5404f8066026c051851701ee335c06b8da3063e0d341a3834907a6112c027855703a6359a051c033014613245eb40a38066146428b844500d610ec35f842f08622f1406b80bd01720254048828504920b1c13182390476042409e81470dde028c126409b813600cc10984991821084e04d80f78876304204dc09b0d420ee4658409b80d6146428b809b077203dc6768cef014e2f144a781ef1d2606b42ea8191043a289c18983d1196903de1dc83191f3201ac053409b806601ac28c851708761afc4928bc5204e0f4c79d865303961bf2019c03301360514035802901ee147c5718d971a46384c70181950626075c6b141578052078a019c0291bf6026c081851f0052078c28b8d971a46380c0198195066e0c4c6b14103805201ac704409b813600a4691806b01ee147c0148b711c060c543298d6281ef00a4704409b805237ec04d843b00520ee4669409b80522ef40f183b880d7055c4d8821300d6040c0ab843b0136148c07b83cb074a368c5be89b7137638c46b3819320de0c847158a61075213ac57543cb8136040c0ab843b0a2e0f2c71885eb20de29821e5c09b0a460e960818e1c81ef040c07b409b842601ac08181570876026c7188da31a5a2df40cb86ab03ae2bac6b38e791c5613ac7958a60842701ac10989b102ad084e08181570876162418c85190a2e03dc10981010a461b541ed8b7d1c6613340f78e2b0342069c2f8905b07962bac1d488b28427040c28c82131a5a38cc0f7829906d33a4c0c881cb021608ec20a42139ace0c545be40f7805237ea04dc029028a1aac56d406b8206055c1b489b119ae055c4d8843b0d56040c28b80d706420c7c1d383a5069a0d1c1a483d308963cec02584350122017407b82130912025c04c809b002a2344035449999ae145c06b831f069a0d1c1a483d308963cec02580910396017404b80991d26005453243d183e212621b4c10302ae00a44d88dfa8207178c1b485230206055c21d85890632145c1e884f70c0a2e1c5a98913121e2e540c9906f16822e6c2f58a0687a3178c1b485230206055c21d80290a32145c6cb89a51352380c5b8906f14b2384c2f58d630326383434883d08bc7055c21d86ab099200ce014851915c60c840198cd2889b13dc59343698a320da40ab843b0899132621d84618a32113628b844586420c7c1cd834d072e0d242428e6286d3040c0ab843b00520da40a283d11a4600a46cb8029032e11142268e791ac511360cb86ab03ae2b92222c0290d562b821e8c589063200a428c8517088a0ffc1cc839509660f4427e8425084e12542f180550cce03a2222c6ab15110da60818157087600a428c8369088a32ac67f8d2103b2113419044458206055c21d8029088a00a428c851707d2366465e825b026a0c840e5844d87363eb479d4369820600a41b48d271a4a33fc230855d04923bcc67a4369820600a41b484459b2e00a40cb89e91ac50da6014851707d236642ae8d9a820718940ab843b06d2146418c85890db6148c27b81030a2e111434f844d164e24445c38b95151a409c2f880c1208a1fa2226c3b90d562aba1b4c157089a189427b843b0b120c6428c8517077214ac488902707d60fd45cd8b9d06d20a6428a848f072e12fc834444d8c4a055c21d85890632146428b894f0a56409c1f583f50d562abc6768cef06d21134264462582ae10ec2c483190052146431286e50a46380c1ed8e0d0be21bdc0f78e148def334c0d081a70bfe1a7c57180c10fd11b960ab843b0052334c1dc81450d562b8a312c519099e055c21d802919a62dc41dcc51901ae0c841cd8397072a12141e980bd07723cea0abcbc508ce1bec0ab843889ef146428b85d08873146428b89250c4a2c4217cc5190a2e0be4492862482af0c642c4815709ee1bec30284390a32145c5f889251846076476883d30ded) (ReplayFast.packedGroup 6 0x30c7248d7f185a396c21d85d50d562a0458586f303330bdc5cf4157877206b415a85310a76146c0c980c30846055c0c8819d03de3a3c6d78acf17e6175452286f305ee2d520abc2b50a6214ec29f85370a36064c06184511b5e30744e781ef05323a4c21d821d0d562bdc0cc84fb08ce082c7ee81570215119e83081f7006203a4841445181860c4c211c2b50a7614fc28d8193196e354c5f1843b1d26072c190839b216641841e98f3b16850ee615a853b018614c40d6853f18a2317c1ce8c8e835b0ad4298853b0a7e14dc0618197035a39e41898e40835b05d4080858917c635c46bb843b0baa1aac51d84d106422b1c0d68b42856b064c019851d0b0215f43ef80c3056a37041dc8dc1032e39e472d43b9832600cc28e8581056a030c1f48d7e856b064c01987df0a3a16042118cc3077215f46308bf51b7610ec2288b5703be0ad479d445188a2064a211c0c30772065c4f48193006614742c0857d1cf20c4c5cc8e4307f2071c7958a7a8773064c01987df0a3a1604233857d01860c646aa825b0772108a233c0c3032600cc28e8581032e15f42ca8d7917ca134421d8b4508a30fe479c431d9de2188a0c9c59301860c7429b853f0a7614c41d88e2d1ad238d44e089bd1c3e064c6d2839d9d26072c49c431d89aa38cc01984d509d60c7426a80330a3a030c0cb8e79073a38d42bd8e2c873b030c0cb831d02fa0a140838137095a08ec73c84d50066114421d831f04720d34129834910ae183c00c856d073911460198c151d4a303a18ec03309aa0c7426a8da30186135422883e91ad11146061819709aa16546b341ad873606b2224c13d09e111160ea81cc8847096c0cf424189c219ca0cfc1331d5a04dc10f8209021212740ab409581ae025206ec0d70179030e061853b1a8e030c29d851b0632037421d86ab033e2c1c12085090a2641f44c5903b21010906019903f1b79067e29d853f0066067c1b38d7a833f14ec29b8e5681bb030c29d8c288187067c12080c301ba00cc3208cfa8483037401987df018603742c4803306320904211843b088a19046a58d451a12096c62583b908922cf21dccead02660fe405381fd068e03a433990830c3600442b383b8888b030c22880dc8847030c06e8033093109062be86d2818703740cf8241018600cc28e85811af9108625e8fb2818700cc18c81510a3a1f7c2be85810842030c1dc83d30846390c6d88c9102aa2e2a211c423087611142f8846720de291c0aa8a0a88cf2c8c85a8c60888b10ec8378a7a88472ed45fa8b1302aa309a210c4031eb60c0c18890850dda08221dcc34720b2141427e851308461b341c985810929030e84280c2848300cc3208cb9006619040a88445178e28a42ea8ce081870fe4061834720b2160428284fd084612541c940dd833e119c2c4803306320374210839f0bc62f840a883b902a60ec45e082411419178e21080dd00660ec475d8bc6884303740198421181e3a4460a442181ba1624019831908422f740a883b9026e054c5098c0d06b23cda210c0dd00663aec60a41519fb2108206ec9b1087600cc28e8589063203746b38445077205441ceca6120de387206ec1751d760e7471a89c501b9119e65883b11a59112615a8154833f119c019819f08910d6e84283f906b641822e5c4850725112628e85811855067e0198641033e396401987df0c8210ec2248dbe8b7b320c7528c8688cf119c2c9cbc51362335a2abcebb19dd020e11d808288cf119c26a8e3288cf00cc28e857b08ce1354715446788ce10ec26a84490aae38ca2c8c1a70231155e01984eb8a3a13262c18da2893319045ed44618b06063a228c0330c8232ca224c1d51cf20c842c7831f111e17220cfc3f70afa067a222c153026608cc08b44319ea63ab2210d0091f1e054439c8133022e08741708271062d105620281c688073d6c0a98117209a04521edc27101d90f460a983b8879740fc0d3908085ab10140ff82d5200d0ee608b8115200604cc0988271043a0714170909103610ea60f982ac874f16040cc43a58afa11221cecd6b0b06353a1b3c1d51cf20644782433787ba055218ecebb1c650be629d8eba806700a40198c7900662ec40198c370876118421d80330a2e321415a861683af096c0eb42f7827a3e4a16bc5930b220e9c32142c787ba1c0a15ac88f063d098e0e98f3a819b0ad4066424d8692086430f424186b20c72109c5510b7a138422b41d7853208e20e6c19702f5067e1a382f70729055e11d823882ab076479d40f783b205fa053c45308060d2a019c03301ee149c0aa406b89c60152019c06b014e03dc28f8527006600a428b8157033e0c840818212833f029c07b851f08761a64491892717c204f41898653021224e4091869d054a0b3c0e6824b0481055e66e8cb5164e2f14189843b20de06441908a2707360e841068aae80d703dc293806b02ab00a469180330632145c8618103196101ae01980a701ee147c03580290a2e0554190831f073a0e840ab848d01ae165c85b8103071202f405c8d631352380c16b82a11272074c0e783130d6e067a0abccdd196a194c49c81d31981055621d869917c2194c49c81d30d3902b625a8492814f075c05380f70a4e00cc28b8cb1020603dc29386a1014f055c019851703ae040c12681d702ae03dc28f806b0a2e029c5938ced19de)) (q (ReplayFast.packedGroup 6 0xbd61fb8f6884cb146428b83f71d3642cc259840f092a1094334855083470fdc77c41998a46178a0c9c533093d05960b1811681870fe41a54083810630dc04180c302ca0ec464240c3810611440198165032609940cc819302ca030c041845100660bd418f843b03450c7e62683670b790bd60418bb08333064c0b2808308a200cc0cc826584ca10ec0d18c810422321a0ccc0830326059406184510066066421d82f5034712340d1831e85eb00cc6268c870b7a320461f8eb50a5e075449c8c7e84cb2eb45d982118aea41520d1c335086906665d48bb3091a3a947328bae82cb064c0b284510b02020c17a8353191905962288083006616047878ca08187020c22880c3006605941328199020205940418451018600cc2c18211053207bc2c981a303523c3c1a78c80833305940418451018600cc0cc826598aa315c2788c5f1d4a316a0ccc08308a200cc2c1829904ca06646508f0f20aa0d3c1908c3e869f10ec2468387063e0e841a9860c864331342248c7e833311442c18083006630a482a819884cb114414c8083018631cc5d38c77087613fc80d8a9e8333160c0198ba117662e8c7878449175505960418c5d0066020c0b281010331084662a81ef035231da0b2c0830326317401984510b02020c0b290551941059622880830b0200cc7498ca103963c3c2c0821102ca3102108cc8d1272313a0c9c0c3010631e207ac33908ce0482041c0f5010608442278451032615ec132843b0aea335c73582d7867a0f5c6714265977e39a45e1419381ea16bc019851d01ea113c10880830326336466f852d1cd233aa108c08301ea08442c68bc48423020c67684510b02064e04180331e1e337207ac0830186334a041c32108a2020c2ba857b0b02160c28d821106a203d42b183531c3a00cc71582651a5a064c6b3426586ce34b2108c44f07ca165c18d856281eb0c8422880830aea16041a8856306a60d541a780f51c4a065c256817d02f63a1408382870512084413286cb0d9207543518e8b05ad0d46228858109910c861a883b108a2020c2c185810aea0c841d5857b0a36030c0198d1b1bf20d9c602843b08050eae22880830aea15ec2c085830a36030c19083510762065c6fc8dfd088a16546b0435188a2020c2ba80c31c110c8606185ca8107020c190843b1851020e0198f0f0642020c2d78698864300cc1a890550106113c1e7859706420e6c19e851d07a614cc1ca8e1e86a3020c227859706a20cf419083d307360e54718435181060f3c227859706a211440198ea51e1e0eac19e832107a60e6c1ca8d651c360d9c69443ab806611447878083079e0d441d58dad03de34cc0d38af48757020c227859706a200cc355833d0642158c1e9839b06a60e541e8862286a3020c22780330b2e0d4482a83e10a3a14cc70f858d18250d46041844f0b2e00cc28e83e10c1e158c190835306a20d3c21a80f50912121c3128d691382387c374852d0db238b42228e79032a0eaa312cf0f1c39183e04183e1089e165c718808307c2113c2cb80331e1e188c3078bdd0b1a3592311cbe90b1a3672307c0331e1e020c1f0844f0b2e112470e460d9c7213fc57a4083818600cc0418359a0aa384a041c0830186358a0f1c53d1d75020e06181e30186384c18f860d06b200cc061845106420e6c752860f0c4a190c31180830b2e37ea321c0c3089204f418989390322190c0e990bb03aa2b8452b820d16dd190e0618d968c4b030c604460f80661144752860d01860c841cd8397090a10d4604860f0106188e3118d968b93075409085490b91188e70683671a45020e14c8e9303960494124808b010608e2307c13d0212048c11d8249011a1a2c11c460d8186380c01980c31e1e384a302c15320a117e6238861e83fb09740fe8134880700cc6b0899d02a2100c52a906f1bed17ae21285ea8bef15b42f5c22d0c01133e2c284ce8bc714cc201440f8716103c24a45cb9b1e0ec46c9445199de30ac6518451089e10ec2cb85cb1c65025612480948b97328c228844f08760cf419083d30736172c21a44f187ae185a26ac3d710f911460618e1487a326cc70c81571a51068e49b8c9702ae31220cccc95126a055c62341038a5e1f7a061c1030a7630a427881030a3614dc29f853b0a6210ec0cc80c307a23a4c0e58d7b09aa068c72843d189e2040c28d85370a7e14ec298843b0332030c6bf8e551c92396c6788e3508a241bc1f28d4b15020bdc189839b07422e7c0c8820d1615066606180330bc635fc72a8e491cb60f446a581991fa641822f1ce930396178c6bd84d589aa39122f1c3d11ca1164e5d6891b02ad13c627885930a7636f22c9c4f11b7e00cc0618eb51b6513c608185370a7e14ec29880331af6395c72281d506ce135649c8d46820700cc28e84d50aea15dc6778c2b1c6610ec08144eb8bee08e226ac0330a3a030c6728e530d3616040818e24897b08ac03a449989c219b21c0c42b0701119e09b8f7e88a300cc1e881a28847191c2fc82d487a3055c842815703520c0c188820b03150ee6280850f08ae41220d6c0d712ed068e0198157035a144c0d141ad80660c642bc8157035206b215ac49300c106b6284851321023fc20abc57902ad00460dd80b1002200e2051c53b0145064e019831907a1055e0d490168187055c15a853b0a6214fc29b851b0326) (ReplayFast.packedGroup 6 0x4ec4d6899f2082256a2adc50101fe03e428980550ab6014a350c6d50a02142424988c3210a233c227869f81fe03e419e83d300a9177e2bf858a8b730f7430b455b83f6101a021c043128a248406088ea895f14b4748445b88b61b4c4b740df92d2037c464445b8276050c4ae44098d86093a1dcc5250b750e8621b8e6280fb1ecc3a5807d0f6d0ad61da8f28838b14cc77140df86ae25ba021c9691346140407f80fb0a260c441818909081a082c0ef80df0e52010c3e041bf928612344c8415386c23b12020c1530082071429e85190ded054e0a981c51d4a1af20a9c311060614042898153080e1ff41048041038a14f42dc41538082071429e81bf061e096c099810f021a054c28e82390d7a18cc17842af81f203f415787770eb202343bf42af855e2264044881a855f022c0438836838b1404287804108ae1af40df80ff01f60c2c18882af0a7e3a9c37e83d3038a00dc1cd8385137d0abe15786b700810abe0df80411fb2143c2808513055e14fc22b8ea708160ad474886bc856b14a429183b8855f0abc47d8931125e0f64846833c855f06fc020850f0a02116c28984091fb226b446b844f055e1e0447c42af889e02643ae8910842f140428482b48083010407f80f900a61a7c02a85d90bbe1bda059c08b011a1d52020c50100821424249819100c2011e142817c8083156c280851308120c0c059869f037e03fc07d898112fe240c02084af12fe0f6407f80f906160c440e288e70a4e085c02383a112fa39fc19642178ae616a42f385351315010615783d90b7e03e407d830b062201043ce86a1038a239c2c48021107616c42d48843042e2102350c0ff01f612ba157c3d901fe03ec15784af806e0e6c4e842af81fe1cec07d87c10b7e0c2c18881c511ce1624010887f0b6216a44448885042f0abc25782171f721bd234fc55b037e140418780ff01f60c2c28983110606101c10287fd0d3e06ec350898113063acc4bf890311ce1b6c0ef87c10e7600844e846a1837e1a7c0dd85010a26156c20387fd06220c0c102819101fe03ec37786a10dca268c4b8890d11e20f640e986f28dcb1a841888303040a03fc07d86db0dca240446d81d50de71f04010873a8dcb1b940bd469f86160c440e280ff01f600dc1cd85010a26156c20387fd03221a7c35089808d3f1a7c4d189b513a2243234fc6ef02921a7c48446ef92da27a4485455b81fe03e418883030ab61ba4847455b837e0c2c18886ef038a1af42ad8191212214a47588983121a27a44b846ef837e1af42ad819101fe03e418883030dfa14dc102898312e227a4029890c8dd303fc07c840500a91a6624b80608ab706442ad8311060616fc10280ff01f2014c4818e791201156e18883030b7e08140df850f0a020c2c2898509007e102c374853b0d7a1bbc030855b0de6092437b85190aea18cc0e290910c361a6474046fd8aea3e2a37bc1bf06160c447c5851d038a14a484846f38dca04944b6848d127d1bbe280850909251ba618185010b7e1b94289803f08160c44102830f01f203f412f86e90ee6203c4398087126d1b96187830b06220c0c37246e987ba26fa372c1d903be3aca2adc0ff01f21cfc2ad46db87ae0f7448446d981fa00542aa80128d47074c49c41bf8d460c44185907d037d1af62808509092e1af2351c08303220e6c1858311038206fc1e189910d4625f236bc30f06160c4418188ff127a24ac48e88e101ae22420d7c5130a1206bc1e346d585320182369c1470286255a365c5010a2614c4296840c8d93140428484948d7f14ec28e46bd80c20c2c181829a8d6f140407f80f90a26014c02a81ff080d1abe242828500c11a8e0be828500c212141c346a18d3e268c0a489088d3f27447bb890c82cb148c0b2469b844a05c234cd03504320d848588ee68d2b0b7c14d465b84fe215a2e3c65b0b8d1a4e25c8442829f053c1218691822e145c099468b89be115a113c52902b6089c00d467d8a7a096c334c133043e04d232bce6109c611d485846519e4e0dea323c5231df90af615e86508c8737fc2468cd48c4b149c08a46238c46257c0ca88ee8b5b16b432a422185c20882311c1970336237a30cc529022900be213802f061201ca017c02f20251306213802f09820f32307c48d017118360d381888bcb06842f1c15b0229176e1128f82844f089c08a41518a7e05422e5c1d5024116d6298851c83f3160c31f41e983f207a22d7c57f0a723fcc2f245938a7a14fc22c418b8b0a062a2a2c5270b69138e12d853d0c4113266af843b17c112b67698494893f116422b8473068d06360d28245031a146408c448b80a61abc02b40d38986034a244c293053219c2200c5370802271a243c5b70b660b0425d42778c323a9474b82770a4218ba240c57b0915119e258847109ae1452228d0a51dea0e62214c32f065a11c48024425876e0cb2211cd8703be35321f3c13b1e560f9c090440f832a27a2201c5310a7634d21e8c5310a7636ba1e7c53b1c810eae29b8422875314dc32342f38cfa0bca177c42905dd07f629e81fc86db14f42ed41578a4e055a1b5c53b06d50d4e29c8544837b15fc0de43518b0607ba155c57705550d3e298836c853b3f5c14e401780da005a191c48106450cd6036850d080a015473884e305cd07a60f48316815b02b431c4321845a416a18fcfd70751))))) (q (q (q (ReplayFast.packedGroup 6 0x10c422a41af891a06bc0e0c3d3071106be03082990ffa06ba0dfc25b0006143c187806309c618cc0e2862e835f24d40308285091a0374187830b06220c0c1048903121a399c480825b1d5a13bc36d8909089e22d204fc30b0606027c1a18285053606bc28e87df030e41ec3128952835f027c181830b06860a6c750853b06060c2c14d85010a1212544d7893510fa113c1e98e9b13ce39a44e2417d8a6a1bb2097c3b50aee16ca04fc0030a42143c187862f0a4a14a428b850106160c0c3648061050a0a6c11b861b0c3e19cc22a86e906a609944bc809f21020644097893d0c2a23fa097c0030a420c4c4e6409f92f2000c29486d70ca6000c29089cc813b09dc1fb845480970c4428980030a4a148476a830b0a121954287830f0c5e14a449a80fb01fa25844eb89df139a23542f881470eda1ec44358869013a027c378403d8c5e1872012c0412101007e298850f0a020c3c188862b08ae15b41a7821b02d1000e0418002803b08d408c400987360f92001c00307a600742428061050a002428085130a12007c4c883c70ffa266c482857507ba0f644cb898f0a6e14742d585a108de120480e8489039605fc4be401f80060f4c00e848500c20c2c1818e9b1d320a6a001c5090a26002400183c9126a007c842887d131d007e4828003003e23a2001c0250006250a012d081003a1214030828501fe03e40c8817d12fa06040294003804a264400e848500c20a1449a80ff01f603f44828f3b01ae072c0259081032205f44be8e831d36256408381370006004c4664003826e24d44c28f2b0006264c4b3808f0d9604ba012c00907360e1200ec00901fe03e42898509007a00741e48025210a263c02a810b8b3e24d2012c025007b0024474803d210206bc020403d91d200f408580fb01f21e8c07e875f0a1e142448f844100f62112085c10b120a24d406b8942821700f403089350a1e140407c80fd210a263c22a844f0f06212404382371135011640880870ee900f6004838b071e0eec07f80fb0a260c4401e8e8312fa42040c887fd120a27a478c8967132e14e40bd81cb0bce3d6c76a403d807a41fc482403d928624d400483bb12b20e2c01180d701ba0a1401e8fe10322042c28780f90a1203f448f844100f201fc3ad403d92b2265407f80f906160c444be81c1032e05ec40380450e5d002607f80fb0106002401b88e88013020c0048025920a007e4a180230182247a004c083001224d484287fd0b3e263a004c5010a12124c041867f00122414002899112fa06fc03082850c15002604189430cfe24d406b801f0012010200fc08301fe03ec01e801f11d1008e0118934803f007c2d6402381ae02dc35780b8803f03fc07c80fb00461e6c00f8732804703fc07c80fb004a008c39346a18a663ae234fc53b0df919fe041899a8c4b245c30ac93501ba12344e242f58a020c2c28483030686125417a460b81fe03e40bf81cb07120f4c02c45ad81fe03e407d88050f1e008439744ed8a4e1ab21bfc30b06060a6c1a1437d8ae63a8a05cc0d701710d564a081d512990d0e364806085eb09ac14d42ef826e072c09042af83ea407a136c19502f509a674183cc83f7147c33f41ef8ef6022444f411181fe03ec18583110a4a21540e44067800a0c441818e931e3e3a4c0f7835105de0a6400283110606019c10581110346085a088c50f0a020cfc14f845680cf3aec74983510532160c185850903ea019c088825b0b5a3d3a088c23920ea044425440679d263aec033829906a2160c753850f0a020c3c18585090c5e173c136860a80cf3a4c14c81ef000a160c18585090a62155400481fb00ce09a409981f5114109a618883030346082a0f7c00506220c0c0f7853104d2086c1a18e9300120fdc105426983de14c40fdc5830a120c2c75d80670a460014287850106220c0c14c8e930c72115c32f8615041612a411c41ef8b06143c280830b062207ec10d853f05320d4422b826904b604cc15781c90a7e3f64187831102e6160c75d810f03dd0abe18780ff01f60c44741884b02e507ee002831106063a4c105829900c2140428482f50925001607f80fd000a1ff41aa81fb068200520fdc3550a2e03fc07c800500a607ec2898311055e180c0e587fd07a63f542c1850f061e03f4843855b026e05ac00a837b06fa0dfc4d0887d12650dfe0d483b50b6d0df609089711da225ba1aacebb055e001407f80f91faa0c3c18880fd002605ac0878350855f00142c180ff0db10016002908500130a6410b400783521892002c9350d3e1adc35080ff01f23f542c1830f06220abc1aa8007212a259c820816912b204ec187830b06220c0c2778004800f1a8435b82af01fe03e47ea850f0a020c3c1888171000e1154002c44f01fe03f439b80050ed1001e2878501000e002422a80ff01fa113c39242af8b061a7c1be86b70d4203fc07c8fd5061e0c2c284831106fe05c427682af05320d4436186d308b606a432a86390c261b56014851c8da703e407e87668d8703fc07e87430efe000c432460b8b5a18e21bfc5830d3e0df4287850106fe115415744ed8a0213b21bfc69f0a5e160c1be80ff01f23f54187830b0a2614241888299215a410475c816900ce180431c860b0add0df6287851306fe42541be469f8d6e423434f46b78d4203fc07c8fd512d23a4c0e581210286) (q (ReplayFast.packedGroup 6 0xd2a17dcd6d028e33da17acbc902862f42169c13d14210b2e5e9819b15210b262478396855b1a746c442a983aa37aa14dcce5032e330213ac275033a065465f42759556065c55342698a7e3a9c85484d900b1099606080b8846f160c2bf867281a3130c16180d0844315ec265421788360dbc196420389be0cb420d81be83df16042e8400380060f6a0f4c0030441079e00181e8837f000c21441b3800611420d8c00308cd0666001819882af000c0ab41af80061b320d1c0030cb9064e00183a6830b000c1d6418180060e920b8c003219505ae00181b082d3000c0d9411f8006079a08ec0031e61042e00182d281ff000c7ef40fd800640aa07dc003059503e60018f2281db000c80c40df800640ca059c0030591027e00190268117000c154408980060ab2043c0032051019e00180ec80c3000c766405980061452025c003062d01161d783948087000c1a28467073101061da8f26804b0fe42ac40238326117413a8f64803f1864773852302960cbc2d4856b0ade14bc23d827d0c55007628b83410659001629286828007010c4a88005003a14042848003092e01841428615122e156c35e4005808600744d680030a02142424a837f02163a6a001c04312a2007c021801d126a008c00289ad1316113c2cc800301f603fc42a88f501f201642ac81cb04de2762011c00301f603fc00f88550086008a00fc043003e41f41cd8025122a007402189bf13a226b2012c0050049008e47a891512520304011401f803e10dc00e8043135a010c49a844f137e010c2cb8950803f007c02085090a26000c29283cd126a113c00182fb0675010600e80431359007e021801d135a24d4227800306760d34197401d8006007c00e8529008a012a00ec01f000614a4022851d00820072022c04501fa000c07f885b0086143c280830f0a260c44181853f0a6214dc12f81710c06021c10b908508ae082c03340878006007c294830f01fa03fc42d853f062214c40b88235022d019e044809e808b010c287850108ae0112020c51b06160c0c0c2829b0c820102022c2490006007c294830b0606011429f8ead0096019c14d81870a39019e001852905321904020801c809714042848061092619041a14045808a14dc18780fd000603fc42d8311009605c404340458006007c294830f01fa03fc42d83110492012c0b88115008614042898509060619d430189e30166027c2e18045040a082c0338181210a1a62043c003003e14a408a850f0a1214741a5808708863c32043c0ff01f6144c284838d0b3a09a4020404b8006143c284844302a5007e07e800301fe216c021850f0a020c3c1888457009605a4045801f010e24d2025c04b0a02143c021845701fa000c07f885b01f2144c1888fd50a7e086c7538ee5094207d4205858500ce3aac17a408b8a02143c22b80fd000603fc42d830f06220c0c12f8169023a007e045852106c2007a045c45b11a6231c09e88c880971404287804308ae03f400180ff10b624d4187851306220c0c1bf804b04be05a406f857b1d62143429b858b0a4a080c76a85e707a6022c08e845b118a230446582631191047649a80f901fa1fe2045c311061e05a449a8045023a021e043808d01161d4a08ec11d08b62322043c93501f203f43b480870ffd037e187830304be000c28083110cea081406f9093013e022405989e30b860112044c50f061e18b418185010cea24d4044878710ea227c43085c30a8e2722044c3030a0219d407c8089101620842e189e28113143c187862d126a03f404481ef0eca151c4e7409f926a03e407e809f0ef21e1206fc51306221804301809d8a623ae2022c93501f203f404e8044816724d407c80fd0f0e02340458762813f24d407c80fd0f0a02340458760813b24d407c80fd0165012e280850f0086115c07e800301fe216c2848311060614fc77284a100960184249908503460822025c0430a02143c22b80fd000603fc42d853f06223b941878173046e04ca021c09f000603fc07d80fd0086027442a858111ba42544a4804b01be251442d853b118a19042948525127a252c088c19d1309037e49a844f067a25341e983e3023d02760218935013e14042848493128e06fc4a6809d09aa251204ec043013e14042848493037e018414c8941050a05fc0e58355127e096c756404b8006143c28085130095010e04f80030a1e140428981af0b024254021804b9d4a197c292809d0aa1010e04f81af06220c0c06f811104ca081483d809f035e037c08884850006160484a80fb01fe215402586410a76000c49a8043089e158c76b84348097000c18783110a5205ac843830f0622000c294816b009504460018581212a143c280830f06220c0c29e825b20aa14a4088862f0c3e186c22a8069210a3ab47f0820884cb16041888303000a0a6435240df8006027c0d78581212a03fc187831101fa018414c838b0c8214a406f885b02e6012a06fc003212a143c187862f07160c2c188830309de173c4c38061050a037c132438b80c20a1449a80ff01f20c44181853d0a76081413280df12c625fc227833d0d120f4c02c890284cb24d44d1844f1f620cf206fc9351cce25a42b1834d1096037a0d7c09f0a02142424981af037f000c18585091d4a12042928654835f018414c82850a1e14040d78981136a399c4b6825b037e) (ReplayFast.packedGroup 6 0xaa408083350b123e641c044178066333c1ce82cd19750e062ad85130ae20aa401985170ac218d430b83d3068e071c1a6841714a10cd6019846d055200cc19a8deb1272194c0ea8d88866b150c15480330a2e12cc2868405099a11cc0358381066a36243538ad6855300cc154850f8d6a00cc37142a9855200cc070450980661aa2154c0330a1e15c43138543006600a428b8dc91a2a37c40538ad70ad636242cc83d3080a0aa42844599868e0d2c03585a708e60e022b8c55309ee00cc6ea410f8a2e12aa04bc4ab168d01ee0198b628093035c2a880330a2e3cec1e980490696047402e844b0122025c04c807b149637640098351026e064408781071a1915ae68a8ad71be6069c1a84569812201ee246859700f602e22afc0990121143e2878d14811f023c2adc0331995023e0478555806631b2047c5130a4600cc68a80330a2e023c0e585550269023e2898033011e156c5b183150a2e11b42558d888ab700cc2aac25b1be1154e01980291b91023e2a880330052145c06b8f3b07a6012402e8553026609240d6808f012e02642af8a488aa700cc01485190a2e15541a38dc88aa300cc5ff45158a3214522a3cd130302343228ac0a30cbe02b4110451380663772287c0330202148c31b411d8a2e04741a345098a4e148c6ee8deb1da2379208ec5190a2e0d2c1cc811d072901ae1a5806b05cd14062b685eb0ad113fe0a18f92896317dc2b444978846125c59f44238846074c0ec8d5c85c70b8c074425583d609540f640c988c2032408f42698962419c134447f8a7e0fde8508363081a0fdc1a3440d818e3cca17dc10105f5086e29a821a875b11fc1d6438f834a103203ec38f00f9010e1fc804289df096c32b4427884e23921d2c529074904be292812e87e314dc1f844018af61002274c1e50b5d0636146818c81ff14e407f44b3880a3da220dc4b30835029e29d80a689b7187c270861a874b08541e181bb0162099c1d28ebd084d134e28b83490cb60052216d0570855109e30c85291e4e052c83185710b7615cc1d2415d809605ac0ae8618850710b40a542058a62081202ac05b00aa0a0c2138f7a89973bec6d943538b0a3e5a141c2831ef903fe1a981f5055e15fc098855301fe063a261c19d1e5512fe1f183d91c45129632f8ffe892f125c5b0449b97fa07545f3449783aa2d1a244cacb032e2be2240c13b0b950b2e1658195032e2a5a213c427065911d617482db0c71104e31e84db0c710bd60418b5a85a70b4c20982f4845308a4301446789661364763446598f6321c1ec8b2084bb0c6c526813d146903e61ba8f0b08fa005206fc0df075e0ecc07e80f91d35095612e8255009511761da85251db60ad222dc3dd1e8a3f9222bc3f70691114634b8f5506ee191c0b281630062110600d827b1ec9004610a83c30021044e025816b02b6044a07dc52709fe03ec7c8443d80da122a216c579000e0e94821442b8a7e04c200fc16306ee007a20ec0b3066108161b0820485cf01541738056882704ec0a38bde8403080402d431b945a343c0a18cf285a728541698a0e847f104c23284a5063608fc363438b99f228e40a38d6e85f70e2c17d8a36871704ec09e8a6886072b9c0cb8ab8845f10b41178ed50a5a1802022c4fd0a16115201cc3eb008900de01b8fbf00710ace29d830285071074215805484cb1234373421787de0e52102c52106920d1c10b852107ed03ce1a4868b068d03c607980f10c1d07b629e81fd0cd2012a0d9d00109e5018e12d8062825314f40a7812784b604d47ff806780ce049c174814f03da012c15982b1051e046429480331be5019e03381b30a2e04a408a41b380ce0ba40a781b30ce6090433784fb0b9e0a0c31741b3824e0ba410280670c6618c410f867d02660e2c089412785d2053c0d98067024e0914025821f04c910c61f1815484cb08cc08a85170cd1049e11c81271ef106ce174814f03da012c12281b30472049c7bc816b058210c20d9c2e9029e07b402582450bae07fc2f085390472096c0938f871ef219c4753816b09f213ec26d81b31dce400c36a80330c860992218c5d703fe178429c865f0cca08e431e86d5093e049c2428e911d4e3b9c019826595a22fdc6628c6304ca2d62033c2e9029e087402582c102d205ac41a80670472096c09386810cde400c28c863c840b0a3c14c804b040a053e128814e8853090c033431186963ccc188441b89b2106c02c440d834240dc02543f789be06fa1a7c521069e3d543fa81c708e212e426f821700b10f6e23d85f887930d3477b402386ee008c7aa4025804a0c5a1e3c53707ee027a1c5c2311e9d006600c8f651e150bae29f8132853f12fc240421b8cbe15ec14f90310bf63d9a0f3d00f03ce407a007c34d001d042e7e5821b0836042a168c2eb07150b262c082c881c70b4426980e2875b142c23a821b08190e9e17e830904110b6626c840a81ff0b6407f43a5845a1594805431b88ca0c6c21e438f871e1dbc03d886c871f01fc03c8770871b09d45528ca7033632b21c5c4e901d10afe10682bf006d0dfe1bf83551b260674564437f9a3e2adc0cd8cfe86ab065c0ca8ade85630ac416d804a8687126c07f40038a7e04c40998ee70c320b84001434186623c9c2a843178ab214940b7806105690c464f081b1213d0c3e030839686170edc043430388a6))) (q (q (ReplayFast.packedGroup 6 0x60427b81291c7e3c645c341298092055404a8197011e060427b811d0a4a145c18989c30262281c5a083632142043c094825b05ca119c1d982b71cb904c60cb83130a2e073426881cb1aea2624098408f8092145c0478c850346287c1b181b48347023c0248155012a14844e18c8c811f055404a80490a42145c0d1808f069642841e981ad1386185c70e41ad87a6185c53041a3835a055404a8197009214844f48313170e38fc25984051e560d8c0fc8a7e811f112c0aa808f012a012429081a31386024c6b78249021d068e0d68155012a012428b840d0a4214940d1832506c60d7c193833f14ee28e410983411f0e043a0d1c44b02aa023c04a8517068e0f4c131807d0345098e30b8d6680fb05540cb80490a2e1034292810f04b608cc36880f3002a140c833832b1e2e00c4260807c835b055404a81970092145c20685211e3239e40d68b7d1c3a359c4e1810f14c2096c1b190a101e6419c13141ad811e055404a81971cf2012429085170c2e0f4c1a5834708960d8c0d18a39138635ba0d1c10f0492096c0498a7c812b023c0248517037214840d681b918ba04741e9851709ee039c024840d07ea068c2928521066a16fc0708155037236b45a985f101ae3cec17b884703963544217809502690cd60dc8335030236da19ac08f037201242908517035b06b41a383d30c2e368a0d6c34d06c631746d6845f1485023e0dc8bf1009206b450b836302aa065c0478517036b0d1c1e98616811f30440c0808f184506b60aa81970092148428b89c31e56041c0bd888117bd05560aa86dd009105560d680490a4a32540248525037236cc0da818109ee04741e98b8f02aa392a0dac0490a4a06d419a836314e10cd602485250a2e0d1c1e986171c4906d60dc80490a42149428b8e39192a36cc0a38099036a08ec77b800b130a42ec1a6805d03222bec1a486cf08963d4411c42798456122a131c50308ee3e8478b41f987e21484292851706963da41af8212837306e40c0804907e21484292851703f23a4c14c902d0a2a1004056849f069507e60dc80ff0092148472386531af902b628c8e930532178405681f8837306e4329833483730cd40dc85170092149429080e10a5235d46b98d7d1af617c41318e930552313c5f0827902da0e2c51c80ab0be909e6024851706c609fc1a3827909a63c4a19ac1b9009214846b7803308da06e419a84f7009214841318e46866b0cd40248521170e38fc70e81df07ba323479d8cdc866b012429085191c3a33743138af507ce09fc53542a986be1aea13fc04906c601b4269801681cf3f1407384e70695098e02485291d260d4414c821d04160bf417f82e1217d094613f903c837306e428c808903e207940e580490a5212a418a852503ae39645ce8ca30b723cec1548e3283af0d4414c823904a2096c7a7804b0c9a24b20dcc0490a5212a467781d719d906b6346804882eb33a40c08cd68253012428c851706560d1c8338443082206e2093c2ff02e503867e3904f068d023e0148c091e3210e203dc029089a334a028c2811ffd01260198029009201446e48129006637546f583c71b110146028807b0aaa156c09480330052023a024c55b00a201ec0948033005201242aa808f9b9212341c180dd1be20a146f985151bd50126024817500a201ec0198029011e03840e984231ab206046ab40e18a26148c0708033039a11b2070c129006600a42a38d0a809304a4019833501c2154c0938049035a06046ea41ad80a201ec0d681290066374c08e83d304c50126028807b006604a407081ad0aa6049c1c081811b0e01240e58e931bdd0e0601980e11ba9049e66381811991038619a80330aa6049c1e9861701c2105c36f4127866a049c2a181290066145c1a3834d070237ac2878df11be61624370438180a201ec01985190a2e04f432989390a9e072c4468422866b049c19a41ad825200cc0148c6318d606046324127870206b42a9803318da014403d8543025200cc28b846f04b604d40e581271e763322093c51704b604d40e581330cfa049c028807b0bc2138c30d833f0cb63fe400a805d009911be0198df087030f4c0d6c129006600a428b81ad0702371c1a5811d0896374c094803300a201ec66480d70ad215421c0c543006600a428b8dc9069600cc014851707020d1c22c855d1b990e060198df308e6145c1c0855d093d0e0627e84e109ae11bc10941ad825200cc6358c6f0aba31c2094c55b0252023c028807b0252154c0198519035a133408e83d30a1e0e0476844cd80a201ec01985b91ba906b62aa810100a201ec09485530b7e145c2668049035a092409a8f81074e0bfc286c2db217d1336028807b0252154c01985190703072c0ec80891b1104a60198d5f0aa6014403d803303be156c1c0851308da04a4636804909a236221c0c05100f6156c0ef85530b7e00cc28b854305ee143c35485890be2012406b82071da20f4c1a3834b1f8e3f1440a42a987a60472094c5231a2901462a9838100a20aa40198128824f053c28b8126825304a46f84051870201442b880330a2e32a424683890a1e345c1e98627014e166455a43818552150c04742a985520cd60198d5e80a30aa40198d5f00660c546c4808f0a86154c01985171be2029c12d8135123206440ca8ad70b32014436784f3006a0aec11c42a98aa6) (ReplayFast.packedGroup 6 0x2d6417b8dc488bf1604187852f0106372a22ac5810106114c1ce8dc50a5e372a229c0af061d11366c882f716910c3e28b8f41076e0c3c7cb40af8a2e3d044f08f97014202ba223c5370a76160414c83511d260f1c10e906104163c8417e84439fba42fa21cc3f509223a6a1e3c29906a23a4c0d183c6884704ec7c944218b02028a20fc38119dd105e1c0829b19e214ec66a438185360e04676853519d10e0614d8381196a14f4676440387360c521c0c2d719620e041ce8cdc87030b5c65885bf07010f861eb833d08660e221dcc39b069a0c5216bc29b0a5e33b214dc2d707c206d414d82d707c2100c1dc840d84b600cc09a813320aa0d240f881870472111c27784fb0ce5100e1c8829b07c20ee416b81b50a42096c200c34907df18a41f3c25b026608640f243e199e20ee616b829b077233b21e3c4750c72104c33a43bf87220a6c1a98cec85af33bc66b839119da0efc14d8cc106ea096c2ae8353078e0f8422784ab05ad0f8612d84ab18690f1e12d84ab19a10efe66b829b072233b46178cb30aba32bc1a984d519550d4e102835285ab160c1de427989660b5413c8964877b00cc76043b98066078a14dc29b19690ea632f857b0246048412481cb1d2e17342f6429b99da0a6c6588cef00663aec7528380874b00cc7524393832a3caa14dc39119da33bc65883750a423a9475d8cc119d20a6c73c43918106332a1a3c1971e55080e8508363068e00cc101438199ba330420c8ce886eb149475a437180663aea1afc23b02090d6e1d285731fa1042e085814a86a7096c29e803305d619f423f905502e60c1c1388281046e08e21a4c53d0c36136c2318134867f14ec1b1833e868314ec19fc349081a114c0df423789b608da16fc50b079908de30d82df0c6608dc34a42bf8922123c15980d986ea0afa00ac0d900290296052833f1c360f64700433f87c60f746fb433589ca19b2195c43708690b0e2bb83b881a70b0c06942b986ba0ae401c4327883e156205ac5250aee04bc0b780b50b6d0c3629283268573146419642478572091c18681c8864f15dc24340ad87de02b205ac2c101690c9685185590bfd0c8627c84fb08850c56019832c862342cc030826a85cb14a44f740a9815602a427d82ff01d10896112887a85b30efc0a542c78b0200e47d283f90ba20d6c02184d71f2e145c79a8076857f0dc402c42b380660cba14fc1c3218a118203bc2e700ee3dec1808f6c836315dc0208039036205ba146c3bd06e23ca213fc34d042909de0d488e484bb097418d8277028e356a13cc565064109de09d831a84c7050c2a7425182f6066c0cb8ab48427074c0ac41fd80da0afa0fcc3b508ba05bc1988ed308850796197869306590766149804a83af104423c8058820b065c08241b983ca0a3402541b580663a820d6c03110b1068e16085b1218905d61cd902282ab16141a983ef021d0516239845482630c0413c41298776414a08ec3a30c21007601983b713c2109408e83930fea0074833835d07f20fd42108058823b00cc0b8851b07220c4203dc08300f6343c2978d1680f701ec08e8d23069a158c094411d80660cbc21b811c825331242978c40823b146c03d811d1a3a0f84620411d8a3614bc69283e11891043e01989e1084a3e5c057c41108f202b61fe8058814700cc28e408f8aee1472044c2a900660d1c15980b300b23b4c1c9407b8066100c02482050c8234da024c0831a2900ce019807b0a1100ce03d8033009214a45eb403380f601242948033196101f60a185ca8067043c03e807b0092148429480330a32023c0c084f7023a0f4c31b8b391a823b440e581d903be341c0448cf8811f01ec0248521006618dc087807d00f60124294808f1a5a33e405782c70252351c6a480a30a2a07e405682851356341a057c08f021e01f403d80490a52145c6968b3919f20514246827f1466050c1c4888f1ded023e08780490a2e103403e807b0a421494294808f07520c540708d411a5a341c0a285f1091a09fc5198d4701320aa433e80a703fa02ac02c84a101d21e2425b81cb0ec21d44057817e811f01ec0248529167201f403d80490a5204c404781459a5a189c55f413181ae145c08780e70092103403e807b0a42149429480e1025217c4696848d07ba213c16c8840825301ec02485291a81023e087807b009214a428b8129086e10bc0988a3306c642841a384df1a8e023c6a4413181ae157a094c0d70a2e043c0738049081a01ec2948d2d091a165c225834906964284192835f064e3ecc7708844821f0124294802900f6348a07fc2510151023e02483f10a2e0aa413b8059067e0cac233829e80fb0124294807b00661ad203dc0490a4a00a403d8e09011e01ec014807d1ac6043c12d8e1280fb023c0cb89e900fa00a403d80ff026204a4669413180f61bea094c02900f6023c0248529028a14941aa851716e22b8c6b1817b018224640e5802704ae017424540ff811e01ec02485250a5200a40a28355062502561db9052811f01f403d80490a4a14a401485191b2e194c6b180ff0952384c70a867d1d86075a03ec029009201ec2908e0280f706e40478cc100fa05540cb808f19ae05d478c807a80fb023c024852119ba023c5e28155032e023c1898cb502aa270c0478a270706012428b836300fa4282047c1550092148404a8197011e)) (q (ReplayFast.packedGroup 6 0x160410b8017073a377200bc0830b02085c21083510a5e064400b8f2b14a5005e14c80c9084214bc2c0806d0d1e059c1fe801721360de420d8036814700ac2c080a308a61082051c0a300520874041825d08420e7428b8b5d1bbe3a943448dda84bb1084749852d0a5e072c6f6850716c908762c0821d01061124633417185ee316a094cc690cf22c5a014c581005600a42298347014500a601580a30236160413581710052020c094844f06d20cf41e983990d1e121412e843502420424083807f02ee02ea1b4c44f0b0236144f28a3d0b3e1a3a094c02b18a631bc0948c6b0832319a094c12905e500a60b880a301062fec09e8c0100523a9424d812082e3160404181711be10b4e0418c6c84d700ac051811b0b0209ac1b4836b05a60ea41dd8b5d1272125c29a86d48777113c08d85810d120cf41e98f8d072a086c24b89391bb50ea6227843b0c110dae1b58b0d17ce1a8c5fd436b889e21f41f683d3161e2fac4f48f8d032e305a1b4c26b01062c5c62981d31272319a135c581014600ac10e826b02e20b4e227887d07a63e341cc8485086a10ec6c58b650cf2379a135c58104d63c3c28f8b1117e219e460f426b8106300210ec21d0b0205c210ec08318dd05c60198f0e81b300cc32081f908e902be1e3826a805700ac026c29906d20d42015c17101b202bc015804d058e087417982d3027a1064244810685a72bcc2228af0843b2bdc1668afc82e30364057802b0b021484787858b160611140fc8afc81b32b34057c0a3009a00ac0b881950d4e39e410e80af05a60362179d05307fe086a169c1951cda0e6c8298e3e81b3046c1698c1d06d63062057c171032a39e410e86a7005207e40578e6d07363ef4164849101b102be057817d183908762c085210b16425410e8a79098607e4726421d8d2e0e6c7368c2482e316040b8821c858f14940fc421d805207e410e82c7027a132a163cc591b52158c0ce834d080639b210ecbeb058e2fb20b8c521212a05c452284c303f236d20b8c69706ee0ad41cd8bf302e236d2015c02b01062b5a0c9c1cb00ad00ae02680a303261604015808318ce1a9c629402b90fa0f4c1ca839907361244173805d005606540d1c0831b11064e2c08083077637c2026c11b009a05e62c0842105320d44749821d2132068c2ee8638809b01340bc808303262a340ca86a71cf22e14019817d1711064e5a38a85169a04f477d8317169d05e602680a302f2064c01983a91d4a3b7409e82f315e50ea60e9893915ed0bce3448aa08327103c0bccacd02f201340c980a2858f04f477d419385e6064c28b82c683273a940c942f39b5e04f477d83171b6905e6026808308f200cc09ccea51b15013604180a30b02013409c813b02f20bcc2e590bb150e162c54542f3968e42545aa41798276160476e81790a5e42541d4847682f304ec76e8423006612bc6dc4139827227f44f989ff032a162c73c8a04827304e40e98ef3049205e4179909513e90bce0bc89f6827328f484a8a44809b020c0518581077601345aa8a8f0b02065473c8b650b162e5a026c5810776150c21c81d31dba3bcc0e68139049205e401984af08860f8c07b90b5009a0a2414382f288872b542308af882f3065435989f102f110e62c084391b721a2462f44398b16362a1ddc52f0da90dae29a83a8868f160436a42c79b5a064c09e83a883270b1c6d640af982e30642228bea8147160405180af08720d1c0c9906107f200c61a8803105cd0d1e05180af0236064c2c084470ba1064e05180af0302046c10e4171833a39b2057c0a3089a064c0c0811b0b0205c4221836b0ba2418405784870776020c12e85cb149e0d1c6f1436b888605c4051844d032606042c0836b0106117c245846d16c228145c2831713862e32236c1d50c8224e4222846c8917074c49c81cd0916108c6ed83171c6d122e526831714cd117e0c0853b061e117c5b081d512722e221b5c18102360dac00e8083092e117c49c8b5c88bf3b7409e8dde8887028c298842082e3028c226818102e207bc2218083003a11e2221c0a3089a064c0b881ef0b02110c245818108bd122e1b5848a82e3113405185810a2e14ec0b8848b8106362a243c3f909f6169a23ccd87168e0bdc6c2444d889a108223bca3d1b0e108c5a3445f94862d4c2118db6858f0bdc6db40b38b023e9424883f920c20b1c059834488ab29045a684231b55113605185310a76391409e8dbd21762c1a10bc3b7042e043a221c3b71f2e0e5c29080610659028e2c080a308aa1604221844d08be11dc29a84491c0911de2c084491c01117e226845f0a6a366457286a71c09117e6ca8ae10d4e3802226c52f0a5a383a221c455023616fc2218083089a117c23b84750a81036606c831488ef145c2c0852f1b960f1c10b826a88eb160414c8351053e129c160907108df184c11c426b84d60b24196849106e6016222fc44d0106145c2c08e130a5e07e42248dc4889b1154709852f08de365a221c5bf08aa046c226821d85320d44749821d04160bf417f8442889b117c226846f83aa09b420c8adc88bf14bc22f4461876a1a5a22fcae516e6103c6cc44558b02117c22a80af0106371c29a8dca88ab117c22a8581061e020c6c08b591b8e3b74296813d1b89117e22a858108be02bc709852f0106360420c8dc488bf1604187845f0106) (ReplayFast.packedGroup 6 0xcc2c18f0f1c61037601984af01ba005c0718da314c2120471540e39eaa0ddc34b80331c6214bc1ba850108f6079206ec0170106375206cc0171b4500de00b8037070101866fe8ea51bf1013e7528e00806f013c00b803700c20994019808309e203c406e813d1f2a0e7449c8109020e0984167820f01b2158c227887d069a165c1ea83e5086e08fc159890681bb2e147528b88817f00cc7588c24817300cc17c407b8066301c7528c0a80c3005c027803700c201ec05c813d091a00cc083893903220e7406e86a7070e05dc1cd80bb017e00ec54640dd96923ac45a840d9859e123458a838902ee02f420480e2817301ec059c13d091a04241c481071272048c07882a503ba07442e282610a9a153c33d846b063901ee041803316d62d747588b85171214ec0128ebb170611145a64061809e005c01b85b901061234078806101720374150807b027a24e47ca8edd03b6073c125828b0d8a19642a5407b809e00cc03d8ea51d62381203dc04f0066046c7008ddb1c8214ec19f8ebb01ce0bec0b680f680c316e40198061027a3b741ce80b31d623152030c03318ea3ac4645403780c201ec17a8b77027a0e745a580370b960dd45bd853516fd01ee01980d900f615ec7528e1f127211240e98da481b31a2417b8c7e80c300cc0308b6916ee3ac409e8b7b0b960e745a540618066018403d8eb11d4a37f203dce1b073a01ea057c03318e63ac46414061806616fc17b80f5015e020c6e783630682387a027c017009e03640308083006612bc087844f0ac639a42cb834d16c210dc159410f891a00cc2578e65163903660308033095e2dec5bf852f1d6a3aec5bc84451695032e0198baf1d4a2eca030c265006612bc0308e2d0a5e3ad475d80d880c300cc3448061190d013e01984af009e005c0878083019604ec5b882050a622d8475d85cb168d032e065820513fe12340e081c6819728045ac80090d2d013e00b810f010600cc257804f0002108c70682050a62027475d8de30cf211da027c033095e020c08d8125040a14c404e8ebb0196125c79d804f07a60f7433c81c714dd049601984af0b723832087c083021e2d6c1028b68821f020c0878423006612bc6fd82051ba5043e0418033095e043c1028a5518e637e41bb80d703be1a1c7c9410f9496370c6328dd3038e035c0ef86f881b3036471140f782361154645820703a6035c3fb40f588460bdc52e40d98cf23682065c12918a502ce0b88c58815f37e417b8df6809f314c0278d86815b197c2bd8221014718e425a865481371494194407b9b421a8c70d40618a5e0f8c0ef8e77067a03d4124844b0bde026c310403796ee2de41668b4a805f147c2da40258a760dd200bc0250b0200dc10b8017004a00dc0178581019500c60308424805f00746694025802e32c401880370166005c2c0811b004a00bc01981f9071a01ec55890951d4a2aa420c8aac80f716043538e7900f6162c7528cde80f733ac84a8cda805f046c0188037016600940174037802e0e42018c031002e2aba018c017023600c40bc802e8063103c593402f802e3302015c53b0c8100a66928ea51a4100962c08421099e036401980a1015e150200bc0830062009400b802f0056142c2c0807b021e30ec22789e5145a00a419e402f805e009401880830146005c01980ad006e07e46a0803320a63a941cd8bd91582184469e40ad8b02005c0188083005e01ec01981d50b96399c73c8125027e05041428289050e092411c823b015a07e431182cb01ee238c54d8abb0a9621f42f8871907be171a07bc26f1ce6310c21b8563069a0aca056c167156900de68980371a2d00be01280310106028c19980170236160436a802f06a2133c0c8854101b22ad45e68c3b10fa0f4c859839b1cd900de17985351d4a197c82983ff0b423e22018c0250106005c08d8581006e02b401584fb1a46060483083f90166121c6898031063603262e58cfc815b020c00b80ad01663452056c083002e342c0568d2120a60ffc1da821b1a4902b600b80831a16046c2df803303f219042a080d919fe0dfc73c4037802e16042a180370a621742012c017167202b401280830191032e18786d48193005c2c086d5061e30ec227868501ed02b60128581010602b41878420815b005c68584210a76345a012c025002e2ce2012c025010602b400b80c90196061455e80331d4a2b020c2c0c90196074c00b826f01ee00cc18b8d391d4a34f207bcd13074a345a065c3e30b920ce2064c0170b0201ea056c11b02f200ba051c581002e150c03dc07b0da9009608d81790106028c01280c8805f005c6834025802e00945998b2d16562a0c0c08b3703aa172c0a1826f13f6032c59a4025802e06040568249005e074c0128d31157a344c109826f1462032c69c4025802e03dc14280330472190411d853b158214ec0e9801704de34f40128167979a430c739402f8236060410380170b022acc6808d05179633f40ef8f9309fe030401c81371456080c1b180cb1e26145c1968d030bfa00bc2f887c48193005c69140ad9de639dc68240a3823605e400b8083014616040c0852d1dc6342a051c0170236160405185311dc633f424b82511d723442051c5430b0200de685807b1dc500ae2c0802b072a0e64248818480570ff40568185059100a61e9868e802f00ac01480a30106)))) (q (q (ReplayFast.packedGroup 6 0x31146578d13024e166c6954127824a055468941259a2a04940b8812702ce21f2093c171083e04c40bb84f1024d05de0f9836d1d26352a0b8c38302aa049c0198131015e0edc2c29055078e00cc098858520aa352a0aac131058e0552092cc2f024a13c461f4125806604c42c28c4920aa04920aac155024a07cc358416787ae0f8c5984131826205c40988167010600cc65484f11a1a345c00b858120aa33ca0b8c0831a25059e04181311a3105660418d188263350406e81311a59052e2f8867682830f8c43e4131824a050429e825b0262148432084008283049409885210a6619046a541318262049209fc52f0a420ddc34b85010c52079209cc1d504dd04c66a3853d04b600cc36a867d026604d432083490aee072c6a28d371a120a0469f8ed102e60f4c1f1826f167a2b0c2f9909e82530ed40b782ab092a104419841279a5a049667c80171a91043e02e81928213050c1ab83390242171413141078b060c7a032c3ab00c901c629483f70a360d8c785814b0972055c1e583cd1e4a0fcc03882e6806b01b40dd8267041a00d41e28eea811b07ac046842a81ef069c03681b281eb126419a834a81c70c8c055402f8aee00ba06cc3eb06ca3f2a06ac66905d6049c7c040cb86ba0b62064c6550c7502fe08b869b0231001e2bc81a90506001c2a2822d1f9102f64f489dd1db902ee08b85db023102e629d824c816b14fc1f440b380660d02057c311065902a61da830c813b0ed405a408d843e04c2044c53b01110156019805480ff00cc22b407b83e206e203cc4fb0759019629f827880c30ed416140578a7e09a2029c53b0551013e0198e90809b12dc067403f875e0ae201bc101006d00a61f98f328013002400b80371a59002601f8037009e013401f8037002e00a41c08083006600dc0048b2d1d6216e468940298702020c24680290dce166c596402980662cbc7f28028809b00fc01b804d009f020c61d8c2f0066013c0048c3c809f30bc278803318923a94622404d810600fc0198037002e01341c08d171d4a344c27886171a160f4c05c853b014e33f475a85a703aa0944688404d807e005c1c08033006e166c691800980121fd201fc03700a600fc01b8017009a27ec0418a2d070228642cd85b9145e0244518404d809a050c0198037002e013c2e9805700c22cec75883810b72350a030c03307920d0202bc033165e00a42dc8380807f00dc01f8053941e00dc0418bcd00662edc5d0859b17b22f3c75280b902b22f540ea8bca807f00fc01b8a32807f00dc01f804f010630ea027c143006600dc04185d31a2e342c75280b90192344a01fc03f009b00dc623403f8132050c2a1811b02da005c1c0848d02b23bdc00581cb069a01740298057062a02a4233876a801702640054037802e0e0401b803f009a018404e839d009d00de00b8381009a00fc03080830066027401b804f00ca01e42cd813901c501962468e65006630a47528c22809f123473280830066166c6ed8ea51bbd0136026803f00c200dc00b804f070204f42468065021208ec7ca824904720a1405d80bd00fe02342cb4065891a00cc059807b017e3a9406a8bee809f018404e80170702020c019848d00ca02bc1f2838907360f4c19884370b2e112c0278eb1079e0d2a027c033009e3812057cdc51d62376a032c48d010600cc1f2838907360f4c6ee8331086e165c2258e0306960f442e5803302760f9473c839b032e1fd4536802514cd00fe01f8061013a0e740578c750172323a01fc061013a00dc00b8065015e0e0409e803f091a032c0598109024208f406a81071f2a083c167824f03c21ae436040cb974a106406540af810600cc63380dd191e3a94645406580c2027401b801700ca0b4c63c8381091a02bc06ac13d07120f4c0838939039605dc4cc805a815f00cc24683e5071202cc1cd83d31d1e0cc41d0834a812300cc75840658106319c619848d00660f941c4839b07a60cc421b8435089631d40328c8e80c301841ce80f480c303d409e8037002e03dc03080af01b20e0403cc44f027a24e4189887d0212072c0bb83d300b6035405b8079012102be0198c570b9616f2030c01701ea04f407b809d023602bc0878125000205b409e8099000200cc09486a70b96270c0308eb11dee2ba413f8e22825300cc6c78da51d62009429d8da11b3e038415485f101561db2092c0f5027a043c09e8033002e24e41898109039608ec7ca824904720a540928a3f14aa172c7588a5e824b00cc01b8017087a0494353830315b6009457641259b1e0cfc6d2410f810600cc00b8d831b863ac42e58dd2815f04f405785cb18ad03de0198be90b96303c7528c1281eb027400b8e1c81cf19142d140dd87ae3ddc1dc8338813b037400b809d01ce03dc1c080330b063c3c07a852d1d7503de04e80330b063c3c07b82051c2503de01985831e1e020c2da8dca81cf00cc04e85831e1e037461c80f701ce020c0198c630a623aea07ac48d1cca166c0418dec813b037400b809d01ea043c2cd8380821f027406e8017070203de246838907ae00cc2578c9a81eb027406e80170702020c019848d1cca12bc6f5409d81ba005c04e8381040a00cc6cb83e5095e0e6c34b8e0d0902296204ec0830066068c2578dc91bd602742228de481e3020c5ff40e7840a31e2071c08309aa361a06ec01701ba) (q (ReplayFast.packedGroup 6 0x3b3c1d3850d041100be02a8079005e00e416b8e110b7237fa02ac02f00f2015c01c80550066040a03cc02f0072015c29e8079081a366c7088dff18fa0cdc66a407980ae00bc01c807900ab366c6e68e1109a2015203cc53d0819015e01780391c2d015618b8e0a805f14fc02a802f04b60a4475682eb026e015c03d84ea80ab14fc01c802f04b63ab403c80551f02120c17482f080f3096c1758ead077a14fc0f88187047209c41788241017100be01780391cb6059c71a402f80720274017853f077a096c14885851d5a015e7c083a7093a42fa017c02f00ae01e46e081471bd901e629f808b013e072c1e98ccd1e7631ba02bc0d90a7e1484796836106a6015c07980790961027604e853f077a096c2c2819e813b00e46fa812b016e02741a98e5b025f134472a412b86a605bc6e04039809e00e2093c617083d00e601c81271b9204ac0978df0828f13446f3412f8066096c108818507023ab40cb81cb1ba2378c22d817e825704ac01981e31b1104ae16a8d8a824f049c0958c79070237ec19b8e0c825704bc1b88d96824f049c29f835319420efc71883371cad049e29f8371077e36dc2dc8da2807300e42998420807300e409581271b9104ae1ba853d00ae384a01cc581025600e4210812f8a7a384a095c52b1d820d62083c58108420a642298e9306a2091c095823880c304bc1938060820b0f641c484330e0903fe14682b508ba0ed403086510c923b7a07ac3571c35035e25f887d190103566fa806516150236382808c81a70ccc6478a2108ca3d82066c3e31ec102363428e2c80cb161401840638b0a071202ac53f01aa3ab2018c0331f2e0edc0188396807314fc0198581007206bc1fa807f03ae1072024c055009215d41de80628093023402480831bc901260318055011a041c0418d8900aa018c03280490066415412d80ff05d608e409b835e809302340244065811a01940418de680cb018c0468055020e020c6c58063016a018c03280cc80df01bc279408d80c60d4c0318205006611fc02a810701a614fc0f7829b011a12840e580d701ea07346de40f5840a38ec5398c971842051c30b83d307923f2a06bc1cb1b4a05ec0cb8e2681a7018c0328353019b04c46a140a1826234aa031c06303e63a4c02a404d81a60334026863c80c7015403180330142084470940a180c6365c019806301ea0154050853d04b6415407f8133047204dc11d81051c110286709806380aa00cc75480830066015406b80630422362c163819280c7035c07a8063014236dc6d184d518b90286041803300aa160432090550b2636bc6c58db918be36d42f882170142113c0e18acf0bfa0674438406381ae020c01980550a6619040c980631b11064e6dc8da509aa317a06bc0830066015406b821103620e040c98ca10b3638c20d8c083058e37c206bc083006603d402a81b103660e0406b81930a7a096c82a813301fe04dc11c823b020a379206bc03301ae14f412d9055026604dc27580ff8a7a096c09a8133051e08dc140825481af03fc0cb8179089e166c70f80d71c5906ce041803300aa160482a81b31bda377c6378de710fa065c1e98175072906ce650844f10fa158c1e9834d1d320acc242832a8363020c01980f500aa14cc32081b11bca05cc6f841b180c6395c1f08e30832737b463784d51bad018e12d8533006605c41f381e500c6136c0a24179990e13c464e40ff9c9a389c26a8c9681eb015407a803302623aa469040f580aa02bc2ae8d46809f14e402740d786760d34201902280c30184114812e819f14e4002405580aa020c6f940c38262344a02ac0cf00aa01941a98205016e00cc23f853f01ea03fc062841f1c6a12346168ca51cb62a0404c878b0f1217041c440898262351202ac53f00520fe406180551f9602242398f5c819f020c06b8dcd0106033c06b8179200e096c6fa4179810637646f784d518e1035e06b836d1c2e033c06b829d02f20db471a84f11cb5035e06b8e1482f333c429e829a81af033c06b81790a72401c14d825b0b3632920bcc0cf01ae043e20f810f0b36327a087c4d51945035e0198d2f1b4e30546448cd7089e0cec43e8e35069a0f4c12d9055062a009c803858707862bba067c0cf06da3972067c17901ae033c0874173832e0612087c0831b1a37346018c71199e21f41e9802715b23e346f48197030a37d2013c195018209b40878026819f0b1c0bc80d7019e366c7058197030a385a067c179019e0edc0198425042e146c0b9834d032505ce33e825b069204cc140856703da07f40b941938ac63292067c2c7038605e406b81931b7e033c29e825b1232065c0ca8afe819f116472a8b0b194a30b40cb844f0ac603043dc834d019e0ecc18a419399e209d466181858a7a16520bcc1ff0a72401c1ff857d00b63f8c171409b8782026a0bbca7b13ca390a094c525025105c6285862906e612c20b7c585077904c6098804882cf16e420f415580660cfa098c5bf024a04c46a4820519f2002469941318b7e04941a98d46824f16041de405587f2010c00e8054824b02bc69140d7815e349a05bc53f085a08b47af404380660d8c1fb8f35007e010a02bc1b102de015c02040438a36010a057c083026204946898033188a32bc0938b3701ae02bc1328d2a815f2f54057839b076e2af406080b7050a128c7364127824a) (ReplayFast.packedGroup 6 0x13cc115804b052618340fb84c700ea141477540c99be6003c08d85290192069c1728591201a063406b80f301e9031e063840680d301a40818e5c80d3003c06f85290236041477380bf05fe0a041398e5d04723a8430e8ffd00d23a6a082c00f01da068406f818d0b0a090c021804b071e3f7430e8e5c81f31afc72e40f582ba0a4c279860d03ee12f2079c50b06de0792022c045028a06fa06bc2450a5227bc0d38f57045613ca007c00f1b7d035611a823305d9003e06b80dd001e00cc06a40dd8066020c1b38dea81af035c29483671cb10366019836681af003c29480d4808740d4858403f8a5200fc1b180431e6a079407c847d044e01ca06ac17d1cb9003e041800f1be5033e03684f28197406c58440a98486057a049c5230486058408b400f9b7e14a404980cf0196003c1fb83631e6a14dc0f283210c8a11c42058344801f024c294800f06c2054c0f284711dc9003e61580cf06b6024c2948e5d1c8e14ec28e8a7f1946050c2c380991dba2e7400784b2812738546df80d51856015c72e8e590a6a024c0548a7e812714a4651844f0ac6024c1a68249065e0f6c0f240a98a52114406b88e502be06dc054811281af091412180a9015d03560678dbe81a738d43568e2e819f032402b85291cba1ab472c40c99c662c2467786271ca502ee29480bb05760322066c3211e4a0cc2064d01120260cc205cc5270171030e11182b08173012c0b485e2816f148c25740b58d5a11a4722406f82d601bc02540af809605ac2f140a98a6a09643358ffe814f2c1c75280571601004e0b1864702ca400c0098f2f04f61442052c1630c8e05941bb86971eaa06b422040a3803e04fa04fc0bd172a3a945cd409d9b2e368c6de8ea501ba36da04bcce91d4a33b2009c11520063cbc00940918a36060c3238ffe811f37c47528dea811b368c80d8acc8117199c038408786ce395a03dc583052e198c03840798a6a1292038c0a30c7d01962c0830a80c713e42488661056d018609181210492072c17640599d423972006c13b001900a6053853b00a600a402c40578a520d9a00cc16306ee006202ac39b010d01462978170809f010c03840498a3608da018c2170061008e0248022807300e46918d49026202446a04041830201041da80a91e860c940308309097500e66a38d49074a02ba011c04f004600e41a981250072008c2ae8d48809f008c01c804f0106030a027c55d02b100e60118d46805f0dd406440238106013c011802f00722d6c5b2805500a22d8202ac4f1164900e60278023005e00e402a80b50aba376202ac04f004600bc20f82651ba60504632404f805e008c01c8df30a7a0d1a01ccdf1004700bc02a80390a72008c027825b090604d436a85d71ffd00e602a8023005e00e402b853d04b619f4241813504120ba47ff40579736018c02b80b51c61015e0318b9b00ae018e29e825b0cfa04d40998209026e0b6c275405780ae023c04b8ca480af008c1998581006203fc0e1802303560ccc22c8057193a317c64b814b191d015e22785630d0a36e47208b03032a42ec2a4887080730154011802f0072015c20f80b7011a113c0bc4057805e0154011803900ae2e7c65281411cb50156017806300aa019403c855d019e01ec04580d516ad022e2ae80cf013a02d4045844f1c422794532409d8aba369c1ec887d18c101e60318055019e01e472e408b9902286c4e18c7e80f314e42bd8ee300f1019629c857d0da9013e0278e5c80ab018c017809f00ca022c052805501722c8c22780cd013a0f8450240cd96ee279450140b98a7a0dd406c844f013a281406e8a02814b2d445a583d7024d022e0328055011602940668c8907c2327a052c53d06ea107c132817301ad022e20f82650116113c62b40658172034c02a853d014a019406a40d996322c6c4e189f881ab2e2c50589c31725034e0528b56817302e402a853d014a019406680d31926322c4e18a1c81a7134464c40cd889e1a140bb40b9814a31840a08dba814b14f4210409f80c600bc04f80a5016f2e5c1f08b7e814b064c05a80b7014a1a8471a40a5816a029205bc0b51c5a387c0668a62816b099420f40a59c5a1344713409f80c6027c50482c716aa2e444e18b890a6614843208b9e813f027c18b85330a421904047409f858e01e204bc87d07a61562047ce5b025e370203cce451ca236f44e18a7c80cb1494047406380c614f412d8039036a07ec1b8852102e20f9c1a44063805e018c0278065009e177c540809f13ca3922031c02f00f214cc1b88063173e14cc1b881051c6901e60178079012d027e22780d2813b0ccc19e89e50149025e19980d3089e21f42b1808d014a0d5c504408b8d0a1c1419d80f514bd01e602b83171502035472481111ca900e629e81b506e21032017c02f00722d645b98b750a7a0dd41b88b6d02e62d2202bc2c7020d01462ae8b66807300bc01c8b67005e00e41a98b9e807300e4028853f077a096c2ba8583012e2d7a028cb6500730d4c29f837517220d4c05a82d516a900be03c802f0072015c6e6805100f74254290825b0a7204d42eb83ef1cc1014612d8539006604d409990550bae0144730406583ea15fc0c78293055e06f429c8065025207247f984e907f60a8a03cc02f00ae0ef412d8ead05d6175c2ec8e6104323da202bc0391cb9015612d867d0522))) (q (q (ReplayFast.packedGroup 6 0x372016c1bb0162046c1338f57045609142794013800e02dc00784ed0022011c6144011801e0b1c00880131b790046009802f005a001c00785750a4e0042017c02f002600b2017c00f0026149c1be8e1314fa32842e980b480230044026802b052a199c31f86391da6124c19084d9066216c42d2811505de17a2015c527015202e40b4828f048a192c1624013800e003c2938025013a001c00785270d5a009400980571c19004e003800f0a4e1ab42ba8f110026015c03b40138aea3c4429380a9051a004c1228043046608d405c8663214e187476980fc802723940278168801f001c007858100560a64210802f029a01c400980451fee42ca022c581005e108414c804900e2004c75790390d0241a2015c045005636f2028c0831be101160158051007f00cc043402d80ae395a015c02d034600b45f88007001e1604788802d00ca00ac01f80510a52018c6db8d97017601146d680651b6606ac2f88cc1159a3174060844f0fd900ae00780070b023c44016802b055a290c6d6906f1b1100ae00780070b023c440168529005601e46cb40698a5201a203cca431b5a174c62e402d805a03c406c800f000e01e4028802d00f6020c6e3407b800e003c02885811e2200b471f858d1bd501e6019802a805b003c003805100ca00b461181d5183e09bc54c402d80a2015c007800700f214a42c080971c9603040cd8055005901e60038065160101de71f8c9b0ba629da028c03300a1011e0238df080a3001c02885bf0106023a034c8e51dce02fc1838f6e80a3003c003852902fa046c0288069047630a46de80650a5202f45838b9b19da10fc7398437057d014600380b7001e14a40be81811c26003c294817d014a29f2007c007001e160c017829900e2014402480770cea193c2094077800e003c037c01306e10126024837080db160c14c802f00e201448258529019a3aec00980490ce901461748e928093160c14c802f00e21774749402f834a42f2009c2990b0606341a88e9300e201ec214846e801f004c6de8013001e368c6c48cc1076236ca007c007001e02dc009852300a207941b085230139004e007802f0092148c0548647032227a45cd81630a46004a024c00f009200ba009c0eb0025012600380b70146148c024402f801e00bc00380b70a46021a017c00f000e02dc291802f0093020c0038367011d00be0498523000e03cc1028051009200bc119825902d60462017c02f051e036a017c52f02ba0a54331862109ea42e40174049800e0334063807700ae027a023ca7d0baa3912007c033001e01246de400f801e0124718400f801e012408d8079008e02a408c811700de01b40b54079800e003c024811b008e01a60548119022e01a4037cf6f044a0bf412f8238808f003c08d804680d305ac0db82950115011e08c8117017e06441398046809301246d18049000e3a940344049800e003c752804f00de01240548119032205ac048404980de001c0078ea50236290c03c8119022e02fc0db808304a60a0411c80490a3a14ec03ec09d1b1101be003800f1d4a013c03780a9023206440b5807d020a020c56b86eb1bc901be007811b023202fc0c88253008f011c11c404f852a096411c400f800e0914121800f00de02bc0278e31000e0914121800f00de02bc14a808b009e01b66768e570b722e6c30b806d07a63dd4738408b8af6022a048cacd1b6e36cc6d683a3204501be0488e3100de02460078243048a001c027804b02b6178c797860680fb01f473c8c2280fb01f45718e0d0272382203ec07d07c233a43138e4a80fb2bec05389b115ad01be5838ced0c4e3942027c29504b2198c7ff851b1e95003e0078243048a001c03e80ad17e1003e007804f1b4601a61b38e2a809f003c027806900de33046db8db31b5a0f942f889b10736098c79f8d8880df090c1228007017a0d9c0488ce91cae38fc5ca89b107ca0c140378deb07360924331804306620bc430e83210089003e0278243048a001c758800f1c26029672285d3194101a602780691822013c03480a5015a2a4c5f68627177102b61b38c22814b090c122800700fb003c6144069800e01a475880791b4638ac03e8e1c80d3090c122800700d2003c052807980f236cc5668627198102967158e1d021237ea03cc0790122066c3138e7919d1024671c807d1c9501e657a807d160101a67188dbd19da2c1c08e8e50809f290c027836714ed013e1218245000e29f4007c0ad046201e2003c00f009e06a42bc800703163f8407785270486030c7e74007801e013c07d80071c6630ac21d80ca800f003c02785270af206a46f98e5d084e09dc84a86ad07820af4003404f81060324034804f1be6003c2f280a9031a012c14980d720723f7408f80df014a03d472e404f80d202a4007804f034e0f2c0c680af052613cc30681e905d2024472e404f80d237cc02780a501d2003c02780cd0236040a082c3630fea3cd40f284b905bd040e2f28e5d1d420cfc1058463008a0a4c17080f58c3a010c11c40e9801e033405485e51cba0cfc022818d00960a4c12c818f0472146c021861e809f02a4007818d023e003c02780cd1cba011475080c700b60b8c07482dd05a2063c28d862080d301a4064c5291be501a606480691be5035e0c6818b029a06840ec406980d2003a03ac033031a069c2c8900d13de) (ReplayFast.packedGroup 6 0xccc00780111d763972009c00300460a9c0a7818d00960a4c12b81f1025a08e40868188801f000c0198ea10026007c00780228027150c0068003000e00bc0048e5909e238cc2c28018801b000c019800d19da33bc0f18001000e0022006c003006633b466e852f0aad000e0068023001e32840068013002a00b41a68023000604dc0198151001e30a477b8a7c802b0034011800f1c26004c0068023001e053c0cc8563069a0acc7b289eb1c8a113c4f28a7c80270034011800f00a100460098540801b0034000400f807a096c01a400d801e00340038033026234140108d08801f003401b8dbe800300046ba8d7b074a35f2000c00f1ac600041028030800335bc0088a39001e358c00f8d51000233e46bd8d7d17c2270c2ea8d73004a357a008c00f1ac6020c6af81551af5003e0418d5f196a13c46b3801f1aa235ec6be8581212a35bc62784310ba621f45a08a3907a60b1c34783951ae600540ba4001806235f40008d63001e1a7c6bd400f989e32d46be8be10002358c294800f1ace00742c08040801f35cc5f085bf091a003c1028d6f1af617c419f80530a7600a451c80ab01c23b4c008400f9fca2d02000ccb5000213c46b34001800228e40078d7d17c20ccc2df858100ca03fc020cac5002a015473640018a5235f400f8001196a2f842788d7b1ace190403282c70a5e2b146b780690182279411d842f0109007e65a801f0063020c6af401f8086358c5f08031008228e400f8d67091a313c04c838907ca35ec1e9839b0a763d0c1b8838b02da0314071876a808300cc0208043803e359c2cd8c4e8083358c19f8d7a8063010456280310086055c6b940439abe132435540418062357c00f8d67034e03ec0198075031a079c6b980f71aea0e7c0a48b408063007c0ab806d1af9007e6be803119f2007c2c4806f1af500c66be8031003e1624080858506e20a641a8829f048e0b0483882390c2635ea018c585010600c46af401f9ae6020c1638d5e802b2b146b98191002a066c67c80ed1aa1003e294801f001d00f60a7853d04b61a4411c80330686046201ac6050a7a13bc0338134805b042c011402180263a4200acd73033a2b12005c01306e1001618c800b000a36fa005c00b006a161400a400b98560d840168043027600f402082151c662c2465180990016397402f8b9d00523cb404d83d3086e0e14010808080870d3c53f403d9cba0d8401685211ca6130c584803d084a38ca01ec03d000e00e429d8007070600ec729829b007f04f41f283130b1e2754059403d800e0e0c79683d30c2e0b5a01dc0071a6600dc72340138a7214d400980071af5004e01d85351a8e14d4009403b8a7214d46bd4019806e00562248e46801b020c002c02d003200f400a8005001a0d3c101853b0a6e00dc5cf8e5b05ee3922006c205000a00fc0c88197001a0f0c26280d10075003601b8b930d4638f2002c033000a0d8c0738f34800b00dc01f8197000a39642e5813b14fd001601b853709661014002834d00d601740068a74807f00dc7958a7e807b00b400c803f007a010c01b8b67081e2b6201fc019005a00f4021803f032a00dc3538e791bc210546f7403f807a00fc021c045032a010c1b1853707e201fc7b44045806e2c22021c0371cf2396201fc03715b100f601e803707262c2201ec03714fd00d60038088805f001c0988d40805b001c01c401b806a001c69140198106009c00d8007003200e4016802f058e00dc33c8e0a805f001c01c8037005e0b1c33c8ce71c9e10c464c402f83a6001c01c857d006600c4136817d160d00b60038039006e2e7200dc01b004f001c00a80388037001c00c8039006e00cc013802d1bfe001c01c8037005e006c2dc8e10804f00cc0038039006e009c66b8b8113d2065c6448e290862034a013c03310ba001c01c80371652166c591401b800e00e401b8b748033006400a803300360b1c013803d006e382c2228e10807b00dc04a843f07fe0d5401e402780360b1c01b8033007e010c01b8027193e111464c4027806e00cc2b1887d069a0f4c2128045032a009c73c8c26808b00dc582844515fd010e0be8095087e0ffc25684dd00b6072c1368b0a807f00dc677403d895a05ec26e81cb00b5006e00d8035806e3852017c0371c2e1ab4705819707ca3cac189839b14b61a5c703402d800e105a00dc01b0056001c01b810e8037006c015c0371c65006e00380370036166c651401b99e214d414d4019800e04946a48033000e002475284af1a69005601b8df2802700dc72e401181321e22007c16302ca0ddc00c827d04f615bc2b6822f0035001e00781570022001c06e81a2800f001c007852702fa00440284007801e0044003801300860142009c00f00260044003811b002a00ac02885270152099c12280b90aea198c01a820701ca0352015c0110026003c00380510a4e02a42ba804d00560a5412c86630c7e18e4324849309f6135c01e4015801e149c05480070aea005413380b10376091409b80b9019e0a5433380e500c1005600780070a4e0df42ba804d00560c0414a86670c7e18e4324849309fa13ec26e84d906f6005410080728027001c0078575002600b47888dbc8027003c00980070aea00b4788803e805b003c016802e808715d4788402f802200bc00780071b7a0ab4293869f011a01f2017c0110026)) (q (ReplayFast.packedGroup 2 0x600980008007004c001801f000a0034004859b0076081400d400980160024003802b0141002e001803300160162004c007002e000c2c280051cba42547234005801a004c00180330002001c007800900223a840178e1501f200142bc8e33007e394a008c0130002001c0048e5c801f004c2a180030066) (ReplayFast.packedGroup 0 0x6001400080371945001601c80070001000e0018083004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27398 : (runProg 6 (evenMask 217) (s27398,get4 s27398 0) p27398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h41 h50 h57 h73 h89 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u41 Z2901 41) 49) 57)
  have u59 := (R u57 (R u49 (R u41 Z2907 41) 49) 57)
  have u61 := (R u57 (R u49 (R u41 Z2910 41) 49) 57)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27398 := ⟨⟨⟨⟨⟨⟨Z141,Z5203,Z141,Z141⟩,⟨Z1194,Z6739,Z1194,Z1194⟩,⟨Z2020,(R (R Z7255 u59 59) u74 74),Z2020,Z2020⟩,⟨Z2890,Z7783,Z2890,Z2890⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5560,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1457 96),(R (R Z6883 u59 59) u61 61),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R Z7372 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z883,Z6118,Z883,Z883⟩,⟨(R u96 Z1645 96),(R (R Z7031 u58 58) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z7506,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3859⟩,⟨⟨Z1070,Z6462,Z1070,Z1070⟩,⟨Z1870,(R Z7151 u61 61),Z1870,Z1870⟩,⟨(R u113 Z2724 113),Z7643,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z5030⟩⟩,⟨⟨⟨Z262,Z5257,Z262,Z262⟩,⟨(R u96 Z1235 96),(R (R Z6777 u59 59) u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R (R Z7285 u59 59) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u121 121),(R Z7807 u61 61),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z586,Z5697,Z586,Z586⟩,⟨(R u32 Z1522 32),(R Z6926 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R (R (R (R Z7395 u58 58) u59 59) u75 75) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6198 u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7066 u59 59) u75 75),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2551 113),Z7535,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3885⟩,⟨⟨Z1122,Z6582,Z1122,Z1122⟩,⟨Z1931,(R (R Z7174 u74 74) u75 75),Z1931,Z1931⟩,⟨Z2772,Z7663,Z2772,Z2772⟩,Z5067⟩⟩,⟨⟨⟨Z308,Z5288,Z308,Z308⟩,⟨(R (R Z1330 u25 25) u58 58),Z6823,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7314 u75 75),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3158,(R Z7838 u59 59),Z3158,Z3158⟩⟩,⟨⟨Z676,Z5958,Z676,Z676⟩,⟨(R u96 Z1560 96),(R Z6957 u59 59),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7431 u58 58) u77 77) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3577⟩,⟨⟨Z998,(R Z6302 u77 77),Z998,Z998⟩,⟨Z1797,(R (R Z7104 u58 58) u122 122),Z1797,Z1797⟩,⟨Z2626,(R (R Z7561 u58 58) u122 122),Z2626,Z2626⟩,Z4854⟩,⟨⟨Z1143,(R Z6623 u59 59),Z1143,Z1143⟩,⟨Z1967,(R (R Z7196 u74 74) u77 77),Z1967,Z1967⟩,⟨Z2795,(R (R Z7687 u59 59) u61 61),Z2795,Z2795⟩,Z5107⟩⟩,⟨⟨⟨Z359,Z5357,Z359,Z359⟩,⟨(R u32 Z1414 32),(R (R Z6860 u58 58) u122 122),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R (R Z7342 u61 61) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3249⟩,⟨⟨Z740,Z6046,Z740,Z740⟩,⟨(R u96 Z1603 96),Z7005,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R (R Z7478 u61 61) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3684⟩,⟨⟨Z1030,(R (R Z6390 u58 58) u122 122),Z1030,Z1030⟩,⟨Z1847,Z7133,Z1847,Z1847⟩,⟨Z2671,Z7597,Z2671,Z2671⟩,Z4933⟩,⟨⟨Z1172,(R (R Z6692 u58 58) u122 122),Z1172,Z1172⟩,⟨Z1995,(R (R (R Z7224 u58 58) u74 74) u122 122),Z1995,Z1995⟩,⟨Z2833,(R Z7758 u61 61),Z2833,Z2833⟩,Z5152⟩⟩⟩,⟨⟨⟨⟨Z161,Z5217,Z161,Z161⟩,⟨Z1198,(R Z6746 u59 59),Z1198,Z1198⟩,⟨Z2025,(R (R (R Z7262 u58 58) u74 74) u122 122),Z2025,Z2025⟩,⟨Z3031,(R (R Z7788 u58 58) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z519,Z5564,Z519,Z519⟩,⟨Z1480,Z6892,Z1480,Z1480⟩,⟨(R u41 Z2308 41),(R (R Z7376 u61 61) u75 75),(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3335⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6134,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1649 96),(R (R (R Z7035 u58 58) u61 61) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7511 u61 61),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3864⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6484 u58 58) u122 122),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7161 u59 59),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2734,(R (R Z7649 u58 58) u122 122),Z2734,Z2734⟩,Z5047⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5261,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1242 96),(R (R Z6792 u61 61) u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R (R (R Z7290 u58 58) u59 59) u74 74) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3086,(R Z7811 u61 61),Z3086,Z3086⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5733,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1532 32),(R Z6940 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z7401 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3460⟩,⟨⟨Z969,(R (R Z6226 u59 59) u74 74),Z969,Z969⟩,⟨(R Z1759 u97 97),(R (R Z7081 u61 61) u77 77),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2558 113),Z7540,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4754⟩,⟨⟨Z1128,(R (R Z6591 u58 58) u122 122),Z1128,Z1128⟩,⟨Z1943,(R (R Z7180 u74 74) u75 75),Z1943,Z1943⟩,⟨Z2776,Z7673,Z2776,Z2776⟩,Z5071⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5298,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1360,Z6839,Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z7318 u59 59) u75 75),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3192,(R (R Z7842 u59 59) u61 61),Z3192,Z3192⟩⟩,⟨⟨Z680,Z5978,Z680,Z680⟩,⟨(R u32 Z1574 32),Z6973,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),(R Z7449 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3615⟩,⟨⟨Z1014,(R Z6326 u77 77),Z1014,Z1014⟩,⟨(R (R Z1815 u67 67) u97 97),Z7109,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2647,(R (R (R Z7565 u58 58) u61 61) u122 122),Z2647,Z2647⟩,Z4904⟩,⟨⟨Z1147,Z6658,Z1147,Z1147⟩,⟨Z1972,(R Z7202 u74 74),Z1972,Z1972⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7738 u58 58) u122 122),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5127⟩⟩,⟨⟨⟨Z378,Z5412,Z378,Z378⟩,⟨(R u32 Z1426 32),Z6870,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z7357 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3254⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6062,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1607 96),Z7012,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7483 u58 58) u77 77) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3760⟩,⟨⟨Z1036,Z6414,Z1036,Z1036⟩,⟨Z1852,Z7137,Z1852,Z1852⟩,⟨Z2675,(R Z7610 u59 59),Z2675,Z2675⟩,Z4946⟩,⟨⟨Z1178,(R Z6700 u61 61),Z1178,Z1178⟩,⟨Z2002,(R Z7230 u74 74),Z2002,Z2002⟩,⟨Z2837,(R Z7762 u61 61),Z2837,Z2837⟩,Z5174⟩⟩⟩,⟨⟨⟨⟨Z186,Z5229,Z186,Z186⟩,⟨(R u32 Z1206 32),(R Z6751 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z7269 u58 58) u74 74) u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3042,(R Z7793 u61 61),Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5577,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1501,(R Z6903 u74 74),Z1501,Z1501⟩,⟨Z2335,(R (R Z7387 u61 61) u75 75),Z2335,Z2335⟩,Z3394⟩,⟨⟨Z924,(R (R Z6158 u58 58) u122 122),Z924,Z924⟩,⟨(R u96 Z1655 96),(R (R (R Z7050 u58 58) u74 74) u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z7526,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3876⟩,⟨⟨Z1095,Z6538,Z1095,Z1095⟩,⟨Z1911,(R Z7165 u59 59),Z1911,Z1911⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7654,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5059⟩⟩,⟨⟨⟨Z289,Z5265,Z289,Z289⟩,⟨(R u89 Z1281 89),Z6802,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u57 (R u41 Z2089 41) 57),(R (R Z7297 u75 75) u77 77),(R u57 (R u41 Z2089 41) 57),(R u57 (R u41 Z2089 41) 57)⟩,⟨Z3135,(R (R (R Z7815 u58 58) u59 59) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z622,Z5746,Z622,Z622⟩,⟨(R u96 Z1546 96),(R (R Z6944 u59 59) u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7408 u58 58) u77 77) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3515⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6262 u75 75),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7087,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2604 113),Z7553,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4773⟩,⟨⟨Z1133,(R Z6600 u61 61),Z1133,Z1133⟩,⟨Z1954,(R (R (R (R Z7185 u58 58) u74 74) u75 75) u122 122),Z1954,Z1954⟩,⟨Z2780,(R Z7677 u61 61),Z2780,Z2780⟩,Z5084⟩⟩,⟨⟨⟨Z336,Z5304,Z336,Z336⟩,⟨(R u89 Z1388 89),(R (R Z6845 u58 58) u122 122),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2223,(R (R Z7330 u59 59) u75 75),Z2223,Z2223⟩,⟨(R Z3207 u122 122),(R (R (R Z7846 u58 58) u59 59) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5999,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1578 32),Z6992,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),(R Z7456 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3619⟩,⟨⟨Z1018,(R (R Z6342 u59 59) u77 77),Z1018,Z1018⟩,⟨Z1820,Z7114,Z1820,Z1820⟩,⟨Z2660,(R (R Z7575 u58 58) u122 122),Z2660,Z2660⟩,Z4917⟩,⟨⟨Z1155,(R Z6668 u59 59),Z1155,Z1155⟩,⟨Z1976,(R Z7209 u74 74),Z1976,Z1976⟩,⟨Z2821,Z7743,Z2821,Z2821⟩,Z5140⟩⟩,⟨⟨⟨Z386,Z5495,Z386,Z386⟩,⟨(R u96 Z1440 96),(R (R Z6875 u58 58) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R (R Z7361 u61 61) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3260⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6086,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z7022,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7488 u59 59) u61 61) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3764⟩,⟨⟨Z1040,Z6434,Z1040,Z1040⟩,⟨Z1857,(R (R Z7142 u58 58) u122 122),Z1857,Z1857⟩,⟨Z2680,(R Z7621 u59 59),Z2680,Z2680⟩,Z4959⟩,⟨⟨Z1185,(R (R Z6712 u59 59) u61 61),Z1185,Z1185⟩,⟨Z2009,(R (R (R Z7235 u58 58) u74 74) u122 122),Z2009,Z2009⟩,⟨Z2841,(R (R (R Z7766 u58 58) u59 59) u122 122),Z2841,Z2841⟩,Z5184⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5247,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),(R Z6765 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z7279 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u121 121),Z7803,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z567,Z5666,Z567,Z567⟩,⟨(R u89 Z1510 89),(R (R (R Z6914 u58 58) u74 74) u122 122),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7391 u61 61) u75 75),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3432⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6168 u61 61),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1712,(R Z7062 u75 75),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z7530 u61 61),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3880⟩,⟨⟨Z1104,(R Z6564 u59 59),Z1104,Z1104⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7169 u61 61),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2768,(R Z7658 u59 59),Z2768,Z2768⟩,Z5063⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5272,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R Z6815 u58 58) u122 122),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u41 Z2141 41),(R (R (R Z7305 u59 59) u75 75) u77 77),(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R Z3153 u121 121),(R (R Z7834 u58 58) u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5879,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z6951,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R (R Z7422 u61 61) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3540⟩,⟨⟨Z991,(R (R Z6288 u59 59) u75 75),Z991,Z991⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7092 u58 58) u122 122),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2614 113),Z7557,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4817⟩,⟨⟨Z1139,(R (R Z6618 u58 58) u122 122),Z1139,Z1139⟩,⟨Z1959,(R (R Z7190 u74 74) u77 77),Z1959,Z1959⟩,⟨Z2784,(R Z7683 u59 59),Z2784,Z2784⟩,Z5096⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5332,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1399 89),(R (R Z6853 u58 58) u122 122),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7337 u75 75),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R (R Z3233 u59 59) u61 61),(R (R (R Z7850 u58 58) u61 61) u122 122),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z736,(R Z6026 u61 61),Z736,Z736⟩,⟨(R u96 Z1599 96),(R Z7000 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R (R Z7466 u59 59) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3675⟩,⟨⟨Z1025,Z6362,Z1025,Z1025⟩,⟨Z1834,Z7128,Z1834,Z1834⟩,⟨Z2666,Z7589,Z2666,Z2666⟩,Z4927⟩,⟨⟨Z1164,(R Z6682 u59 59),Z1164,Z1164⟩,⟨Z1990,(R (R Z7213 u59 59) u74 74),Z1990,Z1990⟩,⟨Z2829,(R Z7747 u61 61),Z2829,Z2829⟩,Z5144⟩⟩,⟨⟨⟨Z471,Z5545,Z471,Z471⟩,⟨(R u96 Z1450 96),(R Z6879 u59 59),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7367 u58 58) u75 75) u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6102 u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z7027,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),(R (R Z7498 u58 58) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3830⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z6446 u61 61),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1864,Z7147,Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z7629 u61 61),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4998⟩,⟨⟨Z1189,(R Z6732 u75 75),Z1189,Z1189⟩,⟨Z2016,(R Z7249 u74 74),Z2016,Z2016⟩,⟨Z2867,Z7772,Z2867,Z2867⟩,Z5196⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5211,Z158,Z158⟩,⟨Z1195,Z6740,Z1195,Z1195⟩,⟨Z2021,(R (R Z7256 u61 61) u74 74),Z2021,Z2021⟩,⟨Z2891,(R (R Z7784 u58 58) u122 122),Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5561,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1458 96),Z6887,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R Z7373 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z894,Z6122,Z894,Z894⟩,⟨(R u96 Z1646 96),(R Z7032 u59 59),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z7507,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3860⟩,⟨⟨Z1072,Z6478,Z1072,Z1072⟩,⟨Z1871,Z7158,Z1871,Z1871⟩,⟨(R u113 Z2725 113),Z7644,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z5042⟩⟩,⟨⟨⟨Z263,Z5258,Z263,Z263⟩,⟨(R u96 Z1236 96),(R Z6783 u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z7287 u58 58) u74 74) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7808,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z588,Z5712,Z588,Z588⟩,⟨(R u32 Z1523 32),(R (R (R Z6929 u58 58) u75 75) u122 122),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R (R (R (R Z7396 u58 58) u61 61) u75 75) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3439⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R Z6221 u58 58) u74 74) u122 122),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1749,(R (R Z7067 u61 61) u75 75),Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z7536 u58 58) u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3886⟩,⟨⟨Z1125,Z6586,Z1125,Z1125⟩,⟨Z1934,(R (R Z7175 u74 74) u75 75),Z1934,Z1934⟩,⟨Z2773,(R (R Z7664 u58 58) u122 122),Z2773,Z2773⟩,Z5068⟩⟩,⟨⟨⟨Z309,Z5290,Z309,Z309⟩,⟨(R u89 Z1335 89),(R (R Z6826 u58 58) u122 122),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z7315 u75 75),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7839 u61 61),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z677,(R Z5966 u75 75),Z677,Z677⟩,⟨(R u96 Z1561 96),(R Z6958 u61 61),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R (R Z7433 u61 61) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3578⟩,⟨⟨Z999,(R Z6310 u77 77),Z999,Z999⟩,⟨(R Z1812 u97 97),(R Z7105 u59 59),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2628,(R Z7562 u59 59),Z2628,Z2628⟩,Z4862⟩,⟨⟨Z1144,(R Z6624 u59 59),Z1144,Z1144⟩,⟨Z1969,(R (R Z7198 u74 74) u77 77),Z1969,Z1969⟩,⟨Z2796,Z7733,Z2796,Z2796⟩,Z5110⟩⟩,⟨⟨⟨Z365,Z5368,Z365,Z365⟩,⟨(R u32 Z1419 32),(R Z6861 u59 59),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z7353 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3250⟩,⟨⟨Z749,Z6047,Z749,Z749⟩,⟨(R u96 Z1604 96),(R (R Z7006 u58 58) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R Z7479 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3708⟩,⟨⟨Z1031,Z6402,Z1031,Z1031⟩,⟨Z1848,(R (R Z7134 u58 58) u122 122),Z1848,Z1848⟩,⟨Z2672,(R (R Z7602 u58 58) u122 122),Z2672,Z2672⟩,Z4936⟩,⟨⟨Z1173,(R Z6694 u59 59),Z1173,Z1173⟩,⟨Z1996,(R (R Z7225 u59 59) u74 74),Z1996,Z1996⟩,⟨Z2834,Z7759,Z2834,Z2834⟩,Z5160⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5223,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1199,(R Z6747 u61 61),Z1199,Z1199⟩,⟨Z2027,(R (R Z7263 u59 59) u74 74),Z2027,Z2027⟩,⟨Z3032,(R Z7790 u61 61),Z3032,Z3032⟩⟩,⟨⟨Z522,Z5573,Z522,Z522⟩,⟨(R (R Z1488 u25 25) u61 61),Z6897,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨Z2310,(R Z7384 u75 75),Z2310,Z2310⟩,Z3337⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6138,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1650 96),(R (R Z7036 u59 59) u61 61),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z7522,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3873⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6486 u59 59),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1899,(R Z7162 u61 61),Z1899,Z1899⟩,⟨Z2748,(R Z7650 u59 59),Z2748,Z2748⟩,Z5050⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5262,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),Z6794,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R (R (R (R Z7291 u58 58) u61 61) u74 74) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3101 u122 122),(R (R Z7812 u58 58) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5743,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1533 32),(R Z6941 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R Z7402 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3465⟩,⟨⟨Z980,(R Z6238 u75 75),Z980,Z980⟩,⟨(R (R Z1760 u66 66) u97 97),Z7083,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2574 u122 122),Z7542,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z4757⟩,⟨⟨Z1129,(R (R Z6592 u58 58) u122 122),Z1129,Z1129⟩,⟨Z1948,(R (R Z7182 u74 74) u75 75),Z1948,Z1948⟩,⟨Z2777,Z7674,Z2777,Z2777⟩,Z5072⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5299,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1368,Z6840,Z1368,Z1368⟩,⟨Z2189,(R (R Z7319 u61 61) u75 75),Z2189,Z2189⟩,⟨Z3193,(R (R Z7843 u58 58) u122 122),Z3193,Z3193⟩⟩,⟨⟨Z697,Z5982,Z697,Z697⟩,⟨(R u32 Z1575 32),Z6978,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7450 u58 58) u77 77) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3616⟩,⟨⟨Z1015,(R Z6330 u77 77),Z1015,Z1015⟩,⟨(R (R Z1817 u67 67) u97 97),Z7110,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2648,(R (R Z7566 u59 59) u61 61),Z2648,Z2648⟩,Z4906⟩,⟨⟨Z1148,Z6660,Z1148,Z1148⟩,⟨Z1973,(R Z7203 u74 74),Z1973,Z1973⟩,⟨(R (R Z2812 u51 51) u183 183),(R Z7739 u59 59),(R (R Z2812 u51 51) u183 183),(R (R Z2812 u51 51) u183 183)⟩,Z5133⟩⟩,⟨⟨⟨Z379,Z5413,Z379,Z379⟩,⟨(R u32 Z1430 32),(R (R Z6871 u58 58) u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R Z7358 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3255⟩,⟨⟨(R Z774 u77 77),Z6066,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1608 96),(R (R Z7013 u58 58) u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),(R (R Z7484 u59 59) u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3761⟩,⟨⟨Z1037,Z6416,Z1037,Z1037⟩,⟨Z1853,Z7139,Z1853,Z1853⟩,⟨Z2677,(R Z7611 u61 61),Z2677,Z2677⟩,Z4947⟩,⟨⟨Z1180,(R (R (R Z6704 u58 58) u59 59) u122 122),Z1180,Z1180⟩,⟨Z2004,(R Z7232 u74 74),Z2004,Z2004⟩,⟨Z2838,(R (R Z7763 u58 58) u122 122),Z2838,Z2838⟩,Z5178⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5230,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),(R Z6756 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),(R (R Z7270 u59 59) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3043,(R (R (R Z7794 u58 58) u59 59) u122 122),Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5581,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1503 89),(R Z6905 u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7388 u75 75),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3395⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6159 u58 58) u122 122),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),(R (R Z7052 u61 61) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z7527,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3877⟩,⟨⟨Z1099,Z6546,Z1099,Z1099⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7166 u61 61),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7655,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5060⟩⟩,⟨⟨⟨Z293,Z5266,Z293,Z293⟩,⟨(R u89 (R u73 Z1283 73) 89),(R (R Z6803 u58 58) u122 122),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u57 (R u41 Z2095 41) 57),(R (R Z7301 u75 75) u77 77),(R u57 (R u41 Z2095 41) 57),(R u57 (R u41 Z2095 41) 57)⟩,⟨Z3146,(R (R (R Z7816 u58 58) u61 61) u122 122),Z3146,Z3146⟩⟩,⟨⟨Z628,Z5798,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6947,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R (R Z7410 u61 61) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3528⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6274 u75 75),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1765,Z7089,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z7554 u58 58) u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4775⟩,⟨⟨Z1134,Z6606,Z1134,Z1134⟩,⟨Z1955,(R (R (R Z7186 u59 59) u74 74) u75 75),Z1955,Z1955⟩,⟨Z2781,(R (R Z7679 u58 58) u122 122),Z2781,Z2781⟩,Z5089⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5305,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1390 89),(R Z6846 u59 59),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2232,(R Z7333 u75 75),Z2232,Z2232⟩,⟨Z3208,(R (R (R Z7847 u58 58) u61 61) u122 122),Z3208,Z3208⟩⟩,⟨⟨(R Z723 u74 74),Z6006,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1580 32),Z6996,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7458 u58 58) u77 77) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩,⟨⟨Z1019,(R (R Z6346 u61 61) u77 77),Z1019,Z1019⟩,⟨Z1821,(R (R Z7115 u58 58) u122 122),Z1821,Z1821⟩,⟨Z2661,(R Z7576 u59 59),Z2661,Z2661⟩,Z4921⟩,⟨⟨Z1160,(R Z6670 u61 61),Z1160,Z1160⟩,⟨Z1977,(R Z7210 u74 74),Z1977,Z1977⟩,⟨Z2822,Z7744,Z2822,Z2822⟩,Z5141⟩⟩,⟨⟨⟨Z403,Z5524,Z403,Z403⟩,⟨(R u96 Z1444 96),(R Z6876 u59 59),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z7362 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3261⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6090 u58 58) u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z7023,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),Z7491,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3826⟩,⟨⟨Z1041,Z6436,Z1041,Z1041⟩,⟨Z1858,(R Z7143 u59 59),Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R Z7624 u58 58) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4971⟩,⟨⟨Z1186,Z6713,Z1186,Z1186⟩,⟨Z2010,(R (R Z7236 u59 59) u74 74),Z2010,Z2010⟩,⟨Z2864,(R (R (R Z7767 u58 58) u61 61) u122 122),Z2864,Z2864⟩,Z5185⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5248,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1221 32),(R Z6771 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R (R (R Z7280 u58 58) u74 74) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u121 121),Z7804,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z569,Z5693,Z569,Z569⟩,⟨(R Z1516 u77 77),(R Z6918 u75 75),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R (R Z2347 u77 77) u105 105),(R (R (R Z7392 u58 58) u75 75) u122 122),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3433⟩,⟨⟨Z936,(R (R Z6170 u74 74) u75 75),Z936,Z936⟩,⟨Z1723,(R Z7063 u75 75),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z7531,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3881⟩,⟨⟨Z1105,(R Z6566 u61 61),Z1105,Z1105⟩,⟨Z1924,(R (R (R Z7170 u58 58) u59 59) u122 122),Z1924,Z1924⟩,⟨Z2769,(R Z7659 u61 61),Z2769,Z2769⟩,Z5064⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5277,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1307,(R Z6816 u59 59),Z1307,Z1307⟩,⟨(R u41 Z2145 41),(R Z7310 u75 75),(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨(R Z3154 u121 121),(R Z7835 u59 59),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5883,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),Z6954,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R Z7424 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3542⟩,⟨⟨Z992,(R (R Z6290 u61 61) u75 75),Z992,Z992⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7093 u59 59),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2615 113),(R (R Z7558 u58 58) u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4818⟩,⟨⟨Z1140,(R (R Z6619 u58 58) u122 122),Z1140,Z1140⟩,⟨Z1960,(R (R Z7192 u74 74) u77 77),Z1960,Z1960⟩,⟨Z2785,(R Z7684 u61 61),Z2785,Z2785⟩,Z5097⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5334,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u89 Z1401 89),(R Z6855 u61 61),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2240 u75 75),(R Z7339 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3234 u59 59) u61 61),(R (R Z7851 u59 59) u61 61),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z737,Z6030,Z737,Z737⟩,⟨(R u96 Z1600 96),Z7001,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R Z7475 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3677⟩,⟨⟨Z1027,Z6366,Z1027,Z1027⟩,⟨Z1844,Z7129,Z1844,Z1844⟩,⟨Z2668,Z7591,Z2668,Z2668⟩,Z4930⟩,⟨⟨Z1165,(R Z6686 u61 61),Z1165,Z1165⟩,⟨Z1992,(R (R Z7214 u61 61) u74 74),Z1992,Z1992⟩,⟨Z2830,Z7755,Z2830,Z2830⟩,Z5145⟩⟩,⟨⟨⟨Z472,Z5547,Z472,Z472⟩,⟨(R u96 Z1451 96),(R Z6880 u61 61),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R (R Z7368 u59 59) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6106 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),(R (R Z7028 u58 58) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7500 u61 61),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3831⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6448 u61 61),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1865,Z7148,Z1865,Z1865⟩,⟨(R u113 Z2718 113),(R (R (R Z7630 u58 58) u59 59) u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4999⟩,⟨⟨Z1190,Z6734,Z1190,Z1190⟩,⟨Z2017,(R Z7251 u74 74),Z2017,Z2017⟩,⟨Z2876,(R (R Z7773 u58 58) u122 122),Z2876,Z2876⟩,Z5197⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5213,Z159,Z159⟩,⟨Z1196,Z6744,Z1196,Z1196⟩,⟨Z2022,(R Z7257 u74 74),Z2022,Z2022⟩,⟨Z2892,(R Z7785 u59 59),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5562,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1466,Z6889,Z1466,Z1466⟩,⟨Z2295,(R (R (R Z7374 u58 58) u75 75) u122 122),Z2295,Z2295⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6130,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1647 96),(R Z7033 u61 61),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z7508,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3861⟩,⟨⟨Z1077,Z6480,Z1077,Z1077⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7159,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2726 113),Z7646,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z5043⟩⟩,⟨⟨⟨Z267,Z5259,Z267,Z267⟩,⟨(R u96 Z1238 96),(R Z6787 u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R (R Z7288 u59 59) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3077 u59 59),(R (R Z7809 u58 58) u122 122),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z590,Z5720,Z590,Z590⟩,⟨(R u32 Z1530 32),(R Z6932 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7397 u59 59) u61 61) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3452⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R Z6222 u58 58) u74 74) u122 122),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1750,(R Z7072 u77 77),Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R Z7537 u59 59),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4745⟩,⟨⟨Z1126,(R (R Z6589 u58 58) u122 122),Z1126,Z1126⟩,⟨Z1936,(R (R Z7176 u74 74) u75 75),Z1936,Z1936⟩,⟨Z2774,(R Z7665 u59 59),Z2774,Z2774⟩,Z5069⟩⟩,⟨⟨⟨Z310,Z5293,Z310,Z310⟩,⟨(R u89 Z1338 89),(R Z6827 u59 59),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R Z7316 u75 75),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,⟨(R Z3182 u61 61),(R (R (R Z7840 u58 58) u59 59) u122 122),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z678,(R Z5970 u77 77),Z678,Z678⟩,⟨Z1570,(R (R Z6968 u58 58) u122 122),Z1570,Z1570⟩,⟨(R u48 Z2402 48),(R Z7444 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3589⟩,⟨⟨Z1001,(R Z6314 u77 77),Z1001,Z1001⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7106 u61 61),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2645,(R Z7563 u61 61),Z2645,Z2645⟩,Z4868⟩,⟨⟨Z1145,(R Z6626 u61 61),Z1145,Z1145⟩,⟨Z1970,(R (R (R (R Z7199 u58 58) u74 74) u77 77) u122 122),Z1970,Z1970⟩,⟨Z2797,Z7735,Z2797,Z2797⟩,Z5111⟩⟩,⟨⟨⟨Z374,Z5376,Z374,Z374⟩,⟨(R u32 Z1424 32),(R Z6862 u61 61),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R Z7354 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3251⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z6048,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1605 96),(R Z7007 u59 59),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7480 u58 58) u77 77) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3758⟩,⟨⟨Z1034,Z6404,Z1034,Z1034⟩,⟨Z1850,(R Z7135 u59 59),Z1850,Z1850⟩,⟨Z2673,Z7606,Z2673,Z2673⟩,Z4940⟩,⟨⟨Z1175,(R Z6696 u59 59),Z1175,Z1175⟩,⟨Z1997,(R (R Z7226 u61 61) u74 74),Z1997,Z1997⟩,⟨Z2835,(R (R Z7760 u58 58) u122 122),Z2835,Z2835⟩,Z5167⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5224,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1200,(R (R Z6749 u74 74) u77 77),Z1200,Z1200⟩,⟨Z2028,(R Z7266 u74 74),Z2028,Z2028⟩,⟨Z3034,(R (R Z7791 u58 58) u122 122),Z3034,Z3034⟩⟩,⟨⟨Z531,Z5574,Z531,Z531⟩,⟨(R u89 Z1497 89),(R (R Z6898 u58 58) u122 122),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u41 Z2313 41),(R (R (R Z7385 u58 58) u75 75) u122 122),(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3339⟩,⟨⟨Z920,Z6154,Z920,Z920⟩,⟨(R u96 Z1652 96),(R Z7043 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),Z7523,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3874⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6492 u61 61),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1900,Z7163,Z1900,Z1900⟩,⟨Z2749,(R Z7651 u61 61),Z2749,Z2749⟩,Z5057⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5263,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),Z6796,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z7292 u59 59) u61 61) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3103,(R Z7813 u59 59),Z3103,Z3103⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5744,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1534 32),(R Z6942 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R Z7406 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3510⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6244 u75 75),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7085,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2602 113),(R (R Z7543 u58 58) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4763⟩,⟨⟨Z1130,(R Z6594 u59 59),Z1130,Z1130⟩,⟨Z1950,(R (R Z7183 u74 74) u75 75),Z1950,Z1950⟩,⟨Z2778,(R (R Z7675 u58 58) u122 122),Z2778,Z2778⟩,Z5077⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5302,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1382 u25 25) u59 59),Z6842,(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R u41 Z2202 41),(R Z7324 u75 75),(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3194,(R Z7844 u59 59),Z3194,Z3194⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5990,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),(R (R Z6979 u58 58) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R (R Z7451 u59 59) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3617⟩,⟨⟨Z1016,(R Z6334 u77 77),Z1016,Z1016⟩,⟨Z1818,Z7112,Z1818,Z1818⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7568,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4910⟩,⟨⟨Z1149,(R (R Z6662 u58 58) u122 122),Z1149,Z1149⟩,⟨Z1974,(R Z7205 u74 74),Z1974,Z1974⟩,⟨Z2817,(R Z7740 u61 61),Z2817,Z2817⟩,Z5138⟩⟩,⟨⟨⟨Z380,Z5436,Z380,Z380⟩,⟨(R u32 Z1431 32),(R Z6872 u59 59),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z7359 u58 58) u75 75) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3258⟩,⟨⟨(R Z775 u75 75),Z6070,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1624,(R Z7014 u59 59),Z1624,Z1624⟩,⟨(R u48 Z2457 48),(R (R (R (R Z7486 u58 58) u59 59) u77 77) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3762⟩,⟨⟨Z1038,Z6418,Z1038,Z1038⟩,⟨Z1854,Z7140,Z1854,Z1854⟩,⟨Z2678,Z7619,Z2678,Z2678⟩,Z4948⟩,⟨⟨Z1181,(R (R (R Z6706 u58 58) u61 61) u122 122),Z1181,Z1181⟩,⟨Z2006,(R Z7233 u74 74),Z2006,Z2006⟩,⟨Z2839,(R Z7764 u59 59),Z2839,Z2839⟩,Z5179⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5231,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),(R Z6758 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R (R Z7271 u61 61) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3044,(R (R (R Z7795 u58 58) u61 61) u122 122),Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5603,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1505 89),(R Z6911 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R (R Z7389 u58 58) u75 75) u122 122),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3397⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6162 u59 59),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),(R Z7056 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R (R Z7528 u58 58) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3878⟩,⟨⟨Z1101,Z6550,Z1101,Z1101⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7167 u58 58) u122 122),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2763,Z7656,Z2763,Z2763⟩,Z5061⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5267,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u89 (R u73 Z1286 73) 89),Z6808,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u169 169),(R (R Z7302 u75 75) u77 77),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u169 169),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u169 169)⟩,⟨Z3147,(R (R Z7817 u59 59) u61 61),Z3147,Z3147⟩⟩,⟨⟨Z634,Z5823,Z634,Z634⟩,⟨(R u96 Z1548 96),Z6949,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7420 u58 58) u77 77) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3533⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R (R Z6282 u58 58) u75 75) u122 122),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1770,Z7090,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R Z7555 u59 59),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4779⟩,⟨⟨Z1137,Z6614,Z1137,Z1137⟩,⟨Z1956,(R (R (R Z7187 u61 61) u74 74) u75 75),Z1956,Z1956⟩,⟨Z2782,(R Z7680 u59 59),Z2782,Z2782⟩,Z5091⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5306,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1395,Z6848,Z1395,Z1395⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7334 u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3210 u122 122),(R (R Z7848 u59 59) u61 61),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z724,(R (R Z6018 u58 58) u122 122),Z724,Z724⟩,⟨(R u32 Z1581 32),Z6997,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R (R Z7460 u61 61) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3654⟩,⟨⟨Z1023,(R (R Z6348 u61 61) u77 77),Z1023,Z1023⟩,⟨Z1822,(R Z7116 u59 59),Z1822,Z1822⟩,⟨Z2664,(R Z7577 u61 61),Z2664,Z2664⟩,Z4923⟩,⟨⟨Z1161,(R Z6672 u61 61),Z1161,Z1161⟩,⟨Z1988,(R Z7211 u74 74),Z1988,Z1988⟩,⟨Z2823,(R (R Z7745 u58 58) u122 122),Z2823,Z2823⟩,Z5142⟩⟩,⟨⟨⟨Z404,Z5526,Z404,Z404⟩,⟨(R u96 Z1445 96),(R Z6877 u61 61),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z7364 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3262⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6094 u59 59),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),(R (R Z7024 u58 58) u122 122),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2468 48),Z7492,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3827⟩,⟨⟨Z1042,(R (R Z6440 u58 58) u122 122),Z1042,Z1042⟩,⟨Z1859,(R Z7144 u61 61),Z1859,Z1859⟩,⟨(R u113 Z2712 113),(R (R Z7627 u58 58) u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4973⟩,⟨⟨Z1187,Z6721,Z1187,Z1187⟩,⟨Z2014,(R (R Z7237 u61 61) u74 74),Z2014,Z2014⟩,⟨Z2865,(R (R Z7768 u59 59) u61 61),Z2865,Z2865⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨Z247,Z5253,Z247,Z247⟩,⟨(R u96 Z1229 96),(R Z6775 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R (R Z7281 u59 59) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3048 u121 121),(R (R Z7805 u58 58) u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z573,Z5694,Z573,Z573⟩,⟨(R u32 Z1520 32),(R Z6922 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R (R Z7393 u59 59) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3434⟩,⟨⟨Z941,(R Z6178 u74 74),Z941,Z941⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7064 u75 75),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7533,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3883⟩,⟨⟨Z1114,Z6570,Z1114,Z1114⟩,⟨Z1929,(R (R (R Z7171 u58 58) u61 61) u122 122),Z1929,Z1929⟩,⟨Z2770,Z7661,Z2770,Z2770⟩,Z5065⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5280,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1321,Z6819,Z1321,Z1321⟩,⟨(R Z2162 u58 58),(R Z7311 u75 75),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3156 u121 121),(R Z7836 u61 61),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z5943 u58 58) u122 122),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1558 96),Z6955,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R Z7425 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3564⟩,⟨⟨Z993,(R Z6294 u77 77),Z993,Z993⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7094 u61 61),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2616 113),(R Z7559 u59 59),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4820⟩,⟨⟨Z1141,(R Z6621 u59 59),Z1141,Z1141⟩,⟨Z1962,(R (R Z7193 u74 74) u77 77),Z1962,Z1962⟩,⟨Z2786,(R (R (R Z7685 u58 58) u59 59) u122 122),Z2786,Z2786⟩,Z5100⟩⟩,⟨⟨⟨Z353,Z5336,Z353,Z353⟩,⟨Z1404,Z6857,Z1404,Z1404⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R (R Z7340 u58 58) u75 75) u122 122),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R Z3235 u61 61),(R (R (R (R Z7852 u58 58) u59 59) u61 61) u122 122),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z738,(R Z6042 u77 77),Z738,Z738⟩,⟨(R u96 Z1601 96),Z7003,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7476 u58 58) u77 77) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3679⟩,⟨⟨Z1028,Z6378,Z1028,Z1028⟩,⟨Z1845,Z7131,Z1845,Z1845⟩,⟨Z2669,Z7593,Z2669,Z2669⟩,Z4931⟩,⟨⟨Z1166,(R Z6688 u61 61),Z1166,Z1166⟩,⟨Z1993,(R Z7219 u74 74),Z1993,Z1993⟩,⟨Z2831,(R (R Z7756 u58 58) u122 122),Z2831,Z2831⟩,Z5146⟩⟩,⟨⟨⟨Z475,Z5548,Z475,Z475⟩,⟨(R u96 Z1452 96),(R (R (R Z6881 u58 58) u59 59) u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R (R Z7369 u61 61) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6110 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),(R Z7029 u59 59),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z7502,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3832⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6454,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1866,(R (R Z7149 u58 58) u122 122),Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R (R (R Z7631 u58 58) u61 61) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z5007⟩,⟨⟨Z1191,Z6736,Z1191,Z1191⟩,⟨Z2018,(R Z7253 u74 74),Z2018,Z2018⟩,⟨Z2887,(R Z7774 u59 59),Z2887,Z2887⟩,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5214,Z160,Z160⟩,⟨Z1197,(R (R Z6745 u58 58) u122 122),Z1197,Z1197⟩,⟨Z2024,(R Z7261 u74 74),Z2024,Z2024⟩,⟨Z3030,(R Z7786 u61 61),Z3030,Z3030⟩⟩,⟨⟨Z518,Z5563,Z518,Z518⟩,⟨Z1474,Z6891,Z1474,Z1474⟩,⟨(R u41 Z2302 41),(R (R Z7375 u59 59) u75 75),(R u41 Z2302 41),(R u41 Z2302 41)⟩,Z3333⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6131,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1648 96),(R (R (R Z7034 u58 58) u59 59) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R Z7509 u58 58) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3863⟩,⟨⟨Z1083,(R (R Z6482 u58 58) u122 122),Z1083,Z1083⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7160 u58 58) u122 122),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2731,Z7648,Z2731,Z2731⟩,Z5046⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5260,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1241 96),(R (R (R Z6790 u58 58) u77 77) u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R (R Z7289 u61 61) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3078 u58 58),(R Z7810 u59 59),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z591,Z5727,Z591,Z591⟩,⟨(R u32 Z1531 32),(R Z6934 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R Z7399 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3455⟩,⟨⟨Z967,(R (R (R Z6223 u58 58) u74 74) u122 122),Z967,Z967⟩,⟨Z1752,(R (R (R Z7079 u58 58) u77 77) u122 122),Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R Z7538 u61 61),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4751⟩,⟨⟨Z1127,(R (R Z6590 u58 58) u122 122),Z1127,Z1127⟩,⟨Z1941,(R (R Z7179 u74 74) u75 75),Z1941,Z1941⟩,⟨Z2775,(R Z7666 u61 61),Z2775,Z2775⟩,Z5070⟩⟩,⟨⟨⟨Z320,Z5294,Z320,Z320⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6828 u61 61),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z7317 u58 58) u75 75) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨(R Z3184 u58 58),(R (R (R Z7841 u58 58) u61 61) u122 122),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z679,Z5974,Z679,Z679⟩,⟨(R u32 Z1573 32),(R Z6969 u59 59),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),(R Z7445 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3614⟩,⟨⟨Z1005,(R Z6318 u77 77),Z1005,Z1005⟩,⟨(R (R Z1814 u67 67) u97 97),Z7108,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2646,(R (R (R Z7564 u58 58) u59 59) u122 122),Z2646,Z2646⟩,Z4878⟩,⟨⟨Z1146,(R Z6628 u61 61),Z1146,Z1146⟩,⟨Z1971,(R (R (R Z7201 u61 61) u74 74) u77 77),Z1971,Z1971⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7737,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5116⟩⟩,⟨⟨⟨Z377,Z5404,Z377,Z377⟩,⟨(R u32 Z1425 32),Z6869,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z7356 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3252⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z6054,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1606 96),Z7011,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R (R Z7482 u61 61) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3759⟩,⟨⟨Z1035,Z6410,Z1035,Z1035⟩,⟨Z1851,(R Z7136 u61 61),Z1851,Z1851⟩,⟨Z2674,(R (R Z7609 u58 58) u122 122),Z2674,Z2674⟩,Z4942⟩,⟨⟨Z1177,(R Z6698 u61 61),Z1177,Z1177⟩,⟨Z1999,(R Z7228 u74 74),Z1999,Z1999⟩,⟨Z2836,(R Z7761 u59 59),Z2836,Z2836⟩,Z5173⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5227,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1203 32),(R Z6750 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R Z7268 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,(R Z7792 u59 59),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5576,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u89 Z1499 89),(R Z6899 u59 59),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2329,(R (R Z7386 u59 59) u75 75),Z2329,Z2329⟩,Z3392⟩,⟨⟨Z922,(R (R Z6157 u58 58) u122 122),Z922,Z922⟩,⟨(R u96 Z1653 96),(R Z7047 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2483 112),Z7525,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3875⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6534,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1905,(R (R Z7164 u58 58) u122 122),Z1905,Z1905⟩,⟨Z2750,Z7652,Z2750,Z2750⟩,Z5058⟩⟩,⟨⟨⟨Z288,Z5264,Z288,Z288⟩,⟨(R u96 Z1247 96),Z6797,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u57 (R u41 Z2086 41) 57),(R (R Z7293 u75 75) u77 77),(R u57 (R u41 Z2086 41) 57),(R u57 (R u41 Z2086 41) 57)⟩,⟨(R Z3104 u122 122),(R Z7814 u61 61),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z621,Z5745,Z621,Z621⟩,⟨(R u32 Z1535 32),(R (R (R Z6943 u58 58) u77 77) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7407 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3512⟩,⟨⟨(R Z984 u81 81),(R Z6258 u75 75),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7086,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2603 113),(R Z7545 u61 61),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4769⟩,⟨⟨Z1131,(R Z6598 u61 61),Z1131,Z1131⟩,⟨Z1951,(R (R Z7184 u74 74) u75 75),Z1951,Z1951⟩,⟨Z2779,(R Z7676 u59 59),Z2779,Z2779⟩,Z5083⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5303,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1383 u25 25) u59 59),Z6844,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u41 Z2204 41),(R (R (R Z7329 u58 58) u75 75) u122 122),(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨(R Z3206 u122 122),(R Z7845 u61 61),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5994,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1577 32),(R Z6980 u59 59),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),(R (R Z7452 u61 61) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618⟩,⟨⟨Z1017,(R (R (R Z6338 u58 58) u77 77) u122 122),Z1017,Z1017⟩,⟨Z1819,Z7113,Z1819,Z1819⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7570,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4916⟩,⟨⟨Z1154,(R Z6666 u59 59),Z1154,Z1154⟩,⟨Z1975,(R Z7206 u74 74),Z1975,Z1975⟩,⟨Z2820,Z7742,Z2820,Z2820⟩,Z5139⟩⟩,⟨⟨⟨Z382,Z5459,Z382,Z382⟩,⟨(R u32 Z1432 32),Z6874,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R (R Z7360 u59 59) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3259⟩,⟨⟨Z777,Z6081,Z777,Z777⟩,⟨(R u32 Z1627 32),(R Z7015 u61 61),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2458 48),(R (R (R (R Z7487 u58 58) u61 61) u77 77) u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3763⟩,⟨⟨Z1039,Z6426,Z1039,Z1039⟩,⟨Z1856,Z7141,Z1856,Z1856⟩,⟨Z2679,(R (R Z7620 u58 58) u122 122),Z2679,Z2679⟩,Z4953⟩,⟨⟨Z1184,(R (R (R Z6708 u58 58) u61 61) u122 122),Z1184,Z1184⟩,⟨Z2007,(R Z7234 u74 74),Z2007,Z2007⟩,⟨Z2840,(R Z7765 u61 61),Z2840,Z2840⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5242,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R Z7278 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3045,(R (R Z7796 u59 59) u61 61),Z3045,Z3045⟩⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨Z1507,(R Z6912 u74 74),Z1507,Z1507⟩,⟨(R Z2345 u77 77),(R (R Z7390 u59 59) u75 75),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3399⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6166 u61 61),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),(R Z7058 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2506 113),(R Z7529 u59 59),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3879⟩,⟨⟨Z1102,Z6554,Z1102,Z1102⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7168 u59 59),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2764,(R (R Z7657 u58 58) u122 122),Z2764,Z2764⟩,Z5062⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5271,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u89 (R u73 Z1292 73) 89),Z6814,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨Z2136,(R (R (R (R Z7304 u58 58) u75 75) u77 77) u122 122),Z2136,Z2136⟩,⟨(R Z3152 u121 121),Z7833,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5875,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1549 96),Z6950,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R Z7421 u59 59) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3534⟩,⟨⟨Z989,(R (R Z6286 u59 59) u75 75),Z989,Z989⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7091,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u113 Z2613 113),(R Z7556 u61 61),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4793⟩,⟨⟨Z1138,(R (R Z6617 u58 58) u122 122),Z1138,Z1138⟩,⟨Z1957,(R (R Z7188 u74 74) u77 77),Z1957,Z1957⟩,⟨Z2783,(R (R Z7682 u58 58) u122 122),Z2783,Z2783⟩,Z5095⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5330,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1397 89),Z6852,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7335 u75 75),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3211,(R (R (R Z7849 u58 58) u59 59) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z735,(R Z6022 u59 59),Z735,Z735⟩,⟨(R u32 Z1582 32),(R (R Z6998 u58 58) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7465 u58 58) u77 77) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3658⟩,⟨⟨Z1024,Z6350,Z1024,Z1024⟩,⟨Z1828,(R Z7117 u61 61),Z1828,Z1828⟩,⟨Z2665,Z7588,Z2665,Z2665⟩,Z4926⟩,⟨⟨Z1163,(R (R Z6678 u58 58) u122 122),Z1163,Z1163⟩,⟨Z1989,(R (R (R Z7212 u58 58) u74 74) u122 122),Z1989,Z1989⟩,⟨Z2828,(R Z7746 u59 59),Z2828,Z2828⟩,Z5143⟩⟩,⟨⟨⟨Z405,Z5537,Z405,Z405⟩,⟨(R u96 Z1446 96),(R (R Z6878 u58 58) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z7365 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6098 u61 61),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),(R Z7025 u59 59),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),Z7497,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3829⟩,⟨⟨Z1044,(R Z6444 u59 59),Z1044,Z1044⟩,⟨Z1860,Z7146,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z7628 u59 59),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4992⟩,⟨⟨Z1188,(R Z6729 u59 59),Z1188,Z1188⟩,⟨Z2015,(R Z7248 u74 74),Z2015,Z2015⟩,⟨Z2866,Z7770,Z2866,Z2866⟩,Z5194⟩⟩⟩,⟨⟨⟨⟨Z261,Z5254,Z261,Z261⟩,⟨(R u96 Z1232 96),(R (R (R Z6776 u58 58) u75 75) u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z7284 u58 58) u74 74) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3049 u121 121),(R Z7806 u59 59),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z574,Z5695,Z574,Z574⟩,⟨(R u32 Z1521 32),(R Z6923 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R (R Z7394 u61 61) u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3436⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z6194 u74 74),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7065 u58 58) u75 75) u122 122),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2549 113),Z7534,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3884⟩,⟨⟨Z1119,Z6578,Z1119,Z1119⟩,⟨Z1930,(R (R Z7172 u59 59) u61 61),Z1930,Z1930⟩,⟨Z2771,Z7662,Z2771,Z2771⟩,Z5066⟩⟩,⟨⟨⟨Z300,Z5287,Z300,Z300⟩,⟨Z1324,Z6821,Z1324,Z1324⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7312 u75 75),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R Z3157 u121 121),(R (R Z7837 u58 58) u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z671,(R Z5951 u61 61),Z671,Z671⟩,⟨(R u96 Z1559 96),(R (R Z6956 u58 58) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),(R Z7429 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3572⟩,⟨⟨Z996,(R Z6298 u77 77),Z996,Z996⟩,⟨Z1796,Z7097,Z1796,Z1796⟩,⟨(R u113 Z2617 113),(R Z7560 u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4821⟩,⟨⟨Z1142,(R Z6622 u59 59),Z1142,Z1142⟩,⟨Z1963,(R (R Z7194 u74 74) u77 77),Z1963,Z1963⟩,⟨Z2787,(R (R (R Z7686 u58 58) u61 61) u122 122),Z2787,Z2787⟩,Z5104⟩⟩,⟨⟨⟨Z354,Z5337,Z354,Z354⟩,⟨(R Z1411 u75 75),Z6859,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2242,(R (R Z7341 u59 59) u75 75),Z2242,Z2242⟩,Z3248⟩,⟨⟨Z739,Z6045,Z739,Z739⟩,⟨(R u96 Z1602 96),Z7004,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R (R Z7477 u59 59) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3680⟩,⟨⟨Z1029,Z6381,Z1029,Z1029⟩,⟨Z1846,Z7132,Z1846,Z1846⟩,⟨Z2670,(R (R Z7594 u58 58) u122 122),Z2670,Z2670⟩,Z4932⟩,⟨⟨Z1167,(R (R Z6690 u58 58) u122 122),Z1167,Z1167⟩,⟨Z1994,(R Z7221 u74 74),Z1994,Z1994⟩,⟨Z2832,(R Z7757 u59 59),Z2832,Z2832⟩,Z5147⟩⟩,⟨⟨⟨Z478,Z5551,Z478,Z478⟩,⟨(R u96 Z1456 96),(R (R (R Z6882 u58 58) u61 61) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R Z7371 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6114,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),(R Z7030 u61 61),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z7503,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3858⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6458,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1869,(R Z7150 u59 59),Z1869,Z1869⟩,⟨(R u113 Z2720 113),(R (R Z7632 u59 59) u61 61),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z5015⟩,⟨⟨Z1193,Z6738,Z1193,Z1193⟩,⟨Z2019,(R (R (R Z7254 u58 58) u74 74) u122 122),Z2019,Z2019⟩,⟨Z2888,(R Z7775 u61 61),Z2888,Z2888⟩,Z5202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27398 ok27398)
