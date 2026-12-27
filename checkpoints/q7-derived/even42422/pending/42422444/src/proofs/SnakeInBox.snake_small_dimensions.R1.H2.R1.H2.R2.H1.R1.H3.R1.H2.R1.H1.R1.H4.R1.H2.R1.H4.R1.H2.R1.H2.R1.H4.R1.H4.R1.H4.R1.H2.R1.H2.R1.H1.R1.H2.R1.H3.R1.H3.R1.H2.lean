import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32551 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 7379535391378320605224) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829174317131) (lf 891803996489564198) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638241445) (lf 882795691481792534) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006483456327693) (lf 3260777) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879686313) (lf 9372026949020989390894) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 5682227753418909384712) (lf 7583965257) (lf 7583965257)) (node (lf 8523751503) (lf 8560172040397571784730) (lf 8523751503) (lf 8523751503))) (node (node (lf 679959) (lf 9371720687753653223440) (lf 679959) (lf 679959)) (node (lf 4094009373) (lf 9150548944137946316878) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415303) (lf 6051171644292049518604) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117028512710705334) (lf 137452107808836) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914386186381) (lf 9371783744745506291740) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853765) (lf 1157540562351046668) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369933) (lf 909805195020648462) (lf 8389369933) (lf 8389369933)) (lf 1153061709118423230))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 9150566937645734903848) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 14093533217) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 13556596758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6346382602072256233604) (lf 3162487) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515701) (lf 9150485880549023481910) (lf 1515701) (lf 1515701)) (node (lf 5839167571) (lf 9224011622776840503304) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9076897047244492931098) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519273092) (lf 9371909838938003128336) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8523341883) (lf 9150666042126304673878) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 7453178237092054122508) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360888) (lf 134155988795496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140627843104910) (lf 6862963501421172195358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486189767) (lf 1157536164438687758) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376054863) (lf 9224110705267177717774) (lf 6376054863) (lf 6376054863)) (lf 3350935))) (node (node (node (lf 1188989886728962057) (lf 3195211) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103915460010125) (lf 9371756733043346669614) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 1157536168062566468) (lf 13758931085) (lf 13758931085)) (node (lf 132506789159081) (lf 1108000964973576214) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577454263) (lf 8043708259921224646714) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230546) (lf 9076491713382424199176) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13724936101522781667380) (lf 8560172045895129923620) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 972878685320454280) (lf 7527046284777389129752) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 499745) (lf 141303619682337) (lf 499745) (lf 499745)) (node (lf 67626072694859) (lf 107761535320076) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140411) (lf 9076897078030818508882) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 160532187643941) (lf 7600959365160463040542) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259987013) (lf 111061479538710) (lf 57729259987013) (lf 57729259987013)) (node (lf 761945) (lf 137448483930126) (lf 761945) (lf 761945)) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697969049742) (lf 8043708253324154880046) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 1157559258209747018) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175161517) (lf 7231871359099246788634) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907356971112272592904) (lf 1144050657881211000) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622745) (lf 7896161336625625464904) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 7453367386077380771848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 7305793449980110340134) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008776331) (lf 6862900449926877265948) (lf 102815008776331) (lf 102815008776331)) (node (lf 1450145) (lf 1157536164036034568) (lf 1450145) (lf 1450145)) (node (lf 138003407855819) (lf 9076689873965052117004) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 161631833538599) (lf 9371927861033094037534) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147913) (lf 1157552657918656538) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777825) (lf 9224416950041839468558) (lf 1777825) (lf 1777825)) (lf 3440925)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 7896107275837910876200) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246157188972619) (lf 1157552658723962918) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16443547845) (lf 1044925280483049494) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3244399) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686377) (lf 9371765743541136310324) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 7305541231908302716936) (lf 14027448521) (lf 14027448521)) (node (lf 8523472943) (lf 7748524308352129875994) (lf 8523472943) (lf 8523472943))) (node (node (lf 14295474329) (lf 9371729694952907980816) (lf 14295474329) (lf 14295474329)) (node (lf 12685107373) (lf 9371927887421373104206) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571270) (lf 9395421196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393817) (lf 134153707094086) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414157133615939724) (lf 9371864809538799108124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7822338331541218279556) (lf 1157560353560641548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853197) (lf 1125977980355657742) (lf 14832853197) (lf 14832853197)) (lf 1056893))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 9372062974519473537064) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082885) (lf 15570108449) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361844068098088) (lf 16509747222) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7527046286980976582788) (lf 3309943) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16443220149) (lf 9150512902146787754038) (lf 16443220149) (lf 16443220149)) (node (lf 7718232147) (lf 882780298318888968) (lf 7718232147) (lf 7718232147)) (node (lf 7986896979) (lf 7231871364596804927524) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650343447) (lf 5829873772398985314328) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 9298239996915272777818) (lf 12819325111) (lf 12819325111)) (node (lf 14564384969) (lf 9224065668171392303116) (lf 14564384969) (lf 14564384969)) (node (lf 2056315) (lf 137455329034356) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 7600842271570151194654) (lf 270365) (lf 270365)) (node (lf 127007083520135) (lf 1107974028549603342) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967070935) (lf 7453232281387094294542) (lf 14967070935) (lf 14967070935)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 846773498580074636) (lf 9371765740242601426990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 1157559257807093828) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855486620552901755048) (lf 1126035154961088534) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697611) (lf 3506557) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655833) (lf 8855419042361449857082) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 91268592222216) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 7748524313849688014884) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 7527091320773662916632) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 1157503178686709768) (lf 1564861) (lf 1564861)) (node (lf 104575551798932480008470554) (lf 127552744914956) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 140204578791643)) (node (node (lf 99517145063557) (lf 9371846796239801221150) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 141302814277654) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194915959185433296928) (lf 9076680867865308987406) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326223))) (node (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 9371873826633658515502) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157552661676752978) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517037) (lf 9002758790178584969242) (lf 16980517037) (lf 16980517037))) (node (node (lf 79724190736521) (lf 6346382602065745772560) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 9298239987019668127816) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254295) (lf 8560181037701221892104) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798705064518622036022) (lf 7748524314949199642662) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 837756402579759242) (lf 9297870667660967264284) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1614019) (lf 1157559253780561928) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675210) (lf 9224281840953506480140) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599005)) (node (node (lf 100616656707719) (lf 7379481348182792060968) (lf 100616656707719) (lf 100616656707719)) (node (lf 119310502109321) (lf 1157516374705487908) (lf 119310502109321) (lf 119310502109321)) (node (lf 942187) (lf 738675003700232214) (lf 942187) (lf 942187)) (lf 3359007)))) (node (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 9371864816135868874792) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410282221707) (lf 13154656324) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638257863) (lf 11140382742) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (node (lf 1491124) (lf 9371909858729212428340) (lf 1491124) (lf 1491124)) (node (lf 16174948557) (lf 9076428662987640897544) (lf 16174948557) (lf 16174948557)) (node (lf 1648386739964330030) (lf 9224263834251578359834) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 14295474309) (lf 7600959357463881646096) (lf 14295474309) (lf 14295474309)) (node (lf 12685058205) (lf 9298276019115222040654) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568621101254) (lf 945832893064855564) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 113643749955258445950812216) (lf 127556905664586) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696838159) (lf 9150566931048665137180) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 747686058359308302) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 7231817309306648477710) (lf 16980353237) (lf 16980353237)) (lf 2105597))) (node (node (node (lf 1122313) (lf 3260743) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 7896107278036934131756) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980293) (lf 16375881844) (lf 13758980293) (lf 13758980293)) (node (lf 132506789404841) (lf 1098986069003108374) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443187381) (lf 9371927874227233570870) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739748034) (lf 1107960283042856968) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528306159669) (lf 108862657576996) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838725143) (lf 6641539518842936737816) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 9298276037806919712880) (lf 12819292335) (lf 12819292335)) (node (lf 16711885013) (lf 91268860657676) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 9224281871739832057924) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319069) (lf 8043591150937750011934) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 141298384551958) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967038159) (lf 9224119712466432475150) (lf 14967038159) (lf 14967038159)) (lf 3211529))) (node (node (node (lf 110510650499205) (lf 3293523) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 9297996778346138517550) (lf 4228243495) (lf 4228243495)) (node (lf 52232104534031) (lf 1157536168196784198) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925227) (lf 7305649328194964455450) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825541145) (lf 9150666026733141884986) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 107761266884616) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982748852) (lf 107763280150566) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6107160603) (lf 9371864807339775852568) (lf 6107160603) (lf 6107160603)) (node (lf 2105535) (lf 747686057956655112) (lf 2105535) (lf 2105535)) (node (lf 121510733439131) (lf 7305793435686459179020) (lf 121510733439131) (lf 121510733439131)) (lf 1144052860663447770)) (node (node (lf 1026919682631073957) (lf 8043708244528061857822) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455614661) (lf 10335035418) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105567) (lf 9224263827654508593166) (lf 2105567) (lf 2105567)) (lf 3490065))) (node (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 8855401021365870575662) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728590) (lf 1157559260223012968) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980222125) (lf 108861986488346) (lf 16980222125) (lf 16980222125))) (node (node (lf 114910844559503) (lf 9371648630159615164432) (lf 114910844559503) (lf 114910844559503)) (node (lf 16845873339) (lf 9372081006510169096264) (lf 16845873339) (lf 16845873339)) (node (lf 47834326425623) (lf 8560199052099731406856) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775440055) (lf 9224471006431507546150) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 981886983952621706) (lf 7379472334386467536924) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1613893) (lf 725164211797442572) (lf 1613893) (lf 1613893)) (node (lf 9224362949183415074970) (lf 9076897039547911536652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2089087)) (node (node (lf 127005875364007) (lf 8855220874082240544808) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443769540) (lf 1157552658589745188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876163) (lf 891797393312530454) (lf 1876163) (lf 1876163)) (lf 3309861)))) (node (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 8043744278822639026216) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058123378647646346) (lf 17248600134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15503777959) (lf 1107976775717404694) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 3506545) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299813) (lf 9372080995515052818484) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 78074452492296) (lf 16174948497) (lf 16174948497)) (node (lf 16175145137) (lf 9076743924857162055706) (lf 16175145137) (lf 16175145137))) (node (node (lf 116558702772356) (lf 9371864802941729341456) (lf 116558702772356) (lf 116558702772356)) (node (lf 1564735) (lf 9371927890719907987540) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 1125976880844029964) (lf 5973401625) (lf 5973401625)) (node (lf 136905775456473) (lf 127557442535506) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014032031887) (lf 9372062967922403770396) (lf 105014032031887) (lf 105014032031887)) (node (lf 179225630408775) (lf 17248141326) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353181) (lf 9076491716680959082510) (lf 16980353181) (lf 16980353181)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 9372026947921477763116) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13758980237) (lf 16778215457) (lf 13758980237) (lf 13758980237)) (node (lf 136904835899561) (lf 1044946171204288534) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1216014783430770703) (lf 3195259) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 9372080996614564446262) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 134151425392676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210760) (lf 7822131139562495524888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 88520082333708) (lf 17114325167) (lf 17114325167)) (node (lf 16711884953) (lf 7748380185467472363532) (lf 16711884953) (lf 16711884953)) (node (lf 114248139091603013227069498) (lf 9224281872839343685702) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 29140078370853) (lf 8043600158137004769310) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 2105366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14966972575) (lf 115458251046926) (lf 14966972575) (lf 14966972575)) (lf 3178765))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697969049742) (lf 9371846805035894243374) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 1157560357452955718) (lf 5302181903) (lf 5302181903)) (node (lf 2056427) (lf 9002749782979330211866) (lf 2056427) (lf 2056427))) (node (node (lf 7600842271574514024582) (lf 1144024269602144328) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639145) (lf 9371864833728054919240) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 127552476479496) (lf 16443449557) (lf 16443449557)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 9372062965723380514840) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 17248092168) (lf 2105533) (lf 2105533)) (node (lf 138003676356819) (lf 9076680866765797359628) (lf 138003676356819) (lf 138003676356819)) (lf 1135045110511911098)) (node (node (lf 1368103) (lf 8043744273325080887326) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1157532866709061658) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105565) (lf 9076707889463073259534) (lf 2105565) (lf 2105565)) (lf 3473689))) (node (node (node (lf 24740957921293) (lf 3309923) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 9298140893534214635566) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 1157562559563251828) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063197843628) (lf 134150754304026) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 7674638256168252850316) (lf 8043492064049366286352) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 9372026965513663807564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 9002956938666584981512) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 115461874925636) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280076) (lf 9371720694350722990108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521434181) (lf 1157533965281181708) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369947) (lf 747675606019391502) (lf 8389369947) (lf 8389369947)) (lf 115457138711704186634616894)) (node (node (lf 1035927981128999046) (lf 7379517376979811090472) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769480) (lf 1157562554194542628) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128658297356482) (lf 1107970178647539734) (lf 128658297356482) (lf 128658297356482)) (lf 3227943))))) (node (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 8855274917277769089064) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1157533967026012198) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 891802890870751254) (lf 2007269) (lf 2007269))) (node (node (lf 1207006484530069517) (lf 3309929) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686289) (lf 9298276001523035996206) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 6124949611188743929864) (lf 5436416017) (lf 5436416017)) (node (lf 8523751471) (lf 9002893898167406329882) (lf 8523751471) (lf 8523751471))) (node (node (lf 679963) (lf 7379481334988652527632) (lf 679963) (lf 679963)) (node (lf 8389107757) (lf 9371909873022863589454) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 9076437672385918910476) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050110474928310) (lf 111063962566726) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 121506572230797) (lf 9371846795140289593372) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377247941) (lf 1157552656979132428) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241755165) (lf 1044913185855029262) (lf 6241755165) (lf 6241755165)) (lf 1153061708849987774))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094493458500) (lf 14094180434) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129453998121) (lf 14093533206) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7526974222789667537028) (lf 3211639) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443187381) (lf 9371846809433940754486) (lf 16443187381) (lf 16443187381)) (node (lf 6107603027) (lf 738665108095549448) (lf 6107603027) (lf 6107603027)) (node (lf 8255348851) (lf 9224470999834437779482) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080579607) (lf 9372026932528314974224) (lf 2080579607) (lf 2080579607)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 8559982881516640485388) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 135255500439656) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 999903581619609742) (lf 7527046288075924013086) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113812943986823) (lf 1157552657113350158) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604055) (lf 91268994875406) (lf 8523604055) (lf 8523604055)) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992677) (lf 7600878309163263246382) (lf 12684992677) (lf 12684992677)) (node (lf 14832738445) (lf 945863684692525124) (lf 14832738445) (lf 14832738445)) (node (lf 136904835670185) (lf 1126015363751493654) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577388711) (lf 8855364999165921312826) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230532) (lf 9224065665972369047560) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104933028053) (lf 9002893903664964468772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 7600842268271616311320) (lf 1269787) (lf 1269787)) (node (lf 466993) (lf 630578716837249032) (lf 466993) (lf 466993)) (node (lf 50033349713947) (lf 108861046964236) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067163867) (lf 9224471030620763357266) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 160532187676709) (lf 7896107270340352737310) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 141300800765974) (lf 40136939708425) (lf 40136939708425)) (node (lf 761937) (lf 7305793436785970806798) (lf 761937) (lf 761937)) (lf 3211535))) (node (node (node (lf 7379454317793297612932) (lf 3375457) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 104465350049934) (lf 8855364992568851546158) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609439695047) (lf 1107996569813041226) (lf 122609439695047) (lf 122609439695047)) (node (lf 15772262573) (lf 7305658335394219212826) (lf 15772262573) (lf 15772262573))) (node (node (lf 82209907429036952849072140) (lf 1144052856904466556) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 9371900862525073948744) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 7748515291257270468616) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 8560172046994641551398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194820747) (lf 7526983236581629083676) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105521) (lf 1157540562082611208) (lf 2105521) (lf 2105521)) (node (lf 120410684874907) (lf 9224263826554996965388) (lf 120410684874907) (lf 120410684874907)) (lf 14020102025499227422780)) (node (node (lf 100617059377319) (lf 9372026940224896368670) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 1157559254988521498) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105553) (lf 9076897040647423164430) (lf 2105553) (lf 2105553)) (lf 3473693)))) (node (node (node (node (lf 1597579) (lf 3506477) (lf 1597579) (lf 1597579)) (node (lf 89462576903014139050622984) (lf 8855337967672552390696) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416455883) (lf 1157559255793827878) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 1098968476816801814) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3285391) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686353) (lf 9371846808334429126708) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 7453115184498247565320) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740367212622) (lf 8560181047596826542106) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 12147957893) (lf 9371756716550672252944) (lf 12147957893) (lf 12147957893)) (node (lf 12685107357) (lf 9150666037728258162766) (lf 12685107357) (lf 12685107357)) (node (lf 999917878962176198) (lf 882782497342144524) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528440393785) (lf 135253218738246) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 17044242358287) (lf 9371900838335818137628) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412634141899923931268) (lf 88520215674894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353243) (lf 6051225688587089690638) (lf 16980353243) (lf 16980353243)) (lf 1056889))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 9372080988917983051816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027432139) (lf 15570575464) (lf 14027432139) (lf 14027432139)) (node (lf 1621357445551554600) (lf 16778215446) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1171471) (lf 3342711) (lf 1171471) (lf 1171471)) (node (lf 1482917) (lf 9371873831031705026614) (lf 1482917) (lf 1482917)) (node (lf 7718264915) (lf 891787497707847688) (lf 7718264915) (lf 7718264915)) (node (lf 8255332435) (lf 9076545771971115532324) (lf 8255332435) (lf 8255332435))) (node (node (lf 47830836387863) (lf 6346382606463792283672) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 9372026973210245202010) (lf 12819325103) (lf 12819325103)) (node (lf 16711885015) (lf 90169349013516) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979507) (lf 137455463252086) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 270361) (lf 8043564129339985739806) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 1157560353694859278) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 8560036925811680657422) (lf 14967070927) (lf 14967070927)) (lf 3547567))) (node (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 7600896323561772761134) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 1157560357318737988) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150634525732254580904) (lf 6125057707475405668378) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639543) (lf 9150566947541339553850) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 7305658325498614562824) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 7748542328248197529636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 9371765728147973521432) (lf 6107144219) (lf 6107144219)) (node (lf 1564857) (lf 141296371154952) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357961242) (lf 134149814779916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140204578791611)) (node (node (lf 99517413499013) (lf 8043699237328807100446) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 141303619682326) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 9224254820455253835790) (lf 1827037) (lf 1827037)) (lf 3408145))) (node (node (node (lf 10403029131) (lf 3490145) (lf 10403029131) (lf 10403029131)) (node (lf 7583703087) (lf 8855392014166615818286) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728646) (lf 1157559258746617938) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16174915757) (lf 9076545766473557393434) (lf 16174915757) (lf 16174915757))) (node (node (lf 97316511015053) (lf 6420169578360718196752) (lf 97316511015053) (lf 97316511015053)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 9002902895471056437256) (lf 52232641470535) (lf 52232641470535)) (node (lf 13798732086116386258998) (lf 9224281855247157641254) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 981871590655615114) (lf 9371657643955939688476) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1630403) (lf 1107974028146950152) (lf 1630403) (lf 1630403)) (node (lf 8191345281055680184474) (lf 8560235083095773691916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980598973)) (node (node (lf 127005875314855) (lf 7600842277067709333544) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595131529) (lf 11006148641) (lf 128106595131529) (lf 128106595131529)) (node (lf 23757471850) (lf 747682203089190934) (lf 23757471850) (lf 23757471850)) (lf 3522847)))) (node (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 8855364989270316662824) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226456770) (lf 17248583748) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15638257831) (lf 882796790993436694) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3441009) (lf 95117487743109) (lf 95117487743109)) (node (lf 1523892) (lf 9371927873127721943092) (lf 1523892) (lf 1523892)) (node (lf 14027432081) (lf 639585915353808904) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 9224281848650087874586) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 8043681215233716191248) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 9372062995410194464846) (lf 16980091061) (lf 16980091061)) (node (lf 1108007568553951430) (lf 1044912086343401484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 134153975529546) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882882575) (lf 9298140883638609985564) (lf 52228882882575) (lf 52228882882575)) (node (lf 47834058006599) (lf 1157516373229092878) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 7305604285601620901902) (lf 14832803997) (lf 14832803997)) (lf 2105593))) (node (node (node (lf 22541666230281) (lf 3293511) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 17248977012) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 1107993268392067094) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863667727) (lf 3473785) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443154597) (lf 9150666024534118629430) (lf 16443154597) (lf 16443154597)) (node (lf 117661972979906) (lf 6051225685288554807304) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727597867093) (lf 111061680865316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 6715326495137909162008) (lf 5838921751) (lf 5838921751)) (node (lf 12819292319) (lf 9372063014101892137072) (lf 12819292319) (lf 12819292319)) (node (lf 14564368537) (lf 7231871351402665394188) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 8560235113882099269700) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 7379517371482252951582) (lf 1319065) (lf 1319065)) (node (lf 7896134315035445444742) (lf 270358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587351) (lf 107761669537806) (lf 17114587351) (lf 17114587351)) (lf 3227913))) (node (node (node (lf 110512261111941) (lf 3342675) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154436111) (lf 7600959373956556062766) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 1157540566243360838) (lf 5302214671) (lf 5302214671)) (node (lf 1007723) (lf 7453223280784909303834) (lf 1007723) (lf 1007723))) (node (node (lf 7600842263877932630150) (lf 981891931754414110) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 9298239979323086733370) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 108860778528776) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982617780) (lf 108862791794726) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738740763) (lf 9371873814539030609944) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 1157516372826439688) (lf 1548473) (lf 1548473)) (node (lf 138003542139083) (lf 7748515293456293724172) (lf 138003542139083) (lf 138003542139083)) (lf 1144052860663447738)) (node (node (lf 1026915284316102788) (lf 8855364983772758523934) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119310502125765) (lf 10805788698) (lf 119310502125765) (lf 119310502125765)) (node (lf 1826977) (lf 7748542316153569624078) (lf 1826977) (lf 1826977)) (lf 3375385))) (node (node (node (lf 13624369291) (lf 3195235) (lf 13624369291) (lf 13624369291)) (node (lf 3288670225) (lf 9150548926545760272430) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 1157560359734657128) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135039063198040268) (lf 111061009776666) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 97316510998665) (lf 6346391609265000529936) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325083) (lf 9371873843126332932172) (lf 12819325083) (lf 12819325083)) (node (lf 65426781003799) (lf 9076707886164538376200) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 9224480013630762303526) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 7527046286976412385308) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9395511308) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956382669815962) (lf 9224470992137856385036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8523833463)) (node (node (lf 819750800968704134) (lf 9150368779262130241576) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7969930299079227113608) (lf 1157559255659610148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925351) (lf 945840589646282774) (lf 1925351) (lf 1925351)) (lf 3326245)))) (node (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 8855401018067335692328) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 13556596769) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1108013067185733798) (lf 1125991174495322134) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460931514421) (lf 9371783759039157452854) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 7231763262812585050120) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 9224317877447106904090) (lf 16174948529) (lf 16174948529))) (node (node (lf 116560313417880) (lf 7896134284241535614992) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 9372026969911710318676) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 6125012663782550487052) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456441) (lf 134154512400466) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122606218076303) (lf 9372080982320913285148) (lf 122606218076303) (lf 122606218076303)) (node (lf 179226167279687) (lf 891801246435426318) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376087639) (lf 90169483231246) (lf 6376087639) (lf 6376087639)) (lf 3252619))) (node (node (node (lf 1188972293469110281) (lf 3457353) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432133) (lf 16778535034) (lf 14027432133) (lf 14027432133)) (node (lf 128108474212521) (lf 1098989367538040854) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577405111) (lf 8855337977568157040698) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158341) (lf 7748326140072920563720) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 135250937036836) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10330573028833030774792) (lf 8043492068447412797464) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 141300532297761) (lf 17114325151) (lf 17114325151)) (node (lf 1794139) (lf 9002758782482003574796) (lf 1794139) (lf 1794139)) (node (lf 114248065300118170422165562) (lf 9224317903835385970762) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1315079681447624741) (lf 9371765731446508404766) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 107762944606230) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 127552879132686) (lf 17114587295) (lf 17114587295)) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 104465417232550) (lf 9371864819434403758126) (lf 104465417232550) (lf 104465417232550)) (node (lf 6375989263) (lf 1157562556476244038) (lf 6375989263) (lf 6375989263)) (node (lf 1925323) (lf 9076536759274302636058) (lf 1925323) (lf 1925323))) (node (node (lf 1187857) (lf 1144026468625399884) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 8855365006862502707272) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 134149546344456) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511283) (lf 134151559610406) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 102814874558603) (lf 9372080980121890029592) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515697) (lf 1157532865501102088) (lf 1515697) (lf 1515697)) (node (lf 122610245066907) (lf 7748524300655548481548) (lf 122610245066907) (lf 122610245066907)) (lf 1144052309766652090)) (node (node (lf 30239724216359) (lf 8855419026968287068190) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 1157533966220705818) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 9224281842053018107918) (lf 1810593) (lf 1810593)) (lf 3490073))) (node (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 9371927869829187059758) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 1126035157578367094) (lf 7583965263) (lf 7583965263)) (node (lf 1135035764260307116) (lf 135250265948186) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 7674638256168252850312) (lf 7379454313390888255504) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 9372062994310682837068) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215052822) (lf 9076743914961557405704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371723990) (lf 127556503011396) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164998020239958028) (lf 7527055294175667142684) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 178126521466949) (lf 945832893064945676) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241820749) (lf 9529638926) (lf 6241820749) (lf 6241820749)) (lf 1153061709118619870)) (node (node (lf 1035927981531652230) (lf 8855256902879259574312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443753096) (lf 11141390374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908965) (lf 1125984577425457174) (lf 1908965) (lf 1908965)) (lf 3260711))))) (node (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 9150422822457658785832) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156383649867) (lf 909818394999078950) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1876165) (lf 909817289648668694) (lf 1876165) (lf 1876165))) (node (node (lf 1207006484530167821) (lf 3342697) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686381) (lf 9372062977818008420398) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 76974940848136) (lf 7583965201) (lf 7583965201)) (node (lf 7583948847) (lf 9076680874462378754074) (lf 7583948847) (lf 7583948847))) (node (node (lf 10537345157) (lf 7600842263873569800208) (lf 10537345157) (lf 10537345157)) (node (lf 8389107741) (lf 8855419053356566134862) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 693631310174011404) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 115462009143366) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 8043699236229295472668) (lf 12684861581) (lf 12684861581)) (node (lf 117111747289221) (lf 1098955282677243916) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369885) (lf 1098956382188781582) (lf 8389369885) (lf 8389369885)) (lf 2105473))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 9298239969427482083368) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052440094493458444) (lf 14093918290) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 15570108438) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685058213) (lf 9371864823832450269238) (lf 12685058213) (lf 12685058213)) (node (lf 7718215763) (lf 747672307484508168) (lf 7718215763) (lf 7718215763)) (node (lf 7852679251) (lf 9224480007033692536858) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 9372062961325334003728) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 9372062999808240975958) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 9002704739286475030540) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 137454523727976) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1318945) (lf 8043555122140730982430) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1098966829294845966) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054815) (lf 7231871352502177021966) (lf 6376054815) (lf 6376054815)) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611185293) (lf 7896026214343152943150) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 1157540566109143108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 1108019656671526934) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 3441021) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 9298086856935755857978) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307530437) (lf 90169080578056) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028021) (lf 9076680879959936892964) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2080612379) (lf 7895990173451506008088) (lf 2080612379) (lf 2080612379)) (node (lf 401441) (lf 630578723279699976) (lf 401441) (lf 401441)) (node (lf 67626072694811) (lf 111060070252556) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067163835) (lf 9224480037820018114642) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 99517413531813) (lf 8043681222930297585694) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 141301337702422) (lf 48933166964745) (lf 48933166964745)) (node (lf 729169) (lf 7453367389375915655182) (lf 729169) (lf 729169)) (lf 3244303))) (node (node (node (lf 7379454317793767399558) (lf 3408225) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450033) (lf 9150512897748741242926) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1157560357721391178) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175112365) (lf 7748380193164053757978) (lf 16175112365) (lf 16175112365))) (node (node (lf 82209907429036952849072136) (lf 7526956208386795044880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 8855401035659521736776) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 9076680864566774104072) (lf 48934106587159) (lf 48934106587159)) (node (lf 13798732086666477846614) (lf 9076680881059448520742) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 120409073901723) (lf 8043492070646436053020) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 1044923633363648520) (lf 2105505) (lf 2105505)) (node (lf 138003407855771) (lf 9002920912068589207564) (lf 138003407855771) (lf 138003407855771)) (lf 14020102025498824769596)) (node (node (lf 96218610196615) (lf 9372062969021915398174) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 1157560354500165658) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 9224470993237368012814) (lf 1712289) (lf 1712289)) (lf 3490077)))) (node (node (node (node (lf 106661890015364) (lf 3391797) (lf 106661890015364) (lf 106661890015364)) (node (lf 89464347826477860678565896) (lf 9298059825442386935848) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129206509478091) (lf 1157562554328760358) (lf 129206509478091) (lf 129206509478091)) (node (lf 15369543845) (lf 1107975676205760534) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 3309935) (lf 112710479093899) (lf 112710479093899)) (node (lf 12550856885) (lf 9371864822732938641460) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 7748263089678137262088) (lf 14027448465) (lf 14027448465)) (node (lf 1648386740367212590) (lf 9002902905366661087258) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 14295670937) (lf 9371765723749927010320) (lf 14295670937) (lf 14295670937)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 1108007568621101266) (lf 891789696731103244) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528306077785) (lf 137452242026566) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 34636696870927) (lf 9371909845535072895004) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670170696942895236) (lf 141296773808142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832853149) (lf 6125012664882062114830) (lf 14832853149) (lf 14832853149)) (lf 1056881))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 9371765739143089799212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 17248878696) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361843598065704) (lf 909834881834975254) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603766799) (lf 3408249) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154597) (lf 9371900852629469298742) (lf 16443154597) (lf 16443154597)) (node (lf 12470512453668972429395) (lf 909801896485765128) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2007157) (lf 9224119724561060380708) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 7526974227183351070744) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 9372063002007264231514) (lf 12819325087) (lf 12819325087)) (node (lf 14564384921) (lf 7305649320498383061004) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979499) (lf 9002902928456405270596) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270353) (lf 8855220868584682405918) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 141297579147286) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587355) (lf 9002758783581515202574) (lf 17114587355) (lf 17114587355)) (lf 3383707))) (node (node (node (lf 110512261111943) (lf 3490125) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189316623) (lf 8043618181331607306286) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214727) (lf 1157562556342026308) (lf 5302214727) (lf 5302214727)) (node (lf 9150666052579047833768) (lf 90170288537626) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639449) (lf 9298140900131284402234) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 7748380183268449107976) (lf 14832804051) (lf 14832804051)) (node (lf 139104664330421) (lf 9224281854147646013476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 9150485864056349065240) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 1157509775756574728) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 135249326424076) (lf 121510733439179) (lf 121510733439179)) (lf 140204578660539)) (node (node (lf 125906229502117) (lf 9371864810638310735902) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 141303753916438) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827033) (lf 7748524301755060109326) (lf 1827033) (lf 1827033)) (lf 3440913))) (node (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 9150539919346505515054) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 1157560358258262098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980418765) (lf 9224119719063502241818) (lf 16980418765) (lf 16980418765))) (node (node (lf 114908697059469) (lf 7379400270195359711248) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624193450011) (lf 9298276015816687157320) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470487) (lf 9076689871766028861448) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672215) (lf 8560235097389424853030) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952629915) (lf 8043537106642709839900) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663171) (lf 1157560353292206088) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675162) (lf 9002956940865608237068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549853)) (node (node (lf 127004935774343) (lf 7895990182247599030312) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 11007172644) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892581) (lf 10334978070) (lf 1892581) (lf 1892581)) (lf 3178789)))) (node (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 9150512894450206359592) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043708269824413548682) (lf 13288128545) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781959) (lf 891803990382395414) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3457393) (lf 112709673787525) (lf 112709673787525)) (node (lf 1523894) (lf 9372026952319524274228) (lf 1523894) (lf 1523894)) (node (lf 16174948553) (lf 5682236760618164142088) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161131920359472) (lf 8560235090792355086362) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295670917) (lf 9371846788543219826704) (lf 14295670917) (lf 14295670917)) (node (lf 12684992669) (lf 9372081009808703979598) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 1098955282677153804) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 135253487173706) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550798358) (lf 9371927859933582409756) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 9529729038) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 8559982882616152113166) (lf 16980353229) (lf 16980353229)) (lf 2105585))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124849165) (lf 9371846803936382615596) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738507) (lf 16510099574) (lf 14832738507) (lf 14832738507)) (node (lf 128108608430249) (lf 1126007667169984534) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1216014782356914191) (lf 3506553) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 119860996235458) (lf 84671522357256) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867061) (lf 115459727441956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 7526983234382605828120) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 9372081028500401651824) (lf 17114325175) (lf 17114325175)) (node (lf 16711885001) (lf 7305658327697637818380) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 9076743947946906239044) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319057) (lf 7527091324072197799966) (lf 1319057) (lf 1319057)) (node (lf 8486430125394151096454) (lf 1318934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038111) (lf 108861181181966) (lf 14967038111) (lf 14967038111)) (lf 3293449))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524477583) (lf 8855337970971087274030) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1157552660871446598) (lf 6375989319) (lf 6375989319)) (node (lf 876619) (lf 7748371185964799000602) (lf 876619) (lf 876619))) (node (node (lf 7600842271574581174410) (lf 927848737299611694) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639513) (lf 9372026955618059157562) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 111059801817096) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117027413064843444) (lf 111061815083046) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6107389979) (lf 9371900836136794882072) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 9127075848) (lf 1548465) (lf 1548465)) (node (lf 138003542139035) (lf 8560172032700990390284) (lf 138003542139035) (lf 138003542139035)) (lf 1144052860663316666)) (node (node (lf 1026919682362613892) (lf 9371873817837565493278) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147973) (lf 17248239642) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810649) (lf 8560199055398266290190) (lf 1810649) (lf 1810649)) (lf 3408153))) (node (node (node (lf 909811796654784651) (lf 3228003) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703081) (lf 9371909855430677545006) (lf 7583703081) (lf 7583703081)) (node (lf 999912930287337614) (lf 1157562558757945448) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135039063198040236) (lf 115459056353306) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 114908697043081) (lf 7379409277394614468624) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845889723) (lf 9371900864724097204300) (lf 16845889723) (lf 16845889723)) (node (lf 52232641372183) (lf 9224281838754483224584) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310323383) (lf 108864805060676) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51129237069837) (lf 7895981168451274506268) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 10805673996) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869909) (lf 9224479999337111142412) (lf 6241869909) (lf 6241869909)) (lf 8523800671)) (node (node (lf 1035927981531660455) (lf 9297942731852075089960) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560226109437932765320) (lf 1157560355171254308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892547) (lf 1044919782924828694) (lf 1892547) (lf 1892547)) (lf 3162407)))) (node (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 128105521160359) (lf 9150548923247225389096) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 13557309514) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 13153894422) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3277173) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950966136868) (lf 7896107283534492270646) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 7453124191697502322696) (lf 50033618231379) (lf 50033618231379)) (node (lf 132506789224625) (lf 9076843004048964386842) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 116560313385092) (lf 9371873810140984098832) (lf 116560313385092) (lf 116560313385092)) (node (lf 4228341807) (lf 9372062998708729348180) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 84671790792716) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 135254024044626) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 855771900802187406) (lf 8043537107742221467678) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 179226167328839) (lf 1157533965415399438) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087631) (lf 7231862345302922264590) (lf 6376087631) (lf 6376087631)) (lf 3285391))) (node (node (node (lf 1188989885655154697) (lf 3490121) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686309) (lf 9372080991117006307372) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 17249026170) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803273) (lf 1107996566926999574) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113809185431691) (lf 3244411) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669479) (lf 8043699252721969889338) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 8559982879317617229832) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681396) (lf 137449960325156) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12416393353) (lf 9150296712871999160344) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 141300800765985) (lf 516153) (lf 516153)) (node (lf 52232909905947) (lf 9076545758776975998988) (lf 52232909905947) (lf 52232909905947)) (node (lf 114248139087094465260372026) (lf 9076897073632771997770) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1315079681447624741) (lf 8043618172535514284062) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535120453701) (lf 141300398063638) (lf 44535120453701) (lf 44535120453701)) (node (lf 778333) (lf 134149948997646) (lf 778333) (lf 778333)) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96768768655502) (lf 7822347324439237607470) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858300615) (lf 1157540566511796298) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 9224110711864247484442) (lf 16846250187) (lf 16846250187))) (node (node (lf 9346855575561) (lf 1117010368419266646) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 9150512912042392404040) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 135249057988616) (lf 14832804037) (lf 14832804037)) (node (lf 69827109511255) (lf 135251071254566) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407060603019) (lf 6346391615862070296604) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515681) (lf 1157533965012746248) (lf 1515681) (lf 1515681)) (node (lf 122610245001371) (lf 8560181039900245147660) (lf 122610245001371) (lf 122610245001371)) (lf 2072701)) (node (node (lf 161631296618535) (lf 9150566932148176764958) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906183) (lf 909815645750247450) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 8560235084195285319694) (lf 1777873) (lf 1777873)) (lf 3375389))) (node (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 9150666020136072118318) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 1157562559697469558) (lf 7583965261) (lf 7583965261)) (node (lf 1135039062795190444) (lf 137449289236506) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 7674638256168252833928) (lf 6862963493724590800912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 9372081008709192351820) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748167) (lf 9224317867551502254088) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371723958) (lf 134153572876356) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10537361549) (lf 9371765730346996776988) (lf 10537361549) (lf 10537361549)) (node (lf 117111747322053) (lf 945844441829752844) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 882783596853772302) (lf 8389369941) (lf 8389369941)) (lf 1153061709118619838)) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 17248337958) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 747687700647411734) (lf 16443580645) (lf 16443580645)) (lf 3309863))))) (node (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 7600959370658021179432) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246157188956235) (lf 1157540564095877158) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1876133) (lf 945846087204503574) (lf 1876133) (lf 1876133))) (node (node (lf 95117487743115) (lf 3211631) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653521) (lf 9372080992216517935150) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 7231754255613330292744) (lf 14027448525) (lf 14027448525)) (node (lf 8523702319) (lf 9224254827052323602458) (lf 8523702319) (lf 8523702319))) (node (node (lf 12147990681) (lf 8855220860888101011472) (lf 12147990681) (lf 12147990681)) (node (lf 12685107381) (lf 9298140911126400680014) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 747674506507763724) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 127556637229126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832607389) (lf 8855355975473992138780) (lf 14832607389) (lf 14832607389)) (node (lf 8412670172896167502018) (lf 1157559254048997388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853205) (lf 1107963581577740302) (lf 14832853205) (lf 14832853205)) (lf 1056895))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 9372026945722454507560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249052440094493409292) (lf 17248698450) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621361844068098120) (lf 16375513110) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7527046286980775231620) (lf 3277175) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548469) (lf 7896134305132256542774) (lf 1548469) (lf 1548469)) (node (lf 6107619411) (lf 9126985736) (lf 6107619411) (lf 6107619411)) (node (lf 8255365235) (lf 91270471270436) (lf 8255365235) (lf 8255365235))) (node (node (lf 5838675991) (lf 9372080975723843518480) (lf 5838675991) (lf 5838675991)) (node (lf 4228243487) (lf 9372081014206750490710) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 9076491715581447454732) (lf 14564384981) (lf 14564384981)) (node (lf 9445854496202495295672) (lf 135256305746036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270367) (lf 7379481342685233922078) (lf 270367) (lf 270367)) (node (lf 118210990497927) (lf 1157559254183215118) (lf 118210990497927) (lf 118210990497927)) (node (lf 6375989279) (lf 7305658328797149446158) (lf 6375989279) (lf 6375989279)) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (node (lf 12684992653) (lf 9150404811357684154414) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1157552660737228868) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 1126034055449444374) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955787) (lf 3473789) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655861) (lf 9371873833230728282170) (lf 3825655861) (lf 3825655861)) (node (lf 14564368595) (lf 7305649318299359805448) (lf 14564368595) (lf 14564368595)) (node (lf 136905641205973) (lf 7453376408669798318116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 32437673631771) (lf 9371729699350954491928) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 1157502079175065608) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072629275) (lf 115458116829196) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067032763) (lf 9224480056511715786868) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 95119098552453) (lf 9150485867354883948574) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 127554154201110) (lf 57729259986953) (lf 57729259986953)) (node (lf 663585) (lf 9002893891570336563214) (lf 663585) (lf 663585)) (lf 3293455))) (node (node (node (lf 7379454317793767399556) (lf 3440993) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288719405) (lf 9298086850338686091310) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 1157562556744679498) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980517069) (lf 8560036932408750424090) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849055752) (lf 5829873768000938803216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 9150548940839411433544) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 7748524298456525225992) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086666477846582) (lf 9224254833649393369126) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 120409073868939) (lf 9150296715071022415900) (lf 120409073868939) (lf 120409073868939)) (node (lf 9445588753034933305504) (lf 1157552656710696968) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407790235) (lf 9076707888363561631756) (lf 138003407790235) (lf 138003407790235)) (lf 16980599029)) (node (node (lf 127005338443943) (lf 9372080983420424912926) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 1157562553523453978) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445732885817342951584) (lf 9224480000436622770190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522845)))) (node (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 9371846801737359360040) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455051) (lf 13153894433) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577798375) (lf 1125990074983677974) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3342703) (lf 112711552835723) (lf 112711552835723)) (node (lf 12483739828) (lf 9371873829932193398836) (lf 12483739828) (lf 12483739828)) (node (lf 14027432137) (lf 9002641686692668473352) (lf 14027432137) (lf 14027432137)) (node (lf 1648379043382935598) (lf 9076689881661633511450) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 12147990661) (lf 7527109330774125920272) (lf 12147990661) (lf 12147990661)) (node (lf 12685058221) (lf 9372026966613175435342) (lf 12685058221) (lf 12685058221)) (node (lf 1108004270019068102) (lf 909804095509020684) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528306077753) (lf 115462277578826) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 8412670172895966150788) (lf 1157509776159227918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832804045) (lf 84671925010446) (lf 14832804045) (lf 14832804045)) (lf 2105599))) (node (node (node (lf 891803995215036551) (lf 3227975) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 8560118009301034123400) (lf 7527109346167288709164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849541) (lf 16375513121) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404873) (lf 1044942872669356054) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (node (lf 2007221) (lf 9371909859828724056118) (lf 2007221) (lf 2007221)) (node (lf 120410953392339) (lf 945830694041600008) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159701) (lf 107763145932836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691241495) (lf 8043483061248158040088) (lf 3691241495) (lf 3691241495)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 14564368585) (lf 8560027917512914272268) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 9076689904751377694788) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319071) (lf 9371729702649489375262) (lf 1319071) (lf 1319071)) (node (lf 127008023044231) (lf 90170758299670) (lf 127008023044231) (lf 127008023044231)) (node (lf 14967070879) (lf 9076545759876487626766) (lf 14967070879) (lf 14967070879)) (lf 3178761))) (node (node (node (lf 92918464454789) (lf 3277139) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719399) (lf 8855274920576303972398) (lf 3288719399) (lf 3288719399)) (node (lf 43435743043599) (lf 909835987185123398) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 7231862351899992031258) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 9076545756577952743432) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982748884) (lf 9224317882944665042980) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3959676955) (lf 9371846792941266337816) (lf 3959676955) (lf 3959676955)) (node (lf 1564833) (lf 1157515273314795528) (lf 1564833) (lf 1564833)) (node (lf 138003542139091) (lf 137448349712396) (lf 138003542139091) (lf 138003542139091)) (lf 138004481663163)) (node (node (lf 810742502202318980) (lf 7896134291938117009438) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485877768) (lf 738678859909857306) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827025) (lf 8560181040999756775438) (lf 1827025) (lf 1827025)) (lf 3457297))) (node (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 9371900848231422787630) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 1157562557281550418) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15369609389) (lf 107762474844186) (lf 15369609389) (lf 15369609389))) (node (node (lf 97316511015049) (lf 8855139796094808195088) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107355) (lf 9372062992111659581512) (lf 12685107355) (lf 12685107355)) (node (lf 65426781003847) (lf 7748542312855034740744) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 9076897053841562697766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983818403978) (lf 6862963500321660567580) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1728707) (lf 1125988426656464904) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029609626) (lf 9076743917160580661260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124)) (node (node (lf 100617059360903) (lf 8043564134837543878696) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906121) (lf 17248321572) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925349) (lf 882790193923571734) (lf 1925349) (lf 1925349)) (lf 3195173)))) (node (node (node (node (lf 1155205) (lf 3473729) (lf 1155205) (lf 1155205)) (node (lf 97318121824393) (lf 9371873823335123632168) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 13288874054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 909818389160312854) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 9372062981116543303732) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 6124958618387998687240) (lf 14027399313) (lf 14027399313)) (node (lf 16175145169) (lf 9002956948562189631514) (lf 16175145169) (lf 16175145169))) (node (node (lf 98966516727940) (lf 7896125277042280857616) (lf 98966516727940) (lf 98966516727940)) (node (lf 16980091053) (lf 9371909876321398472788) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 1107962482066112524) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 137452510462026) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614550798350) (lf 9372026939125384740892) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 10805690382) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832738461) (lf 9002704740385986658318) (lf 14832738461) (lf 14832738461)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351112876781576204) (lf 9371864818334892130348) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 121509793849485) (lf 17248993398) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899593) (lf 945866977925742614) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014783430656015) (lf 3187075) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424633159703) (lf 9372062982216054931510) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130453186) (lf 7231817306008113594376) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528305913909) (lf 127554355527716) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774806) (lf 7600770210677578252312) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 9372081032898448162936) (lf 12819226783) (lf 12819226783)) (node (lf 14564270233) (lf 7453232280287582666764) (lf 14564270233) (lf 14564270233)) (node (lf 114248139091603013227069530) (lf 8560199086184591867974) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1351717) (lf 7600878300367170224158) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1056790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587343) (lf 111060204470286) (lf 17114587343) (lf 17114587343)) (lf 3326217))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105872015) (lf 9150485876150976970798) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1157559257941311558) (lf 52232104501263) (lf 52232104501263)) (node (lf 8255266891) (lf 8560027925209495666714) (lf 8255266891) (lf 8255266891))) (node (node (lf 7600842271574581174406) (lf 1144021519950659638) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639157) (lf 9372062984415078187066) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 115457848393736) (lf 14564368581) (lf 14564368581)) (node (lf 1135041811574325428) (lf 115459861659686) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 102815008792731) (lf 9372026936926361485336) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 10805641224) (lf 1548449) (lf 1548449)) (node (lf 122610245066955) (lf 9002893890470824935436) (lf 122610245066955) (lf 122610245066955)) (lf 9372081034554964132026)) (node (node (lf 1026919682631049348) (lf 8043735266125826129950) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 110514274869385) (lf 882794047985975322) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 9002920913168100835342) (lf 1810641) (lf 1810641)) (lf 3424537))) (node (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 8855419035764380090414) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1157560360539963508) (lf 1712209) (lf 1712209)) (node (lf 1080992568731861164) (lf 127553684439066) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 7674566190327676371080) (lf 7526983229984559317008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845856923) (lf 9371927886321861476428) (lf 16845856923) (lf 16845856923)) (node (lf 65427317907479) (lf 8560235080896750436360) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310192311) (lf 111063828348996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958042) (lf 9150359765465805717532) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 178125984563269) (lf 882794047046451212) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241869901) (lf 738668406630432782) (lf 6241869901) (lf 6241869901)) (lf 8523800639)) (node (node (lf 1035923583082487942) (lf 9371729708147047514152) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262138234951729288) (lf 1125990077601628196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 1098962979258581014) (lf 1925315) (lf 1925315)) (lf 3211559)))) (node (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (node (lf 128104447402121) (lf 8855419032465845207080) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 17248632906) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 13288128534) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3309941) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 8855337975369133785142) (lf 12416622757) (lf 12416622757)) (node (lf 63227757764691) (lf 9076437670186895654920) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011328954544) (lf 9224416956638909235226) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 116560313417860) (lf 9371900831738748370960) (lf 116560313417860) (lf 116560313417860)) (node (lf 4228341791) (lf 9372081013107238862932) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 7305604284502109274124) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360920) (lf 137453047332946) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 999903581619609754) (lf 9150341752166807830558) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393167559) (lf 909815644944941070) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087583) (lf 9002749776382260445198) (lf 6376087583) (lf 6376087583)) (lf 3318163))) (node (node (node (lf 1188989886728896521) (lf 3162443) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686285) (lf 7600869301964008489006) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 1157533969039278148) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803241) (lf 1126010965704917014) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292327) (lf 9371864826031473524794) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429731908) (lf 9002704737087451774984) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13724918087124272185396) (lf 7305793448880598712356) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14563877001) (lf 9297870665461944008728) (lf 14563877001) (lf 14563877001)) (node (lf 499761) (lf 141302814277665) (lf 499761) (lf 499761)) (node (lf 52232909840411) (lf 9224119711366920847372) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140459) (lf 9224480033421971603530) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 160531650773029) (lf 9371783745845017919518) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166964805) (lf 141300532297750) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 135249460641806) (lf 778329) (lf 778329)) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3539291) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 104465417232526) (lf 7896134300734210031662) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300559) (lf 1157552661139882058) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161549) (lf 91269800181786) (lf 16175161549) (lf 16175161549))) (node (node (lf 44531361882121) (lf 1144046259834699888) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622761) (lf 9371873840927309676616) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 137448081276936) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511223) (lf 137450094542886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 6641539521041959993372) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105529) (lf 909815644542287880) (lf 2105529) (lf 2105529)) (node (lf 138003676356763) (lf 9002902897670079692812) (lf 138003676356763) (lf 138003676356763)) (lf 14020102025499227619420)) (node (node (lf 161631833489447) (lf 9298140884738121613342) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125705) (lf 1157536165243994138) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 9076842997451894620174) (lf 2105561) (lf 2105561)) (lf 3391773))) (node (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 9298239972726016966702) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 630578716099051528) (lf 5436448785) (lf 5436448785)) (node (lf 8523751531) (lf 7305793443383040573466) (lf 8523751531) (lf 8523751531))) (node (node (lf 221207) (lf 7379472327789397770256) (lf 221207) (lf 221207)) (node (lf 8389107765) (lf 8855401038958056620110) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415315) (lf 9076897037348888281096) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 135253084520516) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14832345243) (lf 8043618171436002656284) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342661) (lf 945832896219463692) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 891790796242731022) (lf 6241820701) (lf 6241820701)) (lf 9445881521099733975230)) (node (node (lf 26940786663461) (lf 9371765736944066543656) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 1157532867514368038) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 11006148630) (lf 15638241477) (lf 15638241477)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p32551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f2407c5ef0f1e1e4c55b879115721e144dd81b7003a28b454481d70d6a0bfc1678663053a2a9440785810f4a23143b24a2d855626ee3c78793156e1e4455c8785153626ec54486b505fe0b3c5168663154a16043b288c50f4a203c14d4a2d8f1e1e4c55b879115722a6c4dd8a890d6a17bc36880170be61bf432c86510f2a2ad433e8a2d083a1104638861f207d2a6e32d85ef0f2a1e4c3c885e30bb20d8c1ac82490cfa111454d84df0d9d2a6e5558c329377196432d85df06be0d641a8801713760a5481882f91ed205f47f181189377005c32c865b0f221e3c55c85d90ba20d641a8810d0226252c4be89bb05f215bc54d8ab1029a1ccc5f34aab8cb217bc3c78793156e1e4455c85e306ca0d8c1af835906a21acc35a8aad151204340898115052a252c4be82f903560b542928585060a050c0bb87df0f461f5409d8031137640d407e8231121a00cc4ff49bb8f1e1e4c55b852505aa06ac3c88ab912fa1614182814302ee1f7c3d187d5027600c44328795156a235c3c285e306ca0d8c035800d206e198c55280a308fa03ec2e480c3017e2aac2d389baa06f00c42f787950f221e3c2f185df06c60d7c33e8a2d08823f6e1fd8231154600e44ff4a2da06a01dc30e878f0f262adc3c88ab90f2a1e1451686750cfa0c0c2f986510cb2107422086470c8a1bf41dd9037207e1b3c368810d0226252c4be81ab05aa14942c2871502f63f6c456503f98ee312463c86a7207b0ddc81dc5eb103e40e645b8870a06f1e3c3c98ab70f222ae446b85e30bbe0d941b1835906a21acc35a8aad1512044c14a82f900d64014006805901f600ac80950358f1e1e4c55b879115721e542f185d906c60d6412486750cfa17cc32d8645088a0df43678aad20671acc61950318f1e1e5455a85e30ba20d8c1a8825f08e229243428aaaa05f0bdc14a502d8c163e1a815c06f02e140a617b8168a04f01ac00650258bc6177c00d800f07f5408e01f87f50f5f22dc3d750218f221e3c3a885651ebd3f0e3ff8fc30735407e1b18351005a00ac12c501d80de00320aec58d02ba0622519c281038a089a3c5c78b0a2e166c2e442cb8a2e1e2c16583230dc20d1c3898a3310290ee61b583b8a027123c8094a31946205ea80dc5d108e540661a885d10341056e0ad800ca02f17fc1c750158c020752809c37d07e527061b484890b56403c4e085e7081614bc1c7501186fa163c222500f8b0e16241c7500990260d1a4e0c4892012179a4d3c9c1016202bc4d349c1938202b4529500d86d20e32805c1c504613f867f086fca0130f4c236500786d60e8c006500580d60282437c7ab10dd28ce3d288ae946317243ef88c310c915d62ba9004900f230c40344e5946228cc3c584e4a00b166c80245978362165c04f8188a00b145424e85c9097e2194767c8c310a921ae3d4886b0b912136436884c919b233c4664ecd9d9e150c7665003845e00b41fc50018a6a1c927ffc5ff07193ff632c867a9ff70bd47fcc2bf0529190e32187269fbf24fc35a893c90133f7c4044ff78cb219da5fcc281061e07141244bf797ee2fe41b34ff583663f8c2ef83669fe7184c2fc4ff18bf617e27f7c30f05020d9a7f6c52f091e0df41fd4feb8cb217e25fdcbfb17fa0d9a7f4c02d00193e7e08b8fe71f3d3f5e1b48fd69fcf14cc7f14fe58556045a29bc1b30a6e05027f1c1b3028106760d7832d03393f862fa86170c2a00bc0064fa98bd63ea40ee44ed89da20ba7eec3051fb91f163fc84ed914a1f12272c4ed09ca17221d8c36b07613f7e44b87e29fbb1e242c2834702f6204c7edc8c30fbd3f661a38895112e205a7ebc4d109693f5645288bc9fa71e543c8878f162a1a0c5864fd184a62e62502c6a30bd5280e1b1835104b528063ca8793140a280430f8a029f7f3efc1cc4fcf90c220ca7e6c1dd03823f2e7cc87f49f4301a47d04b218f2a1e4c59047a18f4220a27e4cf7707313f1e3d087fe9f8b1ffc1ce8fc38f4220d23e1c8bb0f853f063ca87930c8a191c1dd81fd073207747dfc83310c21ff27dec01500193eee00e800c95671e543c986230c4a2aca590c6230c4a2c827dcc0151ec93e167c285ea9f6f22944214fb58f421fca7d3c7950f223e9a7d9c36d003610cc1c74fb18c1e184463b84ef18ad3ebe08a800c90a32184428484f9116213a7d6c3d50c893eae2f58fa98fee22ec4394fa7886219ca7d2c20503813e8e12981e09f43006c0064f9f803a047a7cec5ed0f2a1e4c2f185df0c220fcc3274f9b899e1b3a7ccc8b70fd93e5e45b87b89f2b3e042034f939ea6210a7c8c7930f22134c3674047808e03ea7c7c0e900463e3603480d29f171b8c5424f898dc22c4a7c3c7930f220ab43684f8590f221142044f8390ea3d82422c86110893e0642285eb0f3e21e2511c7950f261e3c5148a230d0627ca7bfc069005600327bec44d1ef710247bcc39d1eef3d644204f75880e0dec7b9c83f1ee322dc40f4f6f8f261e3c28386fa9edb0adc0ef4f6b855e1b427b4c00f0bee3d9e0348f65804600327b1c06900193d8635085ea9ebf2ee407f8bd49ebb17ac1ce8f5b90e63d6645d882c8f371e6c7abc8750bd528fe3c98791147e299435a8a669eab315c2268c609ea7229443a4f5191761fda7a7c7930f221e3c37f86fb051a17b43684f4d85863d2e30b86fc9e930d8c1af81e30451) (ReplayFast.packedGroup 6 0xd641a881a90b0a0c143b288c90f521f940bc814305f215bc55f814d15ed3f2e3c887950cf21e4c3c78afb15fa2be43c282d304ea18847e580971312161418288030eca171446386951fb71e9c44a4fcb8f261e3c57d879515f2188413a82d30cfa1e1448c80a3090a1a5444987a5115e1c5428e811315e93e763c887950cf201dc33e878f11b61e4c57d8afd15f21e142f1836506c61acc57a8113021a26244a881a90b0a0c140bd852505aa1f7c3d187d5112204ec5ff8a1104ea00cc34a891908f6021c07d8af31f23030c0064bff8f1e1e4457e879315f61acc57a835f0f2a19e4122811313120c142c28785035201dc0bd87e50f5223243b1867d11b6178c1b28363046228cc2fd86730cb62db4035800d01462f9e01480fa96db1ca43c7879115fa17642e8835906a20be42b78abf0e662bda33ec7910f2a19e400b8b6c8cf319f42f7867896db00745adc36306b2092255bc7950f26191c02d86448c9f183c3098b6d16a60adc5a5464d8c9e17b43264ab596ba2d6c1e08b6695630d8c1af8229045e004c7b24aaf8f2a1e4c0e681c50c9d2ab63d287d702752a8e2fe8a898f261e4436749ff802e00324bec189129701cc006490d811a0032407c39b0e170de4384cf7110550d0e2ef835f1fc5014e3c78793156e1e4455c878506b20d445f380530bda17ec30186fd167e31cc638870b0d661ad43848aad1512044c086897d052a252c2c28305068604ec3ea87a30fbe23040bb876302861ca417c43438f1e1e4455c8793156e014c2fd8be70c0631c43598aad0d6a2a2430285df021a252c30385e306c60d7c0188fda80a7203c3c78793156e1e543c885df0bb219cc02983430a3a14842928aad1546252c1be84e1021a1b42459c2770d290d0e02987950f22203c3398be70f1e1e4c55b8ab90f0a177c2ec85d106861ab435986b5155a2a24270810d02260dc4218837d129625f455181ab0b0a0c1445987a30fbe23040bb8763028615ac55885450a8e3172459c78f0f2a2ad42408793156e0b540d587850bbe17443ea8837115a04dc1e6871309f21b642868aae86872f9c3c78793156e1e5455a879115721e142f1836506c622cc4be81a90b0a0c14401876506860b4c16a88c1119227fc4a587a30f5222443f2869502f6120424280771546243402d80fc91671e543c8880f0ce619d45f3878f0f262adc55a878511661c5445688af116a1e8c3d287a91182224c3ed8bff129606ac09d803117ee2434767c277090a1a525ffc7910f1e2ae43c28109020e2ab4544857d11af0bfc3b248b385aa0b3c4a581071511200e18285850e2a1d943ccc8ad0b8f230c46040538f1e1e4c55b805313fe0b4c24d87950f22203c339867517ce2ae43c28bf5155a1e6445988d70e2a1ad454485c710062fdc4868033021a252a5fbc5e306ca0d8c5fb48038f2a1e4c5b384d11f3a191a2e3c78f0f2a2ad413a8793156e0b4c5f387850062083440188050f4a1e9c44987d90d2a171c240848502762a8c48680571295235e3c287910f1e2ae43c98ab717ce126c02989ff05a62fd43cc8aad0f2a2ad413a880f0ce6235c2f185df0b8a145c2908695155e2a8c449837d0f4a17e440183a5041a00c41f948b38f1e1e5455a82750f262adc1698791101e19cc33a8be70f0a178c1b28363115e22cc3d287a71126201434a820d090a00c44868bf7813603f25fac6b30a3a15f438a84c11d9e22b23ccc0530f2a1e444078673083a19d41198be70f1e1e4c55b8ab9155a1e6426984d118e2311c35a81bd06f51e663c78aad0f262adc20e879115721e54323860f0c9e0eec1be8799052e1ad4368902118f2194c81f47998f323e448108c49189a194c50288710f431e5c3f681c28f330dd40dec8291f6a070a029c7950f22203c339841d0cea08cc5f3878f11ae1e4c0fe80530d9e1b442fc84b9099e0a5c0e2829505d606f4309860f0f421e623f9cfcb03bd1e661b1835f06b20d445f48bf520421e645fb47a183761fb43f887970f3e1fd4413837b03be2ffa3cec7f1049f218441340538f1e1e4c55b8053154614843ca81fd0f22203c339841d0cea08cc5f38ab911ae093c54481c50bf20a54175879d0d662ab4268810d0226252c4be9035037b2fc462381bd0fe61e841bd50358f221e3c55c83050b0a1e4c55b82d50356203c3ca8675038a0d7c3098a33006204ec3ea87a30fbe05ec03b90348f3b31c4309860f181631dc8108c790f33077c35386530fee1fec3cc879d1172229c39e86eb0a76138c25b424f8f1e1e4c55b8aa30a421e5455a84810f222f9c55c878506c60d4435a82cf18e21c543228613115e302c3d288930d2a093c12d8a4880a7203c3c788d700a62a9631a85f880a71e3c46b880f0f2a1e4433a8673154a2f9c3c98ab7157231c435a805315112a963c987910bc6177c36785f906fa18d455250318c3217e25f3c78f0f2a2ad43c98ab70c3e2a8c31089ff0c3a203c46b85e30bbe0d8c1af83510522014c2f686050c0e0fec114803100b2013402d81fb121a252c0d68277090a0b54292813b0fae1e943e680e50156097a029c7950f220d8c1af86750ce60714118804d00a600340478bf8955722c44624aa587e21e4c3c8836306be17e43688619038a08a254dc37d0d9d28b60268053001926ee32d85f30bde1e543c987910bc6191c32281c52022)) (q (ReplayFast.packedGroup 6 0xbf4470857d09721e443c285e30bb21d9446487a90fca05ec0bb8077088a112c085849d001a417c224449d82861e4c3c78365082201c4596901902922792225c7930f221e3c2f185df0da6312462b811f00220fcc5b483c315dd04163c9878f11c2178c2ec836506b204148268107152e1ae4224800d011a111403981888893315c62485e30bbe112402583f288931e543c9878f15de0f0c1e08b6918e2012432642fd8f261e3c0d481ab133225648268107168202f635c8a96810b17dc25c87930f1e178c1b2836306d2007c3028441071a021405e81ab035a2564492805701f902f63c9878f010a007c1b484b90c0a0e342fb8441086215f42f185df0ba20d941af8359017a16fc28a851f164a25647af81430a163f8c0258057096a0034492849d02ba059c03789e513322b5c236831f060a05dc58987dd015e1eb43f48196818f233c3f440bd8f261e3c0428795166617dc218801f06e20da42be87850bc6174417e8449018e02f42e440c78bee0da41b8801f0862021417e84b90c0a0e3422587930f1e178c2e880c7165a12744f285a70aeb11ac589449d8bbe0d7c0b18159001a04640258fe2818f1e4c3c785e30ba216742cf8b1313ca11b406680c70019112e2be87930f1e1e142ec85d108962cb42b5856f09361ca425f87631556215a225c7930f1e17441b283510b3e067c4f240bd88f612141a08b13124a11b405e800c889315f43c9878f0f0a177c2ec85d110ca1e8c42a88c1097e1d8c24d87290ad22cb424e850b16490bf63c9878f0afa1e142ef85d106b20c1417e830313322b5c51d859702be055c0ad8b2d13ca167c1a085c90aea219459287a310aa12fc24d850a86831e3c3c987951666178c2e8847b090a2c4c49280c308d9021625c86050bee11042188371083a15f43c987910f0a1acc28e84c310aa215c3d187a510ca23143b2875f06820c1418186cf0f0a315c6308b870cae1124202883f0f2e1ee404244498892112c2e445f7897217dc55bc36920d117de81987910f2a19e482980b10f1e178c2ef85d106c60d7c1ac85f70be2181c2fd83f1156e1acc62b8c4918e20dcc3108a0f045208c4012801104920034036806918c22e9c236844f15bd2ade8318c128bef414c3c887950cf202c425c87930f1e178c2e886730be617dc32d846b18661acc35c8b13152e2adc8318c3f089a310255bc7950f26178c2ef86470c8a2fe41f9800f156e013408c808b001940ce82987950f261e3c8198b32a0d3181483250678e261b642885065803e0e3a80bc01f202d418e3c9878f0bc6177c1b8837307e22bba275c3030eca230446287a30f4a219442b85c9098211542758394a0c31e443c9905f855e1b4a82ec13b157e05ea451c8bb1145416e3c9878f0c2a1bf282cc06b203140de55a83cb206d415e0e082970da14156036800ca0a70abc0bc41bb83761e763ce8378a0a3189451350478c160752546ca8d0c06411a827c621141d41363c987910212041c369494f8bc6177c1fd87950f261e3c4ab8959207e253a825c03716cd41263c987910f1e2cdc3708b26a08f1e4c3c886d102261b3a822ca870d0a2c52546c001151a0abc08f4a8d80021e4c3c785df0ba20d7c1a884d3055e045c8208343004e142c54685ed0df6410e1628290a0830d8c1af835906a200947fa503f8c3e2ad462390378786315281ac7950f26177c2f183f30c9a1e3c5778959145200e455a50038f2a1e4c326878f1666255c5138aeb0c4a00e45b34fcb8bfa1e4c3c88aa302261b425f3c7950f26178c2ef836306be089c1f986130c8901162f1836506c60d7c0228be7044d3e7635a82ff05361c5440688c311593e4e1f5838a97ff0dec5b6c79d03812d6e3ca87930c26087c3234afb80662d9a57cc35f046208a4012800f00192bde0c58ba295eb3d6c2f54af384b6097c0148f62951b1e4c3c886d094b7149409d4a118bc6177c1b1835f009a400a4ddc6010f2a1e4c30982150c8d07362f58f93080902c63ca879106c60d6433c80b1039a40b412441cd81621e443ca867906c60d6452d82490f1e1e4c57d879115fa1acc57a8a8d01621e5433c8af9038a073450886730c4226ec6164a5b951a02c43c887950cf21e3c3c98afb15f2296c0e281cd142219cc31085f30c8e31c2546c7910f1e1e4c57d8afd151a05e456cc6b518652ab6014800c94b71e443ca89cd96b619e24a8c37711b71e740df467d81ce063655687cc82f31e4c3c886030da102c63c8879502f21e3c57c85e30ba20d8c1a880b10c0619cc32d8f6904be11c452d868515e502c603b87910f2a19e40bc803115ee02c433e878f11b61e4c57d8afd15f20d946388b410c3e188456c8a11009a016402d800d123225440358069011609dc16a901917c62e9c4c48fdd031a273257bc7930f1e2bec3c88afd0d6a1acc5468af5022604344c4895103521614182817b0a4a0b5409d8abf8fbe230c3ea41798f261e3c57d879115fa1e5457c81790d6a2a345ff8f9d0c4228420bcc7910f2a19e412287930f1e2bec57c836306be02c41188a110c4231c430186730cb2196c3688c751f9601ac5b640b18f221e5433c80770f1e2be43c285e30ba20d8c1a8861d0bf619cc32c865b02f2262404b8919035a09dc242869511321ea43e880e30156097c2388a5b01622bca0bcc78f0f222bf43c285d90ba2) (ReplayFast.packedGroup 6 0xb5416544238f0a177c2e89066868b1e3c2ef835f0a4a0b2e7f18954820b1874302837106d2414c3ca87930f22178c2ec85d106ca0d8c20e8679202e19cc26885f30cb2196c23586470ad2127421187a31122041416580fd17f22b643ca878f0f0a242c4598a94859716043c787850bbe174403b842710961e9c3f188c704ce05ec2858a91022626320bdc30502f504162f185d108d61e543c78785068a2cec59e8695089a2c3a022c0850c3a181400f837106d21e543c987910bc6177c2ec85d106ca0d8c165901309a202c433c86730b0217cc32c865b08d6191c2b4849d08461e8c4328891020a03f40438245008a0032082c5170f2a1e3c3c281050b4217240d683450d2a248a082cb09123a06b40824423893a16043c7878510922304133847b084e108c03b83ff17f22a3a24ec7950f1e11f423c8b0e88f71e543c78b2b152611f45fc8077084d0b2e27183690f2a1e443c787850bc617642e8836506c62c6c8348431088203f448f81ad090a09dc34a8891112a1e8c3d387df10d2041458c84b30ad215ac32c87530286057c4c58585060a05da133c6b511ad04162bc878a817b40dc55a8c3f078e311a042c7930f2212e42fb8085017a1acc082826720be177c2f183f30f2a1e3c1b1835f16d2312462b83c315d60b2c23d8a0f046217ec5f3447b8f2a1e4c0fe86210c9a31c2165c78f11b20074303847b0019099e08280bd0a3a1acc04285f7083a12e43c785e30bbe004413383f120c22d046388c4918ae112c1e088d9001a0b2c5f9860708f70aac2f185d906b2047c0eb809f0a36165a165c78f0f2a2bac0fe80110afa12e43c28377103e209c3cb879f10561fc40e081bf052e13ac08e848500aa2452133c7930f2217ec36785fb16b610746248c5704ce183c272426796b6302c5a0861d0f2a1e4c3228647077607f41118bf306ee207c41387970f3e1fd441587f103be07741cd81c1037e099c17f82ca820b02f4359808509721e543c98105004a11ec2fd8a8909ca183c24e864489cb302c5e5835f06a20b1463b82b700a51276026864688f7178c2ef83f108f6112c8298c7088f70094000836306be0124114844985560472082c105017a1acc04284b90f1e178c2ef85d106ca0d8c1af835107e603ec224819720c22da46388ba718920f2c2258915045e079480d81a3134d11262f1836306ca041407d80850bbe02f42fb84b906be19bc7f1844888971e543c7844b0c3e4142225c7950f1e413c57544498bbe178c1f980010f2a1e4c08e84490c9a2abc5f344498bbe178c1f9878f129e0d04801903f122a0bf4507434186c60d7c80542fd8c422bea082c001017a1acc04285f709721e543c9878f0bc6177c2ec836506c60d7c1ac83510156008c01483f31fea046408e8105088a03f432d82fd1466400c326903f122a283c3108b670066253a17ec5df0bc60fcc3ca87910f1e0d8c1af81970cea08bc301860720062da46058bf3207e080c507410586c60d441ac835f1fea177c2f183f30f1e01dc04f8099032e253c1179003207e24542428104832f1e543c987910bf619142f98674820b06b428e86b30f2a1e3c16a810501c2038c01a827715d504160d6857d0f261e142ef85d10f961f343e787a30f4a1e9c42a88c10fae21a42608765027604dc24d8303006a142c27240bd810a17dc2be84b90f2a1e4c3c785e30bbe2ccc47082fd020a256428f80bd0002001c08c811d0682065c03b8439013e02640be8a3b124a09c42258023005211241f99035156217bc2f9864488971e4c3c787850bc617441b2901908da279458985a7015e172407187e710d1065e1a080070f261e3c47087850bc617641b2836306b211140c4865b0286112422580f908362c4c492815902be279456b85a7015e0c7c2e48197018e218a225c5e32035112600387930f1e23843ca879106be008c0149035156228cc2fd867486831e3c3c987951666178c1b2836308f612141a08b13124a10e406180f8817b17dc05e801108921e3c3c988e10972178c2ec84450bb20d941ac897d023102f63c7879312b21e542fb84b90f22178c2ef85d906ca0d8c1f9903515de112422280fd0cb6249401a8ab50bf62a8c33a8be716d22abc05e44498f261e3c47085f7002e2434085c4b90231041617e87930f1e238404285f70afa178c2ec8365020a266418284490d722a5c085844b001a12744f287e90ebe11140478089200a01a480c47e98bc617642e8836506a200c43f4819f0a3701cc222449d8f261e3c2f185d906ca0d8c28d80310fd21114039849d081e01c45c78b1301f202bc49247e98f1e1e4c3ca8b3300ee023c044817b147624943f18271090a039c3f3c7a70f9d146e3c787930f2a2ccc3c285e30bbe17642e883f315de146c240875f088a01dc0348a3108da169c589475f8f261e3c2ef85e307e62bbc039849d17b22f6c1e18b4c88970d8c1af835906a23fd43c787930f72279400389990bc61744011875f162611b4205843902d6112a3dcc5df0ba20d941af83511fc6008c0d1444b8bc6176422283fd0f261e3c22589e50f722c4c2058b2d0292167c5ec817709761f9c2a487ab8f56217a3dcc36306be0d641a88ff50ebf1e3c3c987951666010c011804b009224945778a290c9a02bc3118ba2889717441b28351033d11263c9878f0bee02140828999060a))) (q (q (ReplayFast.packedGroup 6 0xd45b440858f1e1e4c3ca8b3300aa255c16a85250f0a021401580230052030430e820b0e261c5436c86ad011a063a105c78f0f261e54599805512ae0b5429281ab00ee1e4459a87850bbe17441b28351115a22d43d187a90fbe1f6c0bd8137132e05f40cf89e302562c8c285849b17ea3e74070cb1b02262a52060c5e30bbe0d8c1af822f07f2400a046c7950f1e177c2e8835f06a214441628b23025a014a042c78f0f2a01544ab85df0ba20d941a881a313c60234070812b164606e428886d90f1e1e4c3ca8b3300aa255c16a8525035601dc3c88b350f0a00dc042803101822c6a070c78f0f261e54599805512ae0b5429281ab00ee1e4459a87850bb217445e18137031e1f5435687a30fbe23040bd8761132e1ca40be856f175a151c595408d88720232060c13b01821f5435a80e083731e543c785e306ca0d8c1d68027074e2c3c07d8aeb124600d40578b48811b1e3c3ca85d106a20d940d189e3000e01544ab88df0f260d8c1af8a8d031e04ac59181b9082a105c04685ef0be6009c01683a72006191411741b98bc617441d68472831f1e3c3c98795166601544ab82d50a4a06ac03b8791166a2f2c09b86b30d6a1f5458d80e1952a1e8c08987df02f6265a046c78f0f2a17441a883650346278c3c88b350f262ccc2ef850b095e158c58d86b317c62e9c0c58bca8117180432240878f221e3c3ca8b350f262ccc35986b51636043454a405586c60d7c1ac83511fea003c03b87950f1e1e4459a88df0f262ccc02a800d0092012c3dc80430046289c326844b13c6248c1698b3f17922e8c139819103163f745f0817d132d01561b287910f1e1e542e8835100d2068c4f18055132e0234045867880ab069c034803100ee1e443c78795166a1e4c599878506c60d442c2830502f61f7c3d188011026021c51c8055144e0b4c1368347064e0c9418f8a8100a62b5412c81d9051a082c0dc8a9480ab1e3c3ca805b00aa2bac491826f081d021e3c8878f0f2a2cd42c281a700ee05ec3f287a911921f7c3d188370f960c14036806b00d200c43c98b330f0a178c2e8836306a2021c0478923016211fc07380e104d209cc0578a81144e2c3c12c805b08da078c57583910a420f3c5188765031e1c1c82d8be4881f1e543c7848303521f2c2ef835f01ce00c401a83c59fc6255a1a2c7950f1e178c2ec836506c60d64222841100e201cc2078b2b01f2062480c8b0f1246265c4f180af02922e3a11ccc5717961e543c785df0ba231ac285819789e22c8a060c2d50e2204ec45a80bf90da1f6a022cc1318320f0461640378f2a1e4c2f185df06be414c01b83f3008a17ec322864d032e184c51985df0bc60fcc05f8c1918260f0c5ac40bf8f261e3c5778ad9151501162ef85e3006e0fcc82980850f2a1e4c3c7836506c602f446c8aeb15de2b8c0228b3f18e21ad45458113021a04544c1894f05aa08e4507827505fa245407e80fb00ee01a47ee800d017e03044e4832714b108e601b80bd0bbe178c1f9878f0f262bbc829804518e21ad454587950f220d8c1af82310682181c11c8674808b176401b90530bbe1e3c2f183f3017a1e4c57788d90f2a1e441b1835f089608c4117801d0c0e011411c86730cea2fdc1a08245122a2a2c22286b5170e03745d3827180e22ab211cc78f010a177c2f1803707e62b8c3c98aef20a6174432d846b15be08e454586b51ea908e60db878f0f2a2bac3c885e30bb2044c0e289830cf228d40d48585060a11141388077047220240bd40458f261e3c5778b690d6a0aac54540378f2a1e4c3c785e30bbe0d941b1835f06d2007c302804507f20e2c1c684310882134407e803716662bbc4928105145208bc1a283c516ba1e4c3c785e30ba2108c2ba43c58f261e3c2ec85d1078e00d45bc8c5318a2256406e9041173a0034037856b17b6150c596434586be0d8c3c9878f0f2a2ccc2f185df07f22bbc1b280fd124a0414514822f04ee06b424087850bb2174462a8b6718d22e0c34a83c501ba00d44488895174625643d187a70052043408487df10d2003454b899900de0bfc2c281770ad6172429e8b2c820b188c82540378c0a007c1b485e30bbe01141fc838b086217442359053008a178c2ef83f90c0a007c1b4838d06c60d941c5844101fa041421887950f261e3c1af8037045e0d142138aeb0d0a29640f381e308f6113462b87070dfa316223dc7930f1e318438386fd18c9109e3ca878f0c3e248c21187950f1e315c5ae86b5006a2a54086895688470f1c2268b60868b31542268c5e820b1e543c78adf161e247430f8b6718e200d435a8953021a2a3a01bc5e30bbe0fe43c7844b18aa2d9c62f844d15be285c01b891c808b181400f836920a61e543c9878f0bc6177c2e8836306be0d44022838b1ffe1914326819708621344309860f08d628cc284825b020a306416583450d0a2bac1c98b22868b1e3c5818a8f0d6a3ec463542cb94b229a41c98a74820b1e543c9878f16662c4c3428a84808b181400f8369010a1e543c987910f1e178c2ef85d90ba20d8c1a8804516662c7480984d1016219cc32c865b08d615a45898b2d07fe31446338c5d0a8a11643428bdf17422a140378aad04b5011630e80850f2a1e3c3c285e30bbe0d941b1835f008a04140588441202603f458d8b17123e121413b869511261e9445783450846) (ReplayFast.packedGroup 6 0x124058807b168e00cc5139053170e1ad454a8bf90cf101263c787930f2a2ccc1b1835106b20d7c0438ff512ae0b5429285e306ca015407e892300921e4459a83050b0a03043598b1b0372404457580350119030606085e300aa01242ec8445003e1e3c3c9879516660d8c1a8835906be021c7fa895705aa14941b280fd124605cc3c88b350f0a2da44018b87006a00cc30e807915d6289c51c901106820482060c5e300aa01242ec84450c0a1e3c3c9879516660d8c1a8835906be05ec0438ff512ae0b54292836501fa248c3c88b35060a16140d487850bbe1744356833f0eca23043d18865115a1c4436c850d164613cc27b8b8116c6037c2e440878f221e3c3ca8b35060a16143c98b330062045458d81b9010e255c29280c0832f004c006408d83520232043c1b90f221e3c3ca8b35060a16140d48785010e065a0dcc04900aa1e543c785e30bb217441b283510286067c4f1814702922b54595856b0372255c043905309a22e1c6248c61088a107c058411580921e443c78795166a0c142c2879316661e142ec85d106ca0d44359851d022a050c0cf89e302922cac2b7856b0e52126c3b088c50f4a215c26041158f1e1e4c3ca8b330f222cd435983050b0a06a43c28196818306a416a808d82762afc0bb40498f1e1e4c3ca8b3301822c6c28e8791166a1acc046826700e6050c1828585035205cc46f8785002205dc00681190fbe012402587a3144e112c45682d30e29030604682670f2a1e3c0608b2b0ac601cc0bd85df0bb2045482984e0832f05dc14e87e4822b1e543c788df0bbe17441b28351002a003401180270346142c4f18b230256255c04384df047102363ca878f04ce050c08a808d163504563c787930f2a2ccc1b1835106b20d7c7fa895705aa14942f1836500aa03f44918791166a0c142c281a90f0a177c359848302ee1e8c3f087d5115a1e9409d871510ae00d430e84c315d60dc41fd408d8f1e1e541b1835106b20d7c0bd8ff512ae178c1b2805501fa248c13380c11656158c03988df0bbe174408a800d032e0a6c0198a271422025c31a850b011a2c8c09589e285371e3c3ca85e306c60d9402a80fd1246177c5a3808500f6404c05841978f1e1e541b1835106b20d7c7fa89570bc60d9402a80fd1246177c2e88aeb200600d404b8b630a16065c5ae41158f1e1e541b1835106b20d7c0bd8ff512ae178c1b2805501fa248c13380c11656158c08a8aeb006a04045b14273903e0dea08ac7930f22178c2ef85d907020fec27081150bfa1b42060c26700e61e443c78795166a0c140b988df0f262ccc3c285df0ba20d941b1835f06b20d4429d82730b7e16742cf859b161e278c59181a3019a119428886d902de003421380111fea255c06082d50c3a183c38986fd115a0a343d18a95101a1ad414d447b849219d2139c53b04ce050c1fe87910f1e1e5459a83050b0a06a40bb87dd0fca1eb43d4885d1192152424d8272811b17441a8836503461e543c9878f0bbe1ee4015802912ae142c37d808c8707007c006427384ce01cc3c8878f0f2a2cd4182858511be1e4c59987850bbe176432d876508321ab4359843109c22c6a133c78f0f2a099c1398957010e414c5f1429d8f5223243b2427382f61e3c3ca83510ba20d940cf812313c506e63c7879506a217440bd8365033e278c3c88b350f262ccc3c285df0bb2149416a812b02522c8c02984af0a1a15b436c872904e61ad40dc4273860a16143b087990e21099e07f817b8f1e1e5402a836306b20a740bd8249147105ee3c8878f0f2a2cd42c281a908f61e8c3ef87850f262ccc4608267152a0c143b2817b0d662c6c08a84e500aa237c2f1836506c608cc03c892301f203f4011800d04e60e0c1a244e5853a1e443ca8055139909ce3c8878f0f2a2cd418285850f0a17642e8835906a201bc03886750ec619642b782f904e50a760db847b0f4620343c8878f0f2a2cd4182879316660a741558a94893b01c4006429d8d6a0b3c14e44838f1e1e544608791166a0c142c2879316661e14359876488f71e3c3ca81a90f262ccc3ea847b12ae149416a813688f71e3c3ca847b152a021c1578bca88f71e443c78795166a1e4c59986b520a62f2a213c7930f1e3d32211c7d9112e2012207c1ab20b90cfe3c987911f350c9e45887d6864b0d94034905880ab01543ca878f11be005c006830380d63d7a139cad50e662caa105c5ff0c89079612c8a8083730a3454a409f83ca098204bc00700021e543c787930ba20d941b1835f06a200ac01681a3045e089c4f186110c0206e43228b23200e04ac58780af1719021600380010f2a1e3c2e8836506a2401c0158b0f1692068c05789e280ab1e3c3c98795166601544ab82d50a4a01dc3c88b3511be0d7c1ac8085067e0c1417f8303132e2a5451c817d0226165c04b80b1124611fc1398031006a00cc5758a27142228cc0e290170c7600b45f340858f1e1e4c3ca8b3300aa255c16a852500ee1e4459a878506ca02142e185850afa16044cb8b1b016205f4089809f01322a5451c89230d6a09bc0c7901913c6082c38a861d04e600d40198aeb1422289a139c1ab0cf909b63eb88b10f99082e0d588af116a1e943d487cd102a1f6c0718347032204da0c7c7910f1e1e5459a87931666044c54a86b512ae177c01580230052404c0608aeb1f96)) (q (ReplayFast.packedGroup 6 0x2ae401982c503c628aa04cc0170239015e04f810501361e443c78793166e01241b285d106c60d7c1a880570c4228ac118805900b6249c4ad81a313ce02b40578a87162a3d241cf81e480af027c3c8878f06ca177c1af809912b6015c0a040998f221e3c3c98b370a4a026202bc09f020a026c3c8878f0f2a0d942f185d90ba20d8c1ac835107ae004402b892703462f244f3818b015e2f8458a9007047201cc09bc249088a19e204cc1910062026409b4191820a1e443c78793166e01241b285e306c60d7c07d8231053904de3c8878f0f262cdc16a8b3f00921e145b3813b04ea1f6c43688990d29027e04d83910f221e3c3c98b3700922bc4240861f0a4204dc1e7883b112e1f641338b3f013e256c16a813a813f1e3c3c8809f153201243c98b3715e2187c09b8267167e1204290809b07220f3c41c88b110ce1e141b285d106a2043408381a317922c7c4cd89e7032615fc2e4409f826e01243c8878f0f262cdc578861f04ce2d9c0828011167e414c6388bf10902148404d8391079e20f44368819013e238c3c283650bc617441b18351059e0a6400681a3179208e44f3819101f20d1c13b892684cf1e4c3ca809b0c2208362fd8644826f1e443c78af106ca178c2ef836306be00c407d8927006a05044ad4105841a1e3c3c885e306c60d9408280fb124e06b404d83910bbe17441af83510282068c4ad89e7006a00cc5788a2b026e0e7c58a8267015e2e340948ab903c6096209bc7910f1e1e4c59b852505aa414c1af8351164e04ac2d28bcb026e1f4c467885b09f61b64383904917922ae44dd82c4841b2d64082c1b70f221e3c3c98b37009200c41808275020a016402b8a2b12b61884169820d03561494211813a820b414c3c8878f0f262cdc024836306a20d043108a2b04260e8c6058105174d0e8e3c7879106021e4c59b804906821884515805b12b6084c49381ad013209d4018836306a21c3c386813b0fae22c43e680e504c22a1c1a2c25317f90836169820c8683026c18083e1013e0d8c1a883410426186412f81f686832e8c3c8878f06c60d441a04301803a026c04f87910f1e1e4c59b804906c60d44578861f01162e8c180806104260d06604810584a60412180c3650bc60d8c07c809b011601243c8878f0f262cdc578861f003a027c471800d04722f22045c7950f26184404542fd8c2a3dba04dc36306a2178c2e8847304be099a04cc0310f221e3c3c98b3700920d942f183630b8a170c242847d124e2bf407c805900ae026c04c80771456256c51e899b05a60c04207427580921e443c7827504ee28ac02c8926813f17441a8809f004a009c2f1836308e60984133409f8f221e3c17e8af106ca178c2ef85d106c60d7c1a880fb124e027c01681410346256c4f38035169202b4082c261150d027e02487910f1e1e4c59b82fd15e2187c2f185d1013e2e8c62a810518be11b42278b14813f178c1b182fd0f2a1e4c2e883510c9a11cc04f82678f221e3c58a8267009104163c787910bc60d8c1b280fb124e01243c98b3705fa2bc430f800111c62e8c5b38105017a0374306838b08662e0a17ec3410f221e3c17e8b14868721b43e8404786ca178c1b1804685fb000400387910f1e01243c985df0ba20d8c1a88685150e098482081ef004a00b44ad8ab91fc20bf21a0c5e30ba20e8c239433f84ee121407143258f261e3c30786fa85fb1444088429d924e0bf4515429b895e05aa133c685150d08e63c8878f064a01ac03489e715ee2f820f2cab903731bfc088418f802200320bdc5fd02e7183c2fc410580921e443c785e30bbe0d8c1af823107f228ac0828af082b301ac4ff415386d600541eb838a8293182419f41118f221e3c8248111164d048630883fa822b1e543c986110c8d04460968bcc811b02344ca898102a625aa046c08d137e052456740e1855e0a4a06fc7910f1e17642e8856f0cb21d4a060c6030ce9025e7ec8694811b05340a389e0810b18242fc405580aa23c403f890080ab01ec03e89788093414c04280c100aa0d943c787950bc617441b183510092008c01280f9174e068c49189e3015a0792024c35900aa17641b2878f0f2a01244cb8085002203040c48791166a237c006815b02ba2b54595873318f219643ab40858182015404280df170d021604680550f1e1e5402489970f222cd446f8793209a038404b86d309be0d1401b80850019025e3c787950092265c0899060810b1e3c3ca89570bc60d8c1b2805501fa248c04b8a27200600cc04240e18f261e4408781110da5037e046878f0f2a178c1b1836500aa03f449180c10bb20d6402489970312237c2ef8b6901ba2e9c037834312ae00d457580df0002007c22283f30cb6119420d815901a1037e3c787950bc60d8c1b2805501fa248c0608b690bb20d640248997031201bc1a189570066289c04688df06be0034014818f0892089a046c78f0f2a178c1b1836500aa03f449180c10bbe0d7c8298b69011a289c01983c481831e3c3ca8049132e1e4459a879316661acc35a80e0811b1e3c3ca85e306c60d9402a80fd1246021c1ac85d90092265c82981890f222cd446f879316662fe454a86b516d22e1c06e8ba700de00dc015800d003a0922043c7950f2219e2024c0550f221e3c3ca8b350f262ccc2f1836506c60d7c1ac8351010e03f47fa892312ae) (q (ReplayFast.packedGroup 6 0x2a822bac7950f2627ec4fe861f13f114fe7d581de881f17cc2f687950f261e443c785e30bbe2e6461e8c1f0a7e184c30c8617081e30b460c8c37089a1dcc0248b130c3e1c1c56f8c330ce62a6c1f8453f983e019c2fa87950f26178c2e8836306a2096c2ba860f0c2a30b460c846b089a2ac4272853f0a8515d603385f50be617b43ca87910bc617641b183590aea00ac3398675001a02742228021049115d661b836306a20d7c1ac8bfb183e178c2ef85d1183211ac2268bb90a220b1415b84f9154d15b6527873114fd14fe29f868314262c2c3128ada8a97284c50a861f140d15263c9878f089628a2180c7930f1e0c022a1c7950f262994531861f14a514fe3c9878f08962c4a29ecb030d062bfa180c3010a7a1b7c36e8a448a7b1e3c3c9830100a61b8453a45219176221a28ecfc503c1130603380d902ca130228dc61f1439052663b8c6d0292312a28bc87b0bd513ee43985ea89d72cc4512862515d1139603385f50bc6177c1f88fb907f1130e39a873300ad13061af835108f512fe2408b090e622c1a241c41d1f2912063c8878f15822b1c3978ac488f70b1414a44498d02241c05789ac884728bc4b7807b11f9103e2f185d10c3211aa1fbc3c106ed0f1610981d286071a24342804880eb1e543c789d513a61a0c4d440678be617b43ca879106c60d6403383030ce619d4218841d0492307c32a83c5173201d422984051086229443a83f7187a28148168c3287ef17cc3c8878f0ea6059c3a843f597aa307c3c785d90ba230f42b785470ee62c221e7c5eb1eb60e62033c30300cd0f365298adf0d062b6a033c5f30bda1e543c885e30bb2019c2228672878b01bc7af43a38e0e30ca1c6c9a71221019e0398f5e80cb019c000806486831b2c2fc43258caa1a3c202884511190c162d687828603291c7c58a7285a71a3431086e6859f04f408e429d87ea17741fb4299891e16242f342758d9a16443b7426b8f220b8c362872284cf0d9c14f824884730c143b1420b802a17fc7c941e58c0a0e2a0dcc605071d064e29485b10912179a0c8c1950a961eac3f54141828224241358922828309dc1348a808223007480a408786de134c25a40578222015c3ca87930f221e3c2f185df06c60d7c1a88087004600ac01483f315e202f432682270c0219146098c190c1e0f0c162864f1571021e043801700ae01a40c84087810e00442ec85e302220504222805700e2021c01181918f221e3c471800c828301243c7879115fa11f40438793166e1e541b183590cf2092430386730be6196c0a08927032201641118af10c3e30b20c8c1110f221e3c3c98b3700921e5451586470c42064a0a0c0870062015c05587910f1e1e4c59b80490f0a06b413b80e50fa21f3c436889711321f64767861f0c422bc4515805b12b60b5452d408782221e443c78793166e01243ca85e30bbe0d8c1ac814115fa021c12481910c0e0fec3398af10cb6187c0c9cc5f188e107c5c141918c3a1e3c3c8814115fa178c1b1836501fa249c0d6811100ae02ac02487950f0a17ec76786731132196c43687d1067e304c20f8c1e8283178c1b1836501fa044402b87910f1e238c3ca85df0bb20d641a8844500e2196c0a0802b08ca034c12d8619076a0fec2fd89bb08f50506024878f0f22178c1b1836501fa249c2428277035a044402b80ab0f262cdc3c285df07e62bc430f8ecf113221b43e88c1318320f0c07241118f1e1e442ec8057003e0504037835906ca01a40c4899b0bc60d8c3c987950222064407e8927009206a405587850c3a3b3c44c886d0fa20cfc03c8a3d00f62bf408285ff0bbe064c0dc864720262fe408f41b980921e3c3c885e306c6015c00f8141022201c408285d106a2184c12d846b2089064e02b801f028201c408881050bfe1e443c788e30f2a1e4c2f185df0ba22bc41c6864509a2183c284846b164e2c541c98c18832317fc1f5864d0c8a088c2f9847a82831e443c788e3028200320c6cfc303bd05061b2835f00ae177c01181410052044408285ff0f2a1e4c2e8836306a20634162860f0c8e0c94113850b0556134408e418d8f1e1e441b2835f00ae177c011814112b604440828793157206e43c9878f0bbe1744288860f0df904463c8878f0f262cdc47180490bc6177c088818d0322187c3108af1145628b41fc4191831a04443c8878f11c6007c00680570f221e3c1b285e30bbe0d8c1af802300522d9c1fc822f02822bc4515803912b50636088805701561e443c78793166e01241b285e30bbe17641ac806900de06244cd81a9185a187c3108af114560fe402c803104ea016c493895b090a0b54292818d01c904461b880570f221e3c3c98b3711c601243c283650bb217441ac83910056064457884810c3e14841e68b3f107220ec458889710ce21640888fa1001a2e0c037807117c2062462f899b02ea172429f8b2f0ad6126c26884bf163d044600a8021022106461eb878f0f22015c01581110042238c1b285d906b23e84006806f03120d7c1558f9e82231e443c78793166e01241b1835f046228ac3108c2c820b1e543c98611013f0f54105409b91b60de202bcb9901360d942ef835f013e015c1f081410f221e3c4ad878f0f22178c1b183650136027c02b83e101f6249c2e8835f06a2068c4f380ad015e2a1c58a839f164e0c9409581111696) (ReplayFast.packedGroup 6 0x1eac1b18351059602ac12f86190ba2178c23986170c261e3c1d485750eca31cc63a877314d10ea60238613185a011c3d586190ba2178c16580ab08e60e06181854a808f0e0402386111859011e1c0837f059602ac03385f50be6178c2e88473008e1e9403ac5d10bc60b2c05584730f1e0d8c1a88259068a146c534879114ce1e5453180750c1e0ea461b407580ea30221d4c5d10bc60b2c055847306be0d4436c82c50f45011e16583450ba2178c055847306c60d4412c87910f1e0d641d4879b008e0be43078295056a17dc5348a6714960fd43988c7c8bef1d5c16543f58f221e3c5348a67149617dc3988c0d0a3a316a1d4c37f0be64084165851b068a17442f180ab08e60d8c1a88259008e183c1fa8c36870318741b18351059602ac12c837f00ce17d42f185df07520d141c043a986fe0d8c1a882cb0156096403385f50be6178c2e883a908e60d143d38796875318741b18351059602ac12c8345008d0e062ba83a9074a0034259838100220fea1b2c3650bc60d8c07d800f01f11eae30c861300ce17d42f185df07e20fe40128fbc8c471c1c374454b8f2a152c31186250c422b6a311c7950f262c2c3118adc80eb0b2c28d837f0be640843c9878f0c36315463a8c5f0cfe1cbc2048841117620b43fb839d1f46138c15a86fe808f17442f182cb015611cc1b29019008e15d43b28be10f5a01d2023c5d10bc60b2c055847306ca406403385f50bbe0fc41fc8015001a011c3d5879713522f843d6c18b17911eae1b282cb015640643ca878f08b211245ed8bbf031626ba3d4c20703bd1e9e28d87a58ac6106a3d1ca430f261e3c53486df14c91e7e32a84088f370dfc2f987998f221e3c2b087508747222c453437f859602ac1b1835106fe186430a82610746138c1a28799060230da3ccc37f0c2a18641af835105891e5e3ca879313d629943108a628bef1e4c3c78a690dba29922cec0491626188450b43a386fe18641b1861100ce17d41af853d05960dfc30c83450c2a177c2e8850d059602ac30c835106c6098430a86110be61e443c78a750b3a31cc3b983a318e914f6114822f0026103e013800c86ff17dc30b847b06c617dc1a882cb0156097c2ef85d10c2e14242f184730a7a0dfc0f5830308b20c0462c437f8ba217cc2fa85e3059602ac2fb847300ce177c30b850906c60d4412f853d0a36105c3098765081e0fe41bf878b804a00323c2c909015e26ba3b2c45918a913962728b0286ff178c2ef837f07e115d63c985748a971e543c9854a8c9f315463984ef18d117de2ef85d10a160b2c2fb834501560d441b182610ba2178c239860f0be61e4c3c8878f0dfe0ad43b2864f0f0a1d4c3ab87950f261e443c78a6314d229945338a4b0e62316c63a861f0e191e1616585d10bc602ac239878f0f261bfc7a7828d186628fc3abc4591831193e3278c028bef1d5c61b45758aea17dc4f9861f13d11d5e2ef85d10a120b2c055836306a209641a287570ba2178c16580ab08e61d963ca878f14be29c43408a748eaf309c2778c18881f1e4c20787568ebf17cc2f687950f220d8c1ac8249087219ca28dc45308b23142207c793081e2c8428d4757881e2b9c3108a088e2b070c389c5eb20721fb2388c7950f220124594873115911c3e01081d2879b1e543c783cc8e1b3efc0f046f9898220ba370c8a511111b4e32986a70ee6169a366cf51104118d635387730e79171681d837a8b87195c2a384088b4f1cf43cd88bc8b37194c7ae45758f2a1e4c2e144c1914a2224348447b88f6130462c447b88f61b4a2a4cb1314ca1a0c585453d8f2a1e3c29e8a5e85970b2c275c78f0be61e441d1c3a30ea5139655386df1601130662984f3177d11ee27784f91789103e3ca854887470bdc7af42cb86c60d442078b990596186412d84c10b350b2e61e86530f261e3c1b1835f06b20d4460c83a30c1e185c616825b17f611ec37f82b5177213ac61384f100ce17d43ca84e515620b2c22586830a9113ae32980670bea0d641a885a709ca2ac417c844b09d61a04341863489d7112c3ca879309d61cc45008ad10c4a2aea275c7950f261e44275447b8c2e183c32980670bea17cc3c985df0ba20d641a884e30df20a5417c850b09ca2ac42b1844b0aea106c223839d105e2294444847b0b8a17dc347447b8f2a1e440ed8683144a1cbc50f43a3983230f42f985ed0f2a1e4c3c8878f0bc6177c1b18359186e1dcc23d8613185a19cc33a84310872304c1f882490782112c0e28aef0da20e8a23dcc3d186e1dcc3538c190f1e0d8c1af835906a2096c5fd867d0dc20ad423d8c2709de1b3223dc35906a2169c23d46e180a60adc5dc46d398da13c45e646cd809229d4375868511521b2e7e7839c8a93286c5908ae488971e4c3c78049089615243118aee8d1b2f240808c688cfb177c2e885108983185403385f50be6119401584c108350b2e2ce87950f1e193c31a844707260b2c3408a548c9f2ec42788c068c6b07843fe87ff10c22044419888f07321a3c30f8623144516763ca87930b3917de310862314ad17163c8878f13ee27d439789ee8b8729f44f8862514a9169e2fa8563096d167653989ed0c4229c20cbc229045e01340cb459b80ce0d942e8835108ca00ac0cf80d888f70be41af847a8b2f21cc7b0457d90ee17aa2bac7950f2615d45598a9f0c42))))) (q (q (q (ReplayFast.packedGroup 6 0x9f407e4a0989de0e72503c4ef11152816226840494032f245e383668f7f1efc42349ff85560a4a4fec4e313f712e425949f9878635724fac4b9096127c62b284b693df03fc70949ed86de409a4f4c36f2039279e0cf80d893cb0c3c13c836693c71c1c31646c189761b0235ec7070d7927561eb822e93a700142fc48199eae17ac7db8fcf103127361d187fa931b184c4c649c99b220f0c64a49ad878e0e624cdc44f080926661e18cbc932f13bc1cd499589160ed24c6c21503ed262e1568290930700647b1474585261d1436b49818776138c1db497d80d227fa4bcc5ed076925be30883b49177113c45d488f87d6223a4adce5101fe380a054ce4f01fe3802052c0a9000602924acc4b5096613f42ac49578eb21d4c19a830492ab0b74391494f881214ec25a4927899612d2492ce55124703fc703491f877607f44a84819889e20641cc49118bd6093c48849159eae17ac7db824f080e14ec488c4b5121b12e41bd459f87b20f742ac84b7096a140c26585e68323167c0c8490b8bfe0f541c549078aca12d2480c4cd0969207e1dd881e919f138c46748fd85ce1c8a478c5b3096d15662a785590bcd238e29484b291c3006c1c548df856e1f2246dc4c90969236626784b291af1024467c53b096d21c67ab85eb1f6e093c43848c389460dea460c0eb014122f60808de891772bd402646cb8bd6113c36548b785ee205a45ac01f071522ce7e7839a9163040470148af8a561432456c1011afd229e10c81f6830705ac0d881830bcd2296391864c913b00541eb900c91370f441da48978c220f541da4895840606fa449caf51115223e00a87d8911b121c1c548878c22221a445c44d0739222615b81e0910f0f541db487f95ea0e6a43ec6490c8a0b9c43dc52b0e4521e61b485ff0bf121de008806290eb3dcc202487384063ea2438c37b0946101a437c3c7073521b615a81fd03f121a61e58cb890cf084c0e748658e0e1afa431c44f1ef21012430c2f10525217e22381cc9037183440d485d8a72047242dc1011be9216619981a290af0a5c36a485587860e6a425c2af1039207e40f83b4909308240df484380d6006c41ec369001902161b4808490771c1c41cc4fb11461ba241bc1011bd520ce15a882d85560a42413c1031cc5207e2238404903b0bdc149481b8042075a40cc405077610741c5481780d605f40b748158206399a409c44f073920460be8017023d06460d3819084cf0c3c13344498d121122406c0471f811e9603987a4859f004416742398f1208e201bc03700ad202616f8fee8c871e4c3214177835205da3bcc7870ef1039e0d680e681c706b407146958f1a1a5209dc1ab027504e60d581388ec31e243b047638f121d8a3dfc8110f7d1ede40887b68f7b21843de47b590c21ed2402c8971095200e46188489003222c44e47bb914a1eea3ffc8bb10fd1ec645d87b08fef22dc44d47ed916e21f22f5c8790bd5172643485c88fd721942e4434790320d1a3f4c817068d1f963b986530d2106560d3819481cb06b407243058f1e0c1213ac79104e91f8e3c9900083cb0da40f241b986d206e219fc1ad067d1f863c68ece8fbf0da483247db86d2403a0aec1b102b91f661b48ffe8faf0c0c7e940fd836a03f207bc1b501ed03ee0da80fa87170da41c540f9836a03e20c4c1b10311105e1b68416834706bc0d1419f835e067a34fc7950d3d0e261b48388871f0da41c744b386de12ca258c36f09610e1e1b48386876f0dac1db43b386d60eca1dac36b076912d61b784b488270db4209441b86da106a20ac36d082910661b684188fab196c7d347278f261c9a3c1c78f0f051c963c987248e471e4c39147218f261c8238fc7930e3d06860d781a08f031e3c3c0477f8f1e1dfa3bec78f0ef91dee3c7877a8edf1e443b7420b86d2082a3e9c3470b9221bc40d47d1868e207440d47cf80560ee23e4c20503bd11d632b84ef0a823dea237c5eb1ea62222131c4750b9e11ba12ec25d069a098a3e3c4b906f11ee64dd80470f2a1e4c3238b5b17cd1eb632a840489cb139425b430187520c0c18047ab851a045a3d3c7910f1e1d423d1c3990f373d643f747138e2606fa3b2c8710bd51b767c084090a761b7425bc36f096d1d7e32a8f8489cb14ec7c243a987521e4c3c784e48eaf1e4c3c780491626187c56f451b8a3611345d046dd89c63d722fbc709073514f67bb840884e720ac45b827289d70f0425fc70b07311206384837687eb0ad4148437f8902130c1bf437580921e543c8837486ff1e443c784be86eb2b0c3988b0c8597011c2fc4261801e409a0f6c3c1039312ec1bc41c587820dd20cbc2b509c6147203ac8110f91019e43087c6809b13e41ce4047808e019c2fa836306be013430981ed03d6003414881c9002208c2026c04700ce17d41b1835f009a184429e404d8bee0b2c1a285d10bc602ac239835106c609841bf804700ce17d42f9835f009a1e9403a861d032e150a026c7910be617b43ca867506b20d44165834509d60be414985d10bc602ac2398047009a187403a81c50ebd013616580ab06a20d8c130804700ce17d42f6835f045208bc7c381c5038e28fc0068c71009a150a056c9d5015a24721d4c7930f1e0ea47c4805287531b743718aa8808f011c30c85d10bc60b2c05584730c261eac1d4879b0a36152c61643a9808e) (ReplayFast.packedGroup 6 0x178c2ef85d9088a04dc4a98678811705041b5806f001a177c2e8836306be143416180b1073e022c00c800f044e28d4180408b8f9a05043ca87910bc6176422281370cf2022c0e3830188961a32058c14106d601bc00680470bc60d8c1da833f022a014407e405780ae1f340a080470f1e178c2ef85d90ba211c42a483b5077214341618a3d022a29ec5208a69088a414c35a80b107fe31820e5c5d1008e1e4c3c785df0dfa1434394835106b2012417c82910f26011c3c786fd0282288c3e6836b0f2a1e442f185d9060200ac1db811500de00342228137039619e208ac36b06c60d7c035800d204a006400785fb044e0452180c5d90e5217442b4878f0bc611c451e830114f631942a08c6c8127024c04a8678948f056409b4049828229bc14a8c370d4e1f3460980490ca6011c3ca87930f220ad45238c330c061b3c25c857d0bd60e8c12786e706f20eec30f86451859291e15a8c370d4e1f3460f86530e52011c3ca879314ba30b42fd8645077629c452f8c270a82291a52fca5f096529c660984b914d740ec1bc4a5f89c6294e52b86ea948f1ab4609878f0bbe17642e88569184e138425d8b1894031a0c52947cd82820dac30280470bf2196408287930f1e0d8c1af835906a229ac51186fd0f9a31cc63a8c090ee6014c15b8a008f9b011c53587930f1e1bf461b8a6b0f9a27568298c328f9b1e4c023878f0dfa0504511836b0c0a17e432c86510e0e1a8452f8a7100561f3427d80471446291c50889d4948f228c3ff80471422076c3728981930218b22a4ca470f2a1e4c3c7854894e3291c3c985e30ba211c451e8a6494d705045358a6f85fa309c0808bb894d70ad452f86050f261e447b58c3294bf05040828c2d02820dac30280470bf219643288c3d14bb30dc52dc6a30e0e1dcc52cc6e714af0e8c2be4a55839a31924eac1050f261e3c542804906c60d7c310861f13ee275452c4a538e6229e2527cc69097631c251fc7950f1e29bc535868114b928f61b1835f06b20d447e88bfa942330f43b98c3692a7071c0098a3507f524763f981be90873d440ef459d89f61ffc316433f8ba20d4406980d703d301bc0cf4141828217ec3ca80470f2619141dd879106c60d642ce81e9067e26ec1248679083a3064406c44d0caa1ede7e484048a3730f461986a3079d0cfe0a085fb0f2a011c3c98645067e07a428d83eb0b3a191c0fe83bb0a8630643e6839916b220ac41a87af1f8e01040ef81251771146e3c98795008e17ec32386450bc6177c1f98223026d07a63c98795008e05042fd86470c8a0cfc2f185d108d607a43db82231f1e20347e8851b183120360f487cd86c60d7c1ac835117f51ede3ca87910bc6177c1b1835f07e6089c22082450cf107a62ce87930f2a011c0a085fb0c8e0cfc3c887b90882006c339838f0cb230642f185d108d6011c3c9878f0bbe11343db884303d21bf428883a9875230da3dbc5d106b20d4451482f906fe30f23cbc7b71069146e3c98795008e191c1b1835f03b220341138f8f0a35167619f8c1e82830cfc60f81410a87113460c4141947a18141b480471fd605021a2c2130ae905063cb8a3d0bc6177c2e8833f08d6150c1e683f9002a0da402387930f1e30b461e81410aea0d145cc80230fae16720a0cc3d079a1e3c2e883511422016402d87d7028202ac0d180ac82831e543c7814100621f323ebc7d70f2a0d641a886830e5e0dd45278b048f9b1e4c3c78049162624744a9848501ca0b5429287cd064e04ea3cbca3d0bc6177c2e8833f08d6150c1e683f9002a0da46168797142228fc61e8a4b8f22299c3c78a6906b20d44398872f14962984527c2f902ce003251fc5e30ba20cfc2358605008e1e543c886590ce619d40428c3308822fe451f4543867e178c2e8846b077630642268a4f0a8630b2527cc2d0bc6174419f846b0fae306422683bb0caa28f43ab8a4f187a1cac3978f84949f18141b480471fd5291e18187950f261e3c53e8681150928f62ef85e307e2174419f846b14792916303867294871e4c3c89056826f1e543c885e30bb20d8c1ac8136867f1f54401833f0bbe178c1f88a3d808a0f3251dc65b00da10e420b4a0d8cb6282e1b682ca8aeb00940fb4381870215d21e6c7950f1e0f341818a550d02296247dc5eb049e304c022837690071f5432d80470f2a1e4c3c885e30bbe0d8c1ac85fb0c8a19d4339864707e610e41118248867f0cfc3eac6050fa912061e08480867f0cfc223804518263064240c48107311f2e5f7847d8c0e17e219fc5d10bc611cc038865b06da1e543c885df06c60d6420e86790ce6181c302824907e20cfc23e8a0b0f9600a401188fa8f97011c0fb8bef0f96200a505c04701d2030c0fb88fb90062d3c5f4820717e1200e4018b67040a2d4a401c2030412302219fc7950f22107433c836306b20db41fe80710cb619cc303824908fa0cfc0498f90867f01dc2ef85e307e202ac19f80bd00461f2e007806088fb0d8c57c433f8f2a1e445058a0d11f611f42c0833f084a200c3e54a398cb6105a51ac5fb022928ce16e87249463001c00180f901ee0a1c031431183120c4408e4a2d8b2628ae18581889453161c2b74a2780420e2a512c5ef0be60f741db852b0c89288e01681fa943f14bc29383b08c531c1c3144a1b8776192250bc01d03a5285606c80d11427)) (q (ReplayFast.packedGroup 6 0x22e0458c2c80b3022c616804906c60d442fd80590f72096a02cc179083a0cfc4dd85fb0f2a011c3c9864703fa1e4402c86510cea08cc0dd8c1280b305e420e8c130f261e5402385fb0c8e0cfc4dd81fd0f2206ec11986750cb22fbc1bb8829049e3ed4521805918661a8c2f543038d4217aa02ccc7900b217aa0ddc95117dd05e63c98795008e17ec3238049067e078c4dd81fd0f221e3c33c86730466194437e8179186630dc5f786a10e2505e62fd87910f2a19e41198793008e191c19f89bb03fa05e436782970972304c0dd8bee81170d7c05787910f1e17642e8808b09360c0c32c8364879b3f1c4424303860630f2045c303187a022c61343a786de0e0630185f886ff0ad41bac29705210d963a9875105ee15aa19fca03009102c635180b0860730dc4ea86a7015e307c32b87730e0e01242be84fb07461ffc373862d056a07f4023836306a2097c12d802903f106f605787950f22178c2ec8445148a04da0a4c6050f2a1e441b183590cf2289c0f2801b0491037e06f867881631a9c3558148815f1e4c3c8878f0bc6177c3ea80af0162200c1f8835f037a0c0c0228c2d186e1c1c576872d15dd06f61af81bd0bbe178c3ea80b110060fc405786ad0cb617642e88365067e31d43cc84e10a12193c5278ae0867f196c19f879918790cfe1b2835f0162177c2f187d510060fc405786ad0bb217442708509067e11ec570433f8ba20d7c2ef80b10a121f540578803037a0d942f183f10f2612ec19f43658faa02c4401804486bf01242138a02867f31b4383847b15cd0c0e05786a30faa02c4401865b0f2a1e4418186070ce6107447d4303815e1a8c0de87d50162200c3ca8791060619e420e804520790c0e05787290faa02c440186ad06c60d641248a3b088e3064022851a85970f041e741bd8faa304a058c7d5037a0b2c6268653015e1a8c024901f049628342fd83030ee602c2181cc4709f6228c29080470d22111c1dc84e301620c0638386e485971f540de865b0f4e159c2b08bd9020631120e5c65309f5071e32985ea837b28342fd80af0092196c80f87d506da011c2f185df0ba20d8c1a8825f00e211941da83b9082e106c1dd83fb09c6107429d8377104a213c02d8c270f4a067c006805101a105060de8376822b3f3c1cc40df846606fa057cc330cb6180c5054049815e01243018c32809305040248a6f186d02c662582fd188a04045de404980921f5460986ad015e17ec02487d50cb61e4c3c8878f0bbe17640588653187a30b43a885610e0e138461384bb163a1a1c53640b18d4201240a080470eca15f43f683a30162037c383854908ca28f40168a2303ee0ad40fe86e70d0618a206fc0af0bf630b2058c0af0bf630b435086d90f261e3c3838549150a28443c88793150602c435680490faa196c3ca878f0bbe17643a885610816138433c8a6d04661ae438a40b1808e05041b580490cb61f2a057c0490cb605041b582ca815b1a84311409384a60772029c36b00a5016e35284bb0959015e01383b680a7009c0c7404982820dac02385e30bbe17642e8836306be1f3402b80490cb2016c04980ad044e28d41fd85f90c0613840298471147a0e0451f8a4f188d014e02b81410f9a1e3c3c880490cb21d4c3a885d90ba2024c2b58165026e01ac1b5802b019e014c81340ad8f1e1e4402486590ea217642e880930ad61f3402b813702820dac013826081270124045c6592041016e3c78791009219643a887530f9a015c09b814106d6011c2f185d90ba20d8c1af802d144607dc2fc85fb0462003c813856b051a00340348471076a0ee402d84af023901260248c3c80b31a843528c7d05fa31ba02bc04902820dac02386070bf2196461e40498e5205043ca87910bc617642e8835100921dcc0498057005600b4238808b034628f402c8681089229fc5d5872f05fa15a453b40598e521e442ec85d1186e299c17e872f0ad2298202bc09300921ca40a0836b0bc6174402c8471015a0c0c51e87d7084e015a056c1410092178c2e8809300b211c4056808b0ee61ca43ca87910bb202bc3408a7f0e5e29dc2b4816505fa11245d540af8282011c2f185d10126016423883b500921dcc39487cd06d6292c61b80b120b60b0c08a40ad8ee61ca42ec85d1015a02bc340837f186e0bf42b440af8f2a1e442b640ad86061a0c1ba409380921ca43ca879106b20d4417c80df0126130c3978ad30d062942049c7910e221a0c5008a4c80b31f340a0836b00de003402980d3088e29bc02bc01700921dcc63287cd1896194c09b8b89205a107c63b86a314a9014e2f1836300a604dc00980fc80a71e543c8809280931ca41a8835900920be40a087cd00ae014c01589e906d60074523405385fa1ca41a8835905f2194c02385e30ba211c40d18059051a288c029808b015a2e4c5d582b71719022e1b585e306c603e407d836500d6103a02cc5d106a2068c02385e306c60d7c14882b5058a00b40fb83b50772138c04580ad00b203ea056c78f015a1e1453440ad8f1e0c0c056408b97561a9c52940578e520d441ac804905f2050402387930f1e178c2ef85d106c60d7c0e5828d00ae00ac013802d08e2068c7f180fb058a28f437d8a69135e251c48483a7015e0f3401a8b4880af17642e885690f9a05041b5804700ae01bc006808b076e0564058c7950f22) (ReplayFast.packedGroup 6 0x25542c289df0eaa1ab463d876111921dd443546ef8ba60d3c377878293231d844ef4965806a04ea0a7c14f12c924ee4c8814713b916160a3858513bd24be0d781b1036624ec0a3892e8e6b06bc0d887350e620e52363c6c70e4d2a5e1778292952b0fec24a848f0cf12a4e2fa8a918046407243fc3c110fd2a3e2c68188951b16d40cf44db85c61b2439344d589aa136c2ef4a8b88621062544c3b709120ee2543c6590eb51c2e3858396950b1064243841a950719643b38758950300541c44a7f8ffe1fba53ec48b0d3d015e1eb805694f7158c25b4a7985260b5c14a41218b9a173c1dc81210765217e19481d710be411a53bc3d320191e4e24380fb096e1e4c25a440186ee10041cc4a75801e3d9a539c6e50b561062538c60f10f129be30883d50bfe1922536c6531f51273e0da81af06c20d3c06a80d10052096a49bc1af036624dc09689ce94d306d40d78a678056119406847dd802e028a0cac7170da105de60b83c316ad031e0bb8195018e1f72530c5e10ba6185c30c851094bf17f438b864a94bb08cc0e14a578f6204940204a558972046a528c2db03f128062468a00949f0b7c16b81f894830f2c3838379148218b206bc2ab0221035606a800701ad2936177836694970f8401383b4948f301415b8bc0940b0a44289c307052909b632a8a0481cb0b54292813904da0392287c5130b9a143a2ddc2d904f6078c11741a18b76068a0cec1a1033a0a520d0c333109e06842d784b6948b14bc29383b68487186401685710ade16ac28183b88483172c2eb8470847b090c11e8366847708ec12083668def0cd42d986f70f05290e0f483b884eb0c4c13a4a41849e220a51fc07108ca105a4cac9bf132a1a7a51ec619005a1e641dc852907f51ee613f87b9137e1e6251cc6130c9128d630b85f8945f14ac38f4a238b5611ca508c213002600943008613131a07540588a0d83f20cc416b8036941718340ea4a03866a1e02500c27d018a03e214cc5a9053121d620f887506f527a63d8882106f11f067cb87c093cb0f2c1bb49d5896e12d429385108f3300b43cc49c181ba00fa4dfc4950d3d26960098213134926ee2c785de934b074c18781d49343085430981d3000207e24c9c02d07712616243847090cf004c43349738dfa1c0c295872692e316dc3c049598c32288a3d3c7a70c59254e2d585b1096d24262b084b691ff087c2ba48fb8746220214cc529053123b6229840891c30b741c0872690db1624222485f85b20c22427c3330b6a068a41dc32d03450c26140830906cd209610a86130c9520260da81b3004a004c109805c900700740d881b31fc91f5e20e837a8fab007c08c47cd8cea19dc18985950edd1f2e3dc848b0d3e11ac131828b0b72033a3dcc48b04fe1a7a3dbc3c10c560e643d3cfcf11051e6630c83b48f2b17cc2f6867b0cea124434f47938a4e1e462d885de8f1f158420c4785865a16bc0b2819e8eaf1bcc4aa472f8a561c92057c527015d1cae18783090525190e17386428e27201c11b47118b661c420f4c0d701a616d419981e88e230cd437b877e8dcb10c451c46b98d7201ec03f88fe8d7325c403e88ec879b081c31683cd03bd18ee31d8aa48d23005c08b468d8bea17c432346878ac212d2340c44111c103ee2c4858f0969029e05380a3050603ea33ec4cd0c9f047c08c82e11fc5188e32c8ff0806f00dc4f2459f806e167a0c1c0370305187e01b89588ab300dc2ac4299806e0a620c9c0370325099e01b82668bcf00dc4e045e3806e20222efc0370bcd0d9e01b83668bb31b8c34845d1883a15b62238416872b0e544ef446f88de1a422a5c37b049e227a2a4cb6d06f1150e232841a8a3726144e58147157914265178973028e268a0a6c95d134a05344d044c381d2017a23dc1fd0c59112e3ff88a30c5a21b437444278a823e52207c20703b90f3e00789ec81170da404543c59ea23e8a1d4c6a70bd50e56566814713250d967cc81c086c7107c0e6435f8fca1a9c2374359805a07e21a8c6a714ae012219fc24f06f10bf6035817d014d09ce7d58fa2841b09cc1ce41bd8e5e26fa04ac09501f906ee20e87b682f3138c1ca414989a212ca09bc02d076d0416350883a817b148434740b180260f12057c4af0a1901263b986e4808f1fdc3b2404589be403201bc0af183e01141b5804700920dc430285f90cb200dc61e86ab01620bf46134037809200dc1dd8149083a1954022885f01790326008806080b308140ee40498092011480f80bd0bc602bc2e8847101920dac0068059002e04da02cc059002630b401b8c1307962d6205ec03707760124023901f0769011602c803700920d8c1a880450bde17c430280bd037a003c57940459832113419f810500b200dc1dd804904961e543c9879106c60d640228c2d029211041e3841d16b2152c3ab82130caa0c94124861f0cea2c440e686590e5630f2082c0af0bc61744235408b8042003202cc0370776011c3ca8793041900de02487950f220d8c1ac835100b2181404580370cea19cc22082491376096a01bc08b00b218143ca80470f2619141f58647015e0414024878f06c60d4432c825b03c61bf40bc8c6518ce1dcc01b417980b2022c08285430f26011c3c7879500b21814045864700920d8c082835104b6078c37e80af0bc6174423583a90f26011c3c786fd0cf9))) (q (q (ReplayFast.packedGroup 6 0x142a466c41d0b89110e22185de919716ac51448c989c60b32463c3bb088e1e62462c3bb09c604da45fc6550a2d22b60be811881eb03d4238489985c61c9a448c655112521ae17088658a5a3f8a42fc3cb0a91213681d82388a9308242a44825858607d2405c43d0145201e20e8bfe884b1d7421247e98f061d4221bc5dd0a2110b621684368fcf118c28181208fa30ca43e847e18bda1f823e8c32b12b11d1e3a387d08fc313f452284b28fa30c343b747a5841229023c9c0ff1b1d1e462a38f948f1f106c54287908eff00940fc47799b6e11346da43cf804a0f3a3bac76f0cf11d861e0844d097d1d5e1e084f9101d1d560d981b1022d1cd624383b48e6713f41ee81368e270ce43c04247848e08fc1b34709877604da377c6550bd518967cc8f710fee07041bc86250d7d1bb6137864c8d8b0b0c14846c39b1a03fc6bc46c18ca63702272c4e309c91af650187008d2b0f0c1bc46818caa36da333c6671af519c64568dcc8ccf04046dc46658b0e163c20c4641840a1902321c1031b31190615b81df139a02b2318c631083118fe1e0839a8c7b0de43848996864f158419386318f26106a2e0c8e10b7f14c425945bd8b0e177a2ddc517056a3f1c0ef45a3820235ea2c2c02707c20eda2c1cd8f0aff03fc6bd457383821adc316457182023602292c4f110fd148e1e08a6a8a3f08141e08548886f10dc2ef451d8532106a28dc561132114667f185370a5a0ec226dc1171fce047a261c2bb0521112e350844a86a3194c1a84485865229320c1c06b030511fe0158a4288b7182c42f40498d4e0122228c6a50d81109635086bc872b1a84432437d886229ca1a3c00f09850d0e3078774867b183c399422d8cb62a2a022c609003e0112115c22d06b608aa19dc07114cd0bf600b82fc815f16a405743278cba1e3a190c60113410c76300882486370dbc3d240e3865e038a176c33315190b5629884da85a301c453442cd8c32264a164c6111495068619d81a0826f186409b427790122842137c52b0ead09ae302868084d31834513423987960de211bc36b206106f65278290834b1164129851c82ab15ec212414f8d4e27720a6c5730b9615c20a5c4f9073505162c5876e827709e412c4139851218c453e40e79b9e11346ea40e38e9a02fe2d68780811b174c1a7860f0f0500e6468803902aa00e4468814b11a200e40d781b102a2258201cc1b1007225fc46881af029d00e646881af028a24bc0a3808d017e00e419e82ed064224ec29280e3072a161411c88c5064e039c07f813881cf23440a28147035e06d447c892f011a02fc01c833d05da038c2c283950472232432189c5118e3f6c18e89ab063626e40188033133a16ec30e86410fc218f2071c8d1028a24bc0a3808d017e00e4190893b0a4a06bc0d8831d13560c6c4dc81b511f20bec2e981a50bca04ec31e848501ce053433889cb00f6160c0de88990686213443580e3084a114405583fd08e227420dec1b5035e23e42428361069e1a54310899d03c6096a073c48500f208dc4058807068622440738695006200cc30e85bb133904ee0d781b511f206c433386691396029403d8b74817f06d40d788d1028a051c47c81b10f1a1e2431e89df0cce19a44e580a500f62ce2046c1b5035e23440a2814711f209dc31e81b104de0534332866104d226ac46989e10bf100e60d788d1028a051c17d892f034a06c41ab85db007216fc2e085190a3e149429189d913ae24ec4e286ed05a202343e887610e521cd4361876e807306bc4688145028e24bc0d880bf05920b5416689b9127626c4377808d02760e542c287550e6a08e446488bf119a06f42d189d90de600e4135863c837b06d40d788d1028a051c47c81a510d612143bc863d0db200e209dc3570bb61b14543876e817f06d40d788d1028a051c47c82fb125e17840d281b10bca1fa48048347100a02fc32189c508fe06f422d87d30b0a160c2bf851b0276275c333803106fa18f41fd861d0c7d116e4688145028e06bc4e285bd015606bc4688145028e234c0da88f90ba606c42f2834f08b62744238847307fa196c1cf83a113b2168c04687810eb22a7c4e5807b084906f60d2814505f6402423f87d111961fa43f381b5035e23440a388f90ba606c41a7877f01c616f403c807b029a146c33883950ec61ca40de447f836a06bc4688145028e23e417d81b108fe121428d863d0cd6053403c87128eff1fa43e987e702ea038a0a2c8d1035e05144de463f84ee121404b463d835e06c44c7814713b500e60d781b111a2174c1a7877f011a17841ae8725125e06d40d9863f0c7a01944b68aa1006600e4489496d835e06c44b6814713392a865b7877316d524ee468893b15950e5646881af03620e5249dc1af036224ea225c70708952a7e32c866d0bf10d7e329835e9537141c25b4a9986c20d3c12f49e18bca0d841a7869f0c26096a4eec7730dd5264632d806d087210624b2c4cf096923460d781b102da2f4a085c10b06f51dd62fe87170c891cce2fe87170c8d06f63c081bd0e661cc44f041bd837a26f2321c0bf0a462592168c5e1035e0b44166899d13621b2432147618bc20d740d788d111961de436c87230d5a1b0c4c846ed8ba60d3c3768782864306bc0d8831b064226e4377808c84d706bc0d881470dde02340da88f9090a0bec2f081a504d6) (ReplayFast.packedGroup 6 0x17941b0834f04b604ec06780d5005611aa09dc3fd06ba0d845f6813b044e174c2f283fd08e20d841a7825b06ba0d5c5ab8bfb172e114c129820313d504ee11985d30bca0d3c48f8027004604ec2368c1706ba06bc1ab8361069e06cc5fd8b97176a1954229825310c6250c09589a8923f06d40d9891e968f0dac7f44b419d6a2cfe0818e4c967b135c26e85de893b008c24e4b3b865e0be214fc29f05212ce62ff864a966f16c4286485d8a62217259ac1eb05212cce26f86090da92cc630b870096230f044074b0b883e3dd2196c32d1621280650080648a270b0c28986c4904b185c4124b07896e12d429385b10a212a0e30b82c312cd25ae2d484b492d301c406c496783f209ec0fd4961842e09542ba48f1861a0be2182c783060a23c24afc2e10521252e2968533096524fe7a58b170a562262088c215022124f614380fc927336a42268da69263149c2c885de92530c4c3b7484f86da252a3dfc5ed0be619ca398c49308891c4614182488d6b0ca416246b38c1a074a199c023031d058e24c8b0a820f041c5d94161855a2c1a083c10702023082084c4070f7e0202083cb2f00220dbc0838293152e20745418087096e12d44808c2f04de1dbc08481611eca213a084c1a9034e058c084895f12d21ad44b341638356069c7ef8930820f0dbc0d581a7054e0abc1468c2f02da156c2b281451872058c1998113020e12cc49c893f04de1acc49e4333835606a40d3892912c225a4086873109661c444b5416380220ccc0b1800d0046068a0b6c28d096e12d4089816d02de01bc4274b2f97a22cb607f8bb290cb0b6c4324a83802206a40d681a702ce057c0b2800d022e010c47344a5894a13ea2b5c7670cb22a0c3a985ad0b0e15aa595c2bb05420a42594c4b902392c9e2fe84d3096a12cc28e85a915e614420c4c117023a164c0c44b258c2217e2591c5870b5a177a590c2031f9915162a28e5d1caa150472945459d9a151c2a28eca963f0afc0cf4a0b8042282a57ec66515f92c762c4840b0add2c6e2c4856e83a30ab430581d09633184c3ca4b178586185c3814b158a1e143429483b4962705a4588c3330529264e067899301a52c3e01481f2961b126434f45998b320622585c28b01f12c2600082ad05222c1e22d8292960b12cc0008609053119863308320814f028c24680c3014d2c0e33b8673062e2bfe2c8876e8c6317cc3184afd8a4e1e3a57dc5870a4e16a42ef4af99c222bde07f8e5e85330a648064af390ba1b52578c41f080d2bbe16b82dd0da10a661c7829909692bb62d684b6937740341c5852713752bae1298ed095d3088c06b4ae7819a05c2572c0731c992abe30c8aae953f0ff454f49df86da277a404c02510111c76308871c864f197419343018d420c02002c601000906562fe8194958717f456145018c2a14021bec65b06f90d1e0118346937301cc4dc441b80e6106a2c2c6110b092b8e00780e900460182570c36d0056127256fc36b1efd2b7632c8adb8c0608da56cc6cd047127061e5820913812b5e00e8011198d2b562eb83f2931b18044c648af8bf6184c164858507c2087c2d888af0c951dfe309821f0efd2abe0168aae95a73f8c2ea81889567004c0ea4005800a00244c642d180e2119401582d0955f0b241f0821f00222aca138c36d04e11f3e23287ce935701c44d54a1b955e286a568c7671ff9286e7ac8f510732286c0ee49b98cba26e220dc65d08352b3e32a8ec6959b0f04102818c95971c143254ac98a4e1c02563c65b1d651e2632d8f028f0f1e1c3c48738958b19546ed498d8c262632561c7170d9d2b0678686571e052afe3298f0c957b1d9c33947378ee61cda55dc41d0cf52ae637986d4956b3e8c6c74ab383ee28040304ab18b661dea50dc1fd1435269632989a4955f1a4c3474a118ece284454143c5878a2082556c7670dad2aae7a881fd03bd2aa63298ede954f194c66f4aa58ca63c7a551cf0f0cae3c7a550c6531e2d2a7e32a86531d252a363298a8b8caa38fa539ca330da927664ec8a698d561aa47954a679d4a1aa44ed4a4d93ba1aa47244a4b8b661e0238ec3dd0e3a1912168c3b505a20ee24b8c9710df5215e3828856934b15f41d1814e901320244d2451d8e2e1b52168c2d108ca147451f4a438e2e1bea506c547080d26964d28345042602c40fc81d504f20cc45278366931b263410a81d5141a074a513ca4f006d28463a88a03865e1e0a397c6d70d9e0b8c39749e187760eca4efc65d0bf1277672086a71c85276e74c86a71d35276678e86a71e3d275e38284b90da91f1e44c870088870eec3e3443d887a110a4e8c6030bf63c82234c46908c2177a40fc24f108a207c1bb49cb8c063c6a4e2c655137b114c7c249b98ace10624d8c0e90145140628083df076d26ae16889aa830f061c08d49718e020cd44b849ab947e11943cc851d0599268616e8726900b0cb40cf453d889e14f440945c9900a1722469c3c111a526762fd8f18932716e40cf499193221d9206dc6051a15020e06d808293233dc41fb441b8ace106a06dc0db00c115b620e856d0731263e1e0883510520e642e883f6814303a4050497f852e07024b6c1fd00b915ce104857292770f0c1cc491f80be247c02e492f8b96175c2354913878612fa47cc2c30e012386278839c866f0cdc0cf48d389e20e6a468c5cb0baa)) (q (ReplayFast.packedGroup 6 0x4dc2f0c2b509c602b223dc707005a1864454888306021b9c27182b5076e0d641dd847a8bb710a42ed8003082d176e1e88429082e0e2c0038978871b00cc218860503720e1c00183d507a60f441be822d0bbe162c339867b050a26fa134c0210d66282c3008269201a19ac324864d0c1e14c436482e30e450d86037819b14290d762f48874836b196451a41b38c2a1bea0d8c60d0e1d00ce019835d169106be30284310dca000c1c54169802a060a01cc5ef11b2133c25a874f0e8600e414a412f800e017a085caf511c1029622685c2811f10c432d867280731bcc36740338d1e00cc31d8b488067176c2f28039088a00cc00b81b1036a023c802868e8067200c0528b77002e00cc0528b77176a06d40d890050c4102962ed85e5007201dc40184448137134c15786d680732ed40528621007202945da809b11e902965da80ff007202944dc8bd2814b06d40d887d5021602941b08b70814b042c01c8033013606d40d880a5071a2ed2085cbb50066042c0b48123025d05a601987d50072107c5ee808d013617840d781b10bb606cc2708119000640a2085c10b114904be0d881b3125a06d40d9894100f22392085c1b5035e06c4085896300f223da085c1b5035e06c403f807d11cd02363018ad0807300e43318039036a06c41b08b748073241404689051876307432b8c11083e06c40d980390a76101c41f8f71021605a4097828d14aa0dea085c905183a304420f8077172e042c00887dd01ba2d5a01cc1af036206cc01c816b00061eac0974905976a1a3c31d81011845240e008818291eb040462148a5836a06bc0d889a312ba01ec4794803976a040407f8c430c762f5a331c663176a040407f8b7d0c762dc23eecbb5036a06bc0d988f7024623923d0c7a1107d042e0d881b3182230ec5ba8c1d0cae107c203883f1ee2042a347c68f17691f5607f8bb4825f2ed40d781b3025e26d40918948825f2ed40d781b3025e049449a47c580221e2a3c1c4b91ee91a3e07f8bd28cdf196c33d466985d61b4a331c1b5036201b43ee463b835e06c431d4169835e06c403781688c77158c039816a8c4303fc5eb45d384a60d7a236c2030893408c0ef43a1840607021c2c831074602b21c0c6050cf50d8601980a486bb06c40d984d10fa90d5e21881e4869f0e1425a41f58c2621e205bc0b70f8a07720c5c659070105de1ea87d8827707f41dd818c825b15a40b540b381662a7409589b2816704b409489c2813b085430981f481370bdc2b28038811b174c1ab85db069e0be42b780388067200c019405d8cb211f2019c5d306ba06d40d883570bca0d841a7824911ea02341b48605003609ac051806b00d2240c32c85f91532017404d8227013a0f5430a83a10d3e1e0c5cb813b0bc20d7439280b30066298c4f58a650c422d92059c35d069e0b140da81af08a611246318a4714910276302865906d217e404d85e10bca0fe40b98b970ba6179423680b3013a2f4a09dc25317f500ce0da81b31286241401989ea813b17842e9835d069e14441628bb5031606bc49b89b6813717842f28237114901760da81b10036028c034836900d6240c32c86050bf2001c1c784b904d60eec2f0835d0bca0d840d983d707d6017411486170e4a1a7c3df87671856298430b809b013a02ce22c866f189d027604e8399182d027641587f70c2e2cd414b8c31072a30d204dc5d30bca11b45cf8b9b17522e2c5d2866f0e0e13e4580408d923e23d41b08357049217841ae81b5036217940d9809b0276028c003800b00d601a448186590bf2023404e805f00ba0fc430c8228813b17842f283fb1532174c2f28471172e198c059408d86c20d5c12488f5036a06c409d80a300d2002c03589030cb2026c2fc8a99123e0d7431d808d0c2614ec11381770ce61a4c30885e10ba6179423683f30cd2195404e866f08122104290868f04a62e5a337c44d08a62e6a0bbc76702ed18ee0da81b1014601ac48186590016001c0d9805f0c760172334cc4f173e174c2f2846d0bc20d841a783f316be0f0c12f80b282770d841ab8017049102361b083570492174c1ae813b0cb2188c0b98613011a2844113875102ef19a40bb409b91ea0d841ab8249036a06c404d87dc8cc730ac1e58b5681370d841ab891f049208cc0d881b30006001c035866f023217ec61581b5036612e4331809b0fe2017c127823916ad026e2f081b50bca06cc1dd83fb12da026a4a8c44f0731247e47a836106ae092448f806b17ae03fc5dd491f836a06c43ee49038ba6176c2b7813a91eb0d841ab8249011e110460848a58c260fe2337c66f179d1d5622c839c8cdf03fc5d7466383860a5c3aa449d855e0a421c6c10116f905de2f0835d0bca05da059c1b5035e02ca122c6150bf102766008b51013a2e420bbc6110c1e0fcc452408f811e05da0c1c36d093905de1b083571006092209dc0390bc2174c0d783570bca0d3c0c1409d88b20f0c04e40b3934e027448180b311e902760da81af0719023e04784391839023e1b88233083a17942ed83fd088a0914331866f013a023c09d8bed168e26a42fa8009123e0ff42e985e506c20d3c23589cf04be07dc0fe817712a126a62fc8a6113522d266118101176926a625b84b30a7612e432a8f748307060c17c413b8bb617941b883fd088a023c04e8245083a0ff42e981b5035e) (q (ReplayFast.packedGroup 6 0x1f062b189ce821302045b9806d161230841b78bb302122d543e080ff17a2158c0be881702d629d42da883a8f832ecc5848c2101fe29ec5e8410997661e5c6078b09184206ac0d683c3007a1ebc41580ff07362f442718a7a81032cbc0408b950f2e303c0d581ad021212e43e089e916a91f065848c2109db0dbc0d4c02300224072084cb0918421e5c6078907187212d45848c21035206b429d85631836107c32b810881032cbc3cb8c0f0102306c5848c21035a069c2b184b709c611642764081835206b40d3841f089e02043e080b48f2f1e5c59e80151612308430282988f773ecc219806d0bde105a3cbcb0918422d543dd85ff0c1a30a45f582090f2e138c0a447bb961230843dd8b7309a2006c584829918411eee5aa81ab035206b45a383bb007a1ecc3dd8081083a2cf43ef4b47967a007c8064b3d961213446104b31814e105a594c1ad034e13b605a84ed0739263632b898c8f2f06ac0d6886f0f2e00ea592c02700ae1f8c1da49e9878627a401e4b238b261382584c10117652bf615589ff001a0a442f881d495070aac14982910c0e075250bc2af0d8921762d4856e8cdf10e4337471f90ba1c7a47cc2c3166123062498676905b01a4460477d858a083c1b3422f869a0afc117474186723d0c3538f4086731aac3548f4685e33be40f7c1011c39079e57e81ef0bda079c50b41ef95fa0ce414f81ef0f02292c3be85cd058623e4190898b0e4d07be17881ef10590bc64ff833905e22bf43a5874104f62a0c0fc8a9d003a073a582c0ff1c452c060808dec95fb0ce414f823c85e30bc41b3825b053f0ae414f4089843e0222476c65511d9150e038854295f72cac01286c50c2e0b0c5418295060e07ea568c001159318542838a43896e12cc2ccc3b9151216ac2c38a450bbd071e35381c686170c2c0af8598911f16ac24385de911b14d4391478b8b621e3a0a9c5ff002a161444781530592149c2c785b1125a177a0bbc3d50c2217fc28383b7076200040bb888d096d147638b851d0b221b42002c601000a3fca184c36b1649075619481d703aa0b6418440f98a622b2205dc60f148502263098575004a0da41f5801504160184249878b0176022407c41f384aa07ca533c887112e0f543f1c5b114cd18ce25a84b30a9a13fc2ef42e98b6a29ea0adc2dd0de218ca025c6090daa1b5c1b4801f008a0474149811f05d20c342cc804b02b518ce31987e28b3b1a84383859c880b114c32a841f08092a7614689568f23195c3c843598c320d6208ac3c702292a6622684808f470f1c3d1884894cf007c1c5900d090e1c3a532c137077601024ccc499092619e2434c86907822662434c8691d15298e2b08fd68fe71fcc0e04a61883e195448a4a5582d620ec0b74a4980d6005c0be881715be20ec0b54a478f5217aa2a4c3cb0a923b1a518c44f0db9289e1e58209038229fc316499188a60d7a3d4cfcf049e0e6c3c1c4e313f60de22e8c4b30a761e0a225c4e30895017e518805e822b113408a86ee8adb3f3c12783990ba20dda1e6c4fb13223d642b6433f8f520f343fe86b7067d029e00080a69387158c4e184b6942b27f40564a118aa22402505cf59111516f62de84b68bef0f042fb83f686230c4408c49eb878e22ca4e1c5ef0ac601cc4e140a782fa029a4edc4b30a9a064a4e7c4b713871b3c25a49bb852629e401b42fb85120b641b340c785f6051c09580c686930bd43ad8335052909f61a4835504bd03e613e80f89373104c20a85ef00060e3a173c5ff02ee3eb4537800105ce21ec44349b78a52177a4dac329061126ce148832905251f662f48862806700cc4c5453989a612ca1f3c3e70fb114de17485391fc5012e02585369353163c24785de934f14e417487229347141425b499784a63702183c30706560d9a213c6ab084d263635585411f0925e6435811892db00040e08379052e2ca22f3c6e50c0a08b42f3835692c713142ef49498d522bd44cb46b3899e1aca49ec48d127902de22c8253016d250e1ec85de91c714bc471479d8f3a070a4a0c01f09a20a6249bc565205e05b440e41218b56048249ac619059a2a242d585de911b16ac2c384c508d2177c2f3888c8b5f16bc2da84b69263194c139421b842e086c1b3492d890e0f8c1c548cb8966232c25b491f899e0a62482c36f0c4523d61f0802700c1116e00e845a91cf299c35589da91c339c40818f04914b19741684299853212ca43acfc503b91f4614a82910fa20c1c1b34803840e29020bcc17909651f762fd8eb682c304046ff4033806605823eac03316110a6601982988f5700cc513478f806626ea387c03316791bce01989308d9f00cc57e46c780661e3a359c033160918c601986308d1f00cc591466b80662bea002c033000910f6019843c8cc700cc4c64469806611a2193c033064d10b6019842c848f00cc12344d58066135211dc033047512160198484847b00cc11e445b8066116a184c033061100de01980368b3f00cc2cf461f8066187a2acc0330ab1064e019819284cf00cc13345e78066179a2f1c0330bc5177e01985de86cf00cc1b3463b9c9a18de07f8dfe8c4312ec7ba41b38066161c2f685df164616ac38181b307620b7431b86c68b7b00cc2f683b90b562a2425987e10b7917966ff81011d6911ee30c88a911061c1c23d867f0c52189c0fe83bb06b2) (ReplayFast.packedGroup 6 0x1ff41278fc7040a180c1e08acd03820de4315862d0f1a1adc5c28d6d02aa127c28b41cb9ea2072a5ecc6a3039516862d08bd497af2ebc41a4bd58bf635225e9c1011a2516862d08d3097a3346c07f8d068b43168423c45c985420d9a2d0c2b50522081414b81c10fde350c7a881dd0ffe3d641e083990d0a18aa23cc6051a8110063028c86822f17b408b4155905220d41e0839907360fdc20083790b4211e40aa857b0a2a17225e7c9c31647349407f8d14948b00445484117823a045c5228b22979b04fc0d54bcb8972203a5e4c205175e2db441a8396978f081415b87f2978b29ec4304bc38c0618146ab4bc18c06323a5dfc6571a892ef625b816f8c1e02fa025c2af0095043e00182f7103a159c087816e9777085c0f94bb989c626925dac2a7152d2ece039832690a723644b284e30a7614f2201c82910a6016c35288c30806145a548c5f1152105b614a816d05251d8e28385bc8d7f17ec6b542ff8d7e1aec17f87629763003c5d24baf9f8e3ed45b54425852e109454e4bad8bda2d322f0c5ed005a06f42f085bc975701bc06c43f585b20b7c148433f852e0fd419f4ba98bde17cc10e871b0e0216cc325850b8a52142a3ebc4b90fad29461a68a508aeb086c2ba495f85b6257a5d3c0a702b12e961b6905497473e3406a8001100a055c0514b958bda2e5252cc7070d4229620dec02d12ce06f43e84ba18c322c923f1c02d0c320ed43f183b6973f1164026486190c20a445cec2b906cd2e6e226804c950b2a1420c84350bbd119e23385de844b08941b34a51850e264a172c2e514a12bae5758db292f325e408f4b998a9a177a05fc71701761c0419a80be88970b341dd844a94671b4436b853114652606383898101592e5e07f8e74972b00b43628b2f85862cba5c9c2030fe524d62c38a45126907560ea829283af007430082ab13fe035c148888f03ad2bce38b85fd0c1e0cf4325849507e50ac615882ce838b0f040e289fd07350c7e10481c0818f0c7c063447b8bd211ea2b5c56b1559136626c8af2970319547be44a5878212923bec2d90ef9029e03580a6884f195c21343618b9e0d8249fc2c3127d2bf600e8afc8e6f194c39b4b2587ae2c92137c60304dd08be1a5822e8097137c0254935805a24d2589c2f316252cce195823c8e330b7c5c04095891e025228ec0170e310ce6352833888b717f428e41f3805207ca159c2b308b50e3632d838c811f18140474b1d855e2cca4dac5ab163920260098808911f0b644da45898b12223a4d4c52f13511d1e2c5874691ff184c47f4501804e1402584cb09184100f601e8c14934b1a9c4d245b38e0216cc37e47b98f7209a25c8d02303b90e0e1b483828fd30d243f441ad8c2206b2468cb5d0cd514ae38186fd11a22d742da852b0bbd125e24b80f692b308c411582d912b123062458470893312644604b8f8a52125c2ef4b8d86aa096a5c5ce7109de39d25c4c559096d2e1e2af85de940716cc5014b838eb216b43a94037865600da5c0c28120151a7e142869e96fb16242d485de96f3094c46a4aad855e2ab22cdc4590b352dde30a8507076122ce45983a896eb27d42ad85de96e71b141618617165d1bfe14884b709661bfc381860f05a92dc62d485110baa15ba4bcc979096529ee15182a906cd28ae0078ade81330abc149853909a6021c08d809914f616345154b6f8cba158420947378d4e1cda1e6c60508621b941be83cc8e7f1cfc43c446388c611742ef85310c650f363ef88b509121c3a11dc3c1079908862298d78839f0d9c11d8221039d130e15184c296db20a47da88211ea22dae0ef871d86fe0702134c02d0c3207da111c22307d609a238cc17d200919162b18073082a118c22e84b5096e295429385930bbd0b9e30883d50bfe191438e87190a620b9a5b4c4f9056e06924b6c7af1f323dc4020813512d906b61ea81ac81831d9c06044a5873212fc7ac84a4866f034419b80d296cf000c48fc609123d04be001812e961b0a2c5864b658a5614444b5850e96c7052c7e783a896c3080c1028cd896bf3ad475c84bb1d5d0256028809496bb173c2ee850a96b719742094b59941621025abc4290bbd2ab63018aac925b24b44ff4b55840a1fca5a9c53105aa28cc14846ff852a038c37f4b518e2e17bc2f983430c960a241134b4f8d561d925a6c291165f2cbc14a4b4b8ee633725a4c9c312812d1e32d831a8bb711742ed4b3d8cb63352367c4bb101d170643281170236000c25786ce84df17ec2f885ef0bda09bc2e04b378e021bf41978a4a965f259c0fd8a4f060d2cb62ff894096530a9c430469182fa1a4253dc4af02be046a533c071064d27d625b84b513d3140c26485de808f1a8402383948c1b007c306892d855607560ea829091af0b0c817483b883a02323d9c489092e03423cbc6c505860a54071893e8f1732d43c1c0ff194d0e5e1e087830c7d0d3e22f8416835b17fc1db83b5125a17fc3c541ab876e2cdc1da41a7805a04262ff8a66816b12443c740818c12133c1c3834f201900f60848c1b161230840d681a7035600f45ca8b2d016a2ca45e887c309c627c44208c390cae235a01ec03d16aa02045b98b0918420dbc53a41ab8212113460d403d8212306c3cb8c0f161230840d581ad078600f43d987b10f5e3edc410882b089a0f0c20083970812138c29d89f506f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb47e3862d03be34cc1e581c119060a5c1488293059e1ad206fc0b305fe140c27e85df17aa02bc6a684b509c617b40de82b50452162422e848b043617844508f990fee037c212c4790209037e30185ef0ade1094149874701bd11e649b8bbf0caa35a210dc6031a2a03fc10d89371a4908a62f680b3037a0bfc5ea8d4d09c6180c3cc83bb08f208a459144798e0e178447d862c84530ad43028603126e086c0978d40843726946b9412f8e0e220431640c987b60ed424680c881b71d9428b8f991f8e2daa057cbd50c3a02cc17f81b701b602bc2668d17004e140c27e85ed0bbe00441ed83b5025e12340de82bf00c203fc10d8bb51a4d02be05980db05fe18145ea84791a82009c28184fd0bda02bc27b83b4815f13f428180af09d218740db84cd025f0e7c013850309fa177c0088053091a018409783f5045204341a6904289d31a843838027097217b40de85e11152228412787f70c4a0dec1bc86bb052e10741dd875d05260ed400889010bbe12342458061111e19e223ccbd50166036c17f850309fa180c5e18d1508f234ec274879909ef0f6c27b46af81f618f6243844489d30e7c31e84e903fa0a4c134810d140118f62f68603037a2f3c6b280af09d217bc149829703823ed42de8d730b831bdc3ad45bd8d4e195c28b44e98bda06f428184fd09c6180c14684e909ef13342ef44e9804e17b41da81bd056a0afc246801100c2269410b88611ae511e601384b903b208147b68bc70ffa0a5c127829105260de419483bb058a257c16c887681b712e417f84e30c0a180c5ea84e9040a11e406d8bc31a2a323c56c8f6c81b72f5432080db100631fa274c4b905fe02cc302860317aa17bc2f684e91ab234f46b88c91037a08e442f824f052e0a4c27b8d67138628b42e044f79a2e03fc69389371aea1a8c37744e985fe02cc05784b90a0613f4271860317aa13a45e18d15191e08e412780ff1a4a24dc0e38d7289d32f5430280b30bda1c1c35084e9005a06f42f082b5115222841278f990fda1fdc35d875d09ee10041048849120218a431682330bbe1a4c1dd87350cf113de2f6823906f204141dd8901076a177c22e8655191513a62748d3285ff02cc302860317aa18742de84b3096e00b401384b916a60bfc69d8d331a7a13a63d28c8285ff02cc01386050c062f5417f84799ab235c4648839787960cfc42f42ff97aa081430e81b7016600b4013822b0c060bfc5e18d15191e3db41e5896d0fe90bfe5ea82050c0a1c1c50e82ff1a16100415b8b93052e0a4c0988785133d0bfe3508707040a200c5a28b4318fe0adc7b684f709d21ff43fa87fb1ea2093c1d184fb06f60bfc37341878aae15344b184b282ab0a9c266818682970adc4d240b38166052c35f85fb17a5052e0598397029611e40aa878d01b613c431e82c30c0a356231ecbad0522009414b84010c4f0c7c3cd886e82ab11e40a580b3072e180c1e081551ada35c41618d15175a234c012882b191e08244b6415588f2052c05983970c4e2dfc5bd8d6f05862eb41488025052e323442f831f144e3e647da86af02aa1d92313c61d097604042e3cd1705862eb41488025052e226223cc14b01660e5c6b08d5b0c0618141618d5f1aa22eb414884bb004a0a5c42f8c88829702cc5c280b30d6e02cc1cb8603078211e42c0814b1a21160625d863c82971a8438383c1020213e40a5829b106232341d180250f4e1ba223ccd6d0793040468a40b3872e02cc23c8603079227446af8d710782345427c87a90bee203c3f88883083a12e425984b50b5214444a58529037e07f41048bc1004a21da0dfc1c1037e18ac14b82330d260a4c3a38678879302cc6a685fb08f20e5c3cb8d131a1a0f043d483c10e0e1a8444188a9060618b4313820918fe00945d682b50cfe1b9a17fcf710fee1aec1bc85810e5a0f243f585c705fd1e5e2fd86a1072e03fc3cb8d5d1a3e270c49b8ac11ac61d947cc8907056a296a483cbad0522009414b831f19111e5e2fd847901661e5a3d3c2b517591e5e27c8d4907821c1c40787a9097222a425984b5015a16a45b281250a22252c294894c853708241e387a710dd02ce14d80b30c0a3542059c39705362dcc01480250d8a2f0c35680db052e0b0c2fd8605053a24fc6aa8c870342082418f83c70fde3d643d8839b0082138c059429b872e2bec14d4761824e010214dc761072e1b1414b829b0bf61e5c07f88999a26217c63f47979a46217c64045a1895e038c58b429b872e1b142d08113058617b407c8b730052001c30185fb127e22640d0829b0e011d8625c85a1872e17ec25a86030f2d0e5e5ea83971a6a180c3028d3b1a660f042d08d39142a1a8c69f876109c6203c25c890717a11d863028d330966242425c87611a6d28561cb8bd50b4234e45668d349103220c440824f074628541bc4acd9a0e18146998acd09722f62566c4b309c621fc56680ff1a352b364e1893715992f663028d330782148c1bc88211eb218fc27180ff1a36270c4f88acd977e34fa2d0c1011a0d0e5e5ea85a1072e2b325c2cd5b02023432566c7c90c06357c10287f51ea23e640e08297052634345668bd91ac52b3617b80ff1a3d127e2f684b701c61bea1cbcbd50b421f243fe8fcf049e127c1cb8478893f2f542d0849f0d6f1adc3c6c6051aa51ade08080da893f1f243fa87ed1f32) (ReplayFast.packedGroup 6 0x28cc117877d061a0a4a37cc88b089a1be2367c3c110fe203c3678657097239645568e5c913b13bc08248998a9e249a447c25314d90fa629d89c487cb0fa41f247499282393a280c36f05fe18542838a9b0a0217e43a4878c911322f472a45a1896e168425948818c12250243ec36704320b1243bc3c707963542073c0e708b2114c79b48678b5226da08ec5370239217e2268362909316c42ee84610a2120f627e8468906316dc3bd48058a8e38aa401c3c71f7e103a3f5c3db0bbd1e3637d89a10e05176e3c6890a8703196c1c0438987a211742ed87eb071118ce319855709691fee1958b8d05f106be2458495035d064e30484cf11b2064c1c3422d8c0a196c047822d0ff619da1c5c60508cd0e262f7838a868b0e241c784890689119e32d8b0288bf117c23347fb862e0512170c01f09a205241c483d7003e0f4c268850307120f441cf83a513ea177c2c682e08fef36dc1298ed48fd7000400184170be60ed23f0ca7d035d191603985630c8a10523e3ca3f08ca1e3c2f9872c892f006c03685e681ef03dc24b848d035d1e9e2a688da8f4b132428c85df0d6a12da3cbc4c913d22e245ba88cb07610f4e26283d3070e0e2400087e08f1f28fc2f987ce88c7185423189708f1b0004443471d802a20f2296c0010f1d10be27e8503085e14b43c685ef0e3914b627e845d13d214b238ec50309fa10bc3c685f30f2e0f4438e889a8f2f140c27e842f13d214644dc478d8bb61464209473587b201c428c85df01f61052322c4650c891cb6038802b066e2e3c1da471d80020e2a375c6090e5e162c4b246c787a240341c380010d8d1b9e1e88027113a2a042f686c7890e226a1f2c3e50bbd1afe1ea8080886b0cdc07e8a13069a279a217c42f16ad10ae32d843508562df436346bb8c22241235bc5fb0c221a5c43e466b8cb60e3421885db0cd608b42098003073e0d5a35ac5a90b62104a1a7c071069d19fe12588fe8ccb10ec1f2801503c918fe20e84268c63133c556431386262a722e8cb5904d914ae28385d1153506860d0852a81f3186425980f9096d0f763088a8907ba0eda315c6171536141c07c84b28c5301cc2b186308c4b040465345e1820238922e3c49b0d5629322c4c1011c690b8608f82e1023115660808dfa8a5b12d428cc557173113de21a842b0bbd13a615b8889139a1baa24fc1011df111f608081031bdd11ee5cb8e2288f3040473a446f8202389a212c2070c550b86170851887bb0f742ef4211841e08441b3440181fe390a05bc0dd016d0f262ce88c502090e5e0038b2e872b195423743858d421d021a2c5ef12a611ac1a289db09690d16332852f0bbd0cfe2d7880485ff009c3b142cf840a1a9c06d422587ea089210dc2050a7d06fe00e8a8282530a7c2f68345055627fc599886681f300b449a40ad8b52138c3838391078218fc2888831129614a41d1894d015a04a415a89c70f0a0a52059c2b709f20e1431f405f8be217b42f7847d1a5602cc5ea860300be03e45e18b951a7606fc17f8d6d0ec6141c01384b3178212e411c40f98c0a086c68580f902021e3207cc21b0c0a02cc5ea861d0c06017c5ca8d330bda2a6c3b18ad10a0e009c2598401059e03e45c942cf852e0a4414982bb09b6057c516421b81662f5402f8b9502ce086c6838d110ec6141c01384b318fe12e41cb421b81662f5402f816704360cfc16780270ec6351a19fc229110a06fc10283cb04720cfc2b98b9314ae1fba167c16704360814301861d0bda323428384b3059e1fbc7a887c901f30ad414880f90f8d0b3e0e0829705220a4c137849e84533ed47e3811684372e5469c8a9b0ec62b4428380270966320c25c885f052e2cac07f829309b6057c68d41bf904220a47a88fb5022d059e0808d08822f0814057c71d0f91017e301816707922f5402f8205041207f40b380af016606fc302861d0bda009c16784bb0202086c08b824f03920eec5e688768437171c69e4117913e004401386a50c0a180c1ca85eb052e0a4414981170652257c23d82c480bf059c0578bd50166086c21282290c0a0b3c01385ed08f2093c0e4810102060eec68283b70356014c008806f0bba14b402f44798bda1fc444188a903820dfc4c0442585fe059a10dc16704360bfe30183c88437059c302821b059f0404685421b82ce086c114c1011a2d086e25d8bd5148206fe0808c7e82cf02bc6a340df8fda3e641e582090ae62902064c3cb067e289a057cbd501660bfc0578d4d096a138c2f680df03fa0824102816701920ad40de8bd08193140c27e84e30c0603242ef85590a9a08a2064c0c918fe03fc64040c98bda009c0644167816606fc2f682b5037a0a54641816700a506fe4e18bd5084a086a06fcbd505fe02bc6a684b509c6180c06f854f0a9a15440df82298452343c07f8d20845308a468c80ff1a5108a632b8105164506fe05986030bda0ad40de82290d422f4415b8d191a1e195c06d40df97aa0bfc6a684e30c06037c0df82b505220a5c11486a103821fbc7cc87ff11461d94314867f060108a668a82b71a7506fe06f80b305fe140c27e85df17aa02bc6a684b509c6181430182291786345469d8f6d178e24743fe87f5052e08cc1278f990fda0a4414983290e8e0b144cc895f05b20b3c1bb841d037d0b3e5e183bb079601945e042298e0e02b445088ab1f32)) (q (ReplayFast.packedGroup 6 0x18c73a87170bf60dbc2fc80bf0a0a13fc3a587430576132c14785df07da1a5c1a140bf817e12da186c30d0e4a216e73e86a31cf11c9607082af093a065416088f0861b39cc54f8e750a0e12cc46584b9061a2dda38fc507017e2a6a2ccc507096e12cc4658a290b322ddc50f85cf004e0fea37dc2050dbf3e941bf853e8b03160445f42e796020b9a320c1011bed0b9e73a8e6f12e2393417385bd9ce639dc2acc2051ce213661e083d7889a2f5c1cc42e780c625c4726850705ce0bfc54d88c5056a09bc37d874d05260a5c5c98b5519790b9e1b78fea8563148450d428f96a2238c1f985cf1151018e0318e5e829b20dc7324063938e05340318885137105364e382e71c9a018c73989b7023a053414782b10b7a3f1c7b684751be10ac6102885a851f3a8c7488e9f09de0ac20a6ce4d136e39cc03189c705ce126c0a6828f023a007c26c85bd0a823ed42ac83d7004e1b7a2acc22b197e32f438382050382288414b871e89b3330c7518e9f00ae138c158c6411bf50a3e72689b700c6271c173811d006208ac101849b029a1aa473985590cae16f42a0896b1f6a0ad414781c0823b182400f84df023a2c7415784d905621c923cdc609164a047231fc63f04150b9e7268063138e0b9c739879b110b1e5c43cc4d112c63f5a3cbc2e109a23f5c07d84b30a0615ba32fc1fd15950206267808111b20e1c2d48b1a85cf39cc17386570d4e197c59688aa8cbf0b9c3538e730cae054c5968cbb040622121e9c87907aa17fc32f869707a61e5c1c346bf87aa17fc35984cf0d7e225c4da838685cf17fc4a08e9a813f29bc04f82e711f91bae26788d912ca1bac42e40c9856a03224e3c6e300c526e62018e98936f018c7268e73134e126c35489b710f2194427d8b8b141639c24dbc6a902a621e432889071969269e5968e74934312d44ccc4b3130314ec2718b808d8f1b1c46c46e386d218147f5406380c639ba2d3cb9b1bdd147e29d8bb9096d018e73d851f00c620da1b9c65709de0ea4428837280c7018c28f85a71ce6236c3714373929212b41b9842691b739c423ac44d08e91b8e7398e910936239c54f84ef1125169e4c080630a3e126c4738e7311b6169c2ac46df93320ed22d3c6570c9639da147c297051e0bac2d386df0dc628845178a18933f107c40f48db9ce6156424d88e711b52666223898c91b7195c5a78f99131a111c1648cb511b625aa4c0c8bd0a3f147c73d496d896a258e5b884b28f373a5474d82050b7a3f1c3cd49158f9232f2455ce8909f63d642b5cb9b1be5147e0318e730a3e397c2b58e4c910b13ec7a8879b9eda37ca380cdfb11be3a7a2b5ce771cfa08142de8fc71eda37b228fce7300c6147c72f8e751c9a39f42de8fc70d4e0ad454f836f1bda1a747b68d1d156a080c53a8cb48a3f397c739849d0ad639d43748e4d153e145c27d8f511eb20dbc2fd8291052e1a742fc851f0d9d15ae72687010bf62a7c2b546e98d421a9c75146cf9ce22ad468e844d1ed224ec65a456b92c639f42c283e10d4e138c374451f9f6a07040ed8e7d1ce211341af40639cde2c0403140c9852e2d52031ce7b00c6147c2b580c88d3b107c48a40c981923932097c6a11cf1032672f82b5019239d473b8e791ce208141e0812e8d1b364c65c8a751a3d032673b8e790b0208143838885115603244c080271969192e10280da8b0308a473b456b8ece062c3018a3306de0a342b5451f960225c2201c1011bf10ede0808df0816717ec32c8308813b00ac34e83b680c739ec4b68e5f1ce602cc03184031cde0a4414b849d0139100e3548e4f1cae394427786ce80c702cc72680631cdd0dd627786a911210a8e32a85c480c717ec32c8e7305220a5431189d3052e0bd400480c11ce213bc3cd84ef1cf232d42c0840307763ed40e081fd0c96269c03140c18cb22ab41518a7b0d921a64060868d048e2fe2059ce6f12e20dd405943f7840a2db41fb437586ea0a4414b809d9cee39c473c8205078202721bac18b155a0dbc25c8e891d2a0dd428f40b39caa395c728836f031639640598de892e3241473a496d9cf625b472f8e4d05220a5c73b8bc71bd925b61b5862292d7080c29f4963996a393472f82910e270a5c5c94701856e37b22d9cbad0bf114b61e3894883a30a7c11e81d08a17185c37e87010b661c4c0fd8b5d0a1614b24a6cffb17892326149829114660bac3ae873886b309a41ac824b056a0d7c4d28447119124d600b8ade85a707f4134835904960ad4169460d8c1a27fa39fc2030a2e14fc7da82b506ea0c7a16fc60f06d21c5c0bd8b5116720d2c16c82df0b661bf40ca873f0f0124b6010803290eb11641298874823b007c58e82af09be047248ec3c30b01241e10184fb0eca3d447cc88fb83be236e1bf83a091a7007449648c5896e0a5407186fe90af0afc5ce4013802600ca14dc29b10ae189a190c4e30776238c4078511097225aa04ec9e314fe070201bc09d006e0c823a7c4b512f21d3c2c6856e8e970dbc3a585f88f3721543cd83a09153134c3a1474b940a0a5437e874b16751d0e56184b50b161d0c2b746e98afa036c1d181fd15961ba2450c2af00222c9a44fc5ed12811b1e283850309fa182426786eb0d8e177a3bec2530d9b08e4366840e8d631ac4316469d907a0ed2305c3d90d3a1932186c3bb14d508be156860b1316) (ReplayFast.packedGroup 6 0x39c21a5ce4d1cde1954308860f069611e4225839b095a113c20144df8caa183c26f45358d421102225cd990d42365a0f4c0391ce607a473786111142112a285c35d09722682225c0310156195430784df08951396350869c89bf04bc220444b8c22183c2fa868d095a1a720f4ce7300721954308860f1c9a0d2c23c839b03d2112c256ce8f0d423a3223cc4d31559112e226840283d307a47424403878602fa1cdccc10d4232fa1a5c6550eca17ac7b88fcf0696222c27184b3097239bc34a8cb4869718443098e63120e32e2171d00d071e123c29a83f8815b17fc05641a78e4625541718290815b1c5c28540638f6a3f3c1e382090ec221ba01cc039015a018c1a58ded034e11e20ddc60909be01143ef83bb0375069e596823080c70d2c03181a7080639cc1db810108ea37ea0d3c063069602b40d388791d31069e0318e7306962a7c05685a70dd221e44554063869602b403187971371018e056834b073600e427285a7034e02b4302844b1ce62c9401c8a9f003e1f8c1dd86410b3a15042f58851131a018c22384b9059a138c256459d9986167474f444b807200b47398a9f015a397472c81091cae263427d844708961f8a2d3c04b01590e6e473839b0dd113961a580ad0c0a2c942728e73153e00e402585a7005a250408487e319763a541dd859d841216722d3c7971d2d139605687971ca90e6e35f86c686971b8c056412f825e39ea186c02904aa229a10fc453131902b658080ad1ce907e65ca8236815b02b401c81f9043e393c1868e8105861b142cc8b73118a0a5c73f802509c6189c65b430d83f2087c01c80ad0c5639fc7398e870cae00e41618b730a260a540148b3b1b221bf438b8e830d460c3210fc1f9015a087c01c823185862dcc2898295004a0be41a5834d065608c4412421f83f200e4056862b043e39c473982c30d8a2dcc28988c5052a1dfc14b802909c60be4195882503fa07043f78f59102627241cd430d889e13942cd421f9ca200e41b78e7305862dcc28988c5052a1dfc00080291676138c28282f91966362c37e832b0786113c41286390bf21c2c25c874e83f302b473780391c9a24140fc862b06de0b0c3628b73118a0a54012818b09c621a449f874d096a12e41bc880f049e3a2c65c85731d1907e648280391c9a0dbc7398b730caa18ac0c5821e815b39d473d80ad007239cc0fc8e870cae1a9c2f58fcf0d9e090e2d38e7e83f307e4056824312da12e47398a9f061a1ac435385231ce11ac66fd87571d210c361b78df51d163a7c27c880f0d4e0ea4434869d1f9e348c409830c848700e40168b4d056a03e42718e7303f202b454f86b1020a090c30186dc848739cc54f80f909c6041412186dd934a3a8a358c2b501f2138c4d28e9e815b02b473d457384121fc444186b1063d0c9615c80f91ff62ca41b380f1043b153c48041e98d423a0a078c50309fa177c016883d04aa03c40f440ad9cde07e410e836f031639dc7388e791bda0f0427c880f097212d42598a2f0159087e012886909f6145c2f587a914d61ffc7da8e8b1d1a15cc65c421d83f200e4739865506de062c32c80f909c600b42d982b51cee041473c41f99ce625c40fc821d1d32239c74d8657115508760fc89711ce608747428e7f1d0e195c35384fb1eb2169a10ec1f912e200e410e80391ce617ec747896d0972113425f83bb0786330410f877f11fe28e415f824b0d261a64192825f083e2b8c693421d9ce62a7c73e86a71ce20ea427d8fcf0a420872305c3c316c5087622687e51276092c47f8cb483f325c401c860b1d363a646f988af197607e415a821d03fa071c4d287b509c6049c532421d86b23a620fcc02d03f2259c10e87d08c17182c73d46cf805a1b3a305c03912e200b407c8b4d09c60ad430546d789c603e2121c0870136162c121460b934a39f22cfc87d06ce182c2ef42198e6617f47fd80f90b3e226428187990bbe122c51c821917891b3e07c8b4d09c61a3e15a89a48b7b177c1ec809c8b5b18144a04483889a2632220c44d0db90fb626889991fad02fe1cc84bf105e12e47db894e807300e472f4063890606e201cc03907da02fc0318e7308821b8c73b88bd040a16f454f853f056a0a545028b2b167625ca220c0bf0dc6182426f82af01c226cc47886d68097137c0258441156d132630484df055e1d1214cc6b316ce1c7202bc6c70a0e2a6c25984c50b5a28a201cc3ed017e018c7268057007239d41f68063017e1a3c00a86050cca0a6426484c50bbe14144d185ad8b5a1e32347ce730d1e0fb454f86ce8e271a8c48346cf9cee216c39f8cb48d1f1b8c05f4081856a1c4a01cc3690c1217e473a8609123e00e44b288d9002a020428284ff07f2175c2b7405780c602fc1f68e4d0f3639d473985071536015c46284b30a760ad4262878d0b5a1a3c51483d10e9a2ddc32a8293088e0a5c2048b9310823d4448a43ed96020fb22dec6ab0d4a3a8a0d6c02b03591366226810a87db269c05f4393966e0a52173c2b50f9102fe58080be80b717ac127885103923e141c9805a817f02fc73741db840a136205fc2e700c6393405f81db0b790c3653a8d9483b7166473a40bf80c60b9c726830d0bf602fc73a8e73153e0dbc2fc885b03b50a3e74886a31d19076e27d869d01b63d447ac8e710d9e11340ed82b0817f018c173830d05ce))) (q (q (ReplayFast.packedGroup 6 0x1a3408785011c4e1a8471444c981fe38920adc5e90d760dfa042c0ff1c41011658e84c9093a01140ad80848d1b094c32a8fa8832f1c5c05d81970df919b60fe80f48bb3180c157849d0ece28ca057c2050fe21ff4057452184a6113c7ac8f510a42204c2ec8fa28cd3183c52f464188b2094c15840f5801e0b242c288f50b6203d22f4c103160916de129865510e5159e3508f1c880b1854371418b95de0b120b8c4050caa3e02087c0b306d61274157860303161d9c30a8a32808305c4020810f15ca0c9a1a3c0ff1c1105c60208636821f159c0208171068e043c72a4567808205c41a385b71ca901062b3810f0ace299c02081711ce9159e2db8566876f18441db45678ace01040b88e750ac212d42688e6e8acf16dc2b3804102e239d46f6856106da363c25b84b509c612e45888e770c46183c5b48e7a8acf01040b88e750ac239c425b83ab876e13f428183ab09ee2dba20dc10f0b6d05c60b885e9021f159c20d807106da043c17b8ae72039020640e8081205d18e60808e1e82e319742f4841b0ace01cc0b845b7883601cc2b3865d02e30bdc0b885b70eb505c681782f710b205c22f4cb0109360d1a2ddc61505a1146e1e1856c87df12e45568b5e868f01040818922827f0fbc09f83468083040c02080ff0a36388a020c0410206299c582455382e63c72252c3c30ada058e3f887fd11f5057607f8e2e8083010408180ff14c6388a020c041028703fc70e413587760792020c4a50cba050c0b1820307862ebc41a882907320de41bb84470972107420b8b5b0006154c594831102ba04d408f8041052e1ec43f783a082c7058c3c145a789a61a1a0b1c1630206129458289090d0e03fc27184b906432c44712416382c60db417ac60f0c45058e08184a50722076432e814305ea2c142b08909064e1a1c1a485270006001c18281a70ea21dac112832102c50bd600882f482c701840b1864c894b040c25242f596520abc070849d03120bd42cec2db0589160600b8ba48ab301c41e644a5894a2c122a2c9090a0613f427b44a5894a0dfc32e8561096e12d429383ab0a0613dc20944eb804e2ec2252cb0506fe0ede4ef89090a06158454d86870cba1fa4379866d08ba2dba1bfc0ff1c3d076e10283c70c4e0dfc0c641bb83761564739811d03b5090e226875e83b7120c73e41bb8ab20edc01c859d0ab239cc046811d03d200e40dd85811cf639dc473865509f63d440ed82eb0e02150436941db840a16ec14a41bb9ce6023408e81e9007215142b58e5d1cae19543b98669052a038415a8a591cb104760bc808d03d200e473985a71cea06ec22686a90d4a047473486171d41047608e8617106d047635481db0bd2047425284ea83b7399c30b8e9c837705e473981e9011a169c73a82430d4a11342f48e7703b639bc0dd8e788b4f05e401c85590d521a9473d86151d1a17b424e82af0de21d9c368456b9ca2185472d4559811a39d2275ce610c2e3a120bcce730caa39cc01c808d02f213ac2ac86171cca398c26c8dea8ab339cc04684eb0ab215ac74784d91bf115ae739808d09d6156427d8f59140e0eda2acc4fb1eb23a642b58e8889d705e42d3414d811a0532147c65509b105e60bc808d1ce619547388e7509b237b2121c08d111105e673986551c9a148c01c84fb1ea2081430a8ded1eda39ea046c08d007205e430b85ed04860a3c73686a3089639a2147c0390bda2504046803904860a3c2f68e870d46112c741428f8a4613ac12181790072023473981db0c2a17b4225828e89d7090c01c808d0bda3974351844b1cb1090e0bc808d1ce600e454f86150c2e148c121864b0882398a121c179011a39cc01c8a9f0c2a148c2f684ea82f339cc01c808d0ab22a7c29181e902f2090c30c86391d4a3a3c351844d1d421bac3188e848c7300e4046855902f2090c30c8e73153e148c0f486a70dd23a44375844d1d0e18c61e080be848739ac3538e6c82f339cc0468a9f0c6205e42208e8e82f318c429180390bda39cc27d8f5902f22504121417982f239c2318c5590b4f00e42cec6191cbd156604680390a46393410285ed0ab2167475286a308963a822cec039011a393429182050ab217b422586e88ab339cc54f80da89d739443a4844d059504be22389e114d5023601c84eb1ce600e40978617011a0e4472685230ab2397a291c1e91ced04be01c812f09d717b42ce412f811a07a473984eb025e39da0bcc3c102f217aa097c3c11cf639e40978655060605e6291844d1f9e12e40bc44eb811a07a47398e77089a13aa046c039011a160630a8e70811b39c401c86191cbe39cc72681e90b02023409786311cdd0236739803903d239342c0812f1cee08142f985ed0ece2ab425c8b530da20a5c54e8bff052a107417a808d0f7e0a1453d459d928239ba285c6e70c3d13ae55684b909d5071620f81c489bf113428544ad84a61f92225c09b010e14e43b6885c8737021c4c085388697195422041e98072183c73d8e73007218440f4834b0caa39d45c586a911250d2e1cd803883d300e444f8e7300721954308860f03d20d2c47385eb1f9e112c73a8a071cf5112e7478e9111b63a221a5c60f1cf60e6c32a84410d4e39f20f4c03903d239cc3078e7b0caa0e6c1a585eb1f9e281c73a434b8d5239d20f4ce73007218440f4834b0736228426f439b8c22) (ReplayFast.packedGroup 6 0x164632287c6871710c41c5422d886208b215ec2bd175109ee13d8a50818f1694063409f8c22027a07bc49701ed162e4df87e08aeb196c54245719ff62182090c5a9024115562e389dc870310c41c043978c2e0e5a1c2c6d90709148e1b7800c8a1712bc46844f58cae283204dc60301350e26214838880cf06dc03344e7838a290c128c4fd04a102d605a80011182225a05ac3d50bfe02d448542219c66264471a417f82fe3b6430c802d169a0ad407c862b09c63c944d28f2282ff2cb40bf41b381fe38420bfc17f07fa18441b784e70a0e12dc25984c70a7612e427a8523119628a44f783b10b9e0eec0d983790bf2208c3288fb701fe088420444f5896612e429d858507fa0dbc1fd855b130a2e9c7688d31083e2aa47ba44e782fe0ff4273852309ea03fc70d44f59b46151c476884501fe142a273c61109ce12cc25b858514860fec29d855b1dbe12e47688657088e1024585884507fa261427a450b838e386227ac1c7014e34f2273cda31dbe140c32b8ed109ce0a541758edd0da6114c35383630a76292469844e789c60ad44d28edc82ff0ff40bf852301f2138c308802d169a0ad407f862b09cb38ac4d28e2887f7184425984b7076214bc2ad8551128509f607f8e0e84bf0fec13e825f04f21dd21fdc26912b20d541408774873f0fec07d839f0cf10fee3958247049209e42ba439f8b161bcc25a42a987f6175c1cf826912b20a041aa82a8873f0fec2eb827d04be09e4154c76f152905fe0bf8619005a2d3415f82b901f2140c27e862b07fa0e7c238848b09ca0afc15c82a889cb069c3268bb510f905fe30c802d01f2140c27e817e87c30afc016861907c20a4c49486790f56178c13444bd81f213f40168619113612c65ba855113e9129e15f802d0c320fec2eb848f092a0f841498929152a1eac38c826887b703e428184fd07b628442ef43e185720bbc242876f0cf20a0413c81f682ff0ed416483d902fd0aa62fe8a3910fa0aa454b435d81fe37f20bfc5df0aa205fc001835c82ff05fc33e435d82fe29520edc5df0aa212c42c98a54838b154449340c99a8229d4668408187063be2033c08100ce010407f80c88103019c040804102b724dc057c0ff023902061f080811e31019e253815b0102019c0208e2506de38840e281a503b602bc271824f096612e426886951c3907160578fcf049e07142d68e1c848b25fc40e415b894e0d740338e1f126a342423c802b06de1954713865902b6329c2858e290c2a1d8c2fc415b88f2389c0ad82451c52139470e44a787c2388a230cd4914ea33621f0c10100820f8408180c9823a2074064902e87c30204712439d80de154a09ac41d02690d760208e208563207c2f540bf889a041a040c0bf126e0202128c6110a0616f20a0c1fd15e5020e16483e108c1020603380bf00de020c2a980808107020c05f80818282020466b41418c4a020405f413f848e20b41b3410789f63e147ac84a70739020e03380bf0ae2155409f808302ce351a041c01115222a4c40e82af004640bc14b8011020e0ad42c88ef91c46107c3f981fd040207fc12881c302821fc41dd87bd0105094677c8c251e3608d420f8655089a09b42e8880d06c6210427a84e7077a0d7415884bd04a21f4a2c8c1ef083e040471382a38d4a12ec1514555817e187c033413f8022207403788b702fa04fc07485550abe2c4c80280a30bbe178c2c8461f80de014c782806f00a618e22c8c48f15c515c60208f0f021f040471040bf817e17fc4a0810e817f02fc0208143023902fe020811d0ae2043c338806701fe0dbc05f844107860692220c65509be11020b1c1630aff3f3c127857f10a9058e1018162821f043c0208b05023911862308611013a141c30f854f0b221964358c75114061d62338c0b300820dfc08e45718082021408e455386d23ee2278c0ff1c7906966538a751a11043e020810302390306015810880cf03040208067023a207481782b5052e24dc5aa8f1900ce010408e902f056a207414b8b550bc10306278810f0082019c08e8937034a36e40208067023a207481782f70182043c3408dbd089a1a940858d7a834b0104033811d09e2043c05989370ce1043e0338041023a40bc3588391126e0bdc40e81d904ba098c06081a50bf619642278f1b04a6043c46a8552834b17ec32c844f008204740d28b7902e5069640e902f05ee030415a81a509de15c479340c18cb21d9c060817b12ad1ac60208067023a40bc40e89370d61030632c80c10ece0cd43a946b18bf602cc32c82b50d7e0b040b980c10d611afe32c82b5153a1d9c358cf051e1215c6352865504e513c60208067023a24dc02084f10ae2374a0cbc60f032d13c635880411e1e0104033811d205e0ad40d284f11c411ac602080b31e05165e22987ac8aff138c4fd86948a6b0f0c05fc44d0caa02fa033c0670afd14866c18d87020a3612087c6550a42165a033c10f0082019a285c6a1120d024e07f8cac80cf1e0c101808504a6114c04987fd00ce211405c815111d9140604988750ffa138c42284b70a7623b217fc4e3107e12cc7b8890c821f043c2f482ff0a0203fc71280af1f9e254440983c10293138c0a48e1c8a030e4445080ff1c4e1954482860f0a6a38a217fc04101090916268850a82b70dbc17f8244821f056c1bf80410bd2021407f84c9040a)) (q (ReplayFast.packedGroup 6 0x3812139c27301190b3e06d890706be08146568447059238e2139c049010909064e186450ac603e411b84b50a0610344d487988473196c2fc422787b214620f4c5630c8a107448841db911a191a0bbc5610cba00b411b876312121a1c28186b10de6151422e841282df0eb412040b983d2379c3518de2809306fc02440a79cf6027e07f8e2880bb057c26d40578d423ca2024c05d00ae01240338dfe80bb0ff40ad805787fa017430a85071536015c05c805d153614ec56480270a0e18541fe817702de0ed404f8da11aee36746cf86a30bd6093c42280ff07622bc401c85ab130a029c680409f81720ed402e8177153605bc56480270092027c6e58c9b0e26371a04fc05d153605bc05c809f1af502e602e8a9b0a0e18541fe80b900ad05fe712877d194d015e1c380568247195c78040f58cae3c9205cc05d153601240bb816f01ea02e40918e008173017456480270a0e12cc1fe86151536131c5958fe306d6088429d804903b209740bf83fb088e094c05c416f8a0e05ba07ac05d02ee2b24013804901ea048c7188e3507b632a2091c36b0c2a088428384b309722a6c29d8ac907fa14ac585841d0246231446582b5078a0ec2091c02707f6029c68440f580ba2b240138507096605dc1fe8615098e2cac7f1836b04422a6c29d804903b2027c12e8aeb0172111c1f040b9881221043e180b90262048c4a2409f80ba141c25983fd0c2a131c595836b04422a6c2c384b90a762b240138007009207642958b0b083a03fc01c83fb0ab6076c5da8489014e122c3b7805f0c92089c140867880bb01746cd805d013e03d46f383b504721a8c1d68de2847301243258dde81eb027c02e80f5076a01246c182cf1b1103d604f805d076a01240ec83fd045203d40f44229856e14fc1028dba813f0ff404f804903b203d204fc05d1b360ff404f805d076a01241148de31bce3724351869d120e036c681866d193d08a6024805d076a07a448383fd08e232620f4c6a10471017602e804903b20ff407a4191856e12f207ac44b01c2127404c82f30b3901d607f8e0c80bb017432a804900ea3c9c07a8eba80bb012402e81e91d79017602480750caa159415b865500ba036c1028e2482a3195c75e40f581ea145c3518f2a81eb08a4791407587fa1844024836b013e03d40a880751c19054675d8221056e09cc75c409f87a6027a07ac36b0c22088407a40758442126c02e85170bd601d4422845304a60e54476859701720d7c3bb857702a20642110c6511fe103d61fe80490b2608842cc8e451c921a8c0b8868d120e345c0fe80f51961166602e8f570dc2114c12987e51c55088612982208b2701242cc85c11e4d11c62c282c90a06164c23845c187fa3bfc795845304a61a8c1b1887301b635343368cdc8b330adc2b2c2731e5212f6353893084e71a84139405d8d420172258c4431e521a8479544438d4e1a8c79343e187f605fa1dac3fd07690f76269881087b71a8c2db43b58cae2b120f4c4530ba5069e2ea85cd09fa0f720bfc0ff03d1012602481a70c560eb40bf43af81fe0232189c9a51c550aa64d28cde82ff06fc0bf425f85720afc2b8831306cd05fe02486190c5600b45a682b501f2138c12f817f1c5219540828e2682ff05fc057c93707fa02ba12fc17f126e0ff408e81a7099105fe0df82a9009200b430c8b4d056a03e4271862b07fa05fc046865501fe097a1d2c28103ed0aa602481a707fa06fc120425f874a38a2120c0f9005a18645a6850304be0f6c3cc8471130a090424583e084bf00b430c80f9169a0afc28184fd04be1e6425e82a884bf11c44c282410916097a1d2c105134a391a11cc6a71bc901763538e46809301241b583fd0cb20e9402e85ed11a608e202ec659074a0ff402e8238874b15944f882f70b8240ba024c1a707fa012430a80570a0e2a6c1c3c55b05c312cc5958539098e1c9c35e878c8093069c1fe804905c219c42e886b70d8e182446c84cf09fa0e94258843b070d0b8602482e10a763f5c76842e18caa3e5420e82e11da101260d380490ce20eb6269853909fa110a024c049037e0ff411cc1b3011904be73580ff1c31012627a80490eca3dc4097853b096a12dc25c83af0d7e0dea097c61f09ea01247ab8fb715e204bc1d78598825f3e143b28f71096612e40978239004e114c64b40498c3e13d43b28f71009214ec25a84b709720ed41bd83ad0d7f107c2cccd3106d60562024c61f09ea13ec4518f571faa1d947b881a71f0a111c1d883b5097201244e28dae8093138c02486030e5e1d7422987371b61110e301849d055e29ca024c4531b6236b43838048876b08e41bc83bb076a009c66443b18966110c1d8412f825e3e1202bc0570b311ade33886eb0ba119f676e86a71dbd19c63388eef0d4e3bc2338c6a30d423bca30fc1a71db1174677386a71dc9171e3b28f71039a231c1bb42b1883e0ac22cfc02d0c3207ec0fb82b503fa0f2227ac6571dbd0b4e7c186e10e0e1a9c3b9835105a6138c38489e283af037c3b241a783ae069a00cc0190065086620f84f4834f18740bf85c701f2140c315802d0e66184410c81a7169a3fec15c8b29043a167a2e3c61d02fe18440d983fd126e00e21b9c6a906e50f4e30883d2845f085411744c5898a1e922dec06917451696307871e8897180c22542d985b221f22c9c3d90d6d) (q (ReplayFast.packedGroup 6 0x33a07ac08300ba01240158611148609440d38b4d030e0afc0aa80f4820b1844521821d04a103d6308802b169a0ae416c836704aa09a2078c4a71422027206fc02b04aa09ec134405d81060124015805d1d4e3adc30c80f904422d342718eb3056a195408289a51d7203c475e405d8106012402e80df14ce071407a817904423b6433e81d71db50886024802b0fce119430c80f9048228f42eb872c82f319444d58aa881bf020c024802b01be38447128e21194e186407c8209169a138c32a82b5079213940788e2681bf056c1ca808300ba056c07a83ad02f23c4478980df15421d920bcc0490106056c49a83ad0056195407f808d14220b9430c80f9169a027427e84a681eb332436b80490056332430c8b4d056a0aa2078c89901e2253202ec04900563b4477d861901f22d3427182b5134a3c0402e8ef70caa04141d68efc810708a407a85850092020c2718a2b05c218441b5817906ba0e7c110869d0d4e1a847158f2901fe09ca1cfcf17029638821aecd4f029634220bccf010296387207ac229009228ac1ae82d101ea05466958dff02a21a9c0ad8ebc82a33acc34e8151126e03fc0bc40f580ce03d41cac6a70d420eb479440f580ce0b440248a2b00620dac1ca80f5151a012403381d9178e0a5c148829306520b141a984ed05f10e5628b8fc7072a1a7471088df1e210b461688048872b342446f846086bb08a41ae83899df63c0470e8eaf040a1a9c15b86530a7d0d76114805d0637019c49b83af1c010b260338eae84530124515822905c216141648083088e17ec18d8d311da23b54308836b0bf2194433e8362863701245158aae8453012411482d180e2196c168422984523b54114835d1da20e2427a831a8713195434e86a108f23b6a1aec049045228ac6984229809200ac30c80f9169a25844ca82290a060ae415f85d7073d0cb60388332863719f434e427d8a2e3f1c15b8f6d0cbe20e2139c273007107160e2827c85a30124015846506360b42184c93d019d0b86024802b034e184423287cf12de140c39a40f581ea3c420e2c1c5009218a42b18645045202747f684b484fb0b8413e42e59da21a746984229809200ac11442e18be60124015807108ca0b462a184170aae0cdc249851909fa0ecc1ef8a3b086909f6024807108ca0b443e785ef0a061cb42a684cb082a16543974273809200ac27342298452290a12ec65b05a108a628184fd00921fac04e41e98caa2a820cec5470da501260df8048830f0b947f14059926e01620b7c937010a39ca02cc0ff1ce5012602c816f009105fe13a87be82df0e242178187096d04be30c86e280b301642c183e100910166024805902de04bc2b18a9b1d7504be0248059025e05bc0bf82531c1a04bc02c80490a0e2b240f484b31c02009c70484b90d9a328a0bfc17f153601041c8855701fe396c2b5850703d20b820b7c049033a016409782291bfe010436c82dd0ca605ba114c12f0092010402c8ebc833b067419682e9034505be15b86a703b2094c3b98fa309d21fe42718fd5096e12cc29d873d05d60a4c086825d128e04ac4d7412f80b201240b7822904e63aac54d81e90ac604ba139c04900b208a4754816f1d5a071c127827d04e6392a13ec05906ba08a6024805902de186401680f9169a090427182b502ee26940168b731c1a05fe07f8e5a82ef09f472e416f883605dc6fe80ff1c950166024805907c20edc0f4816f02fe38a471586a70ca6094c1af8907088e0b24653417f82fe0f6a113c65b0bf60c220bfc191075505be024805907c205fc0b78e1083d30edc3088507153612cc2a6846316ee287c113417f95ee05be07c87330a0605bc2ef8519120105be22e83d90f310166024816f00b207a41d8822907a60e541fa8507159212cc01384b902fd0fd61d6844287a70f4c1f0c5630c8a01cc25b84fd08550f4e1e983db81fe39ea114c1e9045205bc024812f0ac62a6c76e412f825e0f4e30a85071536155c17043b183d205bc02483b1078b0eac71543b18ac62a6c79543ab81fe39f20f4c04902de08a402c81e91c561a9c1cac16f045238447158e25040a194c06d42dd95622bb43bd42738ac619143eb84b483d309cc353819103d10b3e2b18073139d07a655480ff03d2397a139c6d904ba3c9476f8205178e265c14b829105260ca418282c506a60fd416e82f913ee27cc2b180730db6273c32880da80b3012402c8e1d1dfe2a6c2b181cb81fe39ba02cc22902de2bac78086a71da23bec0e58058845305bc024802d16e608a404f82411cf508a60168619169a0ad407c84e30626186407f802d169a0ad407c84e3134a090473e416f809201761d58908809301247598273126e01240b7822900ba37646d48ddb0a0e2b243298027193a241c35185391bad0176139893702de08a402e865300920b3c78a8ac9004e0e542d28cd50e263c4a1cac5071536156c30a82e0859f01240b78ed480bb012479f8eeb15a22b2454d8253004e33d4590829705220a4c15d805c845305bc0248273126e0b3c6c08da91bb60adc3538653134a08a448384e30b0a3272167c049072a385c71f8a8d04a61a9c167439580923c5c0c88ed482df03e4281802d0c322d3415f82b909fa2dcc139836b072a00b45b9893702dd0e565da815914220b641b38aaf0bbe09a413f886507b20264376438781fe) (ReplayFast.packedGroup 6 0x1bc0148159002e05f42fa8b13169a2ed415c836704aa0e9441642e1800e22c216ec6d31e390b660038ec885a332b418f8e3880a3014402b42cd820600e2165cb1f01a90b267108e2908ea38aa05ec0bd09f50aa615c848484fb0e143a086a31e8909ce309830c83b7076c3244217954a194c0fac1011c5506ae3888249042e019206fc6531c5502d63298e7c812b00b430c83d503ea221c44b81ab0b6202d45124091805a186416683611629015e0168b730c322b843e7846500e21e645a6852905da143406f833b0b52025420a4051805a2dcc037836b203a18643e784650f32015c29480510a1a15740cd8361012205aa12dc02d0c321ee4144899484631a9c121422d8ca618d20cbc54704850636082801a82cb03fc0dd414b89de166a085c1e1032e05943fc40bb89f2052a00dc6e506fa08b40d78472800f179400389370c75001e2f28ebd00361a8c75c800707363aca003cebd00361a8c75c810b1bfe179405d8d9b02823aec22c839107fa0634753800704a6183c38b8bbd032e1bdc1c9418d8d8a0b0c30b83930d921c5c25a85630461006e00d8eaf02163af46ff85e50176366c0a08ebb08b20b2c75b860f09f609446628afb0fba190475341418d4e13e42cd40bb8bca006c757836f01763acc0a084df1a5629d429a8cc48283179400d8eaf021602ec759844d06de050453a83631a55050600d8eaf0216096c2f240bb8bca006c0858ebd1d5e0dbc1c883fd00e209cc75d8229000e09f43518eb90666183c38b8393056a3a9c00d8eaf0bca0dbc1c88cc501760f0c27184ff0282063213ec07106de09441998cc484e737fc75786a709f221fc75b827302963a9a139c0290c261a3c5a6425b998a09461e18a468483184c482422b86de0cb2114c02916e508862b184b5096e149c28885b1168d081e2718bca83bb0f0c45941d78a820dca0e2c0730f89069e277887e832729ec148417b8c1e0db432d8ff08177183c0bd8717098602ec1c98b51066a1e042e785cd07e5058657a893a8037006c0b08eb507da3aca0c7c50b0a2216d40b541878c26188a0bcc06d079905de2688ab682cb1dc426041558202382a00dc01b0bfe25042f2401b87fa0e4407e801b0216106c5318b4082a31c5c59b40a988b212b200dc01b01522d0208ec459141102a600f827108363ad40a88eb50d5637fc0548d9a8037006c5a484d1003e3f5c25987a70622155c4a5895f1fc62bec288410588622d9c3d38104803701b400d40fd9d66047407e41518202383a090c4310c0a005433284c5071d0476753811b8082042e3298ebc820b064c37240d18782034443f40fd800e3aca07cc1031ce502a622c810a800f02a459f800681533a9c0038eb71d6202a403980411d5e3af41e086ab0bd62b1c2b640a980e60f32003ceb3000e3ad42b18073158e273a003c007015103d623c844a81530e1c7394007800e256a00dc433003613441a287ba800f249475380f9000e02a407e80f51b161164129880319660054572852281eb001c05480f5002a148c2688fd70f4e155c20883e5150103d607a80fd800e01c41c180a9800e02a407c80fd1bfe0db40c780ff15c903f672680f581fe35dc07e8ca2815302a407c40d193fa29aa054c36d00e202a419980710cb6273c2a6855701e2238c11580d081e3196c038845f09ee105a054c07106da0ccc05440d180e238040688ca2815301c4115829d01fe03c46594007800e000405485e7015200041ab802311c60fe42148ac7069d02a607a80f9015201040bb83c10c6e362c22c825305961c3435182b5093a396207ec45904a6200a07ac023045603d407cc3471cad03d6011829d01ea32cc07f8ca281eb001c078c0a901a3081c1e3804101a20b745078207078e03c43448ac703ba15b43fe40f1840e200c34187b681a30f1c0688ac70ada1ff4441840f0d0a1092068cac7090212fc20e84b9069e18ca04fc103037501d620f887080af01bc02483b901a2066c58a4049809200ac56485ad00ea01240158611148609441708a11037e00e402b809e80eb06fc1688057009224d407880f5075a01d478a8d4d1e56110c32b869c81e303f402b80f104423b72078c0fd01ea0eb402b8049005624d476e80f1011a041427840f1823603e427e8049005618645a680fd075a03c208dc049005618641928b4c820b18647918cdd1e4e3aec6a683cb083e19542e3881f0ae503f6024836b065a03f203ac067126e01d408e40fd80ae0124276809f011903d602b8efe81070eec13e4057837e015a02ec35b04b5015e07e8057009200ac3088a4304a201740418049005603d452140fd809200ac082805681eb076407e409d8d4e241a02bc05d03b2020c02b85cb0baa175c10e8a11120203d428c80fd1195015e0418049126a0174015836b00ae12dc2598121098e11a42ef83b3091e1e3c04e856f00ce054418d409d80de3ebc3d981650525015e024802b09c613f4281883d0bbe015c0388591091e124c04e8629066d015e0248935075a017408d815100ce0d741cf86550d3a1a9c02b411b85920e2207ac5d7009200ac49a8a11099a240421a858d000625e202ec0f500ba020c35d804900561844521825101fb175c024802b126a284426689010b1a25e4001811b140a0a5419f87fb05f2033c1a680fc82372194176811b05420b141a6833101fa))))) (q (q (q (ReplayFast.packedGroup 6 0x213c23d411585861b2c2718133024e04c447c85371265018e50b8f1f19ae3c6c78c86a300c617aa07bcf1d13b222ec78740898036025407b8db9022a18140448aa31e3e3c3c5b98001032e285c78d41978d462062044c11515463c744ec80891c4504566dc8369030e18140da8cd71e3a3c3c78c8459022a0f1c3d186a1101a08cc41d8f1a81ef006c6dc801b012a388c0cb83690c0a196c51a80f7092e11641c8850f1e3e335c78e8d470ee613e406e89211062246a0cbc41b08f502262f58fcf173d006e00d809515f6065c0de8089043e379c2418dd8843f065c0de80890202360423a8d88811302243548dbe81131a040448dd9051e361a044c665011213bc080809f205e0bdc15a82a90a41065e57d81bd04b60054302821f0d4a1aa40cb804b1e79087e40c85eb1f9e040415142099292190a0eec103016906f600a8025109e0c6a056c1011519006e04a801b0b4606f410f82c3052a0a441c88a71057a17fc30b8209044e02b40ee82398d561a94794422791ae027a10fc61705860e4408181bb11ae1b145b9839305aa000430282e284131b8c0f441dd852e145c2f58fb51f9e07040fe8825060e09fc51c83bb08b20e620dec617044d006e04a801b037a082434081dd1bb1065e227819684130b7478a41bd84721a0410f86a9037a145c2f5809f1f6a3f3c40e82970412070211cc6a909de08e412dc1010caa388211cc6cb0bd63f3c174401b812a0c7c080810300960e4400d8dec844f0da43028238843f1aa42ff85eb108a25241dd8101116a10741368d80837b06f42968ca108ea32720dec2d91ba9025604a8666825f1a943548cfe812b0bb40168b73037a089c04a8ef9025e06f41138095043d089e0168b73037a04bc17882271e3a089c0f48f0f08a63c7c1af8f190496167c0258f1a844f089c35481e90eca13ec7ab8f990fda228c7ea86051742040412d82d188a62634715425b9c7e38e4168877305a60a5c4648e3a843f040471a821f1c59089e0808e3d043e39220dec227025e06f477c812f03de06f630c825b037904be178812f05db18e47824143899239da047c1431cdd020604781af01010ba678a811d1e1d0b361da82cc838b0db40e242e180e6179a0cbc197020d09a6039826885bb065c32a844f020d006e039801a85b3378423a8ddc859b194c6ed42a3823a38f2122caa515ea0912134c65b0f81081e34382071211091622c893a841308dc1048dd51bbe2e6c6c14237993a324c5cd8c9e83f701b459841f982d60ba452a41bd86d6196c3028431071a023c1a0846682cb01cc029415580923c0c5d98e708123194c795405180a2024430c88a50cb205540fc80b3037a1b8c11b82b504be095413481fd050e11fc2238f0f0caa05940fd824500be159c1b1424581220dac014897c83f73cd41e48f3282cb02440288add1e360556028865901222b7430c88a503f202cc0de86e3046e097c12a896104d207f40b2824503f6055415184bb17fe0a5c40e82cc854727447938cdb0caa1aa481d89e482ab0a8c0aa41fb80a2024430c88a515ba19640fc80b30dc606f411b825f04aa0594122841f03f5091613481fd0c32195416c82dd0d4a040c28b80391f6a091216ec1011c610b667608ec30b3e3b120fdc93500bd059602880910c322294087409181223c14028802916e60b7478e8f1b0d4207ec787844d0dde3f3c0b241fb8122014432c82ed1e320b7478d802916e63c7478282d906da01c42ac8ef903f60ccc66b41fb8782146c104888313c505960268e228213212c0b240918c7200a45b9809100a20b8418f84ef0d52027c32c82ed005220740378383052e07ec188865502110c7e20d831b82062c02188cf110c4e3352186c57104be28142e442ed80522dcc309827304be2d3216ec02916e6253413985d88593001c75842a98cb22ab43b38b8309a9016e181805b049e041c1ff88c283eb19540eec0bf032f12a42558b80821317ac7e784d9089a387449d8ca681030e0434f808e80af3c7c78e89d909f22d8c43f89a507863c6415a877f19ad014601480510102065c49a8057154606ec5b98f1f1e1e351c78e89d90a8e042478d80e105d60b72084c7910afa13ec20f83a30ffe3be416981091e31015e02b819780a202040ee81bb00522dcc2008f051e1e27640cb41dd810209c4008801f00522a9478f8b731df20b24782408180a2027c040805780a2015a040c08100a2027a040c08100a200a4138801103ea040c5b98e711cf632d45c5865303b907d60818e7c834f1b4c785408180a2020404f4091820238a2040c05104e2007c23e405180522dcc17281fb034e014404881e9088e07d404089d91a8e0d8c7874081810207d60148b7303f60b940d38091088e01440f48619055207d40808d091c5238844cf81c6855300a40378383055204044c68e2c855300a403783830b11069e0d382a9154a3c140148b7303f63c7c164ce2319ae182c78e42a9834e0206014806f0101069e0d38639005204045b982c883f701bc01483330bea25845a68bb510ad069e014806f070607ec0f786390c2600a45b981f502021aac7148e250ca6069a0fdc02900de0db41998b73061a07ec12a82a90c7204047148ca7123a389a0fdc02916e607ec15a81f50c7204041768e28861b01bc014838303dd0aa607082a909390bb627789a485cb) (ReplayFast.packedGroup 6 0x3d5c7db803b003e05640d682ec82b305642a0842711da10744858db482b3337c2db8dc082ab3c3431f8f02829708e478f86a31e35020e00f8082826b04d41cc414988760f8c0f241418caa217a09bc6550df104c6109822e824f01244ea41218cb60482092c0691361046632c8abc822b0124450411380922c1a073c33904f9025600b88ac80a30144000403b80761792046c605087e13743ef4089871a19ac218838b0bb6162c040835515fd020e38783e70bbd018e27c808316c500ee02482c880370c0c27c89ea8003006c01d800100923ac201dc001000d006e2f28001803600ec161829516e60004362839715f604940448063095e057c4bc40579b6a326414d8dba807700ec6bd801b009200ec0898089126e023404a80571b7e0b3402484f91b820ea43538fcf04a221fc026823701ce02be347877e80af006c01d8056812b0b346e18dc51b92372c1d4844d1f9e01346be408d80920882044c03b1af600ec3c94057809236d201dc01b011a24dc02b803b0112025409284e3022a388204ac0570076006c04689370112025427184b70a7638ac71082311c5102262b184b709c6022404a408d8036023402b803b02322bec0578e210a6a329a08cc12509c61b141cb83271c56166c3518a171c4d023600d803b00ae02347108e2906961a8407a8e26815f38841f68e1c811b015c01d801b015e138c25984b9011a116408c84bf07820f0c7148e2b1c4a329c33f835e8233015c00d8149015f006c01d8057011a015c01d80958eaa3f3c04a8e28811b1a1c4848a630972138c70e82410641015e00d80570d8a2dcc1618afb072e000414a80af024a21ac07f808d00c6057c2578118824b0b0c2d08294822b1b141cb8b810a76018a057c01b00ae0b0c14a86c5072e0a5c289803b064e022459d82f9162e0cac271882503fa07043f78f590ea9022636283970ac6018a02bc03b0036015c0578089126e045478a81e908b228c426f84031a9a0f3c66e41159e2a3bfc0f48f2b10a6110c1a540af80ae00ec00d8049011201cc2b184b7096a2c1c27184b9082a116420e84d1041a3bfa044c3db00af00ec00d804909f2015c1fe881310563f3c7b8815b0caa14f429d84b50972022434a837907820ea41818f2519be2284794408989f21954431841d10263f3c1d481771e01015e01d84f9003602bc044815b00ae3c5a044c03b003604541348088822b24dc10382410782041607f8e76815f00ec27c80af020a044c02b8f30822716b400d4105815e056c00d40af8076006c0578269020a050407f8e86820b0124082865b031a181421880030372119c0d784c4815f24dc53181ca811313e407f8e7d00af1a9c2cd403b8036022402b803b07fa006c07f808d009202bc3628b7305862bec1cb8001052a018c071815f162e142c4bc40af80923c2a02bc01b011200ec02b801b015e195436c83fd009203fc04681150d4e29844de8d430a7601ac089411580923c32059c0ff011102be01d801b00ae02cc0248f0d1e163bd45b986b31e121a8c05740b380ae00ec00d80b301ef012477a40b380923c3435380af87d23f5a02bc03b003602bc044403b8036022400d80491e06015c00d80490076158c0398f0b00c7018c25a40578166015c00d804901ee3c0a089c4b7096a149c0be818e81ef012455f86d91e1a00ec353856300e612d458384b9119a1052059c01b011203fc0aa405780ae006c044c0491c3d018e36289a30226295202bc01b00923c0c024803b16923bd201dc049005b03fc738401b816636e407b803b0166006c01680891e1e2a8c02b82c30c2e0e4c1c881a115f6045478f80630d46049a044c089016600ec07f81bb11ae3c72084c0f30a39022604480f78166388a044c02d016600ec5cf8fcf01122a8c1d48f1e811302cc016803b173e03fc0dd8fcf05ee3c3c32a830301c23c6a016c0b31e0a02cc04480b31e0a049408480b30caa00b41b586d90036276422980f6824b02cc01d8f0e821302cc711803b0166006c78786551e0a0dac016845301ee1a840848f1a81ef0d8c6a3815908f502ce0808d7b016607d401d810e816702cc0808e1f005a2dcc71440b38166186431c40b381661aa40808e1f004a006c01d836b1c4219542f58103133e06ec1308d088167040401d80f71c3e02cc1688e2081ef040401d801b0d5238847128ca708a619547c284a3109900ee07b8db9007603dc711403b81ee006c01d812502623c7430b82c30d8a2bec1c98f1f052e335c3828245144e1a8c78c81278e2e3c6a092c131173e3f3c0e38f1e807703dc09b803b1e0a02260168b731e3900ee0448f050d4200b45cb8aa51e3e17ac1ac87b503fa07142c08cd71a8e037401d8125024e2692044cf0501123c6a09bc0f70263106c5cb40f78b460c7c07b801b02622bec22c81011c56329c355865302c104c600d80f7063e04041b68459020627640988073026e13bc25084bf0f8a0f0c66e41378b3638aa098ce7b029639f207bc0f716e600b431c40f78c7204047148089005a186400d831f0202389c04a824f03920eec09b84e3169a0ad41894095838e38aa044c65b15b5006e00d8ef9003607ba022c6531e01006e04a801b011236e457d8605002a04c40228aa501ee38dc2aa881881ef2a9407b40459c4604c478e8f0f173e19547e78303008a3c6a098c025002a)) (q (ReplayFast.packedGroup 6 0x17aa048c02d2079015e01684fa809b00b411d4005800a015c6de4005813a001402480911b6a3704351817b069636da01bc215006d001601680c5013a00140688da3012202e402484fb1eb23d4406b8dd11bce056c6c481e109f201343448a5281af001404e80d11b4601246da8dbf017635ea068c2770001031600281150139001600280c51b45001604e804900020a7c02b8613042a001430081db01a20c74471849507e619840d882bf0479034643d85bf0e4503160168091037e00ec02b80b9120e326204ec0c51b46012c04e40c58002183404ec09d015a368a04ec04901a236d202bc049018a368c0df803b1b6a02740688299099e236430484e300ad02760628da3009236d40df803b01ae00b404880c51b4606fc01d8dc1053206bc64c809d1b7d0316062800081af36cc0b18115193103460df803b1b662f246dd40c593160b0c15f813103a102de10a80d6816b079c19782111049024604880ad837e000201bc29f16e60b0c36288250faa0a540f38037127d024602480651b4e02446d28a6307da36a2048c06501220194056836f016a0bd46d540b5805a0ff403280491b4e18c40328049127102b603280ad1b5a02d42d38da8816b01940568dad00920e6c6d340ad80ca36bc35080491b4e0d2c048cda917661b0a046c02d01a101960df808c808b084c559402d8caa00b201fce1502023ba2016c1bf008a00b4328803f1552037c02882cf01fe02d201fc1bf008a00fc022841b005a2bdc0168e1080b3181c14f8187040e02da022c02d021e07a40df80451c2e016476b4045808a01440248090808b07a40db816f00a100fe0568050805b012c016811b00ce019401f80c5008a00b408d8067024501160b18044818b1954062803f005a046c0338f390092040479d40c5807e00b40df81d90cae0314016811b00ce0124022c101154500fe016811b00ce2a2c01686571c4100b6090811b00ce2afc016811b00ce1b04025811b00ce011403880650236080c32884a4805b04840ec8065006202ac017802d1c3e00f42c080650236012c70e83c3176e080c68480dd08da2e4401f8323049a1ec43d787ef104220ac44a83a10d2a0ddc49d8855046a0b1c28a857b0842115c3e9402d83b201940188121015600bc2c0804b024200b409981011e0904ce09c849f00ca037408d82030786112401f81330f5e20ac42a41398202351a016c1210ca204e4167802c8273012c3288139059e072a09cc06502c6046a090c11b00ce012410b411b837e046c32a81bf1d6503c60c28ed2818b073476940ad94ce0002020c1bf008102460038ace80cb195403281bf015a07a410b865101220b3c05a40b186de05ca048c0ff01bd019605881e5037e01440008a67016207940df805100020484038804906da19445538abf008a2bec0278417083a02442fc861300c902462fd806581be01942fb84f9012101963298f24809f01440008071139e15342ab80f11296238c0148bb1059e148c1b6840b027217b45d68b1f00ca013c06281f680cb00a406781e300c904e62fc861303562c3409c806483571efc33b8317035504860908a67154d081e107823d04221dac3ca40b18caa079466a81e91c423fec058805900a102c6303829f047a02c20fcc001004a17b45d6896104bd07d60e78ed683cb2aa40e78ed70caa3b545d98af881a701bc06941dd820232920e9c6a90d4a3bba0e7c1011c21073656080671d8d06160df8eb100ce3c3209ec1031cd5047e20c8a23082d026e3518eb881330ca400b8811023e061417c406d80da05f42b181f8810f127404380990a720044432408781c20abc04d84d3010e0c2c08f413b8c1e1c5c5de839309c6141427f82b50bbe1a5c1a1813b067903d615783dd01e9042608482a1027a1a420e4c3c1040a3e943168379052e275a0e2c1bf000d07061a482c482132ed40be8b1306ce091c08441bd87d619a20a8c60f02a106e60808cb0819b01c4078854d0ae9032e595836f12fa01c42b1818d176a05f425b881713460d9c0b584ff01d6032c066842d0b7906d60038ebe835f259446c84cf037e076416f8ac307c61db4433413f96562ed40be813e814301a405041ad9a8e107c78741a19a9e1a8c6a541978be619220c6c2c103130bcc14a4159878205620bbcf0d0d463c220b0cf010d463bf2091c1231ded054e0a9818882bf012c0f7415b9b120adc6f34159878633620aac2ab05220a4c194801d02fa2ed4348895f039e136a0a9cad309b505261bf8e70826b121c23540c9819236ca08bc44d1ded039e1a58cd481830d2c77b40bf883e017a05bc23d03a502b603380411d65012e02580670c1a00ea046c0670075022600f84d714ed012e2d6804a81073c5c3518f1281030524041404b8c1a0234302801f0096022404080890096052c01d81e90eca145c7cc8fc7015a045c78c40ad8096052c044803b0bc208140f487651f321b7a040c43106ae2adc2338081137e0d543b74089809600ec302801f015a10c42ac817905c20d5c044817b156e082c23383bb01ce18bc47080b703ba02fa05bcd471b72335c10180b6817f13ec3208208815b02fc0568aa2817f012c0a5801f018202fc787844d09f607347ac8134817f0304025814b017e043a060c04b029600ec0aa8f051e1e03040a98db90b6e335a0aac10f02b2054c0aa41598296) (ReplayFast.packedGroup 6 0x17c0cf812700aa03542a78a8f08d618f423b85dd109219e47f1874700f21ae403e8423006a01ec0a388f2806b25d44ae8977125623a4095803501c901f603f807d11de1a0c47540798a1201e44c3868312f501e60ba807911ca245c47b80c7121d04e62d7895301a90156533819f024e03542a78a8f0c7a015451b898900f22462096c9fd0601036618480d88247095412b8366823f00a44c14119801a329a023c4b9008d04367ea80d6821300340d88a61199200140048d3081eb16bc0cf40a1883e0282076c7f10ffa2daa071c44f106a211c40988cf0f3d032e30782bb0e360e4a061c0e3065e292c25b40a3883e0742050c13905fe1f6204ac0091a79019603289968113180c08c408180120342036c0e1093a0acc028836f003e021c4be8000807b00f40248b0880c71a9c031405b8d4a016a035c693017901661b280dc808713e40a7403f8d463b6a017c275028a12d200fc0290001005600f83690dc600547fd893700a2008402c401f88360bdc00589ff109624dc00f80671a560fbc7598eb51d723abc352841f01e5007e49b82f713fe0144768802f126e0bdc4ff805110963b6c20d8ed5007e002c40e902f052e107c05f8d39003e1d740218450803f19643ac8753003e19cc19a828504cd010e49b82f713fe01444258edb0016106c76a802f083e34e4352880101bd00be49b82f713fe01444258edb0cb200bc0288ed0807f24dc17b89ff00a2212c32c841d00863b6c768802f80a2106c76a881d052e0bdc017853b0eb21d7401f404380ce0fbc75a8eb900863aba01fced70976152c228402f80a23b5c0918ed0803f19ec33a849110d9005630289410dc6207481782d705ee19640178769002a007c01f861b0102157c0e0403f803e196440e902f05ee1b8c302802f002a0b5c044803f039a070201fc60507a210ec45a401580960bdc81786e30dea2a1c29d840506d20bd4302841b1daa00fc0358eed089a1e7c4208f5907320eec1e38ccd0cca00540e684d7201901ae37182f7080a40bc37a8a870a761d9c01f8edb0d4a106c1218ed4805f2a7437a8752802f1a9c785400b82aa032c017806b009224dc00b8ed501ea012c0418eb31dee3c0c0368163012a20440748cd5052e3ed452e800a80d700bc065815502fa01ac050813f052e0a8415382af002e3b5458981091d663bdc7878f1306ce335425d818f0406201a00bc06b02fa005c32d8a3b0872160405181fb01861234275811e8143012c1e68ed4805f0284017869102fa01ac1488bb516260b6c1b340a1805e05f4035801706b6042426d402f82fa01ac15082a716260d9c1a680a107fa05f40358017005e173407681a3047e20b2076c5cd0baa40a4096402f805e04340be806b002e042432740a1805e043415382a1052e05540be806b002e12d4589853b06ce25e4050818e805f0a9c150817d00d6025401784c716260d9c0c7843d0b5e156c0b5402f805e032c0fa402f82aa05f4035804b005e03b45da8b13027e0a5c15082af06ce063c20e81e1012a12e42c784e10a6214bc08482470a3a0a1c145803b0c9a2d845ff41e187fa00bc5da806b02fa2c4c09f82a106ce005c08681e1105a002c032864f0baa17342b48a5483c32ed4035817d16260a8411f8366831f05f4035801701460a0c17e413f85221a4416d88110a6601ac0848fe281db00bc02582f0805f01ac0178095102212cc084886a8143002c01d841d04661e84050402f81da01ac00b89ed0092032c084802e81db131c508817d00d6005c09f84b70ab6177c076880a827f005c03584c702fa2c4c024813f031d01b603680cb02aa078476a40cb82aa0b94000406d898e05f403580490ac601b425b80cb031d078603580491e063acc0b1810919a9076e35186ab1db63b5c2698539093a0abc3018ab883a312ec021c6a501e5002e035851d0086002a0e6c7db170d066e2ad819b205500b601686fa839700b41584063805a018a0d8c02d146102f601680bc835f00b4426405b805a016a0d5c02d16c506660168a46821700b40854189805a267a0c3c02d0c8101d60168074830b00b410d4181805a2c2a0b9c02d14d505be016889c82b700b44b54157805a241a06dc02d01b5011e0168046827300b44cd4135805a2962099c02d0a4904c60168af0825300b41b14125805a0c0a091c02d0c4104860168786823700b440f410f805a14f2083c02d10fd03ce01685c481d300b428b40df805a15f206ec02d0ec9035e0168f56816b00b438a40a1805a101a02ec02d0e7500e60168738801f00b4345400d805a0942004c00914e9002e007800d001300e4005800915f900e61b685f500ba00e41b785e880bb0dbc05a805d06de07d202ec0a106d60db402e80d708a6116478140d786d60db43bc405d805a0284032836f06d60db402e8db71b6a36e46e086ab020d0176050805d06d60db41318b7881430284004805d001603a4067819902fa0d6c007824710590286004805d001603a40678199001e035c1498a7906ce060418780a081af002402e800b01d2033c7c785b906d60db40078157026a049202ec36f016a035c02e80d706de02d400780dd04b20d9c17781811376028206ec0f304f2147206bc331031102d62f885f51012014201bc2a5055a00dc49f80b50529006e016801a818b000405cc2ab008b04a4022409d805a))) (q (q (ReplayFast.packedGroup 6 0x110402f403d803e021a01cc00100721a9c6a684411dfd00e600080031a9e110478040358d6a033200fc02f037e000400385fb056a07640018049003e002401a80cb016200e466f86a319b622045de813b16a213fc56a4039837e000400380350006080c5c980ed052e00e401e805f8b5a058201ec57f000100e6000800308b604ea01ac001000612c401e888102c60184780401f805e06fc0008007056a000c0028035007212c401e888102c6007c7804035800a00bc15a80350073000400182531f4611647e3810b01c601e201ac003022a12c2017c2b5000206fc01a8039005e13b40dd80ff06963882017c001037e001c0ab802e807306fc000800704d2055c115878a806b015c7a88fa3000900be0738000803f3e8c22c82530ff2042c37080a91dfd003e2d6801f00ee00040df836f0072003c75b815708c200140d88f1104d2050a007c077052200040df836f0bf6001c02a815701ae015c370805f001e032405481870c1e3bfa007c00101ae1b840df800702ae000c1488a05005e0a5406185fb052e036c05a81fd046600d4337869300ca002466a8891089a138c00786ff1695019600081d9000a06c43fb84590179017e00081bf000e055c0018f0119be036c00481fd000a019401a845900d500e600f8295000600e402f81611e020544030c6a71dfd017e0018295018606fc000800700ee0dbc02a84b100f205ec307870309c6058c00581bb00be001407f81a480bf0004001810f01fe201202ccf170d4e3c5201eccdf0d4e337201cc01f00063c9435180551e41007e001801f1e4a00e435180871e4100e600f80179c4a041413480171e21007e14a82eb05220a5c5028001037e00f40018007003e016417c831900c201ec06d80b50332035c0ff8201077e0ef43708fd500be08d41e28039014e05ec04281ba8073048404b81210ee608b401c800f0af211543e9405f8002000c6a78d4502f6017a03dc003010e01e6041817b0961018600f8017010e000400184410341017e6a680bb1a11016613481bf0002001c00f816300b233542208c8480b30a541798a0505220a841b38699010e09a4000801f00060dbc11281a9000a00d404180a1034100d60df8001000e17ec14b8003016a066411983bb032e1f3200fc0010006012c0438161011e09a40604017869600060248079003e0a541758001009200d46a181d901e2000c02c8f07002e2984781817b00be387a00bc04902ee054400b4059803e0a4414b8001037e01247588035000608140308058803f00d40438001037e0124758801f1e0e0ad400181770309007e15a8049006a350c001801f02f63c0c2d680f714c201860438176803f000402485fb006a350c0ec81bf1d6203c40018f0b003e1a9c4d281c705d60374271824f108a0a4c7cc84b3096e0a5c0e184b904ea14ec119806100f316b477a406182620dec3c48aba80bf00040248f0b056e007e000804903b203c40018f0b0a3e007a02ac00301c20abc24e84d3013100d6024800b029100060df8000803f01240d38f0c8003015401a8001003e0dbc4be403580aa00dc02f83fd006a018414982eb037e06ec00180491e1a0674785406180c217ec469806100aa184c000801f04e6293c5a682bf054e0d9a030c2a700aa01b401a8037000600bc03c8bf9037e0004388824900c209541a6828501ea1efc06a89b5022501e601a805f07fa06fc03c801f0002000c0178b4d149e018415f812305f60d9c07a85ad0cf20a1c35780d480f3000c01785ed0be61e543e6867b0d3603ec2d6844480c3007c00081f7149e048a01ac00300c206fc00f803506b60d4c15c819304922d34148802f163100d602f83fd176a06fc000801f00de018401b804906ce048c01a829300d22eac0678113050603bc2ad80d9003e07dc2f685f3093211aa034c5af0f0a049a01ac1bf0002007c034827300de00dc001828d02da066c2a8807903ee17b42f9803501a60a0c14586770f9a22043984035800601243e5846b006a121c0bf84b280f306fc000801f00d200dc146819b00c201245fc82fb050e034c2358003009200d424384b304ea19e2034c06f006e0a545dd81f3050e03640698785022501861798ff8806f2dcc16186c5006e007a02fc06104d2017a030c049016639c202fc0491e0501560248ed2800716b400140358b9e10da001c1bf006a000c3948049000e03c201ac00300ce06cc03380151cbd000e00082291ff60c147fd800114ce007c120801506de00d42f6805504aa017c0018b3503d6178c14482951fee25f410e863d067e035202fca67161a0a0c0758ff701f61cc2001c0151ff6000402a825501ea2c3c1ad8355006a17b453381bb003e090432c80491326000c034807900c203542238113125e16ac235848b0c7a212429d80890cee12cc11984b902a60a5c02f807b19a20604049407b809201ec03e81811226152203ec049036a1e8c05a8f2f0d423cb203dc15d0302244c79b405f809201ec03e8d551a5e017c3ce407d809221dc03e81b50f46354203ec79d122634b203dc0ff18fd01e602488e307e2173c24482ca80bf21dc4fc40559ff619641864035803e000432c836f0b6600d412a825e806b0dbc32c801f0b660ae42fc826f074e3fec00a800114ce06ec0558241009207dc0fc825f053a09941aa827b05020a2414380690272) (ReplayFast.packedGroup 6 0x5400c839d027900660f68efe802b004c76d883302dd002600e8005001e3b540068ccb001200b41ce8826801f06dc001800d001e007c56b829f19da00a430e803319d61c84383800119da143c65584f30206237480e8cb8801f000c006801d001e007c67986a901f200a40378cad011604cc670400f8052000c006801f001e040c660806d00de32c4097808b02663392007c3750019000e007801f001e0054006800500060e741118814800700740028ed5002a003c004800d005a00bc00180191dc900be0098edb00b62ba4771402d9a6a3b8400cc01301463b6a00ac001000a00460288ed3000200140288edd00020144002801d001a040c0a6800100a2003400e80051daa005423a8ede801f0034002800f000201440ee400f801a00140ee800d003a00a40db800f19d22b5c331400f8372003c05b8cf0801f329c354828e801b0004002801d001a33346738cef00a2003c05b8cf6801f000467d801100a2003c4968a9919c500460008051001e0004496801919c6107c646400f800233e40928fcf173632ba006c001003e3b5a002c001003a06fc0028f0519ae3ad4004806713b2003c77c839d0019003e0008d4702823c3a002c01d005a1aa40df8005005e00c47818eb309de019c0838f171e22003c0088a451526018c710403186e21aa400b402f837e334c6628cd500ce075c66f4005800a012c6684005820600141ce81ee805b06fc00e8cdd005a01bc04f402d8aa606fc77f8ebb1e2a005c0338a68803b00740168903037100b6000807106da0ccc67d401d806200bc00e8101000201444818ca4803b00b400e818303b900be000807106da240c0178ccc806301c41b680310666334a018c00100620104038836d066633f405d8cae8063240c312402f80a200a47dd402d803a09c2012c00103e9008600081ac803f000405c8050802f008400d80170016212c00f80751a9d007e00f81bf002e002c00d8541004a035c0748fb71f6a04c4695802d1a91009600f81d9002e006c0108541004a0384179849d0bfa0bac086805d0eba062a012c0e105e60bac24e82b5176a0abc595819506ce1d7434c805d067a2aac45c40218036005c00581ef08de028c0b3401f803607bc00d80170002007c02881ce803f002c155881d003a0aac00f80bf03a9007e00e8033084e0744794401b80023be478780170002002c6a3841f028205c409480911e0a36e422383bb06d600ac0d4896f19ae0f2c78c40178002005c002800d001e3be47878ed7037e3ad406b80671f6e3c7c2e18219014a114c6a38f05126a36e2006c00d002f000400b805100420da414f82ab008a206c26d831502a6047c0564017800211ec000805100da0aac022811108de07bc25d8101194e06bc712400f82060012006c0050206001e000804b1dad00160df81ba8007025466740018036001c0008003000a005c0068edf1db20f040d58e10801b003406280170db20004002801b001a000c0178025003e180c15a800f01be02341d18f2500863892017c4ed0019009600680090b5a02e400280170db2000c00f82bf01ea00940dd802f00720162017c001000a006c04684c8804b02e4012836f0cb6013c2fc81f112d1007e00480b9004a000c0248291140a0a545dd8b4d049201a417c832b0be61e5413a896d009e25a200bc005003e00dc791801b00020f040368016803f0004002801b000e000c76f8ed91dba076c0464005800e007c002802f1dba0004003817b1daa006c0ed8108805f00142fd801b001a00041b780370c2602042fc8d4d0cb6110478a4005805e000400f800509f2001c708402f8002007c00284f90d4e17ec00d800d00620dbc30980d1034a17e432d81411c41007e2fd801b001a001c000800306de3b7c30980810bf2353c32d84411e2d001600680af0d4e000400d800d000e26942cd82b5000a0a5400482eb1a621b4c29d84b5096e12e429380f3083a107c76a865b0069006e00685ad000e0004001836f1da23c0401b8eff0ee6006c2fd861311fe38742fc824b09f2196c09b8ef6803716b40038ed1006e3bfc0018f0100da3bec3b98efd026a1c1c15a83510522138c14b80470965005e0078198801b003400f8037002e1ab400785ad00020dbc6688eff00363bec2fd86131c3a17e427c865b11223bda00dc5ad0002006c70e400d8002007c01b80170d5a003c001800d01be337c66e83a30ee600bc0ac8cd9025a05ca017c0170d5a003c000801f006e015c7ac800d19ba0dbc2fd8613023217e45cd8b3c803f005c356800f0b5a001c0008ed1001a332200bc0070006005c76f8cc9003e1a9c0ed8edc803f000400385ad001a3b4200bc06d000216b477e800f001a336a007c007000612c401b803f1dbd001e007800701ba3e6401681c50001001e0038077010e003c00081bf0006007c5e4805e800f003c0df80010006005c00381611792007e04d8ebc800f007c00180170342003c00081bf04d60eec003820507ad007e00180170342003c30e81bf03b2000402480fd01062f240bc8160802f003c30e81bf03b200040248881002e03f45e480551a81005e440800f000206fc1b783fd000e2f24102811701da14047e789ad0191003e00b800f00ee021a007c00f003e005c02a8d48802f003c00f80031e4a3c843518016803f000c017801f007a068400180790002)) (q (ReplayFast.packedGroup 4 0x1c0bd801a801b00040db8051000e0032007c001000606dc028802503fa08141018f19037a335a006c001000606dc028802500163be40068f0f0042003c0088f1907ee0014015861502361ff4173849c802300040078003036e002c2618ef900420144012861d133a1c5c2f48e75031a2ed4157849d06ce1b5415a869909720cf41bd81fd10862082007c001036e014401280670296006a006c001001a3c640bd8002801b00040db8051004a0db4038833319ae080c77c80030cb616ec0028baf131d000e00081b700a20094006800b1a8e019c4ec8f1d056e061478c80131b72004477c815b19ae008c00780028023000400880131b7206dc028802500ce27640068f1d056e05a40ad8cd6802700040db8051004a019c0068f1d03223c7a008c001036e01440038001036e0144012806713b2006a007c0010c22072c12e8f0e801b0004711400b80120004005847a801300040db8051004a019c080804b001a002470e80171c4100363558e2a80130db4007831b00e600341998008801b00040db8051004a0404006400f800206dc028815f004900360ab8ca680130dc418d807300a600140f7831b00e6015c7ac865b009a04046bd8e2502f60474714400580020bb2001c001000a0044001800d000a003c00481dd0026074c76d809d049e) (q (ReplayFast.packedGroup 2 0x52c4474003800206dc02880250016000c0068db9001e17a473a8ef91a8e1ab424e82b503be1ff43fa89cb0f6a093c7cc87ed00223c644e081c919ae001401386150312059478740118022000a007c001000606dc028802500ce081478c80130296003c008c17b0021004e00081b700a200941028f190006) (ReplayFast.packedGroup 1 0x37e00ec0048001036e01440038001001e00346dc81b700a200940338f1f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32551 : (runProg 6 (evenMask 217) (s32551,get4 s32551 0) p32551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32551 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z5363,Z991,Z991⟩,⟨Z1874,Z6414,Z1874,Z1874⟩,⟨(R u113 Z2552 113),(R Z7310 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3797,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5583,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6716,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2795 55),Z7447,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4812,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1533 32),Z5825,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2223,Z6887,Z2223,Z2223⟩,⟨(R Z3049 u121 121),(R (R Z7651 u21 21) u85 85),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z705,Z5147,Z705,Z705⟩,⟨Z1753,Z6076,Z1753,Z1753⟩,⟨(R u48 Z2362 48),(R Z7060 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R Z3261 u119 119)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5409,Z1027,Z1027⟩,⟨Z1937,(R (R Z6465 u21 21) u85 85),Z1937,Z1937⟩,⟨Z2646,(R (R (R Z7335 u21 21) u75 75) u85 85),Z2646,Z2646⟩⟩,⟨⟨Z294,Z3850,Z294,Z294⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5669,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u9 Z2087 9),Z6747,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2895 49),Z7486,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z511 74),Z4893,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1576 32),Z5857,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z6938,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3100,(R (R Z7675 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z774,Z5211,Z774,Z774⟩,⟨Z1797,Z6140,Z1797,Z1797⟩,⟨(R u48 Z2406 48),Z7094,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3663,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1138,Z5520,Z1138,Z1138⟩,⟨(R u118 Z1969 118),Z6540,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2673,(R Z7381 u75 75),Z2673,Z2673⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨(R u89 Z1399 89),Z5727,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2159 u10 10),Z6791,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2971 u50 50),Z7525,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z616 u75 75),Z4957,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1634 32),Z5942,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2312,(R (R Z6972 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3135,Z7830,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5269,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1821,(R Z6262 u75 75),Z1821,Z1821⟩,⟨(R u48 Z2461 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3382⟩⟩,⟨⟨⟨Z190,Z3756,Z190,Z190⟩,⟨(R Z1199 u119 119),Z5561,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2010,Z6620,Z2010,Z2010⟩,⟨(R u118 Z2764 118),Z7413,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z375,Z4728,Z375,Z375⟩,⟨(R u96 Z1451 96),Z5768,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6840,Z2183,Z2183⟩,⟨Z3009,Z7588,Z3009,Z3009⟩⟩,⟨⟨Z658,Z5062,Z658,Z658⟩,⟨(R u96 Z1655 96),Z6000,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2338,Z7007,Z2338,Z2338⟩,Z3181⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5306,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z6328,Z1854,Z1854⟩,⟨(R u112 Z2483 112),Z7162,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z5376,Z1005,Z1005⟩,⟨(R (R Z1897 u5 5) u33 33),Z6428,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2556 113),(R Z7314 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z3821,Z277,Z277⟩,⟨(R u96 Z1245 96),Z5597,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z6722,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 Z2807 55),Z7454,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u74 Z498 74),Z4825,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1547 96),Z5831,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2236,(R (R (R Z6920 u21 21) u75 75) u85 85),Z2236,Z2236⟩,⟨Z3055,(R (R Z7657 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z721,Z5164,Z721,Z721⟩,⟨Z1760,Z6096,Z1760,Z1760⟩,⟨(R u112 Z2376 112),(R Z7067 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z5416,Z1037,Z1037⟩,⟨Z1951,(R (R Z6469 u21 21) u85 85),Z1951,Z1951⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7341 u21 21) u75 75) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z299,Z3856,Z299,Z299⟩,⟨(R u89 Z1340 89),Z5684,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2099 9),(R Z6769 u75 75),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u49 Z2907 49),Z7491,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z518,Z4904,Z518,Z518⟩,⟨(R u96 Z1599 96),Z5864,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2273 112),Z6945,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3105,(R (R Z7686 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5227,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1801,Z6162,Z1801,Z1801⟩,⟨(R u112 Z2428 112),Z7099,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3337⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,⟨(R Z1142 u85 85),Z5531,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1978,Z6560,Z1978,Z1978⟩,⟨Z2677,(R Z7397 u75 75),Z2677,Z2677⟩⟩,⟨⟨Z342,Z3878,Z342,Z342⟩,⟨(R u32 Z1419 32),Z5743,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,(R (R Z6806 u21 21) u85 85),Z2167,Z2167⟩,⟨Z2988,Z7532,Z2988,Z2988⟩⟩,⟨⟨Z622,Z4993,Z622,Z622⟩,⟨(R u96 Z1643 96),Z5960,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2317,(R (R Z6976 u21 21) u85 85),Z2317,Z2317⟩,Z3145⟩,⟨⟨Z923,Z5276,Z923,Z923⟩,⟨Z1830,(R Z6272 u75 75),Z1830,Z1830⟩,⟨(R u48 Z2471 48),Z7135,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1209 32),Z5565,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6632,Z2021,Z2021⟩,⟨(R u118 Z2775 118),Z7420,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z380,Z4753,Z380,Z380⟩,⟨(R u96 Z1458 96),Z5784,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2199,Z6850,Z2199,Z2199⟩,⟨(R Z3023 u51 51),Z7598,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z665 u73 73),Z5071,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6020,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2342,Z7015,Z2342,Z2342⟩,(R u118 Z3192 118)⟩,⟨⟨Z970,Z5330,Z970,Z970⟩,⟨Z1859,Z6352,Z1859,Z1859⟩,⟨(R u49 Z2499 49),(R Z7293 u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3613,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1017,Z5389,Z1017,Z1017⟩,⟨Z1906,(R (R Z6454 u21 21) u85 85),Z1906,Z1906⟩,⟨(R u113 Z2604 113),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z3827,Z284,Z284⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5642,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6729,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7460,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u74 Z503 74),Z4860,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1557 96),Z5835,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2240 u75 75),(R Z6925 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3075,(R (R Z7661 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z741,Z5184,Z741,Z741⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u112 Z2386 112),Z7072,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z141,Z3647,Z141,Z141⟩,⟨Z1041,Z5467,Z1041,Z1041⟩,⟨(R u118 Z1956 118),(R (R Z6482 u21 21) u85 85),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2661,(R Z7359 u75 75),Z2661,Z2661⟩⟩,⟨⟨Z310,Z3861,Z310,Z310⟩,⟨(R u74 Z1349 74),Z5701,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2130 u121 121),(R Z6777 u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2950,(R (R Z7503 u21 21) u85 85),Z2950,Z2950⟩⟩,⟨⟨(R u9 Z525 9),Z4924,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1603 96),Z5869,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2280 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,Z7747,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5242,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1812,(R Z6244 u75 75),Z1812,Z1812⟩,⟨(R u112 Z2432 112),Z7106,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3352⟩⟩,⟨⟨⟨Z180,Z3704,Z180,Z180⟩,⟨(R u55 Z1166 55),Z5540,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1992,Z6572,Z1992,Z1992⟩,⟨Z2681,Z7402,Z2681,Z2681⟩⟩,⟨⟨Z348,Z3886,Z348,Z348⟩,⟨(R u32 Z1430 32),Z5747,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2171 74),(R (R Z6819 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2994 u121 121),(R (R Z7568 u21 21) u85 85),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z5028,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1647 96),Z5978,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2328,Z6992,Z2328,Z2328⟩,(R Z3152 u121 121)⟩,⟨⟨(R Z931 u81 81),Z5287,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1845,(R (R Z6301 u21 21) u85 85),Z1845,Z1845⟩,⟨(R u112 Z2475 112),Z7144,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),Z5573,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2027 u119 119),Z6664,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 Z2780 118),(R (R Z7425 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z389,Z4767,Z389,Z389⟩,⟨(R u89 Z1499 89),Z5788,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2204,Z6857,Z2204,Z2204⟩,⟨Z3034,Z7631,Z3034,Z3034⟩⟩,⟨⟨(R Z670 u73 73),Z5092,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨Z2346,Z7034,Z2346,Z2346⟩,Z3211⟩,⟨⟨Z980,Z5336,Z980,Z980⟩,⟨Z1865,Z6380,Z1865,Z1865⟩,⟨(R u113 Z2509 113),(R Z7298 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z5403,Z1022,Z1022⟩,⟨Z1922,(R (R Z6460 u21 21) u85 85),Z1922,Z1922⟩,⟨(R u113 Z2617 113),(R Z7330 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z288,Z3831,Z288,Z288⟩,⟨Z1325,Z5652,Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2879 118),Z7472,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4875,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1572,Z5846,Z1572,Z1572⟩,⟨(R u48 Z2249 48),(R Z6931 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3086,(R (R Z7667 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z764,Z5191,Z764,Z764⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6124 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2390 112),Z7080,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3320⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨(R Z1121 u54 54),Z5505,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1960 118),(R (R Z6489 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2669,(R Z7371 u75 75),Z2669,Z2669⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3867,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),Z5707,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2136,Z6784,Z2136,Z2136⟩,⟨Z2965,(R (R Z7509 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z590,Z4930,Z590,Z590⟩,⟨(R u96 Z1607 96),Z5879,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2287 112),Z6964,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3127,Z7775,Z3127,Z3127⟩⟩,⟨⟨Z894,Z5253,Z894,Z894⟩,⟨Z1817,(R (R (R Z6248 u21 21) u75 75) u85 85),Z1817,Z1817⟩,⟨(R u112 Z2436 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3372⟩⟩,⟨⟨⟨Z186,Z3712,Z186,Z186⟩,⟨(R Z1195 u85 85),Z5550,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u55 Z1996 55),Z6596,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7408,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z352,Z4588,Z352,Z352⟩,⟨(R u96 Z1444 96),Z5760,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2178 74),(R (R Z6823 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2999,(R (R Z7572 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z648,Z5055,Z648,Z648⟩,⟨(R u96 Z1651 96),(R (R Z5984 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2333,Z6999,Z2333,Z2333⟩,(R Z3156 u121 121)⟩,⟨⟨Z936,Z5298,Z936,Z936⟩,⟨Z1850,Z6312,Z1850,Z1850⟩,⟨(R u112 Z2479 112),Z7150,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3436⟩⟩,⟨⟨⟨Z261,Z3773,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5579,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6708,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2784 118),(R (R Z7431 u21 21) u85 85),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z403,Z4779,Z403,Z403⟩,⟨(R Z1516 u85 85),Z5813,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2209,Z6866,Z2209,Z2209⟩,⟨Z3045,(R (R Z7645 u21 21) u85 85),Z3045,Z3045⟩⟩,⟨⟨Z695,Z5101,Z695,Z695⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6068,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2351 48),(R Z7055 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3234⟩,⟨⟨(R Z986 u81 81),Z5353,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1869,Z6400,Z1869,Z1869⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7305 u75 75),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z5369,Z992,Z992⟩,⟨Z1879,Z6416,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7311 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3799,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5584,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6718,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 Z2796 55),Z7450,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4816,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1534 32),Z5827,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,Z6899,Z2226,Z2226⟩,⟨(R Z3051 u121 121),(R (R Z7652 u21 21) u85 85),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z706,Z5156,Z706,Z706⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u48 Z2363 48),(R Z7062 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R Z3262 u119 119)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z5412,Z1031,Z1031⟩,⟨(R Z1945 u54 54),(R (R Z6466 u21 21) u85 85),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2647,(R (R (R Z7336 u21 21) u75 75) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z295,Z3852,Z295,Z295⟩,⟨(R u89 Z1337 89),Z5671,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2090 9),(R Z6765 u75 75),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2898 49),Z7487,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 Z513 9),Z4900,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1577 32),Z5859,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z6940,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3101,(R (R Z7676 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R Z775 u75 75),Z5213,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1798,Z6148,Z1798,Z1798⟩,⟨(R u48 Z2407 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3331⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,⟨(R u118 Z1139 118),Z5524,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1970 118),Z6542,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2674,(R Z7382 u75 75),Z2674,Z2674⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨(R u89 Z1401 89),Z5728,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2162 u10 10),Z6792,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2984,Z7528,Z2984,Z2984⟩⟩,⟨⟨Z618,Z4971,Z618,Z618⟩,⟨(R u32 Z1636 32),Z5953,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2313,(R (R Z6973 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3139,Z7831,Z3139,Z3139⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5271,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z6264 u75 75),Z1822,Z1822⟩,⟨(R u48 Z2462 48),Z7128,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3384⟩⟩,⟨⟨⟨Z191,Z3758,Z191,Z191⟩,⟨(R (R Z1200 u85 85) u119 119),Z5562,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2014,Z6622,Z2014,Z2014⟩,⟨(R u118 Z2770 118),Z7414,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z377,Z4732,Z377,Z377⟩,⟨(R u96 Z1452 96),Z5773,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6841,Z2189,Z2189⟩,⟨Z3018,Z7591,Z3018,Z3018⟩⟩,⟨⟨Z659,Z5064,Z659,Z659⟩,⟨(R u96 Z1656 96),Z6004,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2339,Z7008,Z2339,Z2339⟩,(R Z3182 u54 54)⟩,⟨⟨Z967,Z5309,Z967,Z967⟩,⟨Z1856,Z6340,Z1856,Z1856⟩,⟨(R u112 Z2484 112),Z7170,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3533,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1010,Z5378,Z1010,Z1010⟩,⟨Z1899,Z6440,Z1899,Z1899⟩,⟨(R u113 Z2557 113),(R Z7317 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨(R u96 Z1247 96),Z5616,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z6723,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7455,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u74 Z499 74),Z4837,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1548 96),Z5832,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2237 u75 75),(R Z6922 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3056,(R (R Z7658 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z735,Z5177,Z735,Z735⟩,⟨Z1761,(R Z6106 u75 75),Z1761,Z1761⟩,⟨(R u112 Z2377 112),Z7068,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z5417,Z1038,Z1038⟩,⟨(R u118 Z1953 118),(R (R Z6470 u21 21) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7342 u21 21) u75 75) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z300,Z3857,Z300,Z300⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5686,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u9 Z2102 9),(R Z6770 u75 75),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u49 Z2910 49),Z7499,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z519,Z4906,Z519,Z519⟩,⟨(R u96 Z1600 96),Z5865,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2274 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3106,(R (R Z7687 u21 21) u85 85),Z3106,Z3106⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5230,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,Z6164,Z1808,Z1808⟩,⟨(R u112 Z2429 112),Z7101,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3339⟩⟩,⟨⟨⟨Z176,Z3675,Z176,Z176⟩,⟨Z1148,Z5534,Z1148,Z1148⟩,⟨Z1988,Z6564,Z1988,Z1988⟩,⟨Z2678,Z7398,Z2678,Z2678⟩⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨(R u32 Z1420 32),Z5744,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,Z6809,Z2168,Z2168⟩,⟨Z2989,Z7539,Z2989,Z2989⟩⟩,⟨⟨(R u9 Z625 9),Z5001,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1644 96),(R Z5968 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2318,(R (R Z6979 u21 21) u85 85),Z2318,Z2318⟩,Z3146⟩,⟨⟨Z926,Z5280,Z926,Z926⟩,⟨Z1834,(R Z6284 u75 75),Z1834,Z1834⟩,⟨(R u112 Z2472 112),Z7136,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1210 32),Z5568,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2024 u119 119),Z6644,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2776 118),Z7421,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z382,Z4754,Z382,Z382⟩,⟨Z1466,Z5785,Z1466,Z1466⟩,⟨Z2200,Z6853,Z2200,Z2200⟩,⟨(R Z3025 u51 51),Z7611,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z666 u73 73),Z5072,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6022,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2343,Z7016,Z2343,Z2343⟩,(R u118 Z3193 118)⟩,⟨⟨Z971,Z5332,Z971,Z971⟩,⟨Z1860,(R (R Z6353 u21 21) u85 85),Z1860,Z1860⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7294 u75 75),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5393,Z1018,Z1018⟩,⟨Z1918,(R (R Z6456 u21 21) u85 85),Z1918,Z1918⟩,⟨(R u113 Z2605 113),(R Z7322 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3828,Z285,Z285⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5646,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),(R Z6732 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z7467,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z4863,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),Z5836,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2241 u75 75),(R Z6926 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3077,(R (R Z7664 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z742,Z5185,Z742,Z742⟩,⟨Z1770,Z6120,Z1770,Z1770⟩,⟨(R u112 Z2387 112),Z7073,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z158,Z3649,Z158,Z158⟩,⟨Z1095,Z5470,Z1095,Z1095⟩,⟨Z1957,(R (R Z6484 u21 21) u85 85),Z1957,Z1957⟩,⟨Z2662,(R Z7360 u75 75),Z2662,Z2662⟩⟩,⟨⟨Z320,Z3862,Z320,Z320⟩,⟨(R u74 Z1353 74),Z5702,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6779,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2958,(R (R Z7504 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u9 Z528 9),Z4925,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1604 96),Z5870,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2281 112),Z6961,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,Z7748,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5248,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1813,(R (R (R Z6245 u21 21) u75 75) u85 85),Z1813,Z1813⟩,⟨(R u112 Z2433 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3353⟩⟩,⟨⟨⟨Z183,Z3706,Z183,Z183⟩,⟨(R u55 Z1167 55),Z5543,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1993 55),Z6576,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7403,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z349,Z4236,Z349,Z349⟩,⟨(R u32 Z1431 32),Z5748,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2172 74),(R (R Z6820 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2995 u121 121),(R (R Z7569 u21 21) u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z634,Z5035,Z634,Z634⟩,⟨(R u96 Z1648 96),Z5980,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2329,Z6994,Z2329,Z2329⟩,(R Z3153 u121 121)⟩,⟨⟨(R Z932 u81 81),Z5288,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1846,(R (R Z6302 u21 21) u85 85),Z1846,Z1846⟩,⟨(R u112 Z2476 112),Z7145,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3767,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z5574,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u119 119),Z6668,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2781 118),(R (R Z7426 u21 21) u85 85),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z391,Z4769,Z391,Z391⟩,⟨(R u89 Z1504 89),Z5795,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2205,Z6861,Z2205,Z2205⟩,⟨Z3035,Z7632,Z3035,Z3035⟩⟩,⟨⟨Z671,Z5093,Z671,Z671⟩,⟨Z1723,(R (R Z6053 u21 21) u85 85),Z1723,Z1723⟩,⟨Z2347,Z7035,Z2347,Z2347⟩,(R u55 Z3222 55)⟩,⟨⟨(R Z983 u81 81),Z5337,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1866,Z6392,Z1866,Z1866⟩,⟨(R u113 Z2511 113),(R Z7300 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5404,Z1023,Z1023⟩,⟨Z1923,(R (R Z6461 u21 21) u85 85),Z1923,Z1923⟩,⟨(R Z2626 u119 119),(R Z7331 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z289,Z3842,Z289,Z289⟩,⟨(R (R Z1330 u10 10) u25 25),Z5662,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,Z6738,Z2083,Z2083⟩,⟨(R u118 Z2882 118),Z7473,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4877,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1573 32),Z5849,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z6933,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3087,(R (R Z7670 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z765,Z5192,Z765,Z765⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6134,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3322⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3656,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1133,Z5507,Z1133,Z1133⟩,⟨(R u118 Z1962 118),(R (R Z6490 u21 21) u85 85),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2670,(R Z7374 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨(R u89 Z1390 89),Z5713,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2144,Z6786,Z2144,Z2144⟩,⟨(R Z2967 u50 50),(R (R Z7510 u21 21) u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z591 u10 10),Z4932,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1608 96),Z5918,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2295,Z6968,Z2295,Z2295⟩,⟨Z3130,Z7802,Z3130,Z3130⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5257,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1818,(R Z6254 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3375⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,⟨(R (R Z1196 u85 85) u119 119),Z5558,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u55 Z1997 55),Z6600,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7409,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z353,Z4620,Z353,Z353⟩,⟨(R u96 Z1445 96),Z5764,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2179,(R (R Z6826 u21 21) u85 85),Z2179,Z2179⟩,⟨Z3000,(R (R Z7575 u21 21) u85 85),Z3000,Z3000⟩⟩,⟨⟨Z652,Z5056,Z652,Z652⟩,⟨(R u96 Z1652 96),Z5992,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2334,Z7002,Z2334,Z2334⟩,(R Z3157 u121 121)⟩,⟨⟨Z941,Z5303,Z941,Z941⟩,⟨Z1851,Z6316,Z1851,Z1851⟩,⟨(R u112 Z2480 112),Z7151,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3437⟩⟩,⟨⟨⟨Z262,Z3774,Z262,Z262⟩,⟨(R u96 Z1232 96),Z5580,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6710,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2785 118),(R (R Z7432 u21 21) u85 85),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z404,Z4789,Z404,Z404⟩,⟨(R u32 Z1522 32),Z5815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2214,Z6867,Z2214,Z2214⟩,⟨(R Z3046 u121 121),(R (R Z7646 u21 21) u85 85),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z5106,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6073,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2359 48),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z988 u81 81),Z5359,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1870,(R (R Z6402 u21 21) u85 85),Z1870,Z1870⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7306 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,Z5370,Z993,Z993⟩,⟨(R (R Z1894 u5 5) u33 33),Z6418,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7312 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3800,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5585,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2797 55),Z7451,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u74 Z496 74),Z4818,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1535 32),Z5828,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,(R Z6917 u75 75),Z2227,Z2227⟩,⟨Z3052,(R (R Z7653 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z714 74),Z5160,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1756,Z6089,Z1756,Z1756⟩,⟨(R u48 Z2364 48),(R Z7065 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,Z5413,Z1034,Z1034⟩,⟨(R Z1948 u54 54),(R (R Z6467 u21 21) u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2648,(R (R (R Z7337 u21 21) u75 75) u85 85),Z2648,Z2648⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u89 Z1338 89),Z5679,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2093 9),(R Z6766 u75 75),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2901 49),Z7488,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u9 Z515 9),Z4902,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1578 32),Z5861,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),Z6943,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3103,(R (R Z7677 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z777,Z5217,Z777,Z777⟩,⟨Z1799,Z6158,Z1799,Z1799⟩,⟨(R u48 Z2408 48),Z7097,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3333⟩⟩,⟨⟨⟨Z173,Z3668,Z173,Z173⟩,⟨(R u118 Z1140 118),Z5526,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1972,Z6544,Z1972,Z1972⟩,⟨Z2675,(R Z7395 u75 75),Z2675,Z2675⟩⟩,⟨⟨Z336,Z3876,Z336,Z336⟩,⟨(R Z1411 u75 75),Z5730,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2164,(R (R Z6794 u21 21) u85 85),Z2164,Z2164⟩,⟨Z2985,Z7529,Z2985,Z2985⟩⟩,⟨⟨(R u9 Z619 9),Z4973,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1639 32),Z5955,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2314,(R (R Z6974 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3140,Z7832,Z3140,Z3140⟩⟩,⟨⟨Z920,Z5272,Z920,Z920⟩,⟨Z1827,(R Z6268 u75 75),Z1827,Z1827⟩,⟨(R u48 Z2465 48),Z7129,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3385⟩⟩,⟨⟨⟨Z192,Z3759,Z192,Z192⟩,⟨Z1201,Z5563,Z1201,Z1201⟩,⟨Z2016,Z6624,Z2016,Z2016⟩,⟨(R u118 Z2773 118),Z7416,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z378,Z4742,Z378,Z378⟩,⟨(R u96 Z1456 96),Z5775,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,Z6846,Z2193,Z2193⟩,⟨(R Z3020 u51 51),Z7595,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z660,Z5068,Z660,Z660⟩,⟨(R u96 Z1657 96),Z6006,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2340,Z7013,Z2340,Z2340⟩,(R Z3184 u54 54)⟩,⟨⟨Z968,Z5311,Z968,Z968⟩,⟨Z1857,Z6344,Z1857,Z1857⟩,⟨(R u112 Z2485 112),Z7171,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3564,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1015,Z5380,Z1015,Z1015⟩,⟨Z1900,Z6448,Z1900,Z1900⟩,⟨(R u113 Z2558 113),(R Z7318 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z3824,Z282,Z282⟩,⟨(R u89 Z1281 89),Z5624,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),Z6724,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7458,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u74 Z501 74),Z4848,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),Z5833,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2238 u75 75),(R Z6923 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3066,(R (R Z7659 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z738,Z5182,Z738,Z738⟩,⟨Z1762,(R Z6108 u75 75),Z1762,Z1762⟩,⟨(R u112 Z2378 112),Z7069,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5453,Z1039,Z1039⟩,⟨Z1954,(R (R Z6472 u21 21) u85 85),Z1954,Z1954⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7354 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3859,Z308,Z308⟩,⟨(R u89 Z1342 89),Z5692,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2104 u33 33),(R Z6771 u75 75),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2946,Z7500,Z2946,Z2946⟩⟩,⟨⟨Z522,Z4912,Z522,Z522⟩,⟨(R u96 Z1601 96),Z5867,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2275 112),Z6950,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3107,Z7738,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5231,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1809,(R Z6236 u75 75),Z1809,Z1809⟩,⟨(R u112 Z2430 112),Z7104,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3341⟩⟩,⟨⟨⟨Z177,Z3677,Z177,Z177⟩,⟨Z1154,Z5537,Z1154,Z1154⟩,⟨(R u55 Z1989 55),Z6568,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2679,(R (R Z7399 u21 21) u85 85),Z2679,Z2679⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R u32 Z1425 32),Z5745,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2169 74),Z6811,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2991,Z7545,Z2991,Z2991⟩⟩,⟨⟨Z628,Z5018,Z628,Z628⟩,⟨(R u96 Z1645 96),Z5972,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,(R (R Z6980 u21 21) u85 85),Z2326,Z2326⟩,Z3147⟩,⟨⟨Z927,Z5284,Z927,Z927⟩,⟨Z1839,(R Z6288 u75 75),Z1839,Z1839⟩,⟨(R u112 Z2473 112),Z7138,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),Z5569,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z6648,Z2025,Z2025⟩,⟨(R u118 Z2777 118),Z7422,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z383,Z4758,Z383,Z383⟩,⟨Z1482,Z5786,Z1482,Z1482⟩,⟨Z2202,Z6854,Z2202,Z2202⟩,⟨Z3031,Z7612,Z3031,Z3031⟩⟩,⟨⟨(R Z667 u73 73),Z5083,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6024,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2344,Z7019,Z2344,Z2344⟩,(R u118 Z3201 118)⟩,⟨⟨Z972,Z5334,Z972,Z972⟩,⟨Z1863,(R (R Z6354 u21 21) u85 85),Z1863,Z1863⟩,⟨(R u113 Z2506 113),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z5394,Z1019,Z1019⟩,⟨Z1919,(R (R Z6457 u21 21) u85 85),Z1919,Z1919⟩,⟨(R u113 Z2615 113),(R Z7323 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3829,Z286,Z286⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5649,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6733,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2866 u54 54),Z7468,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z505 74),Z4867,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1559 96),Z5837,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),(R Z6929 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3078,(R (R Z7665 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z747,Z5186,Z747,Z747⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6121 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2388 112),Z7076,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,⟨Z1112,Z5472,Z1112,Z1112⟩,⟨(R u118 Z1958 118),(R (R Z6486 u21 21) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2664,(R Z7361 u75 75),Z2664,Z2664⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3863,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5704,Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6781 u21 21) u85 85),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2959,(R (R Z7505 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z565,Z4928,Z565,Z565⟩,⟨(R u96 Z1605 96),Z5871,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2285 112),Z6962,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,Z7752,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5249,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1814,(R (R (R Z6246 u21 21) u75 75) u85 85),Z1814,Z1814⟩,⟨(R u112 Z2434 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3357⟩⟩,⟨⟨⟨Z184,Z3708,Z184,Z184⟩,⟨Z1180,Z5547,Z1180,Z1180⟩,⟨(R u55 Z1994 55),Z6580,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7404,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z350,Z4392,Z350,Z350⟩,⟨(R u32 Z1432 32),Z5749,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,(R (R Z6821 u21 21) u85 85),Z2176,Z2176⟩,⟨(R Z2996 u121 121),(R (R Z7570 u21 21) u85 85),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z5041,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),(R (R Z5981 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2331,Z6995,Z2331,Z2331⟩,(R Z3154 u121 121)⟩,⟨⟨(R Z933 u81 81),Z5291,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1847,(R (R Z6304 u21 21) u85 85),Z1847,Z1847⟩,⟨(R u112 Z2477 112),Z7146,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3433⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3769,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1219 32),Z5576,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2029 u119 119),Z6672,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u118 Z2782 118),(R (R Z7427 u21 21) u85 85),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z392,Z4774,Z392,Z392⟩,⟨(R u89 Z1505 89),Z5801,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2207,Z6862,Z2207,Z2207⟩,⟨Z3043,(R (R Z7643 u21 21) u85 85),Z3043,Z3043⟩⟩,⟨⟨Z680,Z5096,Z680,Z680⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6054 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2349 48),Z7036,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u55 Z3228 55)⟩,⟨⟨(R Z984 u81 81),Z5338,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1867,Z6396,Z1867,Z1867⟩,⟨(R u113 Z2513 113),(R Z7301 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3620,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1024,Z5405,Z1024,Z1024⟩,⟨Z1924,(R (R Z6462 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2628,(R (R (R Z7333 u21 21) u75 75) u85 85),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3847,Z292,Z292⟩,⟨(R Z1333 u10 10),Z5666,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z6740,Z2084,Z2084⟩,⟨Z2885,Z7477,Z2885,Z2885⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4882,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1574 32),Z5851,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3092,(R (R Z7671 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R Z771 u75 75),Z5203,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6136,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z7085,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3324⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3658,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u118 Z1134 118),Z5508,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),(R (R Z6492 u21 21) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2671,(R Z7375 u75 75),Z2671,Z2671⟩⟩,⟨⟨Z330,Z3869,Z330,Z330⟩,⟨Z1395,Z5720,Z1395,Z1395⟩,⟨Z2153,Z6787,Z2153,Z2153⟩,⟨(R Z2968 u50 50),(R (R Z7511 u21 21) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u74 Z605 74),Z4934,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1628 32),Z5922,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2308,Z6969,Z2308,Z2308⟩,⟨Z3131,Z7815,Z3131,Z3131⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5263,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1819,(R Z6256 u75 75),Z1819,Z1819⟩,⟨(R u48 Z2456 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3378⟩⟩,⟨⟨⟨Z188,Z3733,Z188,Z188⟩,⟨(R (R Z1197 u85 85) u119 119),Z5559,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2004,Z6604,Z2004,Z2004⟩,⟨(R u113 Z2724 113),Z7410,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z354,Z4684,Z354,Z354⟩,⟨(R u96 Z1446 96),Z5765,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),(R (R Z6827 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3005,(R (R Z7576 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z653,Z5058,Z653,Z653⟩,⟨(R u96 Z1653 96),Z5996,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2336,Z7003,Z2336,Z2336⟩,Z3158⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5304,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z6318,Z1852,Z1852⟩,⟨(R u112 Z2481 112),Z7152,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3451⟩⟩,⟨⟨⟨Z263,Z3793,Z263,Z263⟩,⟨(R u96 Z1235 96),Z5581,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z6712,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2786 118),(R (R Z7433 u21 21) u85 85),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z405,Z4802,Z405,Z405⟩,⟨(R u32 Z1523 32),Z5816,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2217,Z6868,Z2217,Z2217⟩,⟨(R Z3047 u121 121),(R (R Z7649 u21 21) u85 85),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u74 Z702 74),Z5137,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1749,Z6074,Z1749,Z1749⟩,⟨(R u48 Z2360 48),(R Z7058 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3259 u119 119)⟩,⟨⟨Z989,Z5360,Z989,Z989⟩,⟨Z1871,(R (R Z6404 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u113 Z2550 113),(R Z7307 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,Z5374,Z999,Z999⟩,⟨(R (R Z1896 u5 5) u33 33),Z6424,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7313 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z276,Z3820,Z276,Z276⟩,⟨(R u96 Z1244 96),Z5586,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z6721,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2802 55),Z7452,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨(R u74 Z497 74),Z4822,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1546 96),Z5830,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,(R Z6919 u75 75),Z2229,Z2229⟩,⟨Z3054,(R (R Z7654 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z716 74),Z5161,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1759,Z6092,Z1759,Z1759⟩,⟨(R u112 Z2375 112),(R Z7066 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z5414,Z1036,Z1036⟩,⟨(R Z1950 u54 54),(R (R Z6468 u21 21) u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7340 u21 21) u75 75) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z298,Z3855,Z298,Z298⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5681,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2096 9),(R (R (R Z6767 u21 21) u75 75) u85 85),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2904 49),(R (R Z7489 u21 21) u85 85),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z516 9),Z4903,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1580 32),Z5862,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2269 112),Z6944,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3104,(R (R Z7685 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5225,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1800,Z6160,Z1800,Z1800⟩,⟨(R u48 Z2410 48),Z7098,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3335⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,⟨(R u118 Z1141 118),Z5529,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1977,Z6548,Z1977,Z1977⟩,⟨Z2676,(R Z7396 u75 75),Z2676,Z2676⟩⟩,⟨⟨Z341,Z3877,Z341,Z341⟩,⟨(R u32 Z1414 32),Z5731,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2166 74),Z6797,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2986,Z7531,Z2986,Z2986⟩⟩,⟨⟨Z621,Z4978,Z621,Z621⟩,⟨(R u32 Z1642 32),Z5956,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2315,(R (R Z6975 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3141,Z7852,Z3141,Z3141⟩⟩,⟨⟨Z921,Z5274,Z921,Z921⟩,⟨Z1828,(R Z6270 u75 75),Z1828,Z1828⟩,⟨(R u48 Z2469 48),Z7134,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3388⟩⟩,⟨⟨⟨Z193,Z3760,Z193,Z193⟩,⟨(R u32 Z1203 32),Z5564,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z6628,Z2018,Z2018⟩,⟨(R u118 Z2774 118),Z7417,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z379,Z4751,Z379,Z379⟩,⟨(R u96 Z1457 96),Z5776,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2198,Z6849,Z2198,Z2198⟩,⟨(R Z3021 u51 51),Z7596,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z664,Z5070,Z664,Z664⟩,⟨(R u96 Z1658 96),Z6008,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2341,Z7014,Z2341,Z2341⟩,(R u118 Z3189 118)⟩,⟨⟨Z969,Z5312,Z969,Z969⟩,⟨Z1858,Z6348,Z1858,Z1858⟩,⟨(R u112 Z2487 112),Z7172,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z5381,Z1016,Z1016⟩,⟨Z1901,(R (R Z6453 u21 21) u85 85),Z1901,Z1901⟩,⟨(R u113 Z2603 113),(R Z7319 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3825,Z283,Z283⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5631,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2067 112),Z6728,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7459,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u74 Z502 74),Z4850,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1556 96),Z5834,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2239 u75 75),(R Z6924 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3067,(R (R Z7660 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨Z1763,Z6112,Z1763,Z1763⟩,⟨(R u112 Z2385 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3645,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1040,Z5455,Z1040,Z1040⟩,⟨Z1955,(R (R Z6481 u21 21) u85 85),Z1955,Z1955⟩,⟨Z2660,(R Z7356 u75 75),Z2660,Z2660⟩⟩,⟨⟨Z309,Z3860,Z309,Z309⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5697,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2110,(R Z6772 u75 75),Z2110,Z2110⟩,⟨Z2949,(R (R Z7502 u21 21) u85 85),Z2949,Z2949⟩⟩,⟨⟨(R u9 Z524 9),Z4916,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1602 96),Z5868,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2279 112),Z6953,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z7739,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5234,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1811,(R Z6238 u75 75),Z1811,Z1811⟩,⟨(R u112 Z2431 112),Z7105,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3351⟩⟩,⟨⟨⟨Z179,Z3703,Z179,Z179⟩,⟨(R u55 Z1155 55),Z5538,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1990,Z6570,Z1990,Z1990⟩,⟨Z2680,Z7401,Z2680,Z2680⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6816,Z2170,Z2170⟩,⟨(R Z2993 u121 121),Z7551,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 Z630 9),Z5020,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1646 96),Z5976,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2327,(R (R Z6981 u21 21) u85 85),Z2327,Z2327⟩,Z3151⟩,⟨⟨(R Z930 u81 81),Z5286,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1843,Z6294,Z1843,Z1843⟩,⟨(R u112 Z2474 112),Z7139,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5571,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2026 u119 119),Z6652,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2779 118),(R (R Z7424 u21 21) u85 85),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z385,Z4764,Z385,Z385⟩,⟨(R u89 Z1498 89),Z5787,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2203,Z6856,Z2203,Z2203⟩,⟨Z3032,Z7630,Z3032,Z3032⟩⟩,⟨⟨(R Z669 u73 73),Z5091,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6026,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2345,Z7020,Z2345,Z2345⟩,Z3207⟩,⟨⟨Z979,Z5335,Z979,Z979⟩,⟨Z1864,(R (R Z6356 u21 21) u85 85),Z1864,Z1864⟩,⟨(R u113 Z2507 113),(R Z7297 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3617,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1021,Z5396,Z1021,Z1021⟩,⟨Z1920,(R (R Z6458 u21 21) u85 85),Z1920,Z1920⟩,⟨(R u113 Z2616 113),(R Z7324 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z1307,Z5651,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z6735,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 Z2878 118),Z7471,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4870,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5842,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),(R Z6930 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3080,(R (R Z7666 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z748,Z5189,Z748,Z748⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6122 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2389 112),Z7079,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3318⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,⟨(R (R Z1119 u21 21) u54 54),Z5480,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1959,(R (R Z6488 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2668,(R Z7370 u75 75),Z2668,Z2668⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3866,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1380,Z5706,Z1380,Z1380⟩,⟨(R (R Z2135 u73 73) u121 121),Z6783,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2962,(R (R Z7506 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u10 10),Z4929,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1606 96),Z5872,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2286 112),Z6963,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3126,Z7770,Z3126,Z3126⟩⟩,⟨⟨Z883,Z5250,Z883,Z883⟩,⟨Z1815,(R (R (R Z6247 u21 21) u75 75) u85 85),Z1815,Z1815⟩,⟨(R u112 Z2435 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3359⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,⟨Z1191,Z5548,Z1191,Z1191⟩,⟨Z1995,Z6592,Z1995,Z1995⟩,⟨(R u49 Z2698 49),Z7405,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z351,Z4512,Z351,Z351⟩,⟨(R u96 Z1440 96),Z5751,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),(R (R Z6822 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2997 u121 121),(R (R Z7571 u21 21) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨(R u96 Z1650 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2332,Z6998,Z2332,Z2332⟩,Z3155⟩,⟨⟨(R Z934 u81 81),Z5293,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1848,Z6310,Z1848,Z1848⟩,⟨(R u112 Z2478 112),Z7149,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3434⟩⟩,⟨⟨⟨Z247,Z3771,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5577,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6704,Z2030,Z2030⟩,⟨(R u118 Z2783 118),(R (R Z7428 u21 21) u85 85),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z401,Z4775,Z401,Z401⟩,⟨(R u89 Z1511 89),Z5810,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2208,Z6863,Z2208,Z2208⟩,⟨Z3044,(R (R Z7644 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z694 u10 10),Z5099,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6062,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R Z7054 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u55 Z3229 55)⟩,⟨⟨(R Z985 u81 81),Z5339,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1868,Z6398,Z1868,Z1868⟩,⟨(R u113 Z2516 113),(R Z7304 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3632,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1025,Z5408,Z1025,Z1025⟩,⟨Z1931,(R (R Z6464 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2645,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2645,Z2645⟩⟩,⟨⟨Z293,Z3848,Z293,Z293⟩,⟨(R u89 Z1335 89),Z5668,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2086,Z6746,Z2086,Z2086⟩,⟨(R Z2891 u119 119),Z7478,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4888,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1575 32),Z5852,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z6937,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3099,(R (R Z7672 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R Z773 u75 75),Z5205,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1796,Z6138,Z1796,Z1796⟩,⟨(R u48 Z2405 48),Z7092,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3661,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u118 Z1137 118),Z5513,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1967 118),Z6536,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2672,(R Z7376 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨(R u89 Z1397 89),Z5724,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2158 u10 10),Z6790,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z2970 u50 50),Z7522,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u74 Z606 74),Z4935,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1633 32),Z5930,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2310,Z6970,Z2310,Z2310⟩,⟨Z3133,Z7817,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5267,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1820,(R Z6260 u75 75),Z1820,Z1820⟩,⟨(R u48 Z2457 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3380⟩⟩,⟨⟨⟨Z189,Z3741,Z189,Z189⟩,⟨(R (R Z1198 u85 85) u119 119),Z5560,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2007,Z6608,Z2007,Z2007⟩,⟨(R u118 Z2763 118),(R (R Z7411 u21 21) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z366,Z4720,Z366,Z366⟩,⟨(R u96 Z1450 96),Z5767,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),(R (R Z6828 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3006,(R (R Z7577 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z654,Z5060,Z654,Z654⟩,⟨(R u96 Z1654 96),Z5998,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2337,Z7006,Z2337,Z2337⟩,(R Z3179 u54 54)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5305,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z6320,Z1853,Z1853⟩,⟨(R u112 Z2482 112),Z7161,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3452⟩⟩,⟨⟨⟨Z267,Z3794,Z267,Z267⟩,⟨(R u96 Z1236 96),Z5582,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R Z6715 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 Z2789 55),Z7444,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4803,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1532 32),Z5824,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2218,Z6881,Z2218,Z2218⟩,⟨(R Z3048 u121 121),(R (R Z7650 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z704 74),Z5143,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1751,Z6075,Z1751,Z1751⟩,⟨(R u48 Z2361 48),(R Z7059 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3260⟩,⟨⟨Z990,Z5362,Z990,Z990⟩,⟨Z1873,Z6412,Z1873,Z1873⟩,⟨(R u113 Z2551 113),(R (R (R Z7308 u21 21) u75 75) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32551 ok32551)
