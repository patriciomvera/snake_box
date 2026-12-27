import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 909818391442309158) (lf 57349)) (node (lf 2751766533) (lf 9150404802561591132190) (lf 2751766533) (lf 2751766533)) (node (lf 1035945575462789254) (lf 88519813693448) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 860197) (lf 9002902895471056437256) (lf 860197) (lf 860197))) (node (node (lf 614411) (lf 3506545) (lf 9002956974950468698186) (lf 614411)) (node (lf 1417261) (lf 9372080988917983051816) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 891801246838079508) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 945832894541742092) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849072140) (lf 9150485859658302554128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 846777897163456660) (lf 9372080995515052818484) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232641470535) (lf 1157536168196784198) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554777) (lf 1107963581578412046) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963857191877623942) (lf 7600842270470639566876) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 4228341807) (lf 9298086866831360507980) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 5239505895649074839560) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 9224480003735157653524) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1071965570347876402) (lf 2483200005)) (node (lf 100617059377319) (lf 9371864810638310735902) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290627659) (lf 747686058225090572) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7047028777) (lf 9003083039456151584776) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787531) (lf 3219847) (lf 9224480033421971603530) (lf 112709673787531)) (node (lf 16040468655) (lf 8855419034664868462636) (lf 16040468655) (lf 16040468655)) (node (lf 7583965201) (lf 1125988427461771284) (lf 7583965201) (lf 7583965201)) (node (lf 8121131061) (lf 7305577264003856629774) (lf 8121131061) (lf 8121131061))) (node (node (lf 679955) (lf 6862891440528599253016) (lf 679955) (lf 679955)) (node (lf 1107989974287311014) (lf 9371873831031705026614) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577650887) (lf 1157540566511796298) (lf 16577650887) (lf 16577650887)) (node (lf 140204713140459) (lf 8781388850795878055956) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 2080612371) (lf 9150404801462079504412) (lf 2080612371) (lf 2080612371)) (node (lf 17114325167) (lf 9371927887421373104206) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 7305550239107557474312) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1071946878650040356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3293515) (lf 134148204068914) (lf 1630343)) (node (lf 57727112241161) (lf 7600842277067709333544) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1157562552583929868) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 9076464693983683182604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863553039) (lf 3539327) (lf 137447141638248) (lf 43433863553039)) (node (lf 3288670225) (lf 9150485876150976970798) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 1125990077601628196) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513849524) (lf 7305658328797149446158) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 83418980840614172431630340) (lf 8043618169236979400728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 8043699252721969889338) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 1157555960211685458) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 1107966880112853012) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 4093878293) (lf 7896134290838605381660) (lf 4093878293) (lf 4093878293)) (node (lf 1515697) (lf 9372026971011221946454) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 666607518889443336) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 9076707901557701165092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3408225) (lf 945864780378947654) (lf 110512261111943)) (node (lf 828759099802173576) (lf 9150422822457658785832) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61028197556239) (lf 141296774512654) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 8781397853597086302220) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113811198697607) (lf 8043555114444149587984) (lf 113811198697607) (lf 113811198697607)) (node (lf 1378131176279400466) (lf 9298276001523035996206) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 102762974726248130400632852) (lf 1157560355305472038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310323415) (lf 891790798793261070) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 954862087519273109) (lf 7895918118056491204636) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094074909) (lf 9372062984415078187066) (lf 4094074909) (lf 4094074909)) (node (lf 8255135819) (lf 141304022384744) (lf 8255135819) (lf 8255135819)) (node (lf 140204578889967) (lf 9076743921558627172372) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12819095695) (lf 7895963155152276619294) (lf 12819095695) (lf 12819095695)) (node (lf 12027664488512367419398) (lf 17247830049) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810649) (lf 7748380183268449107976) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 1125990074984267812) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 8781596026274342125606) (lf 155655)) (node (lf 98967590600869) (lf 7600896314765679738910) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101532535098593321030) (lf 1157555955245629448) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577847527) (lf 945830695786921992) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171595) (lf 3277175) (lf 1098989367538286666) (lf 1171595)) (node (lf 11879686309) (lf 9371729710346070769708) (lf 11879686309) (lf 11879686309)) (node (lf 8781587041621250719886) (lf 945844442366623764) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140753663295664) (lf 1098955282677825548) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 97316511015053) (lf 7896134284241535614992) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098981675319459988) (lf 9297996782744185028662) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104422856315822150) (lf 141300532576326) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302812229816) (lf 1107963581578444814) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419810438) (lf 9371729701549977747484) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 4228309023) (lf 9372026965513663807564) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 7453115184498247565320) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 7748380198661611896868) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 111057922768946) (lf 4764803079)) (node (lf 127004935774343) (lf 9371873817837565493278) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486237360290619402) (lf 1157536164304470028) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66527500509225) (lf 639588116256112652) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 3342715) (lf 1108000964973756498) (lf 95118293082253)) (node (lf 12819226767) (lf 9372080991117006307372) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 909817295487451172) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 9224038647673139658766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1728659) (lf 8043483061248158040088) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 9298122883533751631926) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 141300801044554) (lf 8120901719) (lf 8120901719)) (node (lf 140204578791643) (lf 747678905359712276) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 6107389981) (lf 7822257242551085383708) (lf 6107389981) (lf 6107389981)) (node (lf 1056831) (lf 9298276019115222040654) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 639585921125171208) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 7748524313849688014884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 134148204101682) (lf 13745036271621)) (node (lf 89464347826477860678565896) (lf 9371729708147047514152) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912724082829) (lf 747686058359308302) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7453223273088327909388) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 6641530507245635469328) (lf 1108019656671527016) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 8043708253324154880046) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 1157533967026012198) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511223) (lf 8781397854696597929998) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117108257235091) (lf 9372026936926361485336) (lf 117108257235091) (lf 117108257235091)) (node (lf 8254890043) (lf 8043735281518988918842) (lf 8254890043) (lf 8254890043)) (node (lf 14564270233) (lf 1157560358258262098) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 9076689878363098628116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 8043735265026314502172) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105521) (lf 9150666044325327929434) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 6125057697579801018376) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 8781596025174830497828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 1071965570348154950) (lf 110512261243017)) (node (lf 15772016813) (lf 9371846801737359360040) (lf 15772016813) (lf 15772016813)) (node (lf 114912858300615) (lf 1157559254183215118) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143362735) (lf 76973062111244) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842263877932630150) (lf 7895990169053459496976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 8855256909476329340980) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443416787) (lf 141300800766002) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957968363734) (lf 909805197034340366) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10671562887) (lf 9297870667660967264284) (lf 10671562887) (lf 10671562887)) (node (lf 8389107741) (lf 9150512912042392404040) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 135250735710316) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099733975230) (lf 1098959680724336660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 7379481342685233922078) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1157502079175065608) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 9076545756577952743432) (lf 1777873) (lf 1777873)) (node (lf 3309861) (lf 9224471005331995918372) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1125991174495862822) (lf 1204359)) (node (lf 1368103) (lf 8855274911780210950174) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1157560353292206088) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 1071931485487693832) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3408249) (lf 1098989367538319434) (lf 24740957921293)) (node (lf 12684992653) (lf 7600977387255553949740) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 88520619032596) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 1098955282677858316) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850316) (lf 9150566924451595370512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 9150485880549023481910) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631495) (lf 1157555959406379078) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 9076897040647423164430) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107194376) (lf 8043591149838238384156) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 8043744299713359953998) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 8781280757807751200776) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 9002758795676143108132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 1126010965704917042) (lf 9597689991)) (node (lf 1035927981531660455) (lf 9150566932148176764958) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314800843) (lf 141296640262156) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 6051198665889813790732) (lf 16846250187) (lf 16846250187))) (node (node (lf 918820095555379338) (lf 3506557) (lf 1108000964973789266) (lf 918820095555379338)) (node (lf 131404458746023) (lf 9150404811357684154414) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948553) (lf 90168611373092) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 7453223274187839537166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29138736029701) (lf 7895918115857467949080) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639157) (lf 9298140897932261146678) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 1157559258209747018) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134042) (lf 747678909252026388) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 6107389971) (lf 9150422815860589019164) (lf 6107389971) (lf 6107389971)) (node (lf 1564857) (lf 9150566961834990714964) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 9224011622776840503304) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 1108016358136594482) (lf 40133852274697)) (node (lf 97318121824393) (lf 7896026211044618059816) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432077) (lf 1157533965415399438) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 8781388846397831544844) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96216999387271) (lf 8043483056850111528976) (lf 1126030756914511980) (lf 96216999387271)) (node (lf 11879686289) (lf 9371873826633658515502) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639890) (lf 91270270484518) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684415537855774774) (lf 78072305303566) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 99516339658901) (lf 6420178592157042720796) (lf 99516339658901) (lf 99516339658901)) (node (lf 16845873339) (lf 9371909862027747311674) (lf 16845873339) (lf 16845873339)) (node (lf 6241869899) (lf 141303216980072) (lf 6241869899) (lf 6241869899)) (node (lf 1153060609606779068) (lf 909808495837659156) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 990895282853224596) (lf 9150566931048665137180) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 14228750536) (lf 9372081016405773746266) (lf 14228750536) (lf 14228750536)) (node (lf 1056857) (lf 7748371176069194350600) (lf 1056857) (lf 1056857)) (node (lf 3162395) (lf 90167202086948) (lf 3162395) (lf 3162395)))) (node (node (node (lf 900812294652502150) (lf 3260783) (lf 1071965570348187718) (lf 900812294652502150)) (node (lf 12550791307) (lf 9150512894450206359592) (lf 12550791307) (lf 12550791307)) (node (lf 114912858267791) (lf 738671705165406228) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 891789699013197836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 7600869285471334072336) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 9297996781644673400884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368533) (lf 17247830066) (lf 14564368533) (lf 14564368533)) (node (lf 9372063017957162926262) (lf 945833994053369870) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429659271) (lf 7379454319987958022172) (lf 14429659271) (lf 14429659271)) (node (lf 16980091067) (lf 8855419050058031251528) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1157559260625666158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 1098959680724369428) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 8855220868584682405918) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 738678858701897736) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 74773770420232) (lf 1712289) (lf 1712289)) (node (lf 3309863) (lf 91266444836902) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1125991174495895590) (lf 1409359877)) (node (lf 1324087980348211239) (lf 7600959365160463040542) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399305) (lf 725160913262510092) (lf 14027399305) (lf 14027399305)) (node (lf 7584161865) (lf 1071931485487726600) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 9076870052035007725642) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 8043708252224643252268) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1098966829697499156) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 9076870017950147264524) (lf 2007157) (lf 2007157))) (node (node (lf 172051) (lf 9298275985030361579536) (lf 172051) (lf 172051)) (node (lf 12819292327) (lf 7896134305132256542774) (lf 12819292327) (lf 12819292327)) (node (lf 14430134471) (lf 1157560357452955718) (lf 14430134471) (lf 14430134471)) (node (lf 1702429936701104218) (lf 7453223277486374420500) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12416393353) (lf 7822239228152575868956) (lf 12416393353) (lf 12416393353)) (node (lf 12819292335) (lf 9371909873022863589454) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 5460875831733246869512) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 909817289648783396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171591) (lf 3162443) (lf 1098993765584617522) (lf 1171591)) (node (lf 1384489) (lf 9372062969021915398174) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 1157555955514064908) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584194637) (lf 7748299120674179547148) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3408255) (lf 9224471030620763357266) (lf 1171471)) (node (lf 3288719405) (lf 9371783754641110941742) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 1098968479837356068) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 8781388847497343172622) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 7600842268271616311320) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9372062982216054931510) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 115459526295634) (lf 14564384981) (lf 14564384981)) (node (lf 9298289549712696230074) (lf 81370840186900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10404369013426366857226) (lf 9371846795140289593372) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 1548473) (lf 9372081013107238862932) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 7305577260705321746440) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 909817291662245924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 909835983359918150) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 9371765736944066543656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806795) (lf 1157540562485264398) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735783) (lf 7305658327697637818380) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911371) (lf 7526983229984559317008) (lf 9224480056511715786868) (lf 96217938911371)) (node (lf 16174686353) (lf 9371927869829187059758) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 1071947981584711718) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775440055) (lf 1107963581577969678) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 810733705035423890) (lf 7379409283991684235292) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094124077) (lf 9371927876426256826426) (lf 4094124077) (lf 4094124077)) (node (lf 8255168603) (lf 135250735710312) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634747966) (lf 945837292588253204) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4228112399) (lf 9298275991627431346204) (lf 4228112399) (lf 4228112399)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 9002749773083725561864) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 1125990074984235044) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3408241) (lf 9224471024023693590598) (lf 106507)) (node (lf 128655344124076) (lf 9298239969427482083368) (lf 128655344124076) (lf 128655344124076)) (node (lf 131406606491851) (lf 747686058761961492) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 909804097522712588) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 9371765723749927010320) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 9298122882434240004148) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 141303619682354) (lf 16443416725) (lf 16443416725)) (node (lf 113643749955258445950943288) (lf 9224317870850037137422) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905043) (lf 8043555121041219354652) (lf 14429905043) (lf 14429905043)) (node (lf 12684992669) (lf 9372062992111659581512) (lf 12684992669) (lf 12684992669)) (node (lf 1126020867820241098) (lf 1108019659557224564) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105599) (lf 9076870022348193775636) (lf 2105599) (lf 2105599))) (node (node (lf 1319057) (lf 8043591150937750011934) (lf 1319057) (lf 1319057)) (node (lf 127008023044231) (lf 891801246032773128) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 1107960283043086344) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 891803992932794406) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 8781559997477323096102) (lf 90117)) (node (lf 3557072901) (lf 9371765731446508404766) (lf 3557072901) (lf 3557072901)) (node (lf 1035945575865442438) (lf 141296371826696) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 958573) (lf 909801898499457032) (lf 958573) (lf 958573))) (node (node (lf 9597722763) (lf 3539313) (lf 9224317903835385970762) (lf 9597722763)) (node (lf 59926403915789) (lf 7600842279266732589100) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 1157533965818052628) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541456) (lf 945832894810177548) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 82209907429036952849072136) (lf 7600977371862391160848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 7896044233139708969014) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65427317907539) (lf 945864784204152902) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775554745) (lf 1125977980356329486) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870386419859602) (lf 7822203199355556839452) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 4228341791) (lf 9371900864724097204300) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 5460866824533992112136) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 747687701452734500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1098987168514752562) (lf 1105927)) (node (lf 96218610196615) (lf 7896134291938117009438) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500821782538) (lf 141296639819788) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528037642313) (lf 9076870015751124008968) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293049483) (lf 3244411) (lf 115455969525842) (lf 95118293049483)) (node (lf 12819226791) (lf 9298140892434703007788) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 1157562553120800788) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 7453151216593801478158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 7600761203478323494936) (lf 5570453523) (lf 5570453523)) (node (lf 3825655833) (lf 9371900852629469298742) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 111061479784522) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140411) (lf 9002749779680795328532) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 2080612363) (lf 9371765730346996776988) (lf 2080612363) (lf 2080612363)) (node (lf 17114325151) (lf 9150666037728258162766) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 7453124191697502322696) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 1098968476816916516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 135247849914418) (lf 13356032135)) (node (lf 57727112224777) (lf 7895990182247599030312) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458444) (lf 725160913396727822) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389501005) (lf 6125057699778824273932) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789794823) (lf 5756068777307456864272) (lf 1099009158747635816) (lf 43432789794823)) (node (lf 7583703081) (lf 7600977388355065577518) (lf 7583703081) (lf 7583703081)) (node (lf 118211795902611) (lf 1157562554194542628) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982617780) (lf 7453232281387094294542) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 83418980840616371454885892) (lf 9371864807339775852568) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 8043708259921224646714) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1098993768604794962) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 891794097059708948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241361941) (lf 8043708243428550230044) (lf 6241361941) (lf 6241361941)) (node (lf 1515681) (lf 9298276023513268551766) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 8781316786604770230280) (lf 14967038111) (lf 14967038111)) (node (lf 3293461) (lf 9224281854147646013476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 945864780647383110) (lf 92919001391241)) (node (lf 828759099802157192) (lf 7600959370658021179432) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61029271330887) (lf 1071945231530573838) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773485231) (lf 909804095509250060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198828687) (lf 7379481334988652527632) (lf 113811198828687) (lf 113811198828687)) (node (lf 1378133375302656018) (lf 9372062977818008420398) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 12544308438262711230484) (lf 1125991177113255974) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310323383) (lf 9002902898769591320590) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671562899) (lf 8043492070646436053020) (lf 10671562899) (lf 10671562899)) (node (lf 8389107765) (lf 9372080998813587701818) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 141303216980076) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889951) (lf 9224317874148572020756) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14966579343) (lf 8043537107742221467678) (lf 14966579343) (lf 14966579343)) (node (lf 1468216364308684806) (lf 17247862817) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1810641) (lf 747672311913824264) (lf 1810641) (lf 1810641)) (node (lf 3408159) (lf 9076870031144286797860) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3326259) (lf 91266713714726) (lf 155659)) (node (lf 11544101029) (lf 7822257243650597011486) (lf 11544101029) (lf 11544101029)) (node (lf 12101460473106039095304) (lf 1098966828892192776) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911047) (lf 9002956938666584981512) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3309943) (lf 1107996566927245386) (lf 13624270987)) (node (lf 11879686285) (lf 7896026213243641315372) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125297806) (lf 1157540562887917588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 1107962482066784268) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 8043708236831480463376) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 9371783759039157452854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 108862456561734) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 1125977980356362254) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1253401) (lf 6862999529118679597084) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 9298276018015710412876) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 7748263089678137262088) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 747687705076613156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 1071967769371164722) (lf 2617368583)) (node (lf 100617059360903) (lf 8043735266125826129950) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 945844441829752844) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 7453124193896525578252) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552868493) (lf 3391869) (lf 1126015363751673938) (lf 112711552868493)) (node (lf 16040583343) (lf 7600869301964008489006) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 945846087204503585) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 6125057700878335901710) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 9371648634557661675544) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 9371909859828724056118) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1071967772794011722) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 7305658332095684329492) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6107160595) (lf 7896044218846057807900) (lf 6107160595) (lf 6107160595)) (node (lf 466993) (lf 9372062995410194464846) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 8781289765007005958152) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 891802893152731172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293829) (lf 3162451) (lf 135247849947186) (lf 22541129293829)) (node (lf 97318121824421) (lf 7379508369780556333096) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738507) (lf 1157516373229092878) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574799) (lf 7748371178268217606156) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723237347941498886) (lf 6862891436130552741904) (lf 1126034055449444456) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 8855364992568851546158) (lf 11879702673) (lf 11879702673)) (node (lf 133605361344659) (lf 1157536166049300518) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440148023) (lf 9076545759876487626766) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339626131) (lf 9372080980121890029592) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341811) (lf 8043744288718243676218) (lf 4228341811) (lf 4228341811)) (node (lf 16711884953) (lf 1157562557281550418) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792886373586534460) (lf 9224263830953043476500) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 8855401011470265925660) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105505) (lf 9298239996915272777818) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 738665109035188232) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9002956954059747770404) (lf 3473689) (lf 3473689)))) (node (node (node (lf 756688309946753158) (lf 3539297) (lf 1098987168515031110) (lf 756688309946753158)) (node (lf 12550774923) (lf 9371864816135868874792) (lf 12550774923) (lf 12550774923)) (node (lf 131405666967755) (lf 1107974028549603342) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 1071933684510507020) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600842271574581174410) (lf 8043564121643404345360) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987412517) (lf 9297978767246163886132) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916693) (lf 141301337702450) (lf 14295916693) (lf 14295916693)) (node (lf 9372063017957968363702) (lf 909805197302775822) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282224793) (lf 9371657643955939688476) (lf 12282224793) (lf 12282224793)) (node (lf 12685107381) (lf 9371873840927309676616) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356819) (lf 141303753916524) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099197104318) (lf 1107966880113295380) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270367) (lf 7600842271570151194654) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 725157614459142152) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 891787497708077064) (lf 2105561) (lf 2105561)) (node (lf 3211559) (lf 9224480012531250675748) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1071947978162143270) (lf 1204363)) (node (lf 30239724216359) (lf 9150422816960100646942) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 1157562552315494408) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 1098953083654569992) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 3424633) (lf 1107996566927278154) (lf 42333143965709)) (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965263) (lf 141297177165844) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 1107962482066817036) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252850312) (lf 9298140877041540218896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512784544570728486) (lf 9371846809433940754486) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804653068499) (lf 1098987171535028294) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 6125057704176870785044) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10268876937) (lf 8855247889082935050268) (lf 10268876937) (lf 10268876937)) (node (lf 12819325103) (lf 8855401038958056620110) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 9002641686692668473352) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3457353) (lf 115455700910130) (lf 1122439)) (node (lf 1035923583082487942) (lf 9298140884738121613342) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416439435) (lf 88520082161676) (lf 120410416439435) (lf 120410416439435)) (node (lf 2056427) (lf 6124985642184786214924) (lf 2056427) (lf 2056427))) (node (node (lf 918828891648401546) (lf 3539325) (lf 1126015363751706706) (lf 918828891648401546)) (node (lf 131403384938639) (lf 9371765740242601426990) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 141298250874916) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 7748371179367729233934) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801155093) (lf 8043492068447412797464) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 9371927874227233570870) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 1157560357721391178) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 8781397857995132813332) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6107389963) (lf 9297996768450533867548) (lf 6107389963) (lf 6107389963)) (node (lf 1564849) (lf 9298140914424935563348) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 6051198663690790535176) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 9076689887159191650340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 1126030756914511922) (lf 40134926016521)) (node (lf 101716168335497) (lf 8043600163634562908200) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832738445) (lf 909815644944941070) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367253582) (lf 9002749775282748817420) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 113809185431687) (lf 9371648630159615164432) (lf 1108019656671527020) (lf 113809185431687)) (node (lf 16174686381) (lf 8855401021365870575662) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970819895442) (lf 141298385092646) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672215) (lf 78072573739022) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117108525703317) (lf 6641539521041959993372) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845889723) (lf 8855419042361449857082) (lf 16845889723) (lf 16845889723)) (node (lf 8255152219) (lf 134151224066152) (lf 8255152219) (lf 8255152219)) (node (lf 1153060609204125884) (lf 8781559987581718446100) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 990895282853224588) (lf 9298140883638609985564) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1671368) (lf 9298276037806919712880) (lf 1671368) (lf 1671368)) (node (lf 729121) (lf 738665112659066888) (lf 729121) (lf 729121)) (node (lf 3195163) (lf 1071946878650482724) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 1098987168515063878) (lf 900812294652559497)) (node (lf 15772115119) (lf 8855401018067335692328) (lf 15772115119) (lf 15772115119)) (node (lf 122609439695047) (lf 738678859507204116) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762365821102) (lf 891789699281633292) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9346855575561) (lf 8043591143241168617488) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 9371864822732938641460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 10805411890) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372058511608756486326) (lf 945833994321805326) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429905049) (lf 8043537106642709839900) (lf 14429905049) (lf 14429905049)) (node (lf 12685058221) (lf 9150566955237920948296) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867210) (lf 1157560360137310318) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056893) (lf 1107966880113328148) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 9371729702649489375262) (lf 1319071) (lf 1319071)) (node (lf 127007083520135) (lf 747686057956655112) (lf 127007083520135) (lf 127007083520135)) (node (lf 9445732885817342951584) (lf 74774038855688) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326247) (lf 91266713272358) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 909835981346619442) (lf 2483101701)) (node (lf 1324083581899038726) (lf 9150485867354883948574) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14564270217) (lf 1157506477490077708) (lf 14564270217) (lf 14564270217)) (node (lf 7584161833) (lf 1098953083654602760) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 9224444004624952574026) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 8855364991469339918380) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 1157559254585868308) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 9224443970540092112908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 9372080975723843518480) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 8043708257722201391158) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650899) (lf 1126008769299300422) (lf 16577650899) (lf 16577650899)) (node (lf 1702429936701104186) (lf 7748371182666264117268) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 119307280490633) (lf 7896026204447548293148) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 8855419053356566134862) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 6051171642093026263048) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 945846087204618276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 1126015363751493682) (lf 11208351879)) (node (lf 26940786663461) (lf 9372080983420424912926) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995018) (lf 1098966829160628236) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7584194605) (lf 666609717644263436) (lf 7584194605) (lf 7584194605))) (node (node (lf 17043571204103) (lf 3441023) (lf 130849266565224) (lf 17043571204103)) (node (lf 3288719377) (lf 7600959373956556062766) (lf 3288719377) (lf 3288719377)) (node (lf 1522263958689046546) (lf 1157559255659610148) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1135043461982863572) (lf 9002749776382260445198) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46732801122309) (lf 8043591147639215128600) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416622745) (lf 9372080996614564446262) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 141301337882706) (lf 14564384969) (lf 14564384969)) (node (lf 9372076526007534436538) (lf 81371108622356) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10404369013426501074954) (lf 7600977378459460927516) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 1548465) (lf 9298140915524447191126) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 7453151213295266594824) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 909817291930681380) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 909835983628353606) (lf 79791760605864921497911300)) (node (lf 828759099802173604) (lf 7379535391378320605224) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 61028197556295) (lf 88520216346638) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 7748380185467472363532) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955787) (lf 7895918111459421437968) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 9150666020136072118318) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 1157555957258895398) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775308983) (lf 7453376396575170412558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 954848893111279762) (lf 7526983236581629083676) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094124061) (lf 9150666026733141884986) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 135248588226664) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 945837292856688660) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6375596047) (lf 9372062967922403770396) (lf 6375596047) (lf 6375596047)) (node (lf 47834058006599) (lf 88520216551438) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 9076536749378697986056) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 1071946878650515492) (lf 3326235) (lf 3326235)))) (node (node (node (lf 5033271307) (lf 3441009) (lf 945866979402203210) (lf 5033271307)) (node (lf 128654538801290) (lf 9372026945722454507560) (lf 128654538801290) (lf 128654538801290)) (node (lf 122609439694991) (lf 1157516373631746068) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695761) (lf 909804097791148044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 7600896307069098344464) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 9150566944242804670516) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 141303753916466) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 113643749955258445950812216) (lf 78072574181390) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905055) (lf 9371720694350722990108) (lf 14429905055) (lf 14429905055)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868874) (lf 1157560360539963508) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105597) (lf 9224443974938138624020) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 909815644542287880) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16242262246) (lf 1125974681821003784) (lf 16242262246) (lf 16242262246)) (node (lf 3522857) (lf 8781541983078813581350) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 945847188192903206) (lf 155653)) (node (lf 10773132750418941878276) (lf 7379535385880762466334) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1646665) (lf 141296371859464) (lf 1646665) (lf 1646665)) (node (lf 892965) (lf 909801898767892488) (lf 892965) (lf 892965))) (node (node (lf 1155211) (lf 3211639) (lf 111057923014730) (lf 1155211)) (node (lf 11068316686594672459788) (lf 8855220876281263800364) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781650092566125297862) (lf 909815645347594260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541424) (lf 76973062553612) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 82209907429036952849055752) (lf 8043699229632225706000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925844) (lf 8043618185729653817398) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65426781003847) (lf 1157540566243360838) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 1071934784022609934) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 963870386017157254) (lf 8043564128240474112028) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 8523341883) (lf 8855419052257054507084) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 6051162634893771505672) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 945866977925742642) (lf 1006706695)) (node (lf 127005338443943) (lf 8043708244528061857822) (lf 127005338443943) (lf 127005338443943)) (node (lf 1486230763086635018) (lf 891801246301208588) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 66528037642281) (lf 9224470989938833129480) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093899) (lf 3277179) (lf 1071972167417921618) (lf 112710479093899)) (node (lf 11745419407) (lf 9372026947921477763116) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 1157516374705487908) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 666610817155891214) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220755) (lf 7822122132363240767512) (lf 1220755) (lf 1220755)) (node (lf 8120639543) (lf 8855401025763917086774) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 141300801011786) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857179) (lf 9076536755975767752724) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 3959676957) (lf 7379535384781250838556) (lf 3959676957) (lf 3959676957)) (node (lf 516153) (lf 9298239990318203011150) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 7748272096877392019464) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 1107975676205875236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3391821) (lf 137447141605426) (lf 1122313)) (node (lf 57727649128457) (lf 8855220874082240544808) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285802504204) (lf 1157506477624295438) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8389500973) (lf 738667308058443788) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 7895891089861657165840) (lf 1108016358136594536) (lf 43433863667727)) (node (lf 7583703057) (lf 8855355985369596788782) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 141298384650278) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 747675610448707598) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 7896134288639582126104) (lf 86321931657363) (lf 86321931657363)) (node (lf 1531963) (lf 9298086856935755857978) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1157559258746617938) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419804) (lf 891794097328144404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4093878285) (lf 8855364982673246896156) (lf 4093878285) (lf 4093878285)) (node (lf 2105529) (lf 9372062999808240975958) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 9002677715489687502856) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 945846088681275428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 9002956972751445442630) (lf 110511187435657)) (node (lf 12550791341) (lf 8855337967672552390696) (lf 12550791341) (lf 12550791341)) (node (lf 61028197523471) (lf 1157555955648282638) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452495) (lf 945832893065084940) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6420178585566483398790) (lf 7527055287578597376016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1378133375436873746) (lf 9372080992216517935150) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14564368595) (lf 1157562554328760358) (lf 14564368595) (lf 14564368595)) (node (lf 140204310192311) (lf 9224263827654508593166) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282175635) (lf 8855148809891132719132) (lf 12282175635) (lf 12282175635)) (node (lf 4094009373) (lf 9371864833728054919240) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 134151224066156) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824415) (lf 81371109064724) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592719) (lf 6862963501421172195358) (lf 122608365592719) (lf 122608365592719)) (node (lf 1468220762355195910) (lf 137449759055994) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105565) (lf 747672312182259720) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 9224443983734231646244) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1161938600137375748) (lf 3391797) (lf 1098969576328986662) (lf 1161938600137375748)) (node (lf 12080971941) (lf 7896044219945569435678) (lf 12080971941) (lf 12080971941)) (node (lf 99135754527527676485877768) (lf 1157559253780561928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 9224317867551502254088) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 3342711) (lf 1126010965705162826) (lf 1663115)) (node (lf 12684992677) (lf 9371765739143089799212) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125265038) (lf 88520618999828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 1125976880844701708) (lf 16846332147) (lf 16846332147))) (node (node (lf 6493974569610265067656) (lf 8855364976076177129488) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 8043681236124437119030) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 141300532609094) (lf 14564384979) (lf 14564384979)) (node (lf 1153058410180837560) (lf 9003083042754686468110) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10330573028833030774804) (lf 7379508363183486566428) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228243487) (lf 9372062994310682837068) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 630578721601978376) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 747687705345048612) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 1098989367538040882) (lf 4764852231)) (node (lf 127005875364007) (lf 8043744273325080887326) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455051) (lf 1157540562351046668) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 639588119879991308) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 3416479) (lf 1071972167417954386) (lf 112711552966797)) (node (lf 16040452239) (lf 8043591159733843034158) (lf 16040452239) (lf 16040452239)) (node (lf 16174948557) (lf 945846092506480676) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028083) (lf 738668407570071566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 6641539518842936737816) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 8855419040162426601526) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 1157555959674814538) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 7748380189865518874644) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 6107160587) (lf 8043618171436002656284) (lf 6107160587) (lf 6107160587)) (node (lf 96718788214909369626001440) (lf 9372081009808703979598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 9002650693891923230728) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 891802893421166628) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134925950981) (lf 3195219) (lf 137447141638194) (lf 40134925950981)) (node (lf 101716168335525) (lf 7822230227550390878248) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 141296774037518) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574767) (lf 738667311682322444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370723245044522893318) (lf 7600761199080276983824) (lf 1126035154961088616) (lf 81605370723245044522893318)) (node (lf 16174686383) (lf 9150512897748741242926) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954121427) (lf 945847192018108454) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69826975031351) (lf 909805195020877838) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670547) (lf 6198817663272125448220) (lf 117108525670547) (lf 117108525670547)) (node (lf 8254906427) (lf 9150548933142830039098) (lf 8254906427) (lf 8254906427)) (node (lf 1794139) (lf 17247862888) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 7748542319452104507412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 846764701413179532) (lf 9371909845535072895004) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 7305649318299359805448) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 9076743930354720194596) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900803498022609030) (lf 3211631) (lf 1107994367903989830) (lf 900803498022609030)) (node (lf 15772115117) (lf 7896134297435675148328) (lf 15772115117) (lf 15772115117)) (node (lf 114912858300559) (lf 1157560353694859278) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 1098955282677383180) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600842271574581174406) (lf 8855220860888101011472) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64324987412501) (lf 9371765743541136310324) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319253) (lf 10805379122) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372063017957968232630) (lf 8781559984283183562766) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429708441) (lf 6641584557038233780252) (lf 14429708441) (lf 14429708441)) (node (lf 12685107373) (lf 8855401035659521736776) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 137449758998636) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 1125981278891212820) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270365) (lf 7895990176750040891422) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 725160912994074632) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 909801896485994504) (lf 1777825) (lf 1777825)) (node (lf 3227943) (lf 891803990382493734) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 9799024774) (lf 3350935) (lf 1098969576329019430) (lf 9799024774)) (node (lf 30239321546759) (lf 9297996769550045495326) (lf 30239321546759) (lf 30239321546759)) (node (lf 13490512009) (lf 725157614727577612) (lf 13490512009) (lf 13490512009)) (node (lf 1108016365720617126) (lf 1107960283043528712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217707533) (lf 3449251) (lf 1126010965705195594) (lf 42334217707533)) (node (lf 103915460010125) (lf 9371864818334892130348) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 1071945231933227028) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 1125976880844734476) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252833928) (lf 9371927853336512643088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 7896125297933001785398) (lf 12416639143) (lf 12416639143)) (node (lf 14967038163) (lf 1157559257941311558) (lf 14967038163) (lf 14967038163)) (node (lf 68727731871803) (lf 738671706104954900) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12416393365) (lf 9371756723147742019612) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 9150548944137946316878) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 9076428662987640897544) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 9224119724561060380708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 115455969345586) (lf 11208302727)) (node (lf 1035927981128999046) (lf 9371927861033094037534) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1053962173398221003) (lf 141296640294924) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925323) (lf 666609714020384780) (lf 1925323) (lf 1925323))) (node (node (lf 918828892453707914) (lf 3359103) (lf 9003083080138081812562) (lf 918828892453707914)) (node (lf 131404458745999) (lf 8043618181331607306286) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948497) (lf 141298250907684) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 738668411193950222) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004465157) (lf 6641584554839210524696) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639129) (lf 9150666024534118629430) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1157562556744679498) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501002938) (lf 909808493555761172) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10404224882845128212490) (lf 9371783744745506291740) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 6124985639985762959368) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 9224263839749136498724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 1108019656671526962) (lf 40134926082057)) (node (lf 97318121808009) (lf 8855256902879259574312) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989769868) (lf 1157536164438687758) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648379043718479918) (lf 9076536751577721241612) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96217938927759) (lf 6862900443329807499280) (lf 1126034055449444460) (lf 96217938927759)) (node (lf 11879653521) (lf 9150548926545760272430) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954113170) (lf 91270270517286) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672183) (lf 1071934784022134798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117110136316053) (lf 6715326497336932417564) (lf 117110136316053) (lf 117110136316053)) (node (lf 137451705696443) (lf 9150566947541339553850) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087635) (lf 141303619682408) (lf 6376087635) (lf 6376087635)) (node (lf 2089087) (lf 9002920916466635718676) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615890572) (lf 9371927859933582409756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1736904) (lf 9372063014101892137072) (lf 1736904) (lf 1736904)) (node (lf 106390194915959185433296928) (lf 738665112927502344) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 1098968476817358884) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138699) (lf 3309935) (lf 1107994367904022598) (lf 1138699)) (node (lf 15772016779) (lf 9150548923247225389096) (lf 15772016779) (lf 15772016779)) (node (lf 131405532717255) (lf 738671711406555156) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762097385646) (lf 8781541968785162420236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 26939175854093) (lf 7379517363785671557136) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 7822347327737772490804) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 17247862834) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 8781596013080202592270) (lf 2039929) (lf 2039929))) (node (node (lf 12282224787) (lf 8855193845887406506012) (lf 12282224787) (lf 12282224787)) (node (lf 12685058205) (lf 9298239987019668127816) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051474) (lf 1126030759531855982) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056889) (lf 1125981278891245588) (lf 1056889) (lf 1056889))) (node (node (lf 1319069) (lf 6862999530218191224862) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 1157516372826439688) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 1071931485487251464) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 7453376409769309945894) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1409392645) (lf 3473729) (lf 108858631045170) (lf 1409392645)) (node (lf 1324087979945549830) (lf 7600977379558972555294) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 972891882211819656) (lf 738678858970333196) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121032777) (lf 1107960283043561480) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 9076897073632771997770) (lf 81000834017453136196747268)) (node (lf 11879702695) (lf 9371873825534146887724) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 1107974028952256532) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 9076897039547911536652) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 5829873772398985314328) (lf 5570207763) (lf 5570207763)) (node (lf 16577454263) (lf 8855364996966898057270) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068487) (lf 1157562556476244038) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702428837122097210) (lf 738671709728833556) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119309428007049) (lf 8043600157037493141532) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 9150566958536455831630) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 6124958618387998687240) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 90166933209124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 7248609330) (lf 13355835527)) (node (lf 22542605918217) (lf 6715398561528040243240) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 1157559254048997388) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930637) (lf 666609717912698892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603766799) (lf 3473791) (lf 134148204101736) (lf 25840603766799)) (node (lf 3288702993) (lf 7896107279136445759534) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157712302098) (lf 1107975679092113444) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135043461982863540) (lf 9076536752677232869390) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 83417800140907063963435012) (lf 7379517368183718068248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622837) (lf 8043681238323460374586) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 141301337915474) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 1071938082557018132) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 8043699236229295472668) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 9371927891819419615318) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 7748299118475156291592) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 8781559996377811468324) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 8781560015069509140550) (lf 110510650499207)) (node (lf 792726454291169416) (lf 8043618178033072422952) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 43435743043599) (lf 141296774479886) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 747674510937079820) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198697611) (lf 8043492064049366286352) (lf 113811198697611) (lf 113811198697611)) (node (lf 11289668611578937106450) (lf 9298239972726016966702) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 64327135158293) (lf 1098969579348983846) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 7748524301755060109326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954862087250813074) (lf 7600770212876601507868) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107771) (lf 9372026955618059157562) (lf 8389107771) (lf 8389107771)) (node (lf 6107586635) (lf 141303753916520) (lf 6107586635) (lf 6107586635)) (node (lf 115457138711704186097745982) (lf 8781596016378737475604) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6375858207) (lf 9372080982320913285148) (lf 6375858207) (lf 6375858207)) (node (lf 47834057990151) (lf 88520619204628) (lf 47834057990151) (lf 47834057990151)) (node (lf 2105567) (lf 9224110701968642834440) (lf 2105567) (lf 2105567)) (node (lf 3391773) (lf 1098968476817391652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 122891) (lf 3457393) (lf 945866979670638666) (lf 122891)) (node (lf 128655344107658) (lf 9298275998224501112872) (lf 128655344107658) (lf 128655344107658)) (node (lf 131405532717199) (lf 88520618557460) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 8781559983183671934988) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44533509398537) (lf 8043618164838932889616) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702859460773) (lf 9372026952319524274228) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 141304022384690) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 1071934784022577166) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905031) (lf 6641611578635998052380) (lf 14429905031) (lf 14429905031)) (node (lf 16980091037) (lf 8043708269816829296716) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1157562559563251828) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 9076897043945958047764) (lf 2105593) (lf 2105593))) (node (node (lf 29139809902597) (lf 7896026205547059920926) (lf 29139809902597) (lf 29139809902597)) (node (lf 963883583378350214) (lf 945844441561317384) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 893033) (lf 891787499989942280) (lf 893033) (lf 893033)) (node (lf 3391789) (lf 9224263840848648126502) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 945847188461338662) (lf 90119)) (node (lf 99517413531813) (lf 7527109338470707314718) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 1071945231127920648) (lf 57729259986953) (lf 57729259986953)) (node (lf 958501) (lf 945830695518486536) (lf 958501) (lf 958501))) (node (node (lf 13624254603) (lf 3252619) (lf 1071967769371410506) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 9297942734051098345516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8191291231262545068174) (lf 1157536164841340948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731607728) (lf 1071933684510949388) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 79724190736521) (lf 9371864802941729341456) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296204436) (lf 9150422830154240180278) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104422856315822162) (lf 108862456528966) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1153058410315284664) (lf 1098956382189486094) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870386419859590) (lf 8855220867485170778140) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 4228309039) (lf 9298140910026889052236) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 6124949611188743929864) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 7453232293481722200100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 111057654333490) (lf 2617319431)) (node (lf 127005875314855) (lf 8855364983772758523934) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486237360156401674) (lf 909815644810723340) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129453998121) (lf 6051171644292049518604) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835723) (lf 3309947) (lf 1098993765584797778) (lf 112711552835723)) (node (lf 16040452263) (lf 9298276000423524368428) (lf 16040452263) (lf 16040452263)) (node (lf 16174948559) (lf 891802896977936420) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 666610817424326670) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 9150548930943806783542) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 111061479817290) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857147) (lf 9224110708565712601108) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 6107160605) (lf 7600896313666168111132) (lf 6107160605) (lf 6107160605)) (node (lf 516145) (lf 9372026966613175435342) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 639585920856735752) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 7453376408669798318116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3490125) (lf 130849266565170) (lf 13745036271623)) (node (lf 89464347826477860678582280) (lf 9150368779262130241576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432139) (lf 738678859104550926) (lf 14027432139) (lf 14027432139)) (node (lf 68726792233005) (lf 7305649320498383061004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81604190059559036492267526) (lf 5829873768000938803216) (lf 1126030756914511976) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 7896134300734210031662) (lf 11879702701) (lf 11879702701)) (node (lf 120410819158163) (lf 891803996489564198) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511255) (lf 747675610717143054) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99516071190675) (lf 8043708241229526974488) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124083) (lf 9371873833230728282170) (lf 4094124083) (lf 4094124083)) (node (lf 16711885001) (lf 1108000967859552338) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 8781541973183208931348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 7896161312436369653788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9372081014206750490710) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 9076464691784659927048) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 945846088949710884) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 108858899759174) (lf 110512261177481)) (node (lf 11745468555) (lf 9150485872852442087464) (lf 11745468555) (lf 11745468555)) (node (lf 100949364644900102929432590) (lf 1098966829294845966) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 76972793675788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600770206283894702214) (lf 7600842263873569800208) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 141300532297778) (lf 14832804051) (lf 14832804051)) (node (lf 135805189939383) (lf 7748542316153569624078) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429659283) (lf 9150296715071022415900) (lf 14429659283) (lf 14429659283)) (node (lf 8389107757) (lf 8855365006862502707272) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 141303619682412) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204310388927) (lf 1071938082557460500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 999903581619609742) (lf 8043555122140730982430) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468220762757849094) (lf 725156514947497992) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1810593) (lf 8781397851398063046664) (lf 1810593) (lf 1810593)) (node (lf 3178789) (lf 9076897052742051069988) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1107976775717945382) (lf 1138823)) (node (lf 12081004709) (lf 8043618172535514284062) (lf 12081004709) (lf 12081004709)) (node (lf 12101532535098593320968) (lf 1107974028146950152) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16577781959) (lf 74774039298056) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3375481) (lf 1071967769371443274) (lf 1155085)) (node (lf 11611185293) (lf 8043618180232095678508) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092016033906830) (lf 141297177133076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1071933684510982156) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674566190327676371080) (lf 9371873810140984098832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 8855337975369133785142) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384967) (lf 1071965573770756166) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 9224443971639603740686) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 7822230220953321111580) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 9372081008709192351820) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 630578721870413832) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3408201) (lf 1107996566926999602) (lf 4765048839)) (node (lf 819750800968704134) (lf 8855419026968287068190) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129207314784459) (lf 88520082128908) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958123) (lf 639588120148426764) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523466) (lf 3441021) (lf 1098993765584830546) (lf 774704907479523466)) (node (lf 105015105872015) (lf 7896026214343152943150) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 1157540563961659428) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 7305649321597894688782) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190542357) (lf 6862900447727854010392) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 9150566945342316298294) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 1098989370558283850) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 747678908983590932) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 6107389983) (lf 8855274910680699322396) (lf 6107389983) (lf 6107389983)) (node (lf 1564861) (lf 9150548947436481200212) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 9076437670186895654920) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 8781541981979301953572) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 1099009158747635762) (lf 22541666230281)) (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 891801246435426318) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 738667311950757900) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87420906365067) (lf 7822122127965194256400) (lf 1099009158747635820) (lf 87420906365067)) (node (lf 11879686313) (lf 9298086850338686091310) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 1157540564095877158) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684412239320891446) (lf 945833992576712718) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117110136283283) (lf 6346391615862070296604) (lf 117110136283283) (lf 117110136283283)) (node (lf 8254873651) (lf 9298122885732774887482) (lf 8254873651) (lf 8254873651)) (node (lf 6241869907) (lf 130852689133672) (lf 6241869907) (lf 6241869907)) (node (lf 1153060609606975676) (lf 909808495569223700) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 990879889489035404) (lf 8855419025868775440412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295867593) (lf 9298276025712291807322) (lf 14295867593) (lf 14295867593)) (node (lf 761945) (lf 7453223270889304653832) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 9224317882944665042980) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294115631238) (lf 3244399) (lf 1126008766681907270) (lf 900812294115631238)) (node (lf 15772000395) (lf 8855364989270316662824) (lf 15772000395) (lf 15772000395)) (node (lf 131405666967751) (lf 1157562552718147598) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 1107962482066341900) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574514024582) (lf 9371729694952907980816) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64324987297813) (lf 8043618184630142189620) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449557) (lf 8657895474) (lf 16443449557) (lf 16443449557)) (node (lf 9150697582724241866934) (lf 9002920913168100835342) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282175623) (lf 6862945485923151052828) (lf 12282175623) (lf 12282175623)) (node (lf 12685107357) (lf 9371909869724328706120) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 141304022384748) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 1071938082557493268) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 8043564129339985739806) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 1157506477221642248) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 945830694041829384) (lf 2105553) (lf 2105553)) (node (lf 3260711) (lf 945847186716246054) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 1107976775717978150) (lf 872488965)) (node (lf 10846928735012546469894) (lf 9371783745845017919518) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119310502125705) (lf 1157503178955145228) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121098345) (lf 1125974681821446152) (lf 8121098345) (lf 8121098345))) (node (node (lf 42334217805837) (lf 3473785) (lf 9003083075740035301450) (lf 42334217805837)) (node (lf 846773498580074636) (lf 7896134299634698403884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 1157555956050935828) (lf 5436448841) (lf 5436448841)) (node (lf 1126035163149394130) (lf 9003083041655174840332) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1204243) (lf 9372026932528314974224) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9371864823832450269238) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1107994370789785670) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 7305649324896429572116) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14563877013) (lf 6863008536317934354460) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 9298122896727891165262) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 9224002615577585745928) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 891802890870865956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3539273) (lf 1071972167417741362) (lf 13355786375)) (node (lf 1035927981531652230) (lf 9372026940224896368670) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982156300426) (lf 1071945231396356108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8389533805) (lf 7453151215494289850380) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828892453732493) (lf 3383707) (lf 9076897078030818508882) (lf 918828892453732493)) (node (lf 8781505959783715618958) (lf 9297996778346138517550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1157555957124677668) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 738668411462385678) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190509573) (lf 7379454317788934766616) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622839) (lf 9372026953419035902006) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 115455700910113) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034554964132026) (lf 945837291111596052) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404368998033204068362) (lf 8043681221830785957916) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 2105535) (lf 9298276022413756923988) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 666607514997129224) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 7748542328248197529636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 1126034055449444402) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 9150404808059149271080) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 945844441963970574) (lf 1695823) (lf 1695823)) (node (lf 1648386740299874350) (lf 9224110704167666089996) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198713999) (lf 7379409277394614468624) (lf 1126035154961088620) (lf 113811198713999)) (node (lf 16174686377) (lf 9371909855430677545006) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 141298385125414) (lf 1744981) (lf 1744981)) (node (lf 136905775440087) (lf 1098956382189010958) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117110136348821) (lf 6862900449926877265948) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124085) (lf 9298140900131284402234) (lf 4094124085) (lf 4094124085)) (node (lf 6376087627) (lf 135247849914401) (lf 6376087627) (lf 6376087627)) (node (lf 69827243729007) (lf 9076707892761608142868) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1302559) (lf 9372026939125384740892) (lf 1302559) (lf 1302559)) (node (lf 1736908) (lf 9372081028500401651824) (lf 1736908) (lf 1736908)) (node (lf 1827037) (lf 8781388844198808289288) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 1107975676206317604) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006739467) (lf 3342703) (lf 1126008766681940038) (lf 1006739467)) (node (lf 102266259734666) (lf 9371909852132142661672) (lf 102266259734666) (lf 102266259734666)) (node (lf 113813078204559) (lf 1157515274120101908) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372022478413690945710) (lf 9002902897670079692812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 44531361898509) (lf 7896026197850478526480) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 8043708256622689763380) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 141303216980018) (lf 14832803989) (lf 14832803989)) (node (lf 66528440393833) (lf 9002956941965119864846) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429708435) (lf 9371702679952213475356) (lf 14429708435) (lf 14429708435)) (node (lf 16980091061) (lf 9372026963314640552008) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051466) (lf 1157562559160598638) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056881) (lf 9003083046053221351444) (lf 1056881) (lf 1056881))) (node (node (lf 1319065) (lf 7822230222052832739358) (lf 1319065) (lf 1319065)) (node (lf 127007486173319) (lf 141296371384328) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990887) (lf 1098953083654127624) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 891803992664358950) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 2483134469) (lf 3506497) (lf 108858899480626) (lf 2483134469)) (node (lf 1324087980348203014) (lf 8043699237328807100446) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1663051) (lf 1157515273583230988) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 1125974681821478920) (lf 8121032745) (lf 8121032745))) (node (node (lf 95117487743115) (lf 3195259) (lf 9224471026222716846154) (lf 95117487743115)) (node (lf 11879702671) (lf 9150548925446248644652) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 1157560354097512468) (lf 5436416017) (lf 5436416017)) (node (lf 8121131093) (lf 6051198666989325418510) (lf 8121131093) (lf 8121131093))) (node (node (lf 417811) (lf 6641530511643681980440) (lf 417811) (lf 417811)) (node (lf 16577388711) (lf 9150512902146787754038) (lf 16577388711) (lf 16577388711)) (node (lf 14967038151) (lf 945866983227408458) (lf 14967038151) (lf 14967038151)) (node (lf 1702429936633724986) (lf 738671709997269012) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969822190145161560200) (lf 8855256896282189807644) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 9298140911126400680014) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 639585917232857096) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 90167201644580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3260747) (lf 130849266532402) (lf 1368199)) (node (lf 57727112241189) (lf 7379481348182792060968) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1157560353560641548) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 8781316788803793485836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789811215) (lf 3506559) (lf 135247849947240) (lf 43432789811215)) (node (lf 7583703085) (lf 8855337970971087274030) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846519826) (lf 1157560355171254308) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1117027414004367540) (lf 9224110705267177717774) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 83418980732527781374738436) (lf 9371765728147973521432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416524441) (lf 8855337977568157040698) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 1071972170840522834) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 1098959680723894292) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946329101) (lf 9371864809538799108124) (lf 1946329101) (lf 1946329101)) (node (lf 2105533) (lf 9150666042126304673878) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 666607518621007880) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 9002920925262728740900) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92919001325703) (lf 3375457) (lf 9076707920249398837318) (lf 92919001325703)) (node (lf 828755251310133384) (lf 8855274917277769089064) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61029271330891) (lf 88520216379406) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507191861423) (lf 747674511205515276) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113810124955783) (lf 7895963147455695224848) (lf 113810124955783) (lf 113810124955783)) (node (lf 1378133375436881971) (lf 9372026949020989390894) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544200349672429731860) (lf 1157559255793827878) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805995245751) (lf 891790798524825614) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087519248530) (lf 7822131141761518780444) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074925) (lf 9298276008120105762874) (lf 4094074925) (lf 4094074925)) (node (lf 8255135827) (lf 137449758998632) (lf 8255135827) (lf 8255135827)) (node (lf 115457138711701987074490430) (lf 9002956945263654748180) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10551960982613844549646) (lf 7379454321087469649950) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1468220762757857351) (lf 141301337702433) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 747672308289945608) (lf 1826977) (lf 1826977)) (node (lf 3440925) (lf 1107975676206350372) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 8781596046065551425610) (lf 5033287691)) (node (lf 128655344124042) (lf 9372062974519473537064) (lf 128655344124042) (lf 128655344124042)) (node (lf 131406606491847) (lf 141297176690708) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 9076707888363561631756) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82208726765350394861289480) (lf 7600959357463881646096) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702322458773) (lf 9298276004821570879540) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 909835987185123398) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955257345633878072) (lf 1098956382189453326) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 819742003801768070) (lf 6862972507520915324956) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 4228341815) (lf 8855365009061525962828) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1157562559697469558) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 9224470996535902896148) (lf 2105585) (lf 2105585))) (node (node (lf 3557105701) (lf 8043600158137004769310) (lf 3557105701) (lf 3557105701)) (node (lf 1035941177416278150) (lf 1157540562082611208) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958569) (lf 891787500258377736) (lf 958569) (lf 958569)) (node (lf 3506477) (lf 909818391173873702) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p38633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc4c342198bee1dec3be86bd05ce1aec046811f04221dfc2f585dd078a0edc871880110061e0c3c387bf0fd622148ac83211a9244ac27e85231a761b4436783f507de456c10c86250c522c3a8adc6510c9a2c728acc5f70ef61df435e82e70d76135c3078d051a7600bc10f821d053208fc13d8caf051e0bfc616814b191544ae5758c590422185401e847708720f3c1fe4d158bee1df43bd83c5077e456425f84bd09fa135c35d915b05ca200c3c387eb15d631a48ae860f1a2a00bc01c821d047244ac00a915f841a0494182515d84221dfc3bc83c5076e0c846bd85051a2a355423b91510d8e185c59b515b8efa1de418683110dda35ea8acc5f70efa1dec3bc85eb0bca213442987870f26209440482e505c60c3418882e70d7a35ec30786ed1a2a355427e802f07ca10142038c0d22ab00cc8aa50f58efa1dec6a08d710d761af426b82e71231034606890f4a1db0c4428290fa975310745c5c03300292b860198260954f1a7434d891985c632ec25e46a590ba214a068c5e50bba15cc08f90ed0a9a0344404879310a612f426b877f0efa1dec3bc869f0d4a2f4c5ec864b17521a8621583d681a30edc1a2811f0bca17742b982110efe1df43bd877907920b8c8a086a70d422f4c5ec864d0c962b845d48265056e035c2158aa712322e2c04a8641186a034465a515790e621428aac3d5002a049427d5153a2221a348a751518efe1df43bc8b39166a192c58f514fa28e452e6b391498bfa35528a3c5ff0c06353289ec02f0439448e0928014a243180c6b551118c6617ea87dc4bf05ca32ee429885d10112bae015829b043d017e319869500be17ea4c9c8a1100513b66b9845b1a31017e31986950ade017c67a854d042213b44c9910b15d3180c67c497d898e0052276cce901021df43bd8c230882109c41c87830f7e180c67c86bb0d7a13b426b82e718fe0b7608c814b837e00740a1405f823e0b7417386330d2a15bc3bd87790e66448c2a69121029617942f7821112fa264c22a83bf0796074c02f4ae78fd61e1c40182e480bf0f241e281292292083402f914c85bb18cc34a856f0ef61de439991230a9a44840a585e50bde08444be899308aa0efc1e581d3078a0edc65d82dd060a43ec57383210dce04a42684ae78efe1dec5738ae90c7a2baa87dc30d0622444434a877d0ef2146c37642dd824e056c26882dd02e2005216ec3450bde1774044827104d6122c10582390a32146c89e831105ba200c3c387eb043a00bc87d4cbba2461534890814b042225f44c984c1098e451c8a58cbb2299451e10885e50bde11548a483bf0796074c1a2914f1976082c13291510046183c01e83f7227a0c448a3829b0c0631a28a8c02304221df43bc86150dda0c348a38039053617f462e514f84220f241e2820d00bf056402f8260a2930f241e283bf060a45248a683d300c209828a6c01504d6083a8a5c20b04d600528a4c3c5077e0c14106514785ba087c8a1d0eb100532ee17383450efa1de42ee83cb076e08e41038cbb04f6003c04481e72286183c376830d05ba200c3c387eb043a4516015802f18a1450e10883c5076e0c840c4513d8bca17bc22a8d3318da30fc230829b08822b0a65dc345053209c400a802304361fac3c3880305c5264e3be877b07920f141df83b7010a0a3c107820b04f60adc4c991150609264e2f785eb024e13ac00a83d500c200f420e497da216180c3028cba8fcf049c89e414b829634a21fcc801113a1f9a0a5c34504221dfc3bc85e507960f141df808107f210fc8a180d103a630d41eb84e909d6359c6498305037e0bb41078993132a0994326897c81a317941e583c9077e0edc042828f0166083c13d80b5056e03440e8814b0029450e65a910b0c0e359a885c77d0ef60f141df86bd09da0c021fcc77d0ef6109c41c883b107a1e0c3c3878b0fce20943c4880507f2047c8858d670d7a0b9c171510b8efa1dec17186a10d4e2e2a1fcd10b024e17bc2f28455010a13ac00a84d107aa008c27e83f9080a0f94686510b842217bc2f283cb07920efc1db81d108aa324c042811f228609ec05782b7020e3014013910aa2870a041478cb500420ba4102800d042a0b728a0c2eb05c544fe3e887a9913a1ea289ec4eb02bd44868908d6289db1df43bd84ed0d7544863be877b2241201e4398806a277109c89cc00d107a44de4438788a26b43ac10d51338d9a2b8a56ec6cb17552a1e3bf877b15ba2a1a898c85d108144be0408428a25b00f400a512b997608fc6aa512988b6449e21483e7224b43fc41d51238efa1dec88a51218c0644546b8511f8efa1de428b86e8a23b180c6b8511b8a32100a88cc77d0ef2445e28d86e895bb1dfc3bd86410c8e2b7288ac4e90d752a1e543863d1509444e6b591118c0635ea887cd67221b17fc6a6510b8032003287dd0fb1a29442601c8014a20f00840408283088206fc04e51058106440e0188014a203020c00a50ff9142209287ecd2d0aba350287dc6031a192aae3be877b15562b3434e8acea1f32e843268b9aa1ef146426a50f58c06358a879c6410c8e2f2a878c6031a5143be6a290ed8c0634f2875c8a10fd543a622d83e6a1cf1dfc3bc82a70cdd439609084bea1c7047c16e50e1805e087a86fc2ff051e31fc6118119003a01e400650dd893a0b0c313867ea1b70f241e2822104b5) (ReplayFast.packedGroup 6 0x462e3b086090de5462628b84d4a30f18ac2fd5185824e45fa3afc7710ebd460e3b9858f075a071c40c88ad0fb946063bb867f075a21f443f881ca2ff13ac269478f800a000c0dd87d70f1e20fc214517d909e228e44388a2a2f7021414780ae90b322dc42c4849916e21228bcc087089a02c28bbc2ff041d45d62f285dd025215d28b9c55f195d297e2f783cb079202ac0884a5b8efe1df45308a5b0c46297a88cc693223145c68a983e2a2df217441547978fe612fc3cb8854a2db020c884516b883a0f528b4c119003a459e4c3800d226f44dc3ea51658326056a8b1c015006209824c3c119130d45863018d54a2bb075c0dd50ef8efe1df48774793801a1e463c98790a2ab44941f151138f2e1fca68ac7f315cf0f9c10cc7971059017e02f862b0efe1df43bd87790bca177410c86910c121cc439991190cda19bc37486eb0a9a0d142b9845709fa0c34156847515ce047c17290fb100631646828787005632fe41283e695cf31346758ce7005625d23d8c8a10f61264e573821e8fa7146402081888433017c315877f0ef61de43e982190cda19cc2fb860b05321ccc1a290df005e1e2c1888d6b0bfa35723c5c21f0fd61e1c401811f05c908663e98211076e0f14190805f0c561dfc3bd877908ae345439b8731068a17dc34686950cde047c14c826504e20ab410c89931a9234646368d7b08ea01f4699855d085220f43c5880505c64504173820f197d264e18880df10061e1c3f5821f005631a43018c608433047c10c831101be264c8894219805e047c2f585e51af6357410c83e3080a101c8aa8c10843300bc412882b0f0e1e4c40187f12282086c10c8cbea2b7086c8a9c82b10ba1fc268ac4570fa608441db83c50642017c2a68d150ade11d4215811f21be00bc8a98d4922b61e1c4129150a2b7213425e915989ae0f5a8a9c02f0c561dfc3bd87790622444c3c3880305ca0d1439985f70cde0a6410f87f10f2620ac8a8c3e3225710141e95113805e1fac412821d07ce0f8c2828b351a75437e68685fd1a1134562a684570fa608441db83c50642017c315877b0ef217bc2f285dd0ae61a5439983450bf6182c24380891a2a3464680811f0102037c402878b107a10a268ac5e50bba15cc017854d1a2a34cc6ae808121be0f8c871c8250f0e20ec21450df880a101c608803112fa0f5268ac11f005e037c1888803100a1e1c3c587eb104a1f5410e83e707c613f459a8d25010204a401c81bb03ae062259ac77f0efa189c3148b348fa7017c315877b0ef217942ee8cfb0fa61a34398854d21c634542b98ce9010217ec3058ce719e200bc86f4d1588ae15342b7847d08ea345467550f5897e43c63c183e6a1c7017c315877b0ef21f4c34687310a9a1df435d8cfb0efe17ac2ee866d0ce6182c14c8ce719e200bc871856f19d6148c0908505097e21343c387eb104a086c1f290ef8c4e18a45df50e38bca17742748572a1bf339c67485ef0bba115c2438089085220ec3c3882507c6101c5fb80311a6304a400a4d15989a339c0158caf8a0a25d61f390e50f072094450884c81a3221c41e405f8ef61de4319805f0e6e1cc42fb868d0d221a548778121068a0344429879310121e0c3018d6b01be33d23c1ccf91af6037e18882e481a3034406f8cf9062235ea06fc78306224482068c34501a20edc10883c50642444c06f84bb229625d43c14a538aba33a24bac2e510061e1c442869f0d9d037e1df82110bca0f2c4ba808d087610f422681d301be1df43bc8b2f0d8e2cca06fc77f0efa0f241db84b901be1b1c59a89a10c9a069c5588a0101c60ada06fc7790bd617942ee83cb076e268c59181a709f6280c0f380df224525d63bf877b0ef225d48a886c716662cdc5908b3b0c9e2acc1328a8d0c7e1574694497589fa17bc2ee8485091600f4200841504220f141e4826112ea34c46aa8c0d0aba090452949758efa25d4597855d21e125d63bc86f70d8e34942ae8b3281a308441db83c506421df467b8d411ae235cc08f831105ca200c3c3888512ea13f42828d110082100c06890fd1aa21bdc59749759ae61b3c37b8d5081a317ac2ee83cb078a0edc27e85051a2211dc02081e70802061c0c48415024a067a02fc63301a2017c2fd868d0fa5200622683d680bf034402f87d38f0633e23e8c079037e007404e47838c0633d202fc5e50bba017c2b986330ef617dc068854d0efa1aec27c85f70ef61df435e82e70d76135c3bc8733077e02346758121068a0f1463f83010f060a6413d828f184601e40df801d0372050c3e887bf913a1efa3c1c5f70ef61df435d84d7024212f42fb877b0efa1af417386bb09ae212c3c187bf0fa600040118027005600bc0a0814317ee3134673818b037e1054036810718451f4e428878f0f1a21343c387eb0bee1dec3be86bd21be086c10cc239041503462f285dd00be15cc2a686330efa1dec3bc811f22a617dc3998345011a034487a8d151a8a1aec35e8219061a0c446a4860f0dda341469d84fd005e25d440087eb0fe21e1c3c987d310560f9c22b843909f211346458c2d00f2261e0df81b892eb0f141df82990536084c13d8c590072448c18089750cf234f24bac77f0bca0f2c1df82ff040e0a3c0e88c8b185a06fc4ba48018efe17941e583bf043608e411f8caf05fe0744645820b04ca0a3c69e8c2d0cf2)) (q (ReplayFast.packedGroup 6 0x30c40ea81bf13450fc606a83d481af2a3431f8d4c81ab2c8c1eb8ab3008a17bc2f5841d0ef21dfc59b877b16762c8c58b863d17c612642c58ab3008a1df459c876f07920f140208d4d0c4a296413182610c2608dc590808f140611141f888450f3221842ea80d5051e02ca06ac7790bde0f2c1e4811301ae035490c4b218ef22c8c58b8ab3008a17bc1e583c9022a30f447c4a0380821de43bf8b370ef62cec5918b170c7a2acc02285ef07960f24009808323ee044c6308a0311f202fc59083e903112c8e1e787790efe2cdc3be8b3916562964312832d156601143bd8b3b0ede17ac1e583c516461a6c29785870dfe22443cc8857246a18fc546922511f2013c49f819f0256138a91bc041002948d63bc877d16721dfc59b8b2b14b247ee3128d4c96572acc02287790efa1dec2f585e507960f241e283bf23f62cac6b38263079e2c8c36182ff1926067c49f812f24692cae3bc877d16721dec59d869b079e2c8a1f8cab3008a1de43be8b390bd60f2c1e285290a6e2cac49f83f1033e052400a52118ef61de459d858f0efe2cdc25082c503e21df459c876f07961bfc449879b0f6e218c08085d503b602e48fb8a02a3f71dec3bc8b3b079e2c8c3be8b390d361dfc59b8ab3008a18fc54685ef0bd60f241e2841d04c6098402182070c2608dc3618d550cf20a9c6b84ab38ef21df459c877f166e1dec59d83c9078a47ec3128a5915663014131863f0c7a2a3458b8207079e2bb4361869d18192ace3bc877f166e1df459c91fb0c4a29643bd8b3b246e01a4033893f11f207bc2508ab3162e162c31e8c3d011e04143da8799108a111261ec7790efe2cdc3bd8b3b0c7a17941e583bf186a024c9084ab38ef21dfc59b877d167247ec3128a5900ce23e4034893f247248dc2f283cb077e490c1e78c3d15662a34048921095671de43bf8b370efa2ce43128a590ef60f241df82971566081c3614c3d8ef61de459d877d16722c8c34d877f166e0f241df8c35187a18fc3618a8d040e0a5a921c7790efe2cdc250877d167214dc0f7808f2483041491fc7b70f3648ee3e4818ea46b07444d151fb9a9a47ec91a923aa3f71de43bf8b370ef62cec31e8b170c7e2a343be8b390bd60f2c1e483c5077e0cb419783292472296449f8aed040e47ec0cf8297007e049491ec0a7002948ee60187790efa2ce4591852f0ef62cec34d876f0dfe225c3ce87f911261e6c3db877f166e353431e8b170c7e2a341e483bf246e48c414b81fb1aaa0924361820714b148c604780ab11f207c49185239865a0cbc52c8069127d48de16182c514b2019c47c52358ef21dfc59b877b16760f3c919cb170c7a3532918c4a1020948be2b08d20a45b0b142508680a4570d8c3a5522986d2163c37f874b1122489e45688aaa44b17bc1e583c90156045288ac68f22292ace3bd877916761df459c8b230d361dfc59b86231626189452c80611565488e3d087cea44302b4585521f8efa1dec1e483c50bf61af4309820704b52cce6928d610ef217942ee85711a76156c599521d993e1bdc647521b8bf21df43bd82ff0d79486659085b3140519d62c781c68ce719d42fa8672a42f1de41df85e5079607544d18c3d037e326a90ac5eb07960f14019819ea427022400a4b0b8bca0f2c1df81d2956730f43bc85e507960efc5598b0b2423074c4d14b0b837e049464d4ab3987a1de42f785e507960f241df81d3134600540448c6923ee044450188f9034a024405e8b0b151a0994559520f877e0edc02f8354a41b01fc212520b9a3a116c6bb5209824643ea903c4bf240b003442888730f1922763bf877b0ef218ac33685f70e651fce30584028f4b22743d242198fe608641f252038082100a900c55b097947fe3bc85c50be547f61ca81e6a3f70b3c1038258a3f31dd429485a50ba947468e881c6a3af17743bc91d6a3ef0edc2ee81e6a3eb14e41ea48678baa219c27151f382ae07428f8c80d05e547be164822104c147b60fa81d0943328642b951eb8d1a17ea8f4c82507c9479e2a084faa3b312942dc91e523b217cc215854107ad307e3bf8c1e993332443018c988d131dfc34451e58b22164c1eb51e38856121a8f0c62f0cdd477e40c83aca3bb19e432a51d9894a47642f94a19899e134434a857693d3286406080bf13d1286650c80bd157547268e483aca3b71a2c37551d98826121a1f6c3ed0029475e243848d0c5a19ba376c6ed0bee1bc28eac7a110d5474e3cd8892a3a317543ee88ad10c1137e2be85a509bd473e2d083d6a39b113424351cb83ea168405681d289bf149425c85d509be219e4308847915a215a3cfc79f10ce17523ffc58b0c8e0a1c22287ff10d2211a8e4c817116b22dc45a51c7885615ca8e2cfcf0aba3f0a8e1c8ad101947061308043083946fe2a3870aa37b213c661c8870fa9307e2588688983b0b3c1b98207183e30741e64cc19982330c1e651bb840e098a3efc1c705e61f7c8dcc895101d46de34885faa36b0f3c0af51b3840e0dcc18151b18a8a46aa8d7c6130bf546b627c8302a35715241ea51a998f231ec1e651a785ea4696126820ca34710fc21351a19f7e180c7dd519f81a2213a8cec7d9233721744535199819a1ecc41351978c6a17ea8cac3692305464e317918c8f67221c3d951918c6a10f28c7c6310879463630485fa8f0f20943c3883b0849) (q (ReplayFast.packedGroup 6 0x19045544a038efe1de45014a598efe1df43bc8bd5129229ec5bb862900aa300a501c63d0c8e2a924dfc4f907ad250e1aa827e8ceb0c7c3764287878a0efc8d68300829b1e843de40a98cea02a43be8779171a1dfc5c4814d14d618946598287127e005401f8cd3047a00cc6014675824a19d2483c04f180519d63be8779171a1dfc5c4814d14d6189467880a919660f141df8c8f0602250a0a6c0a9050e0f243bc877d171a1dfc5c483c504c6241c5b2862319e20a1c05483c9078a098c12d8035077e24fc00a814d024a0c020a6c0a9077e0f241438297011e0f14131804514061df43bc8b8d0efe2e2412d8035120e2d943118d5517c232cc299893f002a1dec5c7876f15e61b0c1b1832905d21bfc6478891029a1e644df87dd0ce9250e1748af2920f0efc1e480a9052e24fc3bc808f008a1df45c6877f171217941e5806700d2241c058894303e20b1425081050a6e0cbc3db879b0f92064447cc12b03a10a1e05487790efa2e343bd8b8f0efe2e242f283cb07920f141df8a950c7e3534311862516ca29ac1318067120e23e44df81d302af021405940a98efa1de45c6877f171202a45358625151902a61e98157011e07ec3bc877b171e1dfc5c480a9008a019c48381f1058a128408287b50f321ff452c8af3040e2a5431f8367050d29663bc80a900d2250c03389070efa2e343bd8b8f0d3a2962054c1570ef21df45c6877b171e17941e583bf01521a7434d8af31706081c8f98a2095db00e40894a218bde0f2c1e480b7016a020c08940a982ae023c0fd877d0ef22e343bd8b8f0bde17ac1e583c9078a28844838113010602a44df80b50b1e0da41038af306521f7c095812d16411f7e0f687de81530f2c0ab87790ef62e3c3bf8b890bca0efc0548a950c7e359c576820e9443055c3bc877b171e1dfc5c485e507960efc0788a21040e2a5405b863f1ace2bb617f81d094431dfc3bc8b8909420b140f88157011e07ec3be8b8d0ef62e3c3b785eb07960f145798363065229644a1819f02560bcc40687990f6a206408083ad01721de41e591f703b2288252cc7790bca0f2c1df8aed025604b452c4aed8efa1de45c6853706521dec5c7836303e207ec179880d0f321f1c0c6415783f61df43bc8b8d0ef62e3c3bf8b890bde17ac2f283cb07920f141df8aed0c4618945b28a6b1656241c0ab81f11666081c579836317c607544df8c3d083a09840cf861312862cec0968c970cf2324a61ec329008a01a44a18537025a064417991c30f8d2f8e3be8779171a0ca43bd8b8f06c61dfc5c4862514d6188c5b2812b05e620343cc87c717c6011403489430a6e06425f1c5ef0bd60f241e2841d04c20f5c30984f91ace19e46b88b3b8c5e439a59cc5ef0bd60f241e2806123812cde02182609667055c3bc877d171a1dfc5c48aed0c462d943128a6b1656241c3bd8b8f0bca0f2c1df8a950c7e30d46b38091137e45dc0ea41578ef21df45c6877f17122bb43118b650c4a29ac59589070ef62e3c2f283cb077e1a7434d8af31706081c54a88f9137e055c0ea4b2b8bde0f2c1e4806702292c8e188805f1afd2c860cf8942962f335c1908b13862202b2576c7790efe2e24546c77b171e18dc6a64a5983a226fa501c77d0ef22e343bd8b8f078a0efc34c869d0d362bcc5c1830b0256055c0aa89bf128607b42c78369038e14dc197819113471f7445687c6932b1e7443e409f8bde0f2c1e48015127e081c037809f0112044249fc3c9077e021414b48f9837a0a0431f8091016e30d244bc6ff081e225c43dc87f10650fc6099812f1329035e01d801481ab0f241e29162815b1dfc3be877b0ef21dbc59d8b3716720354589849d0a66188c1f88a8d057e18fc340887b0f3620c420780ad011e1de406b893f01aa2c4c2f783cb07920114028811511f102b63bc877f166e0354589849d0efa2ce4311877b16760fc4546863f0ede0afc340887b0f361f2443c87990ffa02b46b3869d15da0d9c06b893f065e07bc29983c5077e0a1c0fd830b025606321f8c7790efe2cdc3be8b3901aa2c4c311877b167648cc3bc877d1672035c49f832f03de035458985330efe2cdc1f889a3015623e4162923f2461268e1f887790efa2ce43bd8b3b13461a7457680d7127e0cbc3bf8b3701aa2c4c3118533093a0f241df829703f6081c2078a59106e0b0c12487a10ff5268e3bc877d1672035c49f832f015a1dfc59b80d51626188c299849d0ef62cec3b78d670dfe18f444b8b170f3a20cc20783f18ef2035c49f80d516260114028922511f1035e1f887790efe2cdc3be8b3901aa2c4c31185330ef62cec3b783c9077e035c5908b23025605540a98aed13460d8c19486ff1406224414b879903f647c2591c7790efe2cdc3bd8b3b015a2c846b3863d162e035c1f885eb0bca13ec90a8129002a029c90b4b21815a0fc43bc877d16721dec59d83c5077e1a745768ab382aa0c1206bc7790efe2cdc3be8b3901aa2c4c311877b01ae2cea501c08f0ef21dfc59b877d1672035458986230a661dec59d876f2452484431e88f901562c5a056c7790efe2cdc3bd8b3b0efa2ce406a8b130c46353431e8b170c7e2a3434c83f10a660f141df84f909d2280c047844d015602b459988f913461a3490886bd065a2964103830094071de43bf8b370efa2ce406a8b130c46323c2f283cb077e) (ReplayFast.packedGroup 6 0x126c24f80a90fbf0f3c5bb47a38efe1de415e82bb154a099c56f450380c60194579440b837e088a114c7790efa1dfc2818bd484471de43be877f17aa0ca43bd8bd70d3a1dbc44886fb0dfe1f1c07f894905ce218411182290816326a281c16702ca2f0436580ac88171dec3be86c307960f142f5819f008a1b14430882f0ef21dfc5eb858f03da2f543b785dd09d2322c3d183cf16ee2bcc0318917093e1754205850307b2148c5e047a38ef21dfc05483d30126019448b42298452088a3cdc4f90d8508a63bc877d0efe2f54194877b17ae1a7417383690b1e07b40de80fd0ede17bc2f285dd07960f241e28193024a045448b8093015246d45bb8af3093e098c2ea81fb02be0bcc40784eb0f3622bc3a385590451088e3bc877d0efe2f54194877b17ae1a741b4858f01fa0f241e28c1b0fbe064c0fd8be904c6090c53d40ff865207b429b812d031903f63bd87790efe2f5c3be8bd5011e03f44a481ef0a6e0cbc1118afd0f4617941e583bf03a203fc4089122934707bc2c7812d243120463bd87790efe2f5c3be8bd504462bf434e80a3014a2a9405489bf24611fe690e8c9a857321fc3fc4223878a0efc11182b90601088e11187c9851e082a1b3c0ab07ad0ae607f8245824a22da111c7790efe088c51b824501fe1df45ea80fd12920cbc29b81ef0ef62f5c3b783c5102204ac4d191b3154a0d9c092818d02fe1f24110879b15be206c1c682b90759268e40889bf01fe03f40928015014a13e40ad48118ef21dfc111824501fe03f42f785e507960f241e283bf06020c140fd824f040e2a9440889a3046e05fc00981d1015e0a9408951158efa1de48ed4b378efa1dec88a49a3844603f412280ff0efa1dec2f585dd0bee184c30886bb09d2148c0c348118ef61de43bf8bd706ce088c51b82450efa2f5407e8949065e07bc047876f04422b7c1c682b9075a20643cc87fd0509118e44a87c88447118c07f822302ea0052111c0ad08c603fc11180148f47275c2c7812d2432268c0c6479d90360eb2111c7790efa1dfc5ea82230d9605dc5e04463879647c2111c24504221de43be877f17aa03f44a4832f0a6e1dec5eb876f0bca0f2c1df83b7024a088c0e8869913ae1bec2c78369111e22443d18799102222ac189874706fe1c3c1aa8b5c848b03fc3bf87790efa2f540428015048a28dc0ba8177015a2f0437686cb19c233ec02f920f1afe0fc61a78b5c848b1dec3bc877f17ae0efc07f8085002a17941e5812503a2275c1b480fd1292088c34c877d17aa0cbc29b81ef0ede0f241e283b707e21e643e388191122063c37f86fb008a1b14130832114f602b4122922487e31dec3bc877f17ae0efc07f8085002a17941e5812503a2275c1b4858f01fa2524111869902521dbc2ee88ab0e8e069c114c70f0aea2f32111c77b0ef21dfc5eb877d17aa17ac2f283cb078a0efc0928129060a13ec0e88afd176a0fc434e8c9a82d30f141df830282a31dfc3bc860b23c103fe07f80fd02d217bc1e583c90066044a07fc03301fe1de43bf89170bde0f241e281510f3a2ddc24f8b3704c2088c11491d708c52cde008800f007603523cecb3901fd118e07f87790efe245c3be8bd501fa252429b81ef011e1dec5eb876f174e2cdc56f867301820aec6328c510202118c22d87b918aa1e7422688650152162c2ea4b378efe1de41e483b704460adc317866c82a30f241e28b3681ff1de43bf89170022003c07e894903de023c53d804f058200cc52c91d10f361edc08280ff092a02e45d383ed02a1474602787790efa1dfc5ea832f0a6e07bc91d519583de064408288138f9222543db4169807a00c401d85ef0bd60f241e28261083a29620a8c7790efe17bc1e483cb0226245c2ee849509362e9c8e680a881fb023c3bd87790efe2f5c3be8bd50ede17bc1e583c9102648540b4803302de05c401c8151025628dc05686ed1782044c4eb81eb064a0e2429485b10d96245c2c78369232a474407e8c109027051445b47a18ef61de43bf8bd70efa2f5434d869d176a055457e41458efe1de43bd8bd70efa2f543b7811702c605140b38165025228dc4eb8bc1015a1bb429486cb064a0e246a48cfb034e06945538b5d0df6483c44d83130f42204a45bc0850029054e45b881082a31dec3bc877f17ae1df45ea921502a605445da869b0ef21df43bf8bd502de05c405686ed17821b2c6bd41458bca0f2c1df814503a148c63238d66a45721a43e64a958c4e2a52914c14f002948961c483aca4330da40e34b218d3a48aa579c77f0ef22bcc3118b2095e71dfc3bc8af316ed485e1e483c52375241e3128906a4231f8442f51f38baa1f2444a8862a3e3020c8fb51c38f3a1ee23f0c8b70fc147063bf877b0ef228ec31e8a36a35b228444251638796100c0c080db23ed439e127820c987b048c3be877b0ef21a2c37486eb0d7a13f418682e717c712ec65d82e0971b1df43bc860f0dd52e263be8779078a0edc190868b0c1e14843744b83805e08740918b658fde201c170493f87920efc14b893f01612cce0c9812503092a363bf877d0ef22a32535cd0d1a7a14146b54a038efe1dec3bc8a0314d62f5a58bccf51ad60f141db8b16964318a453d4af38c4a29a20a8c77d0ef6054c0a886c2952b014c6014a8d951a18f45ea86cb17812a363be877b0ef22f643658bc694d7)))) (q (q (ReplayFast.packedGroup 6 0x245c0888635011a09ec13e82a5241e32920a7c7790efe017406c879911561dec5eb83690b1e1df45ea876f16421d2c57e869902d103e602e80fd0efe1de41e483bf01520a5c5528a03012e30d204fc0312425017604f80f901b21e6442b877b0ef21dfc5eb858f01fa1df45ea85ef0bca017422a83cf176a1a6c29784e3025e25240a28147811a2e2a06ac08d002901763bf87790ef62f5c3be8bd5078a0efc06a86990d3a2bf402e80fb82560c1202ec7790efe1dec5eb877d17aa035434e8afd0d3203e404f80d90f320f5c05487dd0b1e07b407e85ef07960f2490c816f0126053c48b811100ba484a06ac77b0ef21dfc5eb80a906d203643cc88ab0b1e1dbc321874a813f0f540fd80d90f3222ac406877b0ef21dfc5eb83690b1e1df45ea876f013e03ec06a8afd0d3a0ca43a382f10e1e1de43bf83bf076e0d541f840fb81fa1dfc3bc877d17aa2bcc11140d5813e04ac0fd80d90f3222ac3fe877b0ef21dfc5eb83690b1e03f43b785ef0bca0efc1db8207154a03ec0b786990e8e1d2c3878a030152035422a863506aa09f207dc77b0ef21dfc5eb836901fa17bc1e583c90222245c04882bd0509035607e85ef0bca022c22a409f81f207ec06c8799101a1f743bd87790efe2f5c1b4858f03da03f43be8bd50bde0f2c1e49219028e2bf407d8917022200c404f869902d6093c0b7814f011203520b7c3c5077e0c120b5c07115e60554647409f81f217bc1e483cb01fa1de43bf877b17ae163c0f680d90f321f7490c877d17aa0da440681fb028e2bf407d8917022200c40b58207013e2bcc0a78c8e82d71dec3bc877f17ae0da406c87991156163c3b7874b01f200c43be8bd5101a07ec0a38afd01fa17bc2f28a0301521154045820b002a093c0a78c7b0c6a483c13e40fb8efe1de4078809101f62a920a3c69d06520bca07dc20700de01cc0aa921481f303643cc87dd0ef61de43bf8bd70b1e07b407e877d17aa17bc1e583c9022a245c07a8bb501f61a7457e814724320244552820702d62ddc52c815501f105ae07e87790efe17bc1e483cb022a245c3bd8bd70b1e07b406c87990fba03ec3be8bd50d3a2bf40a39219012602a407a83cf1769051e3bf877901ea2ed42f783c9079603f408a8917108a1f743bd8bd70b1e17ac1e2812b028e067c4a483cf0152024c24d816b088903ee3bf877901b21e6407a8bb50bde0f241e580fd022a245c45587dd0ef62f5c1b4858f0ede17ac1e287470e9603ec095819f129204b457e8147079e02a4049816b94062fa4103804f14f5051e3bc877f07960f142f5812b033e25240968afd0bde0f2407e8115122e2ddc52c80f7040e024455240fb8e1e1de43bf85ef07920f2c07e8115122e1dec5eb858f03da17942ee9219012602a41e78b7701f213e427585751a8a157c5e640f98ef21dfc2f783c9079603f408a89170bd60f140cf8bef00a2252207ac7790efe215c3bd8bd70b1e1df45ea869b0a5e138c3bf87790bd60f2c1e2812b025e03d207bc7790efe17bc1e483cb01fa045448b877b17ae0da42c781ed0bd60f140e38be90256014407ac19f129103663bd87790efe2f5c1b481ed01fa1df45ea85ef07960f243e380f515fa03644a48537065e063c0c68045025e04545da8917009e014453d8b7701ee07ec1038aa501220af41e780a909361ffa07bc3c9078a098a06ec68b0d75036607e87790efa1dfc5ea85ef07960f2406c8917022a140c0c9840a81b31de43be877f17aa03e45e0852901ea2bf443087e30ef62f5c2c781ed01fa1dbc0b880d9074a0cb41928a7b015a05cc0b58193146e16c42ea81df01f603dc5f440d991221de43bf80f515fa1df45ea80f9178214a40b888190ef62f5c1b481ed0ede0eb406c81470f421bec36580ad02d605bc51b8015071a0e0c56f827116b9036640c81ed0ef61de43bf8bd706d21dbc4488171075a21840b9921507960f142f5819f01e21de43be877f17aa14a43b783bf00de036400a8229060a1a6437d40d98ef21df43bf8bd50a521dec5eb858f03da1dbc2f785dd01b228dc2d8838d0baa2b7c24d849501522e9c06e842d082a121a06cc77f0ef217741e5816b015a0dfc1c38b5d15be03648fe417387960f142f5819f008a1de43be877f17aa14a443087b50ef62f5c2c781ed0ede01a45bb849f0baa040c2d880b923ee28da0b8c77f0ef20f141df82c1057a29ec55282070602064c90b40f98ef21dfc07a8afd10321dec5eb836903da03f43be8bd50ede17bc1e583c902da059c0b98171146e02b41928389075a03e40c98115122e0b0415e8a7b242e2a9207cc7790efe03f43be8bd50bd60f2c1e2819f01f2245c281840b991e088e0df8c3081f31dfc3bc82bd05762a9456f8267002903d640c87e30f8e1dec3bc877f17ae0da40f680fd0efa2f543b785ef07960f2419480ff1292088c2e58529178205b40b98a37015a0e241d681df0172044448b80f90efe1de41d380f503be05b451b40f98ef21dfc3be8bd5044614cc5bb85291782172c3e380ff12920ca440c87e30ef62f5c1b481ed01fa1dbc0b68173146e02b41c483ad03be0b0407c8a7b00d22fa2111c7790efe1df45ea87c701fe2524194877b17ae1a7444887b503da1dbc2f583cb078a1bec37f8223025604e40cf9215176a011411480150816140c48b880f0f460412407c77f0ef2) (q (ReplayFast.packedGroup 6 0xcc020841c84db1dec3bc8bad0efe2b9433980c118c9088e43487ba82030b14250810080cb088c1e585e5077e0744111877b0ef21df45ec805d079617bc1e48065242a252c142826d04de2dec08a8b3912360af64838a80850b00cc032426f8ef21dec1118065242a252c00789dd079617bc2f583c904da2dec20e826f007a044c058426d8ef21dec111921512961df45ec832f0d3201743b783cb0bde0f24142805115da246a032c7790ef609b458089dd03da088c34c877d17b201743b78b3700ca2dec24e86230a66323c15e8045050a103c1d5832d065e20c4540894b112a018c3db891b037e041215ec05d0ef61de43be8bd90c4634ec1e585ef0bd617942ee83c9078a067c601894b00aa0144540891b242e0454510844d050f34942b9855d17a1019659b87790ef609b458089dd03da088c34c877d17b201743b783cb0bde17ac2f285dd078a01940cf841d129602541978537011e09bc5c78a210932163490b8a810c4a34ec37f8891112622b444a884510c6110c2ea841f0aaa15cc5e8426f966e088c3be877b0ef217942ee83cf089a2ee435d812f0d1a322c6518c870ae2156c5e840658ef61de43be8bd900ca0cb41978a8100d2252a032c415008a2cdc11186990ef61de43be8bd900ba1dbc032894b0a6e0a1c3128a8100ce246c16284a1057a1bec15f8b8f079e2ee40978c8b04de320a15fc1ed0126490215ec05d09420b143bd87790efa2f6429b81ed1126226444a88690f6e1f340828191012604bc5c783cf17710a1e3bd87790efa2f64032894b0a6e01140f686990ede1bfc44c88690f9a063a032c415008a2cdc0f686990ef61de43be8bd900ba1dbc032806912362a0416284a10c4a34ec684826f1aba1be434588930d7622541e787b7171e024c082426f8ef61de42f585dd0d8a14142918bc684db1dec3bc89dd04461a643be8bd900ba1dbc1e585eb078a0b9c194826d1296067c022828504de2dea142c49d0c4614cc44b426f84460f2c1e285eb033e1dec3be86c30ef227741e7806500d22e3c48d820d012624fc05b80f484db1df43bd82230ef22f6402e812d0c2e323a134c68f2215088e134822302561dec3bc805d0efa1dbc2f585e50bba2cdc27c8bb90d761a3434585750a462f445e384b914d62f7c69d867b09bd09a6136877b0ef245dc1e585ef079200e40198041022609a2136c77d0ef609b413784f90d860bfc020877b0ef20f2c2f783c9007200cc088826984d2246a137c4f904da1df43bd8779079617942ee83bf076e1aec3479123011a0224135857303a6079c0b1426d8ef21dec4df80ab1236029c136877d0ef60bfc3cd426da2460104019826980ba1dec3bc85ef0bd60f241e28263083a08a65408a9516f5088e1228094838f105413141738a32060207ac0f5015105be02e877b0ef218fc04889dc81fb10541e940f78d1617ea04ac3bf076e03dc1aa80f700ba017c346809502de184c3058cdb19a619e466b40958d1a017c387869900ba26fc04a80fd0c1e184c3058b1719b619e4669409580ba02a424c85e5077e0f2c0e9877d0ef61de43b78a0302e630d44ed89dd12f602542c58745057e234c455879910f21a04312862312ee2cac4dc416f8bde17948cb845481fb09b42fd40f78bca0efc1e581d301fa1de4137822901ee17dc2fc827f02de058e0b189d5136a06bc4b5416f879647dc071840302d705dc00a416382de285c0d38b58828b18f46b740f784de08a42f283bf0796074c3bc85ef044618d422a80a9137e03dc50181731ade34a42b089d481ef17942f782230c6a1154054877d0ef61af42fa826f04520efc1e581d301fa01743bc83c904d20a5c103801504662cdc0a28b8923ee058c056816b07a605dc58b8415151a18f408a80f71afe071c5e8422384de08a42f283bf0796074c07e805d0ef61de42f783c9076e09fc2fd860f0c26182c15b822308aa2c5c054863d13ba2f440d48b6284df1dec3bc868d0c661cca114c5e50bba03f42ba868f0efa1dec4be86ba84471df43bd8477086e10f42fa85f907fe0f3c35d41c78efa1dec2b0855f1a4230b423b81bf087a322c2fc921b0d7a0a1c35d40fd811203f404685ef07920f2c08885e5077e074c3bc8455015226fc5018173186a02544694173986a06fc64940fd879647dc046826b01fa05120b8c41500dd05be0d481a5146905162f785e5171211540548145162e05ae3458b8c828b17941df83cb03a601743bd87790c7a47044ee81a516c503f604685dd0bde099c0a8848b04d609bc2f283bf0796074c309823707fe100c18684fd166e10542fd85730d1a051407e816b1aee33dc87e8d41023e0d3c87d416b80ba1de433c864f1ade34a42b08ba0828b1de40a28988829f182c33641458ef22b640d48ab8812b024c04a897a81fb17742f285710bde0f241e581110ef230c46928c0318ba34ec6b080f30ab6245207cccd31aba0c4467840f780ba1df43bc89db12ee234c483892a80bb1dfc3bc85e507960efc07e805d03a6275a07aca031869036605f8c6080bb03e406c87990fba03f43bf87790bde179422a814f011a01745c580f501ee1f7c5da405d83da1dec3bc877f17ae0da42c780d90f321f740e3812b00ba0f141df814512920c044d18afc829f053c3bc877f01fa0efc1e4805d052e2a942f285ef01f211541e580910506) (ReplayFast.packedGroup 6 0x18940e38a8082d3029c3bd87790efa2f6402e81690c4a2a0413780a107920f1413180d90ef21dec033891b00d2096c30983cb0bba0edc0928015064a436c13683e922c505a60328d550142181c65940a7814203641ec877b0ef21df45ec805d16f612743118533014e1034419887f0f962f8405b812b02d2252c197819082d31de43bd80a100ba1df45ec8b7b0c46029c05b8193180502de0328d5519661dec3bc83c5077e110a053c77b0ef22dec05083cb0bde0f241e280450226246c029826315010286137877b0ef21df45ec805d079617bc2f285dd079202dc0508113123605a40928015014e2dec3118c5d01e630c41148087050e34ea053c16d057a09bc3bd8779016e049400a81690bde0f241e580a10226246c3be8bd900ba0f141308a81041a082c312815518ba0f5c07980a7186105b61e580d90bba0edc0b683e903ce0af4137877b0ef202dc092801502d217bc1e483cb0142044c48d80650efa2f6402e8a3b03120c7c15f80f3017a2b941108a81041a082c31281551862029c1eb416d81b2184c15e87790ef617bc1e483cb0142044c48d826f00ca1df45ec8bad080605b42908a3b017e0afe6348c5d0dee31b215ec26f0ef61de405b812502d217bc1e483cb0142044c48d80d90bba0edc4a58051009e2dec54082bd057e0fa41368221064b079c0bf42bf824a0f2c2ee83b703ce060215ec7790ef617bc1e483cb0142044c48d8169009e2a041e2826082d3028406c8065181a1dec3bc877d17b201741e483c51806189437b8a81182209842908674814305a40504285865a0922050c04501b20f64137877b0ef21df45ec805d0ede0f241db8b7b093a188c299840d106a21a44408c5d0142246c03782c5049e19fc669864905360a12050c0b704de0f2c2f783c901420442114c0b701b209bc2f785dd024e08a400a83fd0802021c305848a81430f541e980a1015648a410742298a32036205bc0d900ca1dec3bc83cb0bde0f241e283bf016e246c0898111082a0f4c0558305041d02de06c80b7082a1dec3bc83bf0bca0f2c05b822903aa277402e877d17b22dec311840a8453011402e84a1058a07c406c83d90ef61de43be8bd9011e04143de8823106e05a45bd86230a6610320b4c41501b102de06c8169016e05be0328c9b0ef61de43be8bd90bd617941e283bf0ff2183c1828b010d462ee427d8693223d02de3bd8779011e08a45bd83cb078a17ac0cf894b01e21df45ec805d02de02dc15e42298ef21dec1e583c50bd6067c4a5877d17b20afc02e41698ef21dec1e583c50bd6067c4a581fb00ba17941df81d5064a2774097812d17722c040b4809101262aa45c78207079e08a20b4c77b0ef21df45ec805d078a0edc5f482bf009e2dec54083cf183a03d206cc5ef02d217ac20e80d90ef21dec2f783c9079605a4089891b0efa2f6402e8b7b0c46317460180f318610c9660d8bef01e6311206cc77b0ef20f2c2ee83b7064a03642f783c9079605a408991790ef61de406c89dd0bde0f241e581690226246c3bf85e50bba121c5d680bf18aa069c0d28bd116c615dc628845b00be1cbc6328c4b0c1a19b215fc53709420b140f8862300a2041420787bd104620da06cc26f0ef61de415f82f11476036400a42f1879647da15fc125079617941df81d081b31de43bd85ef07920f2c0b48113123601742ee8087014602942438aa9171e2eb432080d882df0f2c2f283bf11f105a63bd87790efa2f6402e804505e2188c3128b7b15020eac03480671296246c0f7832f0a6e12840b49240816f04ac032877b0ef20f141df89dd025e04b45dc8b01079e0c2c10380b682d31de43bd805d0efa2f64178862316f618945408067123601a44a583ab008a0f2c2f283bf011e05a412782bf0c9205bc09581d513ba02440968aa9040e2c020b7c08f00ba12843bd87790efa2f644a58537065e07bc032876f03221f3443488810cfa2c2c4ee816f01262aa45c78207079e2c0424d8bb90d46326a0b4c08f00ba1de43bd877d17b20bc43118b7b0c4a2a04033891b00d2252c03283f1088a124c0b4849b96160582249c08f0ef61de41e585e5077e0f3c5c7809303a62772222c0650ef61de41e283bf19360c2c63b8b0105d631fa1f8c0650ef61de41e585e5078a0efc09581d506160e1e4ee812d16010bc617883ab00ba1dec3bc876f079617bc2ee83c918ba34241c383f10cfe1284249849912362eb45c791cd02210fc617880651aaa0eac022877b0ef21df45ec83c5077e21f4441887f10461fec1f8894b00d22a04196824903f6064c221cc8f06160bbc58043f18f962f843bd87790efa2f641978537031d0eae02e877b0ef20b0c1628a8100ce246a178c0450ef61de43be8bd900ba1dbc5bd849d0a660bc44a58c5d1a12103c41a886911020e1c33f90dd058a2a04031891a870f1dec3bc85ef0bba1924232848d17590afe2f785dd07920edc15f432583ce28ea178c05d0ef61de45bd849d008a1df45ec853303de0cbc0c787cf104620dc207426f806609ba15fc48d056e09b2137c04104dd0a1615b8ae484df01743bd87790efa2f641378b7b0c4617bc2ee8c5d1a120a14692848708ba2eb2136c77b0ef22eb402e8ae50c9e09b2142c7790ef617bc1e483cb0226246c02e877d17b209bc5bd862318ba300c07983d3089a30c2137c5ef0bd6))) (q (ReplayFast.packedGroup 6 0x352c188850502461e5c10f480f8a0a4822406c097007234c23ffcd7f19fa047c18889928f17334c68480f919e200bc3c547fd8c32299a3fdc77f0efa295452b8623149d1fe65928a510c4a2c9a3f1ca6f14e2188c53147df8efa1de45798a7e8fbb1d5c32b47cf812e0052196c77d0ef20cb23e6c77f0efa2b34565862315751ef65cc864d17250cb619687bd0d921b1c55747bd8ef21df419680ad0d962b5a3ddc8a110d91ee61e283b7064203e405647b59a2a087a3d1c62314e91e861888cea8f3735ec59b8d488f332eec3898bbc8edf13f41f3474997a629e43148b748e8b335c6b5831119e91cbe3bd80ad160a1c4458446f98e2e1c5403246af8bfe17f459b8d668cff16c45d08713173d19ee30d8bc88ca33584321c5fd1add16c63bd877916862d1c3888b448b1b158421445339142101441283e28a53358c263c5fd1aa1130e32588ed017e27c224fca850c962a0a222c5ff1ae109a66b085ff1af903d6328864f00b9025e2f785dd0112023404b84450915025e044808d010a025c02f87790bee17d43bd873304d6127c3bf82710bca0efc1e581d3079217bc088867301ea30a46968ccb1a52184c6928d010cf211944e28a9b0122243207ac7790bee17d43bd80970e6609c43bf867301120234042805f04d6127c2f785e508aa0f2c8fb83c90222130c2638269186a30e407a8a8708c219344864269810a0f241e585ef011204448fb87790bee17d43bd80970e6609c404685e50efe09ac22a805f093e130c26386730bba1cc42b985eb04d2082c2208cd70c26093c26fc41d07a5131e4728903018a2362134c3c5077e09a418184df1ac632d467a8d6708c20bac47844c38ef217dc2fa877b012e1ccc138877f0ce60224046808500be09ac24f85ef0bca11541e591f7098630d461c84c708c214a454344c38ef217dc2fa877b012e1ccc138877f0ce60224046808500be09ac24f85ef0bca11542ee87310ae60f2c8fb83bf03a603cc299820b0b16118426180bd1586024c4c0458b99b6093c60445338efe1de433983c5077e09a418184df1ac6359c2308aab0a5302f426144df88824474263c4610925127e2f785e508aa177460b8c551896318430686130882122c6328c5108b6124a04bc3cb011247dc04283c90bde0444046877f0ef217942ee8577093e182c243867304ce115426385290afe17941df83cb03a6137c299856111c2241404b88d08a5302240468085093e1dfc3bc85ef0bba182c243867304ce131c2f284550aee0f2c8fb85290aff34942fe8d288a5317941df83cb03a6137c29985610a522a644e1809716f914ce68e8d6f08ba11045be89bb034e2872294c45d017e34342208a1e89bf30d42fe8c30898f17bc2f284550bba15dc3bf877b182e31546378c610ac2110424d449f811a17942ee8577079602248fb83bf010a074c1e485ef02221de41db848b093e34d462a8d2d098e09c415b81630c221d5c69944c78efe1de426384df19960a6c47688e70c9623ba26fc7790c2618446808d3308ca1d5c48744c78efe1de426380bf018227c432589f2893f02342f285dd0aee0f2c04491f7010a0f242f78111076e127c26f846108ba35dc68885610c260adc28188dd018a23aa281c0bf018227ba26fc77907920edc6328c6f08b6158462886130c1e0adc636875700ba193c56c449f811a177404485ef091617942bb83cb23ee0efc04281d3079204443bd8779093e30e46328d770ac22e7c4e18ba1121628943898091017a2d0c54c82651591127e04685e50bba15dc1e5808923ee0efc04281d3079217bc088849f18de137c133826b0986131c47d81a51199137e62085ef0bca11546b784410925131e26180bd1302069c56444c38efe1de45148a270c9a27aa24fc5610efe1dec3bc8b9b173e2e843268713159209c45a1449d824212f224dcb87170a18fc549449381521dfc3bd8b7f0c962a4431f8b80888b182c243444395762dac3268b66881f27a447f440d83da04bc195819087e31abc2fd43ab85a204421c3c655084a44c443a432d956244cc56a43258946478a15ec4ab0b2617ca143c7770cfd09be259811083ab07d40ea426d86d21d22114c5d70bb6115210cc53b0b7e12942f941c7807203920dac1eb092203140b6c5d52422077a06cc00d226e06d205bc087086d029e34887328143086410e4065814202e43bd87790efa2f6402e83cb0bde17ac2f283bf01b2029c5dc852f00ca188c3128b7b150210740338069008a0eac48d894b03e21284081832f0f7221fc3e58191025604bc0e889dc814f05b4032c065016e4424050406580ca0494647406580ca35543bd8779078a0efc09580a682db02dc06c80a1017201943bd87790efa2f6402e85ef0bd61794311862516f62a0420e83cf00c2019c02283ab00d22e3c00a891b129612640f8832f0a6e040c3de87b9104621fc43587cb032204ac27d84c3098e2f1c5e8857f23f1036606c80a1007a02dc00a805d0ef61de43be8bd916f6188c050803d02da483c6698613054a10040b7c179046d05b605b8cf101421dec3bc8b63069e358402f863319a605a6152827e81b3028401e841524260494032877b0ef20f2c2f585e5078a0efc0cf816f03a20c141c3894a816f022405040a7860a33c41768b008143029c05080d90ef61de43be8bd900ba0f241e28169016e) (q (ReplayFast.packedGroup 6 0x17d43bd873303a2313408f82690c2231b43098c51079647dc398854d068a1df42f585dd0a46316428290e52412214c186885d101200fc171818905ce049435e8c4505da31a20e8c269012e00ec0e8801485bf35cc6888cf7101e35020e8c129022e025c2fa8269054a09ec01d87790bee1dec42287310a9a1ccc1a286110c2618343be83cb0bde17ac2ee83c9078a0efc29187d513120c34113817502ca049407780e508ae137c147820d022a0b9c18280710d76101426b81d11a3233ec48582de83a3261c0e88cf0930f0b94404885d10a6242c25e8d049217202442e88530fb2200c450882507c612f40038c8b130e30b20e8c3bf079617940e8877f19ce31fc6758c2319ea06fc28286791395137e2ee88450ef217dc2fa877b0bca1cc42b9809704d200ec15280ef0856184c2f785eb1216137a4c4c269054a00ec11786130ef217dc2fa877b108a1cc404b827b0bba17942b985eb079617bc1e48989049e0a3c20e811501d210ac1e9498984d21de42fb85f50ef621143988097054a09ec2ee85e50ae617ac3be83c5077e049418086bd09f60f241df8801052d242e04b85f504d20a9413d803b07920efc0728107052d1f5608b8d731a2233dc6a0850521ca214c427885d110e20243ea812505c6242c64b828f05d232da422c98904d21844306884493771af4634498984d2025c2fa8981877e0edc4bdc2a5128521166378c6518ba31b43ab898900b909a62fb85f50ef61de413488450e661cc402f8c4b198a334c01e811f112e224c4b5c54d12d6333a44bccc5068a17dc3be877b05c60b9c35e8cdf05da450463d8ca5024a4532422c84504d2025c4bd8897130125ee13488450c1e025c8968c6c912f25ec13488450eae017444b89b998ba262633c8c60930344b4637497d8abe48ba4bdc84504d2182c04b912d18c92116134860f0c1621148ba809712f625f2422c84518dd25f6094897c8e5f1cbc37c898892fb182c307897d0ef20efc1db8355130233946628ce1199e0d3c3ab89b58abe2d624c0c3bf076e0d54305860f12fa0f14190877f0efa26046b08d7f1a9634d467e855d062202b45978b2d0c96188c58d83eb1619260630783b7078a0c844c089a392ee262407c86790e8926263bd80ad0e5e1c4c59849818df21cbc4c083110ac234ca4c0ca5319d525f61db83c506420efc6bb8cdb1ae633dc1888355069e1cba4bdc477232125de3bf877b00ba2f2c3898b5291db1dfc3bd805d0e222e92134c26900be23b24b5c5f70efa1dec404885d10a612f426b86bb19be180c66b47fd8efa1ff443e494b8cf22e6a4a4c77f0ef643f46b18b9f173618fc54c493f8efe1de4221492b8ef61de45cb8b990e222e4248dc02f22e243823ccc77b0ef21e6437c8b510e222d3a47dc8fb07cd21be443886e901b1dfc3bc8d731a66352422d855b1019245648a920b1a69245e89c8428922b33946bf8d4b1a6a00bc2ae8cae921f344468e8d191a1a1d5c032863700b924363ab871e9217325c61c890780f2261a3fec6170c361ff2472c0810b1922b63148ba2901b43e456447998ef61de43cc8b4a84d322b4472880d04d2240e6848d051a3a339c3bf877d0bca17741df83b706aa15d448248ed9206334a310c6031a8909a64068609012e17d43bf877d0ef217942ee83bf076e0d542ba827f053209a418686ed09fa19443108cd319b63314667855f069e43945a98b5516b22134311864b114220941ef4621805e23b467b8cf119d6048431048ed805e025c2fa811f11da241c485845708b610f469086218abe1882485c02f07ce209c415888710ba21bc3f886550c36086a483c77f0efa35041a7855f21ca2d4c5aa884d0c4a44d2476c77f0ef2354469d834f0abe2d648728b53109a192c4508cbe84d3025c2fa83bf076e0d5413f82990bba17942ba877f0efa09a44768cd3198a333c482c55f069e2d4c30b8b5491db17dc3be877b005e087c3f8885d10a623b46788ceb0242157c25e84d70bfe1aec67c4269812e17d41df83b706aa09fc14c85f70efa1dec6728cfd005e047c134821e920717f466b48578efe1df442b48ff95ce202a3c8c00d0f221fc2472c8e50c291ed601787b48fd70edc1e283210ef635dc66d8d7319ee35041888505015a2ca43898711241109a63f588a110060b8417386bd04d120de1db83c50642344468e8d19199220dc67348fb904e23e63ab888710de195a478cd7f19c233ec01788ec91df0c44476c11f11d70d3c4c948e5876e22b404b85f5077e0ab44a148ad915a3172310c4bf109a228441287eb07ce0f9407a8621043523863268ba28f7b1dfc3bc87bd158d23663be877900ba2f143118b6e91a72c643648b94919b1dfc3be8bbf0d922c92457c4dd0dee2eba43ec77f10f922b62fe8c60915717fc66f4897807a1f3a276c4ed1a65224e2ff8891966e337a43fc7df0f711d263ef877f0efa1d243898a5b16b618a459f47498efe1df43bd874890fb29cc8778b6c8fbf1df43bc805d15e61f7c3138b7890f31c7c8be84be90631dfc3be883090db18943138ac090af2b6c5228629157d21161db83c5064231946258c6d189a20de3ab8b12906b1df43bc805d178a189453b48338cf23432418cad514861894569482f87ce2066006882511421e12408c8a123d11fee3bf877d0ff62cd4587862516211e5e0178d7f19fa) (ReplayFast.packedGroup 6 0x1cc244ec3e70d9e20a4444c8731111225e43988a490fb0f141db83208ff31dfc3be8a41159a1894565428380ba2b8c3128a48828b1fe427e81450c260f241e288970506098401b841507f90a0e04b85f503a202e40a28613076e0f2430582b704fe17dc3bd877905060fcc44e8731241e333c662812310f922760a283b70c26025c2fa81d101720f24305889c912f025c2fa81d10172051430983b70792182c15b827f04f617dc3bd8779078a0efc1f583f70506096c103914d022e0d54907873110fb25ac44b428383a202e40a28613076e0f2430582b70ff213f430783c510fa1f7c14d8857050635723efc3c5076e334c3ef8ce090fb051430983b70c161fe430783c51ae635443efc7df0d9a22b23fcc1d10172051430983b70792182c15b80970bea0f2c2f783c504f609fc43e87f904b609841478207006e04448a682f111b6115c48547f990fa115c04b85f503a202e40a28613076e0f2430582b704fe0d1430787f907de233407a846110ae349469d843d0a9a33c407c9208919b05141f7860f0c26182c1e283b71ae6336c6a8832119ee0c443fd47f990fa074405c81450c260edc1e4860b056e1dfc3bc87f901ea2b4c3258ad68ff3051430983b70c16183c1e28d7319b635441908cf706221fe243ec0970bea074405c81450c260edc1e4860b056e09ec30785f7079617bc1e2887d04b6098490f828f006e005408888cd11b2236e1f7816700d923663de88da919b074405c83c9012e184c1db860b056e17d413d83c50bee487c13f860f07d60fd446d8321241e338466b8cd311b219e446648db8efa1dec6b98cdb1aa235c46b186f717861cfc02f8d7690fb074405c81450c260edc1e4860b056e183c3bc87fd10fa0fbc46d883519a6357414d8ad10eae017c6b04835927e1dfc3be88350fbd236e0e880b90c260edc1e4860b056e183c1e28cdb1aa21f8c3e68213115b0c843fd487d8efe1df45368b93172a1ef43128d508ffb074405c8613076e0f2430582b70c1e0f141f583f50ffa334c6a88d5d05360a0e190832c828b17ac2ee81450c22148c0e880b90bee17d43bd87790796179447b87330e6215cc8fb887d050520d63f188ad0f9920c60b2806a8507025c2fa85dd0bde074405c860d091a10e43088831045a0894132894911b61fe441a844d04160a0c232864b119a3462141c77d1ae6358c61c8cb70d920a0c54f48db9a1211946a8483183a202e404b85f504f620c452f88db144602f448448f7828a18444ba87d511ee17742f781d10172183424680970ef61de42f28575232209a44be867e92eb051404b85f511ee09fc11685eb0bba1844291860d0bca15d42ee85ef03a202e424680970efa1de48c8879904d235fc469c8d31731252e3d18d7292931df43bc8b99172a2c644c386c91ad5242e41888db8182031446d48f78bd617740a286110a4617bc0e880b90c1a123404b877f0bca15d48c8826912ea23dc1328949121626243ea8a6b12fa252a485c90b130e35ba47bc5eb0bba148c3bd877911ee2b445678ac90e221f524bac5dd0bca15d42f585230efe1df43bc829911ee1f544be8b9d17362e84363864d1ae523de3de890b1aed05160e880b9076e0f240a28609056e025c2fb85f50efa1dec3bc827f068a25d427e86ed061a23dc398920f199e3314091896b05c925d604b85f503a202e41db83c9028a182415b827f0bee1dec3bc88f70e6215349078cc9199e20f4016897491ef025c2fa81d101720edc1e481450c12227615b889d04fd215e3be8856915b193445647e38efe1df43f14145828a18523fcc77f0efa1fe20a2c14510fb21f44c447d59a3a1f546bf48af915e338244ec3bf06a921f62fe8a6a828b21f41db83c5064217ac2ee85230bca23dc33489d5113a051467285750f3105162f585dd0a460edc1e2832110fa23dc33489d5113a0edc1e2832103a202e41e585e50bba15d48fb8799028a2c8c67e49d58bd6177429181d10bee17d43bd877907920f144e287310a9a483c6648cd3199e3314016812321ca213442988a110ba209440483e5112e101457084de938b0efc1db83549377025c1e483c5171609824c3c77f0ef62e4c5cb863f152d23de0e8877f0ef20cb43398d1919c2357422b802d130d051605681d10172025c2fa877f0ef62abc5928b2913fa19a458c80bf018623dc4dd827d113a2c0c52f8713028a2c524ddcaaf0ef62ca43bf8b25068a0994545863f19ea335c69e8123132521f61db80970bea1dfc3bc83bf053219cc13f845710fa0d524c4cd091aba141469d487d83a217dc2fa877b0ef21cc42a6920f199221f467048e9812e17bc2f58ba8907b33242328cda906302e43bf877d0ef20f2c2f783c9158e2b4c56b8ad513da192c05f8d5111d220c4311811300ce2af2134c83d04d2344242bc85710da291c3118a3e930f1dfc3be8ad315aa0f9c312915a925715d421e490b8bca17742ba892a915f33242828cce90fb333c0168cae908b17ac2f284fb0efa0f241e283bf076e334c6678cdf115e46a241ec46108ca3402407c71314f91f562828d4a8f4734442828d4089bf1df443e90ef0f4509a622e8d2c83a317dc2fa877d0ef61de4134860d0c2621143998731068a15340e88c51189a319462e811f09be15bc62a845b010210a441e8887100a0b8c2ff82e71375137e42287790bee))))) (q (q (q (ReplayFast.packedGroup 6 0x3e404b80ad0efa1de42f785dd090a0a0c39785f90c661bac3748d351a3a35dc18684fd02fa05ec90587b505320a6c3f58c6e8e5f0a0c2f780ad0bba121407c80972232179490780a71a9615c469a8d610aba482c3bf877d173a185c5cd40a78ef61de405346f9868a4822141c6f91a0203e404b91191a0a156c68480ad0bca177438785710cfe0a0c4bb46f98e1e03e404b9119077e0edc29486f186aa16c62f285dd0e1e15c42f780ad090a13b422d8ce90bca177438785710ef225f44bb834f0c962d62276c5b10df213b233fc70f138913b63bd87790cfd111602e87b90cf22c5a07cc211015a1dfc2f785e50bba0f141db805f0642483c2228635090a15dc07c8d351aee33f46bf8d611ade482c1888679163903e62f785dd090a08441db83c506421cbc07c87ff0e8a19e402e89770eae13b44764445a41e084402f86f1012e17ec3478833011a09fc14c87e3088920ce10880ad00be20dc01783b7078a0c842f785dd090a20cc69a8cfd1afe35846be920b06221bdc3c4889c9067179402f85dd0aee084490783b7078a0c8439787e301f11ffe67b83111ae51fae04480ee8a5302b429446f1815a1bc4319890f0bca177431a85710bd6148c10883c5076e24544be8321241e268c3f547978eae0172378d20f04220edc1e283210bd6177429180ad0bca0f241df805f0aea20dc017883305320adc222808904fa1bc467e89151afe1ffc3ea879708760c440d491cb13351bc62ee85e500be15d410883b7078a0c843bf877d0f321cbc3788d49120a33ea419c5dd0bca15d42f58523015a1de41e585ef077e09fc044808d010a12348fb891503a620343cc894b0eae058a415c7e31311203e07980ca8ffb025c2fd868b0fc51fee345914e8fc717fc2fe8d668f433384664877b0ef217ac2ee8523199e22bc09183e7104a2284401884d097e12ec2a687a105c60d1437c873719c91e8626b877d0ef60b9c3618cdf0dee1aa45e146f18a0a1e8206ec6a30d362be2056c5ef0ef2025c3bf862f0cda177433782ad090e023459d877d0ef602b488c86f1198a333c08f80dd0d221bac37487310e660c3427e854d068a43ea06ec0972232331408f8ccf19a61df43bd85e50bba0efc1db835519ca15d41a7855f087625dc5aa8b570c462a9c59e8cdf079e0372378c097015a446402f890300be025c3bc877f0c5e19bc1569145015a44642f7866d0bba121c14c84570efa1f8c34586f109fa1bb4186821f12361fc442e88530ff634ec6b08cf1024223aa3fdc405011a017c20385e50bd60f5426b84fb024a2e2c5fb8bff1826047c3fcc55f09791bc63bc80970efe18bc33684570cde0a6405685ef0bba0ab4243808d0bca446402f85750876483c13e8a5f228a1df43da83e7061a209441586f11142217442687f104361fe469d81d11ac11fe611c808d00be09043fc80331716059c03547f997ee2ffc609811f0abe12fa3f1c0970efa1de437586e9061a13f43da40ad8ef2025c3bf862f0cda177433782ad08ae2cec3be877b0bd60f141db8321015a312c6648ce119a600b43e787e30d2a1a342918ccf115e337c65786f70a9a2efc5938bc30e6e099454f863f0e891f8e662877d0ef61de41df83b706aa33941a79173199e1a3c66f86f716c22c1c5af86cd0e222d342648b548f9f025c2fd40ad812e1de43bf862f0cde0ab414c914500be02b468c8d1d11de339a056c09716761de43bf862f0cde0a6402f8445015a1f8c47840ad8f9e025c59d87790efe18bc337829900be11142f7866d0bba0ab4243808d076e0f1419083cb23ee17941df87f9015a1fec0e940ada41e1df43fe80ad0d8e2c1c50081a513411ff6907877d0ef21b3436589db16c2069451c47fb8bca17742268801087613142ba47f9812e1de43bf862f0cde0a64336845716761ed43f1c5fd0e891f3e04b879b8c5e17ea0e8c55f21c9025e0e880970fc626ea3c5c03700291e263be87790f122b7405647898d8e1b3458f4097812e07463f181d08e9300fc00a46c98f120032334c44d08710a0e4198d1083a300fc3e74145806a005204bc09719a6224c0a2409783a202e41db83c905060adc3048097028a12dc3cd409780be074405c83b707920a0c15b860b0c120a6404b84459ac233c41a7878a812f074405c83b707920a0c15b8609078a0c842fa805f0c1619a404b877d0ef60f2c1df87f910fe0cb43fd86c9062233f4673845d19d210e41aa91f704fa1d2452f84450c4e203c53047f983a202e41db83c905060adc30588e90fc704a40a244c389820f52222ca1b017e2402196c77f0fc60cb4314862516cd0cb63bf877d1746189c5b4428383a202e404b85f50efe1df43bc83cb04f60cb4222860b0c1e33846ae8d730536215c1f587f908c234cc21c8a5f23ee130c1414445865a074405c85ef0bba11143fe8ce10c12123441e87f919a511160a284451126334a3efc2410439111619687df03a20a6c6a88145166e11123efc145096e18243cdd1210f350cb63ef88ad065a1b1443e432d828a146419647fd812e17d4907827e8fbf1b1404b85f504fe05140e880b907960f141db88ad0c160c849078cdb19a603d43ef883507e60fbc8fb812903111f7e1f587df0ff922b604b85f50bde074405c85dd0efe1de436286150ce6121c13f83bf076e0d540a285f70bea1dec3bc88a58ade) (ReplayFast.packedGroup 6 0x21743e1481b912a216a3ebc8730fad1f0643987c08f57221c3d547a791421e9a2eac86b0ba9205e43285d48ffb218c2ea47fb90c217523fbc85f0ba90eb640f83ac8f0320741d6400d8f0200323cac79500191e163c2800c820707c408141df83d6077a192c5b906491f8e3be91be875707e41d5426f83f209ba080c1f102011f563bb922c8f9f010488d47cd83e647f23dec339236504560fc8114821f07e4087410d83f20432089c1f9022504460fc8110839f07d40e741cd83ea07320e9c1f503a51a1e3bf86868d0b1dfc34246838efe1a0a0cfc1f7033d1d4e3bd87528e1b1df4386476d8ef21db2385c77d0e151c263be87088e0f1df438347058efa1c120f3c1f303cd1dae3bc876a8ed31de43b447518ef61d423a7c77b0e9d05460a880a68f470de48e547a1811a46423c6c60d16751e260198b32848f091c1d6881b0e5f22543fb472d875a17548ea88208def181483e46f18c021bae30290848d8f12247dc4675902e0eb22d8c3ad104620822c5c5ff1fb914a6305848309db00f420144df897a132e21f9158898b18042fe8f8c891f17f47e344898c0217f47dd40098a0a156c2448007001210a48cf84be891314142ad8489001643d2244c5050ab6449a1e5c12321d90cb624785db09110afe34785fa84e7113414b4169869e1c7a050c02f014105961758af681af048c25d40a7a1be025c3be877901ae029c349911681f30224152803b01dd037634985fa815b02240b440a781ae03e404b877d0ef61de405686330d22029c39886eb0dd20d142a6830d09fa0c7c6629209199d02b606b80970efa1de405685f90c6a1bac18f80dc815b035c05680970bde17740b2848d04e614a415f84fd007e0c7c88a82370fc635846788d3b18ba048c016846521ea15342ad84ed1a4a09c421e42bf84e6035c3be87790ce909ce056816501f20f241df83b719b6339415b83550b6209a6046827e82cb0efc1db808912f6035c07c87fd19a5037605680f9077e0edc66d86f119c9035e3bd877904d218d406b80dd0d2a229206ec0d704d218d4046827301f202b42f785dd077e0edc2628ce481af09a431a808d01f202b406e843d0872153406b84df02ca357469d8c5d005a11946574165815a03e4134808d0c6a037421c843d0a9a035c139872f0dee137c2f585dd0a46025c3bf877d02ca119462c8c6d0a0a1fec3258bbf23d60afa0b2c0ad01f209a4046863501ba10e421e854d01ae09cc39786f709be17741db83cb03ce17ac29185ef02ca00fc3e7868d0e5a09fc13e8a5f09960884196841d10620052265cd7b007e352467d80970bd617941e28189046a04948d98c9f09f60bb426e8af482cb023431a8439087a025c1e585ef0bd60f2426586c7083a00fc22685fb002a0444396816500d6088413f44df8bd617742918d5119ee35044a58c65023e12fc03e802d109a21444508873104a1e341f2800d080a137c203844d0b1630e400f8cb68def1bdc6bb472f84e603e43c48ce481af09a431a808d01ba09cc07c872f01ae1e26134863501f2025c66985fb0d1a22aa397c98119c903762f585dd0a4609a431a808d015a025c3bd85ef078a115c246872f054a00ec0bd823304fe09ec186834513021e2434691b30f4233c46ae89891a76355408f82e510062024450885d110a214c36780dd09751e86134808d0c6a17742f780ad091a115c39789810f121e6634687e28f1309a43a2c6350f9d1cbe2f585dd0a4609a431a827301f2025c1e283b719a633846728321198a22bc3d0802300522fd459991eb10891bde63784650f3109a6139809704d20b7c32846c789961dfc3be832d0dee08843de87cd0d8e238216fc6330cfd09a613985ef015a177424280f90f1209a416f87450f4635746a48d3318da01fc016855d0e5e10a23d1c2730bde02b42ee848501f21e2413482df0e8a1e643bc86330ef617942b987310d1a1cdc2f58523099620ac3bf877d172a1ef45c9822104ca29b44c391fa8f3317ac2ee85230efe1df46bf8d610faa132c5ca87bd172618941108a6c85bf17bc05685dd090a035a134c0f904e61e2405680971aee18cc33f80ad1ae618cc67b87a31a82048c16f8c65005a09a487e90f485bf02b404b8089054a05ec13f830d21fa0d1416f47898bde02b42ee8485012e17ac1e283b719b633846658ce508b618cc19084cb0a4619fe34a85fa89971e243be877911a509ce05685ef0bba0efc1db870f04e614a433f808d0c6a1e64262c35504fe0a94246843d0996025c2f785eb002a00d42fd841d098a0f52265c097099617ea37bc77d0ef201745d5862316d519fe29482730e1e03e405685ef0bca177424286f70cfe035c3a2857709d92036016912681af025c04482a5007605ec3f5817501ad1ffe38f919b10811d16134845b18a91bde3be877919a63384665875708b62eac37b88908e5f1dfc3be883b114220941f1861d0c322e8a139c70f015a17bc2f585e50bba148c29487450c6a12142b8872f131229ac2d8867904e601743ab880c8e8b14a438780ad0bde17942ee8745011a1e6433f827f054a123449547fb8ef201745cc846513711ee6016846521e91e6607c8ce10eae11123a2c5290e1e0efc1db86f08e5f1c3c1df83b706aa1e6236fc78d001905ee152803b046d03e607c817b0c6a025c3fd85fa850705fc36f818082f7)) (q (ReplayFast.packedGroup 6 0xefc4be91110d1a04942b991ed09f60c145e789d9176e2bfc09c855d191526f609c8c9a90bf0c3427e885e92fb025c16f49778d2244424a7c9e1012e2b3c11b484b937a287c0d28b408f2f253c4f381a913c91abe260857281eb03d4543877f01ea2a222b8c5710c3a17f46b0461d8ae235bc04b910d1ace02a6346911080bb0174054449b8efe1dec24d8a93154618f4550449b85021dfc3bd90f3093515c62b886af0c39187e33c87968c3b35348b08b370ae3187469d857f0ab635342f2870f0bba15c43bd83bf076e0d54678834f12ed18762bf8aed15ce17f430e861f0bca1c3c2ee8571014e27843be877b010a005408b8601158217fc65a8d67051e10548bb820f180a324c173801912fa17e435d84d7079e12f405a884b037a1efc0a1497d851e02144e2827c8c3f179438785dd0ae215fc4be8af315ea353461a807b0c3e358c2f785e508aa029c4f080970bfe359c1eb809509ae1d5c67a8c3d1ad5187e04b877f0ef21e340a8862f19ae0a64156866d18c2115c0158429107643ac30f821a95eb17bc2f284550afe1dfc3bd85fd186211045c28637170d2bce5738d3a95db156c573c5fd0d5e34f24bbcb570c6e25da536c56121c5278602080a691bf278453680bf11bd2b9627583d695c710141f14ae18a420c8256fcb57034a274a24dc77f0ef6126a56ec08904f52b6e8e987fc95b3010c11a4065a2ae12f202ec05d0c7a019243cc75710f12b5e046827c8cd3021c3344ad594ca29a43268a3e95a710143ccc45d005a455490646438cf2116c5b3461d8c3a1e643214ad1808610023ccc0970f324442567c5ef0bba1e34152848a959b00d412780708c3b18643bf877d0ef62b3430e8bd2959b186402e870f0e222b3254ec7110e261df43bd8123153a0b8c6b382e70d161af2566c77f0efa17942ee86af0c3a15c45e44171806e05c2563c23f04352b16127820a9233048c48c4a278472289a561c77d0ef62f3c3898b5495831dfc3be8b730c2e2dc255fc0970efe1de423a866c957b30e43ab8c3e957720241724ab1853600ac10d4aaf806e1002555c067022519ee91387fa8c3f1dfc3be861f0cf5026e03b809a9553048c42ec07710b92a966b087571ab92a760918713154d127e3bf8779093d2a6e1278aa49513192c562449f9536127c5444a9b81ea1dfc3bc8a9b0c9a2a72552c03504652a7e0148a74952f19ac3b64337866e1c2a54ac00f0222043c16a80709523073c0e9837502b92a362f085d90a8a14fc50c4a8b8b3a0dbc0e94a858b2215da541c0e314f52a06045801494ff0b343434a7d808608da53dc39f03cd29e6034833f033d29de20983d494eb20641f14a7381de039c538c2cb022929be22d842494d700644174a61863208ba52dc09d0f5f1ebc4214a598a7e067a522c1231489295e3a3922723bd29560df809d0f561b22529c5c703cd29461b982c70799292630583fe8b2b1cec39985951371291e6168c2b0799291618882e09487180c2fe906a947717f480e4a3993da0b5c1e98a37895a1a2251ac41504c128a630185fd1d11289e173820c913b046444e4851805a2142511c2d9096a1a22510c50511a522160138884943b17f48524a1ba3921d6250bc603140717f48534a01867209824fec4d7097927ce2fe8efc93e3180c2fe8efe93db307c16b82d3041527ae17b820c93bb12bc1d549db82460474794494b8052252a4ebc8070dbd2756237873693771cec39883710ea526e61bb875293470cdc384485188ba21424cdc4cd09fa0f5420288d290a321441f1498989d20f524c3c6031f9521ee2a684fd12d5205e43d8816930315942b585f292f71ce43a983af0ed925d627483d692d71a5426a494b804a3aba4a4c429127f467c25e492b8bfa3f5248ac80705c9243e3aa86d0921700a41f249098c5647aa482c4dd0975218e2ae88629207467c2144901a40a12ea47bc41507a91cde20883fe8e6b1cdc2fc873491e3157421348ef914212ea476c5fd1fa523ae2628f8a91d3128c1e948e18bfa3e2a46dc45b07bd1f963f283ac91b3222440e48d3805e0f92466c6031f2122be1ea83d30a7216642f948ad832601c2455c2eb05c1229620288a189ae0f52314c6cf0c52087244ec01d0f25225611c823491270f4c1eb840509ae0f943c180d6912300943c948878f262024170488580321e5243fc62b0c1a47aa43ec2f7234921ce30190408b4712bc089437d85f6083a0eac5a306fa0752229c45307ad026e079809a90d7006c4174869894e0b5c344486589fa115c20148638852467c412486186f61d4a42fc12309ba0bb45f1485d804a03cc00b86c90f56026a42dc5ff202906d61c681b490af1e7c45f485385ce083a428c425108b1014420c43f07a520f64088784904300b441048378c06403241ac415006e01b2419c441084920c6172882b9016210a412c55d21c9208e30286012015208622e83e6903f265440b481d8da212fc3aa854d0e7520562c985748ebb07b48c1440d8a621032136c77304d91bfe3ba86fe8dfb1dd437e475b8ee21d6a3acc7710eb91bee3b887588d031dd437d410583e204120f7c7770d0106460f78190831b07bc0c6418f83de063a3a3c7730e8d1d2e3b9874a8cfb1ddc33e47e590d21f923cac8150f29202e40a880a8fb720543ed47c5902a1f123d7c8150f5d1f6642e87d88f87) (q (ReplayFast.packedGroup 6 0x2c56016845d105d2c4e16284a1050d204e1978537031e204c0814b11817a0e340ef4b0f866647ba586c32f0d012c2e01981888ff304843fc4b09889a0f4a583c5410a72100214ac5970ae90a4e149829504d52c0e045847708712c061f48ab707a616641ea4aff8c2246da57ec62d08fa10e257dc03f063208da57cc2d104152b3601a8acd06760832566c06b04de2b3257acaf508c2119480d4af5a05611748104af3874617240f346218c1a1882578c7510d812bb613e827f051a0a24549c2a304d50f2614783c88e8b129c3a2827b05121a221e4c27b04fa0f245494ae98c121a0a1b8c59f06e12b9e344866e95bb16ec395876895af18d41d0839704d12b3e2a3854307a92b0e31a8399072209a2560c7350e761a343a94a97811a18d4544820f041609f41b58a9686e3152c3a8837104f92afe2e2839d0ed12af604686350cdb2aac52642cd8cda19dc1668688957316dc178853b23e92ade10c85bf07aa14e41784aab87ae10ec1e985410b72164425282f0954f18d452687a107fe100c4c0c5b713012a9625781149547170c53d4a93851e1f2453e8a93041d25262ad89488cf719ec3a34aa18d161c2a549c36b15252a76317827a952f18d4462827b07262a4e164826a9513083c19c820a950f095c1054a7f84ae083253ec28f0f920ce410746cb80861b2a52fc24f14bd0ace01d860d056608da52fc20b06e6083252bc521030929460218402949b023421c4a1f8ab612fa4f3c28d22f60dd410749e58b8a1daa4f0c5c5152d094e01a8253045d27663098a7c92870224152803b0c5e18344a180ac90c7141443149c58ade25aa4dec27f06da09ea16bc29d05ae0b4c119800f04f526d6317860d0ced260629d82bc92fb118421449358c26010c49a496d86a209f249ac233126a09fa4a7c44b08260bc24a2c08d0c6a184c0218269128708cc49ac27b072224c619988ae91a709fc457827a8f9b17d411b46b18c5e0a9c30688d30f9a18bc153860d11a61ac41cd81e691a7171c2e48676918b18d456b48af859e0db413548698ac21c7a3e2c4bd0f8a21523c6c233045e17d41c8827e8ef700ec3bd477f83f207dc01a824f00d51df60fc81f30ef70a94072449b8c1e126a3bcc1f903e607dc4a288c5017e24c23a2c4a70cbe29fa365c61307fd1ac6153860d04fe003c11b465189621a0a323c5390b7e0bc2320c6090ec21ba2310c66f0cee21a4119461f8ade10ea30ed0eb21fe00bc46986cb043917ce1bc91ec8bdf045408782cb15b917ae29e870a8ba7173c2e885d30e260e1452b45e58252146c34984d08bbb0d04386432986521a74340457f8b820e7437287688ae318d413f827b06da0b4414b454b86f61d421a1c54b0686067a263c2d90229127e8f58752893701042908402892724d4526812f12d9111635883770bf6061e31587508307060c00881868817066c20d806c879b1a448c643c9810a09ec1c9827c877f164c2cc84d2876f02d405882d10225017602e8a5086cf0174457430980ba260215ec05d0579086602e8218860f01748ec42f180ba17ca135c05d0799025e18483b9060d01768a3805d012e4444346914a81eb00b41f140a78a9a025622b843c80bb017432880a701ea09ac04a8d6305e21a2c88742f19ad61d5c58b409585e2025402e84450bfa2a92178c0a701ea131a04ac26b0d16180c8a4405d80ba023413585f9077e0edc4a180a7008601740468015077e0edc1aa8367096e17942ee857506ce09ac02e85f915ae025415282f1011a19443bd843b2442157c0bccadf146502561b384b70bca17742ba83bf076e0d5413585f900ba023421d817906ce0f2409284b70d2e0a94053804301ea19443bf8ad714be488424980950e261c4455e8b53135a102c0df8679192d124e8bc805c879305e41e4826b0d1645221e4c60302f10d9e0bc80a704d60d9c34586930c410f160d389b286cf09ac328877b078a0efc1db83671a921a3c09383051af633ec64f83550e7e0bb41a78af086cf03d41b381291a810d9e328861f025234ea0bcc0a700860174046801502f204a469e4179877e0edc1aa8cf5022e029c07a8d6306ce0f2425e8855101612dc328877b0bca17742ba8179069e2b0c5ab8757153a35aa1e4ccf5096e09ac328877b0bca17742ba8179069e2b0c5ab87570d3635ac3458d6686cf157c32841798ca20d3c0bc426b8e8a01720bcc6510ef217942ee8d3d0aea26d20a8cab715721c4455a40f580ba18b455f405f88ee10f202ec5710c3a05e402e805f13c21dfc3bd87790bde17942ee897d002a02242b9873504d609c424d815121fa122c07a849f0926191c3208ba482f3017c4f085ef0bca22dc22a405f80be17bc2f28455012e17ac094812522221a3427d83d680bf045c00980a713c215fc04b877b0ef217bc2f285dd07920efc3be8129024a15cc02f91ed222218cc39a868d068a0d9c1ff840302f205dc3c689bd01f208dc11a8265155602ba3c6cae90c390d9e30e8ae90bd61794092812909f617742b98117002615fc2f789bd0f1a2b3c4a7848b04f605d41b381c6937b17ac2f284fb0ef6333c66f8c7b0aba13745538bb28efb271404b91110d1a25f430e85eb0bca17741e283bf024a15cc8f684fb060a1df4310855d0afd1df63be8bb113a22bec35489bc938b15fc04b877d0ef617ac2f285dd078a) (ReplayFast.packedGroup 6 0x1c3c0a887690692141e36a86d303050d363fe881b0a0d0d260a885e7077a1c3c3a881f303ea0d241a681af03521c544b4434d8e1e177c1da87690d8a1dac0fc81f50e220d342a98675034e232c2508495135e196c4d34553875214dc19785e7077a1c3c3a883c50ee615642a981f903d207d42f883c70f3e226434486810e821cb433e81a711960b144d7467d83f207cc46a82c514210d362f383bd0e1e1d441e283a90bbe0ed43b586490ed21b1433e834c8e2307cc0fa8a13034e26c21e2c1f303ea0f1233ec1f903ea19d40d3838d119625fc250865d135d19d60fc81f311aa128424a8a110cb628221d4c1f303ea07dc49081a7125d0d361d383a5075215642a981f303d207d42f883c70a6e1e7c44c88810d121a0439f867d1422069c4d743498e1e177c1da81510ed619243b486c50bce0ef43a881f903e607a42f883c703ee1a243898349141e23f45ab894116aa2d4c3b98369065e14dc16284a10cea053491185b103b2040608081bf03190d260fc81f303d20d241a68247034a28c451988dd0e2228ba389c1f903d207d40fb89ad13a627444688929139e0d241a687118ee60cbc29b82c5094216c433ac89b11061a0439f867c862706942c78a32848f07cc0fa81f71266069449441798eea0cbc29b8adb0df905462f383bd0e1e1d440fc81f303ea17c41e3816302f21c4447e8151048e0b14326424783ea26b42f383bd0e1e1d445ab858f06d207cc50785b5071e1dc40f485f1078e091c2d888c10ebe1b14189864d8d122d4a189c1e903ee25040fc88fd0bda0f0c250872d0a6e1c2c5aa424783e6283c2da838f03ee25040fc88fd0ee217b41e181e906460cbc1938b0516aa2bbc0a98b5309421c2c5a686c50db62d243af8b4b0a4a215a0a9c5f1078e1a220a8c5e7077a1c3c3a881f303ea058c0bc8711135a2d5c2c78a0f0b6a0e3c0fb894103f223f43b885df03d217c41e386490d0e2d4c32684a10c9605445a18153090a122c05c824702d9077e3f081de848f14ac29a8b4b07d22cf20d0c10323861e020a9c5e7077a1c3c3a881790e2217c41e386490d0e2d4c32581f911fa0b14326875703e6283c0fa89ad03422d5c2c783690b6a0e3c0fb89410ee207a41da87130d321f9415b8211048e29741108b05064619d40a98312848f0b14027832b0b62091c45986790e951f965a1864916c207e447e85f1078e1a1c5a982c503ea26b41b481f7128207cc50781e901722ca43f247138bce0ef4387875102f21c445a181f911fa17c41e3868716a60b140f98a0f03ea26b40d08b5706d216d41c781f712821dc42ef81e90e26123405c87e5854a1f9431b8d0b19aa00bc4c98cf28fcb0c8c3f281de8e2707cc1e383b503ee11dc15b8b630e7e1c4c6b44b6383e607dc6bc87138a420c7c0c1417983e607d438b871302f11c460f981f50e220f161e28a1496c3177c2f88089011a122a4f0c44d0cd210ec581830707a5241631986950ade1e844f0873a8fff1414482458d81020d3c2b0858d0eae1ffa46dcb3b005e20b41f1478788b60f541eb8405087e1e1c46d4b5f814e12f25aec11902423c6a5adc3a10cce0adc308876c96b30b1c14b45978b2e47b22f9c5970be52d462a2819e969f0a94119469b8c5e19c2297c52f0d361a02526c63514992d3619e86b70e190b461688114968f01f408f8794968b13bc27a82f0968318bc156827e967f048c9034a498fe626045244b3b805e1e5259cc7b101952cde20084a508052cd61b98300966710ec251843c9663164c22a4aaf882a2aba597c02508c2245a596c84308512cae2e4876895c70aa414f826a9557113421b4a6d8c6226ea219c431085610cc55549318722083c498820c8d43020422d8a6d21d1191e2518695077e1a544b5864709a50386316843c80cb12f48be871c801718d41d7835315ae2b02003c5e70bbe038425b8573165603842a68ae308ae1a8426b842b0016001c1e9840507c6019441446a18d422b8a44ac30d112a0812595cae3085601d4595807903f207d40588c2496572b8c215843116062cac5964ae1878607cc1da81f7008205fc5708180965b01f403c8c14965707e40fa807501612b8e03a8ae315ab07e40f98ad495c707e40fa8ae318b601dc8bc8c2e95c72b8c0fc81f522f201dc2fe8c32964b0d141714b218c1a0a9c3384ae38bfa317a56ac03901cd068e5fe84071a7103865928b210bbe0f0c0fc81f3077a17c41e383b503ee001c03a807d00f230545238b290ef615bc6128c21165630dc3b58687165a115c07080e50532068c4ef823904361fc4036916f15c5277e0fc81f700d5068e03c8c21184a30bc2f683c303e607d42f883c717ce098420e8241080e25c40d189de81c330846128c2f0bda0f0c2f883c7006203845f38261083a09042038ad4965b30846128c2f0bda0f0c0fc81f30be20f1c073803117ce098420e8241080e29a4531864b14c92cae0fc81f3055a11f40754b2983f207cc01e847701cd2c965928b20964f07e40fa80ae964b07e40fa91789647311c3028c5e96430204590417383e607dc0948172964307e40fa8079184e45ec58fcca90c0a349a06ec60901b92c76231879c949f0da43a3493d93ae0b9247ac1f903ee293c49e804f11e92c6619a82348d5f0ce4198823481db16442db86ae81d703ac00780ec962f01ac03884b30755)))) (q (q (ReplayFast.packedGroup 6 0x141a0e2c1f303ee070e2c381a1030504060fc81f5034e232c25087770b560ea40f486490cc6199c33589a7017e07040808711034226ac295816c820314dc08041c183ea0ef42f385810afa26cc4d481ab87e21d4a080c1f903ea232c25082c50eee17b40f485f10f3e1fdc2ea88811092053414384670206188c1ec8045083a2692048c1f903ea023c0d388cb035606b41d4815103e60e9c1c781d9071a0e240b1897f132e0d1c2c389af0e2212844098047009e01243c9896f0fe2156411082170aa6338c3b0865c811f023c2f883c70c9a07dc047894101222d5429b832f048e07d44d681f911fa07cc50783c303d20f1c16284a1038604041b08365038207145778a8f232a011402791bb14b9070e0fb894103f223f40f98a0f03b20e341c48813156a2c14022804f161e2972080c10109420b1439683ad038648ac0c64101858a07740ed83ad044648ac0804091848e023c0fb894103ea07e447e81f3141e05442f6828501220cac191832714ba2c1457781530b0e2d4c0b184a10b6a17740fb894103ea26b40f98a0f03d21a6435b86b516922b7c2c485310cf5091e04781f3141e05440fa83bd0be2179c1e387770ee21dcc5f28b5302c62b7c39086870cb2127a048c08f05760a1404881f7128207d44d681f911fa07cc50781510bda0f0c0f483ad23be48ac913826d14ba013c2068b49048e1c32136c08f05760a14048815104d90aee0f98a0f03ea0e3c1c481630b0e2c12142c1f5011e26b40f98a0f077a179c1b0836915de19d456f426d83ee25040fa89ad03e6283c2f681e9075a477c91592270bba091c5a48531025e0632123c6990d662b7c2c78746812307e447e82c502a62d4a047c15103f207cc0f481f5048e0aec0d2835b11ba023c2e585d10b9e14c42958537145628b451880910342058c136828505e616c2142c5ed03e60cac19389e313f21adc2ee426d8bda0f0c0f988c111661d6c36287090d321acc1a441a18bda0f0c369870a812307cc0fa837f070a27fc2c38162811f07cc15d81a503f223741ad824702a20f0c0f481f5077a09b44f1804f05820cac1898163034228bc3bb84a106b20dfc4ff8587146218940479195020a04ac09687b713f2474c39786ff050a1a640fd830a811f0cac160804f03e607d41de83c7011e02440df879703220a5c3e581fb05720a121acc32b0582013c1d683590446118a0d0c1f903e623740f485f1078e1a1c32d8347144a03ac4f784950a060e045ed81a08627091c19581f903e6069446e82c1009e0d6c0f485f1078e1dc41c283590b620eb40df88c1044604142e684a10eb228bc324868684db07cc15d81a503f22374123815103d207d41de85e7070609b41d28323065e0c9c4ff8a3113f2054c51784a10b0e058c32f86c50db628b42d7875b117e1e7c18986758d6a1d4a32fc5ed07861c2a2c3c5ed07861b54385426d857606940f9815103ea09b41c0837f070a27bc4ff816304420d1c51785591466154c2c3865d87860ed419045878ec218dc6b645538bbe0ed42a945598bbe0ef42f383b50ea21d4c39085590eda1b8c8f545538eda1dac34885078c661ce21a3c5f1078e1974343426d857606940fc81f311ba09b4179c2c5068d09b615d81a5070607cc1ad81510bda07a42d888b305e627e41368a310bba1a6435a831306931d1c519426d857606940f981e907060d6c0a98a2f0b6222cc44d83bd0bce09b43a98699069109b615d835b034a05440f981f5062628cc13687470d3a18fc34c89f90f7a1e5a231c1bf02090e0e0f98777068f054c51742f383e60aec0d285f1078e0bcc3bb8689145d0bce15d8247025a0d6c0f4879d08c6063215dc247078607e40f981e903ea0ef42f383c703ee258c46883830576274c3a98699068e1ad4359899102c227241ab8327026614c45ee835912e6054c4e782c50f3a118c8dc819105e601140fd826286b3013c1608b1d03210d1e2f383bd03ea0aec4e987510ea61a340f989630706091c2f883c713a21a244e785530e42141c1ac8357068e25e44c885fb0b0e25cc3128cec8b0f0f0c1de83c7040e0a5c12d8085044a09fa283c1f503f223441628537065e1dd434c81e90a0d156633391ea8aa707d415d89d30bce0ef43a887530d1a14be319873a8a0f16c444d83498c2e1bfa15dc1f303ea258c1c1824706ba0d244e8873d065e14dc15d87350ee607d40fc88d10bbe07a42f883c7076a1a244e782c5094216c444d85070dfa460436286490ed9141e0fa83c70be21a2430b89ce85771dcc0fa81f911a207cc4b181510bbe07a42f883c7076a35b4283876902c616d415d8689139e0b1433c8a1a857707cc0fa89630b6a1dcc0fc88d103d20aec4e782c5094216c4396889b0e861bfa15dc1f303ea258c2da877303f223440f485f1078e1a1c3248759117622fc46091d30b621bfc15d8743130a1e7c32f84951385141e36281511ada1dcc0fa81f911a207cc0f485f1078e1a246af89cf058a188c31e85b1136e212c44d852f079e27221a4c35d0ee61cf40f981f512c60e0c0fc88d1048e05442f683c303d217c41e383490e6a058c6b686890e161c346af89cf0d8a1a6433c82c50df622e446092270b621d1c193858713221adc4e443498e7a17b42ef83c3076a0d243b687690e1218ac3468738869307cc0fb850682a3177c0f983b503ee) (q (ReplayFast.packedGroup 6 0x1f1a081c2c5094207042ea814d020507060ed91f3031d06c6250881f0fa906ae160804f06561e0415c8248835302042ae8b3e8297052c3df800c8343021c21d41798a0a224a0b1c60d0ed9054e30885fa82a327e447980bd155904b630480f682031a4c8c4409188fa0382047c4e90ea50186140827c809317b41e181f903e607a40fa83bd0bce07dc0a8808f012206bc0d4891d118e054c4b287770942018408086490092058c0e183850ea21d644b488b9116a16041ae92270fee1d1c29b86990e1a259a024c1010c9201840fa808f012206bc0fc81f30352231c0a9896509421ddc0d881b303d20ef42f3812d009205e458988810f3e16042be896912be1d443a9872107e105e60478091035e06a4096810100c207d40fc81f3118e054c4b284a10eee05442f683c303d20ef42f381790d8a1d843a88d6d12d216041ae863f0ff61ff43cb922723a61d1c34c870d12ce1894194894d0f7a254a0bcc1f503e617b41e1870b0c2e259a024c1f503f207cc46384a1058a07dc48e85ed0786182c30686090cce1994385895101d625744b380c118d6313c62d8c490c461894017861d0f0a0124409410183e607dc2ef83b5020205e43b686e10dc6060a0bcc1010bea07d40478091035e07cc0d4815312ca05441de85e715820702080c06103ea023c04881af03f207cc0d488c702a6259425082c50eee07dc48e8151077a179c080875312d216041ae817902c61cd41c28d6d0c7a256c0d085310a6a257c1e78958834307cc0fb81f5123a17b40f487f70e5a22d4191832f0eb625544b386c5134505e62f383bd0ea6154a096c1f503e607dc48e852b0a6e25840d08966820301840fa808f012206bc0fc81f30352231c0a9896509420b143bb81f7123a05440f48699020225a42c0835d0e8e22c43cf85310a5614dc4af896112ce1adc0d0895302c60c9c2e941018bce0ef43a881010c662b02080c5e7077a1d4434687210bf501860478091035e07d40f981a90bbe0ed42d285a90aae15542d3896102c625740e281f5011e02440d481af03e6169c4ae85a902c60ef42f3866500c20d741ab896912a611143a940618122023c0d781a903e607d42d481630b4e2574335895107021994330864903ee24742d289610342259c19785cb03f2231c0a9896509420b143bb81b1036605442f681e90be246041d686230c4a088c9158959129a0fa420e81ab008a01842bf8d1b020a064411b83df003a338c049cb3b105902460fc81f30be20f1c04888d503b2054c04783a901261c4429b81e903e607d404889570b0604b408081630b521e7c4408899065e07e446a8a1102f21bfc30187d482f307cc048808f01261c4430b8a108203023c1d480930e2207cc0fa809112ae160c2ef81e90be20f1c1da810103ba1a1c3b68a110d8a185c0bc41dd8be20f1c34481f301221924096808f0752024c388853703ea255c2c181e902021e7c4408a110cfa185c1434101811e024c38881f30122177c1da85a50aae15542d38a0d1412040450881dd0cc219940ef81ab0ed21b742fd41ab8ec206aa0efc1f307d211d450286231a4506ae2f685df077a179c291869502521ce40d584d283bb177c1da81c58eda1dac37086dd038a18c42fd41c58bbe17c424285171a3d04062f883c70cb61a1a049c12d03e6024404781f503ba024c08085a50b5228340d08162825b07cc04885f1078e1ddc0e2409383e602440fa8957011e0ea42f683c30a6214ac29a8a0b141a28140d0816302a619f4049870b0e1a2d3436d86b313ea27ec1e28363025a0c9c1c5875c812707cc0fc88d503ea255c04983cf140d07760f981f911aa17c41e381d989420712080c08f03e607d404889570b0607a43cf87fb1162211c08041c58d122842080c08f03e607d404889570b060ea40a885ed0786040434c870c820307cc0fa8957077a179c5278a150ea61acc505812f09c5024604783a903f207cc0f481f5077a179c0fb81a70b56232c08081630ee2054c4d784a101221d443a98ac10d3218c40e287110d661ad44d4898b02c215f429881330ff63214423855d09c107160fa808f034e054c4d785ab03e604040b1877103f2232c25085e7077a02443a986990ea22b0431883a9065e14dc30b81e91a461bfc2a88ada812302440fa808f034e054c4d7810102a21cd40e0cd6d1aea19e46af409183f207d404781a71196054c4d784a103e604040b18771012216ac1d481510bda0f0c0f483bd0bce19243ac88bf03861d441e285810f3e14dc38881c10e19070e1de85e70c562b020e0c6991172489c45f81e903ea16043a3879f06c614c44c586b7135104060fa808f034e17c41e381010d1226ba080c08f03e607dc08081c50382070c38841c183f207d40d388cb12fe02f425087770b560ea40f48537038207743fb41c183ea07e40f983bd0bce16042be854f136626a43a887530e42070433280eb09d2315a0e2c08f034e07d4080897f03f2232c2d583a90bbe0ef42f383b50eda1dac0e286c50d221c4429b81d90b0226cc3a98699161a223c0eec7e116210406048808f0b56069c1d485df03ea0ef42f383c7076a04043b6876b0d8a1a440e287110a6e07642c089b30ea61c8434c81c1161a2d6c44780b903bd076604783a90a6e0cbc0fc81f5034e232c25087770b5607a41de85e70f3e226434086990ea6) (ReplayFast.packedGroup 6 0x183438a49a78fe22ac238cc7570e3126962ae912e93470b540894997804e367a4c9c1251ed9262e4048a44930b04947bc497f8abe24324bcc02b00fa1e44575496fa37a241a4b6c37d234e09aa4b4c31115d5259e0928f6e92cb0d3c3fc8cbb01bd258e0928f5092c3163443288788fbf009c3ef495d810201f4773493f8aba24fc3ea48598b620c12284c8590a1112d61da85e7077a0d5425a42878c1e0044143495b8ab6256603f8b2e92af0bb42504287824a0a1a4aac7f1043922ee09488ba92a304a40928f60929f0c340c146ef87fe127c20146e98dde1ba24a6c1251e2525160928f409287289c5224941824a3d4a49ac1251e6524ce0928f6a925f04947ab481b8a9a206a490c59d076d24160928f2e86fb0a341be48fd824a36fa479c1251d49178e0928dc2886f178c2ed84ab0aea10da459c77f116523c67c9868b1f210e36153862f071923761a782e491ab18c48db449f864611dc24f8b0291970b9414c834504d1226e03c8e289103220444d48c7851e083a460c1251e4d22fe319827e917704947ae48b98ac2109a123c6bf048e1af2459ca5f1536093c5628235041a0b1c1cc86af04d522c6357805c90a7214c171489b8c5e0f22447c3970ed9220e1e48881851e2c9a431c2fd041d215e152838c90a31b0435d833d0bd5168e31885a2908f00945a34287850e076c423849b0b8e29ea2c0c62d0b01212e39e884a8cff18c433f484b85ce1b02424c60f12ed211e24d828701c6076a40fc23f00561ffa40dc43f04d91fae00887ea850f0c7c29082870a9d20561a282e48fd7120c156852902ee1faa143c235050e060a409c02b168d20361b583048ca30bb4170436f86de073216cc0110d0a194416c825100dd1ffe3c88ab08903120423882f08e0b1c1417247fd8aba2154421882509fa100c22b912e8bab01e4715438788c20e1a2d1c5a30ada159c2ea45a3887a168c21d47e5887a1f9421c46dd8fe2202436e821e8ff714ac10f46ef8dde0e744f247e588561b2c4c083128fc3090410d47d5810223c23e5c1291f351f1e26e84bc8f6f04a481c47b5825240ca3cfc08108ba19f4596479d824a3cd239fc1290e7d19e622e880c8c4b19e4312479786a609fa3c0c2ad0f011df6094877c8f1b04947a747818022045c009827f0fd60d148ae477d824a3d623bdc12502523d323bac3dd10491dbe09281291e351d7e09281291eb51d767b2812721451d660928f1e8eab04a47e3474b824a3c623a3d15508491d0e0168b4708ba210c9064741908629ba39fc1251e6d1cd622b876e85df0a640e3414b80f20bbc0a5472f80f21e52396c1cd06de0de413e426f80d609bc03845358fe2202429a472180f22cea169c2d30d1114d608b80130a691bee20286fa8e2b0c34311471380ee1e4a388c2a703b51c265b2821c81931ec4064470583761bfe3ec88088dfb00b48cc83e28df703c403746dd8a560b9236dc02d0dab01f43c946d3846e0ccc119467d805a19f235ad0f109751a660928f1c8cfb01f43ca467b862e08da053c82d10aa029a33ac311014119ae0c581408ccf049479c4663824a3cf2330c1251e61197e0928f648cbb04947bb465b8a0a0f9232cc2a503b5193611c806a8c8f08cc11b833304c519060928f208c7b157404084668c4b19540ee8ac68c470a9c11b461f8a0a0f9a057c0af016616848f6461d89fa0c4a2f7c40509fa0bca2eec51908011756043844905e211a421c45d3887a10e42db88148b4711cc22440b5815e168c05a45d186060dd40ad41bd837a06e22d8c37506e616c41dd837506e6044c05745cf8bc612322e6c37306d623122e5ccbb097516c605a84af015d113e1c8826a8893112422745ab846e0b2413145a9823e0b8a2d3c7610e61163e22d858c8b0f07dc0fa815884630c3411844e1810a13822c1c2a7137912762ae849c8b0311d421e8a490871029e87280a707cd15f62c885990875150e2a187048af70bac5224579810e11ac22484388ae30f9c2acc0a7097d15562b7835b0c8e10f22a9c55d010244ea2a7c521008210022a5c127116d14d617290e10a570d1414c827e89c70b9438f830d0eaa1bca270c2910445131e1a7855f2411113e22782f0896b15d402444a1869e157c48c449f930210f2145c28b054209ea233d2050979118e03f8850832314c40c841b18eee06c20d5c1f10355111603f8b14881b021c4f043f1920a09a21e6c11d0ffd0f161278acc875b020443143a78822253a1d2c08d0ae10e3649a89d8842f128c10b4385824a2e2a04dc01701350e0e31583cc87030a8c3c6437f85a217ba1bdc94513b10da601d8b4e84bf13e41ea425d84be0f0412e43658c5e2c821b1c53716190d8609490f686bb021c55542b392860aca1adc6310c3d0d66044877c86af02243bd43498d22462a1a3c6910c810cae15389b4865300bc10d426d8c6a09b20edc03f03b50c9e0448b4082e701040b9432381162ca2189c61314a10c2e1d18b2a85e7184c56842c5896a131a15dc39715b90ae62cf854a84d318d413442878a9229e2142c235046e09341258a9284db023421d424786f6166c3a842238c6625b210bc4a507a507a6232829b0f69077e2bd85d70af1077643787ec83b7184418f823683b30cec55941c59dbe3bf422d8ee8838717d40e0c44707a6129421c4191825e05360c884e3108e))) (q (ReplayFast.packedGroup 6 0x7e40f981f5078e07dc09988c3123a0f5c1ea820d146a083c02789290ae610ac1918923017e319a027c61303ee07d40f9891d008215740d783a9097234bc132892702de0352023c3bd07860c142f385ed09f6048c0fc81f303ea0f1c0fb81a509ba344c41a8c0b003204bc48f88c912a6013c02380510926263451a83d7034e06bc0d6892d93ae0b8a0d3c5df03ea179c4c880070ae610ac30e8b3e825f177c0fc81f303ea179c0fb812f037e24b461d81a722f215cc49d41a583e607d44c789f7034e069448c41418282340a5c8c1f503ee056a36ac3e90c2602a20a0c1410c262de425ac0a907d3177c25a414180820f0c0fc81f3076a07dc5708ccd0026045c0928c89106a2ff400c8b931a8e0c84188818307d2333418881f703f220d45fe83c3078e0f5426b82610032009c47a8b9105c2200c40490eb0f86087402a814087d333340fb81f9106a2ff401381f307d234e407387df18ae1b543f84b9383ee07e4570883517fa04946448117199a0f0c0f983c70a9e148451a81831a720c343ef87ef100e0b845c8c2e705d208346564ae7999a04946448117002607e40fa802f227a0e0c57387f11a7e00748b78c2b07c645e422d8d1e814307e40fb806b00da08e420280a0971f05cc0948b8d1556344a593c125191200640088117002600a41c189d115cf34fc0fc81f3199a2b9c62b8ad501ca115c14c83e70f0a001c03c8049185609945934ae795ce01f423283e70f092b9e2f883c705320a6c69f86090ec218ac5734b8d82e6146c68b4b89803a1e525c2cbfb170a33fa321c5f1078e1a1c2f6841d0bbe12146298beb18b6318c62f8c4f080e190a5c3cbf9189e25646874b8596fe348a5c0c40718b52dfe2f685df0be20f642038487083a03125bec7a70f092dce27d916a929f253c67f8b731a1d253e22e84651a550f9e01781f303ee43fc87583e721c213f44a74b7b806601b25bccd430bfe34e25bbc3c3077a457a49cc5ed0be21072473c1f903ee24e4473804f14812dd62f685f1235e10725b9c45b08c2313a46bc11f11ad09ce1de83c704e527a617385868b4f1a442d343f78bbe17c41fb86090919238e3d085df0be20ed48cb87310cca1db4307848c82c7177c1da8aff02c503160fc81f30189235e08c8c7c881f342c2fe8d06818b27a420788e3018a235a207c1f903e6103a5b8c54d16d70d1402444f3832e13cc0ad4b6989e213dc1784a578082295a5b3c34116c70b3c1304a8180622a025b0c59909f52be6567870a84ab2d6c11b839f04d501ce12a8af900e52d6e11a82c9046d2d5e2cd873096ab14fc2a284d096a714fc0c4411585aa04525a7cec31d92116c7604b4d873606125a5c03302fd2d260438014839b16740e64b418252133a59ec55d036d2cbe25783d285970b2c13d4b2d810a0a3c13b4b2b85120954105495580562554389c02b0e252ca6202825e889f0cc42274b2182421e4a3e2c11909ba1f1416e4629a35a43ac87f802f0a0a0c443148a2092af13744ab4adf8fba1d5c56f4b1d85622bea58bc4d702b92c560198193162d1fae18f803f046916760ac815d0b3a074a33ac0890fd60052155c5050ce90a8615582a0962718bc30682d70cdd2c468e285610abe3eda587c03f02fd2c36046863515d92c1628a84d495df023431a827a95bf1c7c44b887095b72b6c0ef4adda3ca15d256dc5750b262932568c6890ce52b1e1258ac6959b00ec1174ac78512082a560c68f002229442684ab58d1e134a559c68d0d821aec2a3833d0e152ab605884a901a60eda555c68f09d213422d3c62b0b4d2a7e2038a9e9537164429c85b705e1294652883d495272ccc8ff843c951f03c404c4a79904a467c3ea42199302112c10c843c94a30f5c4c084d2949f16e41784a49847a2ac2407c7b3101d28ce17389189463075c0664a2f8c1e03da465c2ff0419087e3f888091196087a4d9c60f1fad259641688550ae106d62d981b4927f00d44d94679824225922c4c121127d10de252843683e301fc33c41918b1206420d8c1f10361220e0428882916700d4459449f8116127a2aac6310aa90f161e083c48cf7022433d465182361942311c60d0c45160e31785828517021414545798c5a15e22a7c60f0a9d0ace159835980760d62081c1f1020528b60fb81f502b631e2515c03d1501289601d9212943700d445b4a15854e183411949b58e8a19ba150c2a104d5215e02183590112215a33dc61100760a941ac867b1369284e2fe8e92942311d43f94a0f869e3faa1e4c085079122060428880941b0d14505c08904f926d61b482a5136a234a377c08b08ee00f437744ed88ee13b2162c2c501d1220e319888294130bdc53f4a07827e075c502c18b030527fe22d83ac93f7115c35a49f9905220b44039113148a270c06f49f5805e12ec3c1c78307c91566282802d00fa15624f7c1251e2d27960928f4893c704947a249b394be1dfc1278ac5051226ca4f0d1ad121d156608b80130f2a20bc42a855893a318444bb46278c4e19522e5c5050b9612ec426885521d6202c52289c385ce0b6c10682392279172e28285cb01bd26de106820f049a0a4a4dac31b055e08da3b9c7710ee61c6a4d9c38104d526c64598e16935f18b409648798a0a21e24d6c84b0dbd26ae26b884a93531a2c8c9484b900e225c171884b0e39054e34581528e2b) (q (ReplayFast.packedGroup 6 0xf7c414880722ae0b945b880bc82df115c0d185e70bda13ec1f485df02de0b941a28049238e0f5a0b7c3d90bbe07e40f985f110121a9405e854d009218cc1ab848d0c1a0a9c88887270cde1d140b741a383f207cc0fb8d4319121944401880921fe0d5c62b86db01ea0064202806d17f9058e02383d9026207dc0f985ed0bbe148c0c181a70bce015409284fb022e0c342f8816300920d1417287a110121a941ea841d0efe2de40b78d791a5e1414412416f8c0e31cc1e68cbc82c7011c1ec81f703e617b42ef85230306069c1f48125022e004c186813100aa179c2a685730c6210e40b18345117e09f41108b7704e5058e0fc81f522f20f0c1de83c7076a0b9440487d90d4a02f45238907191102f625f84bd0a0a35e426e8c9c812b09cc1ea820d09ae28ca02ac04703e607dc1f4868d02c601540c184fd02de05fc08b80a90c221b5c04a80bd1a72334401789f50346228205ec04707d2058c0fb81f300aa060c27e816f02fe025405486d70c220e0c08b80130d1a07e405e806b00da08e41d483e5034620b46668d3f22262ac419482ef18ad0ea601785fd19a9068e1f2889310520f3c40391570d7e12fc173854d16d60b8a05ec0a90c22045c1ec85ed0be202f420e83d509ae12ec4fa884d17e643fc4854095815218442fa8383024a045c00981f903e607dc202806d07aa02f426b8095080e2fcc01786b508ae039c0a040958976213487f885519a230046468d4f005e221487486b5000e0254691416f83ee07cc02a818309fa058c1f4804707b217b42ef85f1004600fc01c8033096a0e0c246841d0dc2097c1ea80c511ae135c0d184bb0d6a21540a0840719a2323462d8019102505060b78bea80ab058c1f4804707b217b42ef85f1078e0ed418f8141007200cc25a8383056e123420e86e30d0e097c46b80c5034601541f740c58be20f1c34383c304c20ed415b80c51892318c5f58c5b08860904532864b14d105060b181f303ee050400981810dce12d20a0c163063e0c341f48047078607e40fa83c703ee0504035806d0472101412d84b5070a00542fa8ae722f60f9c2fe8cd1191a0ea461743e799aa324461983a9805e14d400e8079164105062f883c70d12058c02383d90bda07e40f985f1083a097c46b814115aa071c4d4829908ae0c7c18683d90bbe17c424283d3085601241a282e510061eec1f38cd519a2477466c414182c626a41e18163063e0f1c13085ed008e0f642f8841d0bbe0ed415b848d0282011c1d483ef97022faa1d4c047034617c41ec85df091a0f1c1da8163063e0adc2f6841d04be235c1f480a900ab0f0c18f83c704c217b41ec85f1083a1b6437383d509ae01541ed81ad080e239c66883238536353a0d6c3c3078e09846008bf3180e0a6c520886d1595015601681f903e61de446f86b500aa05be2328c0682c70fa4346804707b217b42ef81f903e617c41e381f70a4604c40c1803f034e12d40098117024a17d4113860d02c608b44ef868701ca2dd41ea84d702de068c0d68c0f17d6301c2828465005a1ad20d6c11707b2101c6ac8c8d18b6141400c8559088a2e120b7c5f107b2177c24685ed0a46031462b8c6b18c614142218b6d0c962dba0a0c0c51892318c5f58c5b0482299451f864f14c504c62f685df078607cc1da81f70a460c840c140bd964e2ff2023c04707d2103c05e860f015102f620781410262004400980bd008e0f0c0fc81f3077a0f1c1da81f70daa0c840c1816f193a46a441a84b506222fb430583f5192a039c6468261056e310c120829b147905be36a84fd07d200440098123078607e40f983c7076a07dc41a84b50c160fbc1fa83d501ce098426b82b709762154405816f05c60d1445f416f85ce0ba41068bf1188e00644234131817a05040f981f7026232040b7818302fe2d2c27e80230072313c5fc8019024617b42f88b4710aa1074477416f82de02f40988c81008e050409181f303ee0c340d3831f198e06b40c086e707d206be31891ea835b008c01c8033189e2fe403e80190f261fc457589af1a1d069e2f685df078607cc1da81f70a4606ba0b7c0bd026232040a083c303e60ed40fb8cff035a0c340b781a709fa06be190803f0301069e0a08131017a320467f81ad061a0c7c0d38cc6835b07cc0fb818302fe2d2c27e802317f200640d441a7826233fc05e8c81008e050409181f303ee05bc27e8181004600e40198c4f17f201fc00c87930fe22bac4d48d0e82df33fc2ef85e70ae6157437c80488263011c36a8ae0825f2e44028c4d713d2014205ec12503ea07dc0ad84f9008f050409183c303e607d41da81f7008e04940ad858709ae0b9c0288023007e010401c8033198e313c5fc80bd09fa060c186832105c2200c8758aeb1a1e0e0c1f440bd8246177c0fc81f50bce12ec42a880b05c60d14024854d000e15cc59f9179002e3092028c12303e607dc0bf8181061a13f45f14047808e3262027c1f303ee05fc42f8180808f05040fc81f5008e0ba41768cb91a26013c0df917b1875013e17682e91972179c2f684fb024607e40f981f5078e0ed40fb804f119e257c492813100a215342ae8d2f064645ec3d08c67187611d405e80f31306302c3bf82b680a307d40f9895f03f2233c2ef85e7139212f4003857310aa0c8c3ca80bb18cd013e1de83c3060a179c2f684fb0bbe) (ReplayFast.packedGroup 6 0x1c55342d1800e0dea165c0070cd90176003805c857b001c1b34283800e0c22139c007057909ae003830684b3001c1784227800e09aa0fcc00703ee10e421e83cf15360fea0fbc411088e0f4a0fac007007a022c1fe8a9b08790246045809083e702ac16841ad80fe117407ac02d103203d20d3c11107560b2a0d2c18103470cd40cf418d800e04a420a851907fa10042fb817307aa0d841df84a309ca293a0bec693232505ce1f583d282df003c036414188b62392098c7d7037104be2ad842681ff022c57e40fb901e1b22076c2a7153903ae0168792818b13a455a40bd8c1602a2050c60f2221025603d8832811f01e444e406b96fa016a02ac085246d014601c9212809f00bc3c88328800f001c67985fd19d9012623089a4808f04648b34007809200cc02a877f000e011c0b98ca70c02341a026c2e905b90126003804702e604a40f981f7009a00fc587831f030213f4186805117f200940278d1700fa01ac5fc8025023e02e42ef85f1068a0d3c0248d1b0a9a15bc67f8487170e2d1c195888d121d01ae08f893c80a307e40f98357189d013e00c80c5190101360238173000e0f0c1da8cc700a2015401c8c4f009a0c84349804f100643ac57591931a1d013e08f804707860ed402683210d8a05cc0038cc700a204a417082e70b0e32043288b8e809b013c2028007008e05cc02a8039189e331c0288bf903e607dc0c184c3004e01241a2811f00fa0b94401880921d608740268792809f011c0b98007198e01445fc804f00d617b41e185f1078e107413088f480d7001c023817300aa331c028812902fa271468d811f069e0b9440190eb0fbe341a02ac04702520f0c0f983b503ee03fc0c0404f808e05cc00381290bda17c420e804e80a3001c02381f303ee0c341888b8d0305013e6638bf907860ef41e380c5009e3204653825906020ba411e8a4a800f011c09483c303f207cc1da81f700a200cc5a5806b0302146c1908227000e01241de83b505be0d52003c0510786011c09481f703e62d2c1da80330302146c190877f028a13f41868007018a101402a808b01422c8c401802d102101560238129000e014401981f703e62d2c0c084fd07860ed428d8321028a1dfc2a68075080a01545918b1f005a117487183e080ab011c094817300a200cc0fb81f3169607e4035818107860ed428d8321044e088426485df0be2179c0758577230e1212028c047000e05cc49c4007808e04a41e181f903e60ed40fb8007001e01d40c0817f00da13f428d8321018a01441ac8c4317d6015408d80190f2a20b41f783e480a3011c094800703e607dc007817f03020c3427e807502e600b4028841f08ba02f404a83450092153407683d1087e023a05ec0c503f207dc007806d017a2fb2062c1f503ee13ac0ad40bd818a02f402440c5817207e40fb800f00da09c41ea8b7f09d6323204ac4fd023623fc172405183f207dc007806d07aa02e400784c1009209c406a8b84800f011c09481f3077a0ed40fb800700a2060c0bf8b4b004600e405e8049068a0d54027869509a613a427588d7018a03ec6548bfb1a5e01f404a40fb89fa01fc22e80fb17da2fc4010882e81f721ac5358c72818b2fac6238c5318ce020404a40bd81da0f52047c45d104244942114051800e02f402381730252177c1e181f30be2179c1e383b503ee0c84362851b0d26135455581810aee00e40198383090e0adc34388bf009e444439582590db203ec32180c500a2180c66a4007817a011c09481f303ee023c28d85e50d26060c26a8aab030213ac01c803311ae008c1de83c3060a001c186869303ea07e48bc85ed0be20f1c1e9842b085e17ec06e82610d121c3437180c5041a0fbc050812f13ad023e05e804702520f0c0f983bd0bce0ed40fb8321030605fc01c84c300920d541ea86330d2a023c471412f878e0ed415b812f035a006400b8c18825f05042328017186d03fe0bf851b064102f602381290e91028646b82e105ca0d14024856f01420ba41a78ca081430f0c1de83c7076a0d3c6604055805200b45f54051878e0ed415b85df0be2121c4a781ad11ce101c191404f83f207d42f885e701fd011e02a8b79009e00cc01c803f017a015402383d900a102568a0801b13ad0146008800f07d201441c185f507ee028421e854d08720f0c1e382610bda17c420e83b5056e09ec1348345012902862f685f1083a0f0c0fc81f5077a179c0508587060603fe1e9917b08a902862f385ed0be22dca027c13100aa17b41e183bd0bce013c09284fb060a028426e82ed0349028664685fd192101464bb83e8809f05bc0238131009e02f40f981f702fe0c7c1f481810dca0c3427e828300aa17b42f38051025e00bc05084fb031a06a407f8c85000e29b20c6cbed03f20ef400b8c1907ae48f4057416f817a07cc0fb817f063e0c340c084fd0262013c023807500a200bc05080ff025e2fb400b808518310146516805118f103fe0918b3f0f2615344048815009103ee66e85ed078607d41de83c703ee1c346a9816f18160984203824112e224dc5338537065e1a0444c922b01fe063407d8a4a82df07e40fb8b7a82630154098416388b61d1a098cd650bfa354a05ec055008e0f642f685df03e6179c0fb85230262060c01f830d034e004c08b812509f6058c22b81a302de35e428283d5080a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440098623054e03b431782330da60d6413f47e1804e1f8240bc44100f6156c89d44098b0a205c204439f84c6097419989d887330e7c1cc817e946717f47634a2d88ca117484749fb9fb63eec22d8fac93ef0ccc12d49e98c0a402a4efc6051c1d22663028dc086c748ac44c836293af18046c6488f8a9a44a23fbc2e9110d142628487f68587170444741ef858607ba4e4c7390b761cca371c1bf1b191a063008e2c84871a0412186e2936f180483044698b72159c23482588647106c1ea854500d90c26180844708960c8c18487a0931f010459b431b824215744ac431786360c5c113498d8c6215bc21a49838d2613524b7c55f12de1fe2252c3d707a6129422449818c6a0f220f9c2ad011209ec0f980e88a87176c316854292fb010c309823292e300a400b8792843b0c4410e474d8e9a1152437c46515620a6c3f6886f0ca925b673489538bfa399a0b7c19302dd224628290f48817004c29a419b806a106c205819b0222094403846f980362242121c23d04863cba359c1e70305150e23c82cc830f150c0c346819b7e1a046d9454395d2150c1ea8ae90df21f8a2a1c6b30a851d6e019806e830f1d6c0c383830d051d6e0c3875b0d16254a4afcf1d0bfe3c8a4a9c68907761d3a3adc18723261a0a356ce4f0bfa39320c3c6f90e161c1c2f086ad0bf61a2434183bb030d0e3e1c7875a84e709cc2b68228929f18c421a493d88e200f420883fc927710fc8a84939888e0962190c6310cd22c2440084a5064124de17f917711962d9c35f46af96b608dc3578814926314442f9c4e704b102ce03c9168816302c42f980b2925312ac22a45318bee1afa0a6c53102991b9e30786e6924f129425980e6924b1a442fd860f0839248e27583d4923f1a540e641ed83262d2a0f5c1ed03d62cf248ec087089a10ea3f2c0870fc911be23f846e8d970bcc25186ca8977141425d422b8bee08d410682330456082a0f8c54d03e1243e1578afa873b38442fe8e1885630ac4310839d046d214e1478005165a0d14429490b93ce02ba0f4c31103d123fe40a820e91eb08a41eb48efa2de44c4231435d88061cdc1ae48e980fe25f2064c077004a03cc0648784808f01e4017804691cf075c27e818880bf022c02f48e38c1e145c26a859189a2100c59b85b90b222c1c12c440f807e08ba1d1c3a315e50fa604383e887430dac20743978512089c1cb83a104fd237e16483c1076618cc1b348d78b7e0af2469c4d7087e1622467c18303ae06da442c011002618c48f581c3079a0c84227451f887e29e2227c51f08e60ff2190c631079a0f3c2b6843a86071824442422d8022003c275917f0bf210ec1ea83cf09a6133c2fc821884370cc419083af06050306060821a845708ac116844e9193083c54482c91029228618887de8dab182c450920308261b52392c33f04c117460ae83310ba112c63d185a1002a083c052837503a5053e2b3872504b212c40a748c38c621a348d748b194f6062208ac1c7022a03ba456c033115922be04683e68ba317440ae48a180820ffa44eca9102b50306060805a912715bc26946cd824201e400b86de864b0c941eb45af8b5e1b32446c36b07220d52442c7610c5619ba2f3c6310bcd21b6092910890d70d541c9827a90bf0e843b4483389ce0f5a2f8c027047a0c442f848198622221a0fcc4750c5a07dc30584e709ca07e412c800f0a2228423b5c60b0bf50d661c8835886db0db42d9c353044d12563b589af0ed105b62de81e6817f07ac24a80bf0b6605b20f9c4af03e51b36366875a902b0dac1c982268d53048c4039157112e0b8c25e86a90e392046021861304662b64106820b089f0e64227442b89ca09621aec80108560d72407c26b08751f9631687bb889a0b2a3dcc4e5235510ce2748432822b12a408a477f8a0a1ee23bcc121240d1d161dd83af04fa09dc31782b681c702240f080e304fe26f41aa4709894a096237cc3c10d111b9e28e84028dcb08f412083111fad1b8e78982411e391b5628f82588d0f18046f84681847e36d2336c23f1be119462e185228c9f18046fe464388920f522f8c11b05d21c22237c46f04b117b65a681e68bcf159c21d45df82460b8a2eec80b0ff90de61dd83c10609073609384eb000d028e009819302b2028c1bc81cc87d716e42c884e507d6096413588e88b93004c00784030bee13420d1c181031215140d145a3808217721d1c5870b920e8c33d82b30ed9161e2e483a30c6618bc3b54581824a064c0c04559900219a426b89fa8aab02240428d80894716fc1e984a3057914d634784e9000d13261dc83390b39130e29c85228983048c0ac815b05ce135c5f144b58c621bba003c00709a1124e1eb83d5087e2b4a240c013002203a2003c00714a1113e00388b08543001c1504449800e2da2221c007152510ce0038ac0885f001c586442b800e2a6a207c007089d0866003821884ab001c12a440d800e26da1fbc00712d90e36003838c8793001c1e443ef800e1f921f5c00709010fa600385a287cf001c2aa43e5800e11221f0c0070b010f360038b44850b001c14243c7800e1032149c00705250f0e0038aec877b001c57143b5800e10ca1d4c00713010e9e003893086f7001c5804367800e234a1acc007115d0c8e0038ab88613001c55b4307800e2a5a180c00715790bc600383a685df) (ReplayFast.packedGroup 6 0x17d42764377924e28aa15cc2b90ea20ddc10748c386ee1d4224acad70929133e2758127099d224e274868f099920361078a89101901c60198070910b14e42f9436786ce09ec4de885187660a5a285c5110a1616dc42885110a1616dc49883d690bf07dc0fc843490a310441e94833816e2d2240ac4eb11ed203e34788510b3e25d23e1c45107a5114e2738452858718cc28382c30e61127e4dd82c312f511d63188b03093e11d20afc1bd02bd1d1620c82588e1316dc273898d0e120f4a28bc14f0a2d1cee5ac88be8dcf25d449489888ce3102c4ba8219131116de225893888d32934234826c8a2f145c16145638b6e16fc21a454390660962287cb030b26017a23ac04108ee113c22383fd0a1e0962141c69504b20a0c58243ff86c214642fb920287f7007400f80171b6507e62b48a68829f11d4305862d029e07dc0fc800f01c210e42b4856305e2096428583fa83f307e423a860b07fe28442a183d6859b19c4166414f88ea182c373814f01c2003c1ff8a110a87182c17885c10a8519c642f87690ce20ecc51b414f8dce164c0a7860b0aea1c662dd85428dcf11d43168435029e10e40078a110b6e2b720a7c04108ea182c1ff862d1126053c21a84ab059a1d94178414f88ea182c1ff8a110a7618b42b6814e8b631804855430b8c120c2a206c013044e16c4206424b84960934113432f8496093420682fd044d063e197818e8d8b0094481464b87aa2d841e943398c0a428a0b0c339067e058226cc5db0bae11543a8856d0c621cea218c08b01fe024423e85930356078c2ba42a98622087a14fc67d014d06462828820829b05340c881331321017614f82a900ba205450543df8b8a1da21d4c07f0f25033e0c9803302de01c416a80cf04b6079e1d881e68713178444e435d880a153a1a5c57f157e100a190c12305b314144b241f1955603140eac4fd03e1073e0eb81ec835700e40774173852202143a240ab815627720b4c635027f28fc236857c816f0044009844d10022c2409f80b701fa05cc583841108ee11cc4908258827f00441e385f508620d7205fc5f50026070c05f8b09089a19a42be880e817f004c0e183210bea05a408b813f080a06ac26b83d7087e112c10c86990256073c7d58cb11c9a06fc7ce80bf005200bc0168dd31f163ad420d86110c1a0b6412c8fd71fa611ec282843d1382272c2dd864b139902fe03c801d037e136426d81d514ea1b7c00684b90fae1ea48b481b701320d2c05f435f805200bc6e441d580f2007441e41ab8d3205a47d5812b027e101419085f5022e004c0d585050976213487f83df08ae10f421c85930752073c1e789c7037e39320d5c3210bea045c0098e4d1fae01e400e86111f162cec46d885516bd04fe190816907a60f5421f84d70d8a3ad47d5807d022e00b434c81d50dce32c47268fd31fae2a5c00e81bf011e119430887c10f0a003409f81430fe23e2c3d887a915d62ac414d80cb019a02741c4835f03550756016850503aa3932373c6091fad1b161ea8f9d0d8a393434c807902d23eac017832109ae004c0e185f5022e007459d86df10aa1f0425e82dd0a9a0bb421e8fd508f60f32362c32107a610fc1ea84d70026070c0b48011022e3eac7268f8b1fa201e43088fd70976213c30187ab1faa097c1e68f1d08f6078c00e81bf151e039a0eac07903a915f60098801161219a41f0c57d0a820cde23d825882d305a4190c1291f8905a60b484d700260f5c1ea880114ee0bc423983211fb218c4139843c8643004c00883e11fa605a426b83d707aa0bc423986e71fae23dc6e988011c9a005c03c8fd1087e045c2af83210bea184c21e8f8b0b7a009c49387951d6a22a442e86450e310c860b484d707ae0f54178801108e60bba0b4cabd02d226cc7eb8fd50d16465a0b4c16905ce0c847ec84a11f390c860b482e7157a3f5446183211f16393434c82dd1f3a1f0c4c541d5803a24020b4c01300220f847e98abd1faa05a47ec83211c9a230c7c581af0d1a1b1434c8125110a06fc7ce853114ee1b04188833703aa26620b4c55f0eae1fe442788a302d23e7255ec6031fa12ae6209850b08012ade00c8dc8956b00646eb4aaf88f20962556c33f16312a9e2ae855f20612a6e0a48834952f01dc54ac01d0dbd240e220801d0aa51f1e48187c6952715743e34317862e0a12548c7a302c129c61208ab087830f041dc829714d721ac13e4a698ac609621c3c07f05360e1a533c00f00260612529c0db14a52996021861311af2abc20a873711ae0ffa39bc2170e6d045601c8114829704640a541f38c5e07ca190c0870641066e2f4819a856318341584047803a011a064c01701910e5e146839683eb11dc0fa4675807a19d2531c00f1559154e09085528c7b048431e41eb810207aa45cc0811171224e318876a89e7049427945b582460b821c7c5b5071d113e020844e8b5f1a54449438b871616ba2c0c0330b01063601b818c93ab182c4ea429d853a2c4a51ac60d14690d66199835894a3183458e428b8c5e0a2a358c2b30d61040e3bb81028b97048c2e547818c5e1e020a5c01d02951c1608f870487ef2b1c1fb4a4f8966019c4d14a4b806e0352523ca81002a01b40438a94924f004400980ef01ce249c5978a709483004400982ad01dd28fe31a8668924f0044009892714e528f63028ea6946b)) (q (ReplayFast.packedGroup 6 0x2ba40d389cf02062342570c6051ec927d630290be92f718c40178079003e2cec046825b0c023b44821897b138b0e0c81f497b805e007c03c86c90f66119414d85170ffe29d406587351be122be08b811f024222bc73248d5a2de1a942f04885822e047c09088af0a210d6e2b7869506b6074c4cd47799d0238ec2b791848e6b08e401986fa8bd3215441681210bc327d425d45c18c0a39a20e9c4470b3215bc2e0801303a5052e26b814a8b8315bc06289c5110a170453644e18c0e364a1f4c97b20650f8603c807d1c590ede304873484b7141405341018a0a1de2037c631153a01bc1f08a9d011a01bc1f484e1020217a42f0844d08260f441db84f123d904060378ae7153901be54e847500de2b8454e806f02022b8c12d84170242235403c868091ab180476883bf1e01096e0a781210c02096c20bc60f11a9096e03e825b0a2e40fc38490c484b737c43848e1480df2a7423a8a9d0ce201bc0cec5b708d101be54e8211006e023431885e9082e069c036c06d00de067446f825a8fff01f43ff43e187c21bba573c0371065143e3008efe88eb18c402f856d0a1e11dc581803d08ea0bc41fe4ae3803e006c4eb4ae1804e00ac4ee4ad98c0a3bea56ac44d0cd206842b684a495a7113449c8b089597009c6d04ac18996050a4c6c6011ce10b1e163898c957f0f845574abd8c622abe584844d0cd209ac0d04a9d8c022a721f0c0871612200433481c307c12a7630290668e1301f438449b78c0a407a080c1010671263615b83af0e7525ee08f8e8121523bc403c870980560efa370c60121490ce630083388ce311cc25ac56d0f410efe3c982a8820312d41df8101131a0d6c1fa897a820319c4305856f0bee18c40808013087a2ccc1fa847308561332338c56f0c6216ba1dfc6310ade0efc2d7c67111250efe2b78631123a15bc2fb8631077e0866009835b1666112c0e983d5043213321dfc6e10ade17dc4e285af0a721be44db83bf0e1126de2b785f70c62263421a866516ad1b862b785f7042218c43248615136e004c1ad8b330896074c53686e1099926de28d89c4934f04a445747098e121ce63b28a6c8df31804834467f8c0e40e228bc23d0df2269a288c605206904062d789c50d2a15bc31881010a22145a25ac7390cfe26dc25a8a9d154718047784a9d91aa18c42fd868d0c0242a481990a7062225a408f914311551ce631891eb0cfe1ce40a7860721691ce631891eb0c0e419228bc49f0b361ce428b8730952f02241568a9c9523135c47b4a518c36195246cc5f70bea455c46c488f8a9a0d823eec12922d90a0e09482828c8f02145c543df85361f7216bcaab111e031214ec03f054e18bc528864705ae0a741ef836482b3010c0ac862295172ab41314a8380860da415280890fda270632383b307760b3c1aa82768e8f13e412f83d7080a10fc3a3488f89fa223a3c3c45b0d6a135c3c344f383b60c7c01f8287093627042e38a82832f097c27c8125002a10041eb84ab083a17840cb84f3113a072405247c7823a1f1a1a5c69506952a162ad89169443115c19543dd87ba287a30ec61d143d21ee417887b122d16ee28d85ba8e6b43ac87f87610c5600bc89e8329061a0a641a487350ced25f61e686ba91f3252421484d7107614ce29983d48e830224436416f96761d02067c40502de033a461cae50a32230c3e740cf83da1e242e180ce91af116c00447ed806e235a3c8c791043916460ff8886873f23e43f6434b808214641b081290b21057601583a882b30a9c306804314ca0d2c4be829d073d028e0428193014605640ae8a8b04f127e60bf8aa30309187622b861c8e6f07840e3406985fe45dc12f806913ed147634584f9126d10060c98385024a13e41eb916502ba0dd405242bd8c1e105401b84010e6e147415e45cb93f2172a4fbc4f915220f5a2e5c5cb13eb229451049019202229441e46938622221c3c982e70fe21a4c10648ad8e52064c58b4729805e141425d89f5109a101487588ad0d2708e410e416f82de22b416a89f68b77184434981290bca0c7c4c186f30b762a1439485fa94ff0bd453f45678ada159c1ea874588361d12547c4e912ea29a61ea843f080a058a432c4051311110e432920683a71a5422a84e909ca18c42218a6c814b168405281d282d714645a040e782d6039a508c601217507160e28a11210e11748344a1188ca118482c49ed82360ba449649dd8c02369a4e6c2d30cdd272e49484d08fe7181c79f45ed8bda0602355c02f080e45c43f046a7873605b230fc1230d4e1aac03245f3805a187a1ffc041025214643e783fd07fe17dc20885bd0be613423e9c519025201040d24335833e0cd43e9447f88fe1fca4e3c9ed07a52706290818893770eec15b4999810e02c221ac62d086a11ae2358aae91670d3c171433788da0cda42fc3d307ae22cc2a0841c8afb15f4880454390be150a4c8c129013d1f4e09487d29317175c2ec84fa92f7004c4e24939949a09ac136485f89ca104c1e84543927207dc42f84730a8524e628585f50bf20f5c27284e707a61044494825909aa11cc00884028ea31d4458141a5834a0622461c4cf09d6049c2c985b914311c2e0948039034510ae2cc842a867b17dc298870b07720cf457845318bee14c446186ba926300f41fe492989ca07e21bbc9210b7a0dda490c05f0ea3) (q (ReplayFast.packedGroup 6 0x11c03e8a9d010a1e2c295807d0056180459088090c0a42ec05e854e8ae3181430390908acf18f426b83d7087e154a2b1c3110ff6037a1f2c33900da011c1358a9d07ca06ca21ac3831cfd0f96090802b164220243f883e5061e10d430589090c02153e81e90bd0af614e61c190be886b00ac18781210f2a210c0248a1087cb0f941c5860b12120e0c21a452b824200ac3ca88430092145c287c6051c09139e30090a88583181c16044db8c023a1a269c6070a1d13063038eee89731804774449f8c0e180482044358e261fc401583f5082f181c844909d082708fc10e43f58c0e40b21f2c81f0a2e0efc15e8e02877f207c813896921150e2e300908686eb101402d43738c024162187c4410aa50b0630090a684d7020403e85d4808f18c4023856f123a011c10c804703a71a542b7863109aa134c29c85af09ce074c2b184350a36127a10cc6950ade18c410c421f8b7e0fd424641f3802e2a7a09ec02b002e03cc203824100d5011e02388ae8207123c7e240ff84d62c22037c03900dd034e3008ed080db180456c404780da034c023406f88fa07cc07f404780de1ab4037806d0116011c436801d013b3c7c2fe8f1c808f01bc04e86ad00da022c01c912305822214037863102061a44090802f00f21e4c10f830d1676029c09e85fd024200bc03c87930fe23c7c6ea80470a561f8209ec30d09fa048401780790dbe1f042be813d1e39040e03682c101162214318810300de0b7209ec185037e011c0c582db0279027603682c1110a022c03786311502040c16e86910afa0f94036808b070a2214017812100de18c403c8b3b0f26029c10f8ae9061a048401780790dbe1f040df8047013a0b6c56042dd8bd23f5a163c0271bad0b06037806d08ea25ea124c5fd1ba9073e30786ee80db2af403640d99fa617f47ed406d80da023406c414388ca0a6c48d86fd061a073a06cc0d900de050c00b86ac82871a443188143029b37542fe8dd282870e145c5857d0bfa393c00e8f1e80db0364036888500de18c40468142814b0c44282801303261ca445684c109ae0dd405283d68287047c16e8e55003a005c79283851bb503663188aaf110a01b40378469011a01bc4d980d90c62047c017800d0f4a2c843f88b3b04221c3c05384fd0286087c18683491ca23f4c0a68345008e19045c58dd704820b020a6c8bf058e09f20a1c11f005e1b243d984650ffe25e414d80f5019608e4187840501e2014c124875b1ba90366318806f0716047c017800d0f7e2c843f88b3b1caa023410f80a7061a0c3c7eb83bf1bb60e143968f25037e011c1a282db04fa04f40a1873b09ae12e426e84db06e6159c0a64047837e13f4017800d0f7e011c06c84b9140d0efe017800d0f4a1b94160ca9f080e0302124c02f0d921ecc59d887708ca1ffc14d91dd01ea032c02982c104910e2e08f85e685bb023401782a98ae20aa2124c2490fea22d41c5865680db221455e806f04220efc318808d05ba07dc33881a7033a01b4575844914ed01b6209803700d90676338819c85bb391c16e8017070a37321dfc06f1366047c20b8b0100560efc578441780de105c01584699d6a17f475b441780de26cc08f8631164225ec0fb808d077e19c410f81a7082e3af42a7841305e211a220bc11f077e01bc3ff823902e2105c3728dda95e32bc40a784171fc52c06757814f1d712bf6723814f1ca12bc67d983831f5d26ce03c807d1c4d19364d98faa844717f42be409d805e1b243d58031013a026414080f104f6088c14c83bd009e06643264aed9ca200747904aeb87f6361400c8e3095d317f478f45718d4a45bc282857095ab005c72a497b9f56233e2fe8fac915f01bc7e285fd00de3f1a442c06f094917a62fe8fde8bcf2cec2f4457d817e17ea252cf9d087b17f47cf43e58bfa393a16ece47003a3c5a069c2dd0bb218c42268669094a034a16ec0870c620b7421c843d0ada0f9216ec08708f60cdc1f285e681a7021c2268669042e06842be80d30161057e09084d70972057a037c06f05ba18c456a42dd80de021c318844d0cd2085c0d080b105ba034c2be42dd957a01ba12dc02f225629d2037c06f036718043028e848207048401783bf024200bc12d850506220aa440582e50d4a06cc25f409380423902037c06f0206022c00f807901260ce4081808b00de21b400f8079005e048436f87c10d92330c318808b0f2a2c843008779043e029c18684fd15c206fc16e47798c0a40f216ec2e905ba04f425c818b119d1c260eb818287cf180471d435b823e3cda049c3e706b6045c04945c185d22062280c08b10d90fa61c18f6a83870a64074410380de040c457810307d2070a27fce810d2a1de21f4c68107d2008400d89d7011a13fc1c285fd1c7913fe1c28e3a87d301f401786010d921c243d98e8b07063a1c232829b0a2e1ffc53a80cb0e6a36320e1c5c10207221403c801f005e18c430086c916761ecc416810303863bc41f48607214e04b485284650536145c3ff8a7501961cd470341c3811a0d6a081c60115b201e400f8b3b011a18c4017897b12ca13f43c9821f061a096c30089f50692040c4ef85170c0a42ea081c079003e2cec0468631005e25943c9821f0d2213fc280830f0dbe1f043648cc30c0201141c2872d15c20ba40df82dd027a135c25c84db0ace06dc2fd808d0386) (ReplayFast.packedGroup 6 0x3343008ef1035215ec282823e819b045c0f780130a5603320f7c1ef01a6008439f845d004200bc2ae8303195e0eda0f7c1ef1546045c040802f1676210c2ae857b0202180411fcefd07063c020f7c1ef022e06b4202845d01022cec421855d1082108a024c049047e0132175c6010ef908fe300823b80420756302865e8093011c026810500922a8c3008edf0ace009c1f28da682cb182c3f64049808e013408281170026075402480cd8c0200ac1d488090fe21c3c06690a50c66158c0b240498c0200ac31e84d7022e02043ca884300920ea440487f1047618ac1c1823f0256045c0098563126508fe040864113e908ee08b801320d223dc1ea8a770c66158c2088925218907560ea851083df18043da41d5809a011c08281d5022e0204015879510aa180408b86671526407481f80bd2081075608b808100561e544218049103e1ed2082c10503aa008411d8021071607bc010879d004200bc08b878d128208fc1c1892f05d608748a985e087170084017846505361e34312896283ab04142be84b9005e004408b807d03aa0e2c1c181250b810756017807d0d921ecc20987ff08ca0a6c11c88db0df6032a082c1d5020908ee0928ea283df04947a641d5804218043c641058afa12e408b802b00fa1e4c3f8810507160e0c0ea860b1212105a082c02b00fa1e4c3f88649077e212426940cd810200ac36487b30f2a210c1d488750fe20a6c23085170ffe25a41a480cd0196195432b823b071e126445e91c3132a041404a81ee8af7116c4d244e788b6245a1dbc663070625121a5c795108626921a4c46124190136026806c8507139414140a588b621ea02aceef0c063baa026c0a50d2a073402a83490036008402680a5008e36ec30381f11b890156052891f009a0d2400f80210036360c02a8db886930d2448f80a486930d2c1a441a3834613421a5c119023e169a1a4c3b7009a01f401580a50692139c03e834b0a2e180432086950af618ac3b5838320d915ee34a9069014243121a5c07d0c82180434a8dfd014238521a4c07d00560edc05284e7014a0d242bd8601069640722bdc07d0a2e143e300903e86930134052850f06920d2c6f5450f80fa207c6f843b7809a01f401580a5008e16442ea811f0f0a15ec2e0850f047a0eda2c8c07d005615f408f85e70b81104e28b881f1c050136052891f00990f9e889880b0ac5052e3c290eb0622164410e404d809a008400f8033116e0f9a026c4130296047c03e802b014a139c03e811f1026190401586df0f82210c34a8033116e19dc28d85e50706135426b854d11d206347a3804d1ce919de34a86770c0241b4862834b8c160d2a33bc81f11d2223c836464180561e148758311043a1814443823f05d23d92273c45d10f5104e0a580a50d2a011c0e68413003e00842734413823e01f401584130af617041c1838a8b8318047a785c12115104e08f807d006622dc20985e78706134c307834a89a7417440f9058882701f408f802b0f0a43ac36f87c10d2a0efc0ea85190696134430584d71cfa01347a941d5a0be104c82c414b8baa011c052814b09a61a540ea45d5808e15f2269c4d3003e00843238e3489a7134c08c85a78c0a3cea269c4d30af90756275918503aa1342269c45d00fa00ac43d414b814a2a7440a8601006e00ac79c8015010a102c73388f7029641020c3c6011e85029605281870036134c4ee44db8a0a0bac41244d3814a061c0108a3d0802134a1f2c41507a6234c47b41bd91de1fc20b2c3832151033e2ff9080814b0ce40c3801b003e0014000821107ca029422e855d060632bc0b290f509fa06f41c180cf043738542fe8e1c819f1174010801f1716021472084010f12160474e821b019d06f6000845d0aba32bc00d839d0042007c5c580851c7e3a6420087890b021a4474b8af30d4e06f41a2852e82cb059426d83831bf1136e5c58085070639ba21aca131d1505966fa8033116e39aa067c39b0d4e294c0b240a5808e061c052801b0a1d02960c383e5008e033c00f80a51716021421a40a5830e0f9426d8021003e00140238b8b010a029471b40cf8036008400f8003008e033c2abce030bfa3812067c04709ce011c1088033171622dc0678e7c89cf191c71b44db808e061c00f801b1cc602145c58dec82872e2c067c0cf02850f960c383e5153a182c3f6805515c5129e1508797044d0bae42a880b109a43ac000821d03fb07f452241bd85d6001400191411232202426b87d9037a4592243c60120d90f960c3801b07ca0c0c37c8487010a1e2c1a44487803e136a1f2c04706e6006c1f280850f16143a1f2c01f0c0239e21a4c6011c210d1e3008e148607012441d90eb04022ac20d8c0470de1061e2ea8aa30baa179c27383e5008e175437b895d005e0f643c2844521d613f431981b10c121d841a48347061a438414c83030cee129c0c384870b72169a0d8c1ad088a149c01787850f622cec43b884308ba180430290a5053623a432a80cb0aae15440d844e78baa139c2f3c11f0a21139e1f280470baa2574017878521d6139c0178511043a181411f90a2876f0edc1c545d580da0f94023854e8af700bc03e87850f62119414d8517103e25e441780cd0af6380a2dfc601211515f630290288af70c3427e81d71615153e3008605210a14ae090855d0f3d0f9619c806d07ca)))) (q (q (ReplayFast.packedGroup 6 0x3f3c7e68427069e1342272c11f215642a41a788b909a320ac06f41b1836201247e243ff9f12180480241a59016444c4a1821c831b1c54172416b88c2163206dc1290a32069401e80db08ee13b43a883fd0bee0f3c26840db834a00f4094818d0fea05ac00a8519034a036c1ff84e50b91060604086fa82d704a428c81a5007a06043e9870b151a05aa3fdc11f11651fd635388c286270c4c7ff47eb9c9a09046c247cf81120a3c083890a8f971f0c3018e89003a3da23e1ce85003a3d923e0c3eb07db0fb47e886031fa91efe2fe8e5c8eef17f441b44c58eee3fc224bc4c5092e40322d1c5fd202d162e3ab886885e737c42fe8df2834b0bcc0d24393811a18d457788c5072626ec4354543a13a17fc845450b9cf600747a84473885a17fc3019084885b42242fe90908807422c2fe909287db17f42c54361803209042f043138bfa4002179c5430a1607dc09482f30bee272c1b042f3808204a420185a3085a0fb2178c2f3062611cc17847b58c0242323cec80b05c91e6e174807d069e24b23c6c78d003200746c8479788221f0a058c4a9016112262448db700363c52244c02109111e3671f80171b850fee71980171b69079e57583fb003600846c141a583ce06923bcc7791b3600846cc47798036006474f47778bfa3fca3b8d0190bfa40423b5c0190ebb378c3adc5fd1bc91cee39d8d95003a371a39dc01700323902100c00500020c44100820316ca0872394c5fd1b191c1609380148dfb180470b46fb869e158438246eb8dd61f2237cc9f10ddf3c1c2ff8efa8dd7083c1bc8a008dcb3b4c2fe8ed089ab08345b1820e866b17f47b541a5808204a428c818d066a17dc26a81a5000d1a9e2fb81cc83cf182c0f346779e7619ae2fe8f388917122c32bc5fd10e5122e32b903c88ff01ec713439f88c20a6c1cf8968866b14644c787cf091617642e388c3031a1f4a0f3c519008211fc02081290a32063455c85ed11860cd40f3819e8c8319043bc8f9c8ccf0fac7f385ff1fad198e3208f9c87d718043028607217906960e683eb09ca0ffc0d244e38ac223941a7883f100e225c271465f8c063bea32bc5ff209119062ff86011f45189630190ca86eb204436580f304720dd22f3c28f14fa216410745e594663b12262c5fd10b5125e301900a891f13142474409892e102209ec0770279178601587fe8b97048c2e545d592720f4a2e0c4e9101d132619f84c88b4b27dc8bb451d80d2147229bc44707ad0ae62cf82b880d301a4465418f8a6e063a2c8c44b07ad07b609281ec83d704840f5452d8c221faa024c1fb0091030601580c0881314b4204456b861a15961a7883111c9149e305879a891f27a47c5434b810204841a5438f9ba2005c72540cd819a0e3a21ec5fd0eb10336092848f019a10f40d880490bfa0f94293443d809203340d8843d0002045c2ae85fd1f5a3f6c2bd845b0aa320ec41f90ff22ae0f8c45284bc8a4f00646ea443d8aa210f40d885fd0a4e01247d64551870601242f445278c5214144268824891f012457444898032372a21ec04908790336066838f808e1222124c0270acd033606681b107ca09221a6c80b01bd0c0e0158566849306c41c78049119d06c6024848e819b012412480cd004e159c0138117009232ac04087930fe222847e683831f920d344248fa8819b009c02485670f95012630080cd0036008400f81b100920ce4293891f0605149e01086050eb9145e54d88f687d31c0c35f42838e8a15ac4cd40cd8c02011c37580cd004606c40248339011234c2066c0cd0e8201220eac039032d03360ea80cd0c02104c024811f01021e4c00687f110121efc14180a507d2206401c8887061a149c7b385172189149e3c98809164a0c9a28bc51b0bca061426b866a87d30ba47b386330112158c1f44283825207560668601082606c47ac811b05d218cc69b80811032181c85490a7069a04b485240cd8c02104c02480cd05062a74040811f0296049c34a803d11c627d2066c0cd0d2a18042098049008e047c04087930fe2202428b812903aa047c1748129103241b428d8607155641aa28bcf430c6602242b188491ed5136e04488be819b180420981b120c23d6408d82e90102206406641d586c214642b2856b03aa2862269c5fd20690c3e733910720790c0e71d91051b7d0a0e0d8833883ab1a541b085650a3224f414141b189a606c41878601005e0c0c0ea44d383620c3c30081d5004218142b38027153a0f947074499938a410a187c60100920224881830f0036277a187c04901120c3c26d823d09320ba44368ae08933134c01781b10c660c3c09184990091136e02480892206277a269c0490112005401e8a9c89331264040879289331fa440482050bbe0a045064417807a484a209c6010ef10c3e30084130baa01248b68e67003e00bc187903c88270124044912d136d0efe81385fd20510d360408b3b10ee20b4017845b02de43a448b8a75092e16942a88527069a1ddc3b88652876f18144f1438f805e159a1c5c45b127629ba181c0210acd0bae0918900847f047479a423b810621b20f7cf4f0bfa3d42082cef1123e3a92066c849215101363038ed680930134094804d008e041402480cd03de008430088f283df033401081ef05d6008418184db047617f44b38383024a3dca066c1ef005e020408b8b3b1086) (q (ReplayFast.packedGroup 6 0x7a42dc85cf0ae907a604686350d1617ec55f83c1149a2b6c22383710bb216f40f4421f8c6a1a2c2fd808d04da1e845998371043e12342ec85c703d3107412f8b35033e1af436c818283bb119423441bd8d161c044be419b88b6119475840a783ba18cc053819b023e07a47e68f891f6e02041af80891d6606f44b4435f805e2e2c1f381671ba220b442188d308c63aca0f4c11f06be01d404480850b1e07a47c98ebd1caa242c00e81431e4907a64798505123a07a21afc11f17160d7c2e88fc108b615742bd834b107e242c8ab916d097a24cc75e45d18a0a44244ff81e99d6207a47c3419b83ba029c0cd8fb7007e116c00a8089010a3acc72585d1002e00746e88f1b080216622e8c02d0102047c53a88450e85066e053811f0e9201d404480850b1e066c282890b1caa007479284010ccd066e2c7800107b224747588e4908ca005c00e86b51b9e3c6426b8401032617440cd458f90ee141448d89ff1d6111162c7844508fe3ac22c7c91b105e116c75840a78c66011c04689450fa63e4c7c4811f17161414053855910821cbc72141ed805e0aa20eec11f03ba2c442c7877f004600fc01c880f03da02047e0477f8b1e2c4408f88a900060054044893b03db1dfc0f6458f9f9e3f342c78fb6915322a40168029115a027c0f68ebc9153005403a808905d621de75e852b1f810e3e03c8e4883bb02344a28b8b03ba03543c48393039621041c741cb889a28fc148826d14c616e40e5857483bb02345c5835f01aa00e40ee89551fd63e4c75e8fdf0abe0d3c409829b08ca21dc454895d8caa18dc38e495585520bac03e8eaa928b00fc06a49438abe21e61a7887883bb3f3c7e681dd1f11203e407893b9fd63f0475e845b12732524499c4d70925203e28281ed0f0e3f0c4078f86908300140018001121614141548dc91082390a175c50505d507b60f68eb0888b111403b8e4883bb077475942a9824618d404682a8924b2bfc7c4491d8aba44a21efc1370ff107764b481dd07bd246e0168465105d22b66e888ad1bb91e2604591088c8300642b3451b8a36260a0f8c1f10c811946416884308c507b646b8ebe8337066c0f686510f11242e56a8dda8f0f14143c348fba2ae27f4249438b8f2a20b4421838a913b04a4275819322ca473c44e48f3805a00bc75548e7805a00a46cd48e389d629a41eb48db861a239a07dc01701f51aae3558fd891a7006400b8f1b0476392a461ca9f1f8922f654f8fd8916b156c47c48b3900e1fea457c5fd1fb122b66e788d71bb5223e00c8f2688cf137408e8466910b022c19b918e89eb13bc27a83cd066e15b48c74873802e1242436d2050ff12106014884090d700a400b88698a0a240242dc60312551c4e1a7871290b30d3c2af89069083005c48048378236048c78d48358c063e32418c68f0399207e4d587f8902b00a408047d3805a1f4a407c02f08ca0a6c47d47d380521f4a1efc46507bd1ffe79280b31ca917ce23285f28387070c7ec47f580f22a523e9ceab150237223dccfdf1e3e1d46282811d0ab22594727807717111c4e2af80b28e17007438946fd949a22743dc85b68b2f119403e8a748397072c2cb41c38bfa3f82078c45701e2070a355cebf1bba16ae232829b0d55142675f87571d791246014840710790d364bb90c0850f056420f80d70c1e010c1a68287063e295a1a6caad063e16ac2964347a402156c26b84d282b30d340ac84af0102012409183d9068e006c013879510aa210c3008d571ab643342ad8a1f2402245c21385250b5a12442c28508869b05642578123069a008c37e434d895e0564091834d004e1bf6040814a869b12bc0ac841f01ae0d3430586fd02460d3c06f8601100a3844451858a8dfb012437e434d895e05643858123069e0d343fe470b80921c2a0acc1590cf318044fa4347883e035c1a3415982b2010c24745dd8bba1fea0acc159091d134e8d183d682b31d4433c86010c2612bc20f80d70fa6156c37d84d302b23bf23e9c4d31e051d4625781230ea2006c03f80250f2a184c3fe467990461d4400d86010c0e184c257841f01ae134c05486791dfd1d4620f80d70c02277a385c41f01ae1bf237dc123069e258235cc07f004a110e22189168cf3211c3fe4599930e3f1a1d4c0250751052e100814a89b70a6426d45638082448a297c63310ad134e021861310ae0da415280890c662702257c0db05850ff6319827c85870ce408142298bfa397a0b3c7930fe220242b140e7877a136a06bc0d701ce0efa06bc2bd01ce1bec20a84d307aa135c06b84030cf203f684685fd2129035e073840301ce134c37d841507aa135c38583110d8e11cc07e87ed0c1617d41e4841507aa166426b85f7006e036c22a8229042e12bc2b983fd106a0b0c27e81670d72035c8a6884d13c214ba38ac0490f691c2e0248601211619e484646fb81ce299418945c98bfa409a28cc02b12aa289c44344e5869e25ba269c0e701b611c683d85fd20f90ffe1518afa81cf0f940b280db01ce042e269903281cf0ffc27287ed0bea10541ea83d30b3200dc04483c908aa11c449e810b01cd139606d82bd082a0f4c36584e509db42942fe90ac89cb10fc26884e51de217f477944e586920e1c41d90eb12d22ac430d90a889a340142fe900687ff047c04080db14ca0ffc15e80fd036210fc27286011622) (ReplayFast.packedGroup 6 0x10f675887791b3610f42b343ef8c26010c1f784591b9e1bec2a84459881e027600c809c881f0c6c09c8f1887df010c3098eb10df613cc75e42439bba103c75f821586363f0a0e5c25d0aea2d740e58f1b1f9e37447598019004a01f41a786df0d921f5c3d58635042a0f1c725421580fa00640df80f3120e206c04c413980fa0d3c2af8025108e2c8436f885510121f5c09c87f883972d742ba825d08b20fbc1c981cb03ce085474f8f130486178210ac1e707de157c22f843d1b92366c10a85e088bf079c1f787131c86389c3f585e087df0d3c2af8635011a010c16883ef10660a6422b8adf08be36cc74f80fb1c61117e4ab845f0a7a00942a8c4f31bb514f675d81531d79117e4ab834f0abe1c4c3ff81531ca5072e05b81ca88b33c9c75f8ddd083e14f42a88f94887b00940138eaa84bb15d412e8f9b0b9e3e642448dcb0b1e09247c1425d8aea12bc2ba85cf007a09742c791010d8e123c1b7c14d06de10f478e436f8032092212ecb5d0aea070c2e78b11069e077c0f3858f0ba2020412e8db318ea31c478980270c7a1b7c903834b0aa614942c286a908b2117c433425d84ba0d3c475821514ba0dbc4b981bf0d5908561a787eb0e26241c10a8cc3100a0b922e8cdcf1e3239247c380270e25173e044863508ee017c58185d315b624c41e7880106ed171e483919d121904e609c81b88b1f184c541413982721fea2bac23312f503ee01280fa8aa301044198fd91cae29c438587f08a7b010c3098ebf1f863774012883305a20bbc72b850d8532115c07d447f8ab61ae20fac4150fda23dc0fb81f488db3e9c78c80d70032373a222cf17003237320fac5f503e9103e4478ddc874b04e40dc435fa2ba03e2136c99904d909c615b82708467025c094823285b72adc789425987aa12ac59842338a6a0fb208ac039054a03e41ab8115095208cc2fa837e845b01fc23f4223811a13ac00a8591045a0c942b48a3f0df9087e428835483bb14f429840c5825213a40628aab0b2214dc2b4850d04b104de0918942812f025c06c4131914a18f204bc097094902fe46a888a812f025c05f82c3026218cc08b86c708b615742bd83ad107620fc87f9157097a135c1ea840507c600bc0ee82dc82630b0c09b8131005a00bc10f8eb70cb23e3210fc137026200b40178223022e2c4410f42239f2a196475f4131822e0f641118fbb1fc227ec3ac8b110af602041a5834f02610aa626b8948844704dc08b8b11115e087e301892b069e1a2c363845b0af6020441f89ab129106be22d8019069504de08b8b11035e27fc09b8fde835f3f0443c8fc2826f17f44ff8fd68263252441f8137026102fe04b8635017e06bc02381dd95fe123a0d7c22303ba06bc16141dd805a11a20d7c2230baa11340ee82230baa113405f821f035d088e16180bf0c6a19ec111802f11d5088e0b481dd10b6087e31a868b044506be0d781dd9fc21d643898e4e835f0494301895f1fd21c4c72940bf83ba06bc05f8fc6835f077410f80e50c6a11a416e802d002602fc3a88758817f17f430180bf035e3f52072c16901c9087e0238f8d119a0f6430a80a881cb18d40088013054a2bbc1d289bd01ca0a5c46f8175081d077608b81dd1f9a1dbc3aa8fcf0eae0d3c10f85d51d66113401684651c961fd4047889710ea1c6c31b8652843f18d408b801302d2392c0d88079003a3e24017816683bb077410f427187262d6414b826907660d5210fc635002611a40168465024a1ee42fe8fd722e63f620eec63500260f640b481b10782077423680e308f62b7413683710b6e18542fd8697079a0f5420d87e306fe1b0c02e81c683bb05a40d881250f421534247802f0552283c3ff41b18c6a004400982a5074a039407184808287005c72440a782a60fb204bc1dd014e025c3198051028606c449241438246050a0cdc7f110ea2944558414383362744479821f006622dc0a1855d0aa226920a1cb8b00ea23cc0cd8f871d62392414d81431e32007422289790f0a13f418687b114622c2a10fc19b043e11a42ae89a511f620fa10fcdcf0aea3e1a04bc0510336025c7e78fb71d6600b410f80851622392c08f834f0d421e7c0f4878f016613f46e881d70b023c6a10fceb3171637443a4821e812f066c1ec832d0246163c03a80851622077c1af809711e60b6c1a78b4304e22b242e3829b11f23ac22e3c8f311f23e1a16dc8f303363f0c72b8f951d7e0d2c0a1801d1e4d025e007831f03b627e458d827504e2064c0a98b43012e0b6c57b435f810a01d4091819b11ce171c1a78b4304e2076c1af88f91c91171e7e18ddd03d2395a2c7c1231716005401f819b029a171c24785750b1e11a22e3c6ab1f29163e03f8938877717640cf435f91ce066c1dd835f1b36373c03b88b486bf066c1af85759d6216ac7dc43bb9f0e37241afc55b03d301ec00b891683bb029c0ee8789008e02345c588eb0c220c7c0ed852d007e2d6c54589f883bb023405381dd1716374401487891d6611940f4821f9f1216ac7e241e9823e076c01f8299169203ec72541dd814e25143c488f3024602345c581dd03d20e4c10f81cb83962d2215bc635011a0ebc1dd82b71379087e1af88350c06375475b821f1c9d0d7e75d8f911ca6376410fc29b01f701dc07d41e9811a2e2c31a83d90d1617ec55f83930782087c2a690f509fa))) (q (ReplayFast.packedGroup 6 0x50c01288470f261b7c3a586d485a3010c30982d105de0a6422b83f908d2184c02182ef08ae0b4414c80db0a1a3944725855f069e2b7c0d343f981b637446eb855f069e2b7c2a8421581b60a1c1b78ebf1f9e395c6ee82151fca053c7e18025002e048c0218a15047219a42f781a8842b036c7e78123002e036c7e7850d042904ce143836f013a04cc06b814f15fa3f940a786ab01b60fe454884e48267036c1438837013a0dbc021861303ce16e4257847f06d204ca214c55b22621a9430e842886d312bc02186130c460c341b4413386de0a1c309804301b6027441b81e70b7212bc23f822d1d7e395c7938ddd004a03cc1d4878510121e9c2578043142a188c11c830d00ae16d4099863c88ff3f9475c847f1bad16e60f380db050e20dc1b785b9029e12bc7e18eb11e3204e46e745b981b620dc04e8fbd1d72375c2868e50853b18342dd889d053914f60ed831f13f10d663eb88070ea10c962af834f0a790a5617484d2834318bc1538a150c4603b41ac827e81630a9c0768623142a0d6413440878c6a021c2268a3f01fe0a540d08325044602c449442958c6a021c2268a3f01fe05145a481a114c616e414a4287850e2a721b3c62d0c1a02341538a150da60d9a2a4c54908391d6651a80d48eaf17f483b475580fa21b2143c2870825143601280430c261432143c28700d91d468ab81d08e5f369c2fe8da88dab215440487d703a3048c1a7855f03a21b541724669804a19a236ac8db037519a603b8668850f0a1c06d83390c2618143f681230c26010c419858b004a1804742850d85a21434177446f88de1b52334c0f300d510ee04e8ab50d5503fe0098669089a03fc21d471b9ce217f473947019dc21bfe2fe8ede8d5337fc2fe8dfc86df1aa41b746fd810a391a1b7c36f12f51b666ea80171c9d050e0a18dce8d57027479046a98c662a7430991eb07d51a862fe8f708cf717f482d46539496035a2eaca8f208d16c620982328b1f163c512459380520e2a2c7c129012d07760ee85fa8a5f08cc7d744cd813a3eba0eec68f09d2077426683d70b2615dc2ec833c83bb13a42e081dd0679042608480ae81cb17f483d4097812e14bc072458b8c02383a143c2870de10f7604e8fbc81cb039415983dc81cb025c319867b0b1e28940728a9d12f5039615982330b16039404b458f8b1e41d43028fb28b1f025c319867b056619e4119458d803e006c6c54093803e024a2c5c6f113fe110a288c4ab0e99143e1f6887f0465137e89886a50703045c3ea855d09bd05a6315816886e728ec80f426385d2225421e41b186e63e9a0b4c7610c4105062b6888481f3141440e4097836212bc15981b1012e144432c850f03620acc0b48097054a2894009803b028217d405689bd06aa0ec41d98381072a0e4413180f906ae019c03184a38946060a0a0c34f0566045c0bd830d05ca2014451814111761dec2c5895082830acc0a086e08717045c1c5450f856606c42d8809687f302747e443dd8672025a1b4c7fd069e1e720d8c58f03610d7e04e8fe48363194c1ee89b707ba194c1598a250a6a0fe42ad808106d206c40928f468363194c51283dd0a6a0fe42ad808106d204941a780810ab60acc08b865903623d24453858d0fb2115c1af43f98ca60f740b4837287bb194c0b483dd0afa180415986590a1e410a1eec653144a0fe42ea8601022e0d3c04083dd0566049432c8f6711ae3daa2eac3f90ca605a42ea82b3144a250409b8659125d17562af82b308b2202432c86a521ca141484c86050ba90fe60b48653144a1ed42ae80810c02264c1b4c01305d20da41a284d286d30ba401082a504fe09dc2fa828102f60da41868239087a0fe41024653856615d2269c5df1232202426b913109a50f762ad802105d2177c40491310d4a1e4c1ee842882d305a451241b1824a27944bf8f4682d305a40d84097812e3ea20a0c11902f60c3417482e10c0a202483190b320fa44c40a0464d9eb217f47ad45d5a12640a409b905a8ba7181430090c08ba3181c84f453d88b21bfc48345358c0241ba28dc08122621a94590877511c9143e1d6845b0a1d11b6553902f102a37b222fc505098d116617487fa88871814508443d85d216d2207c2fd0d810fbe04585db08f629ca04ec64901390f0600c8958871f11dc0fa8833124d090e01a8b48839704a429a41718252146a04ec233039605c404e857501ae011c53288ea813b15d41c78243029a11a404e831b095d0e3e2ba817106de1b1c02388ea86df18cc30991eb07d90b6e8f383d6848715d41218dcb091205c431988571f06011c7cc80271e2a3e6c044803d16ba3e7406691011c8a01ec3c987f10fc20a6445f834504bb15740594243846605c42ba863310ae12bc121855d01022d74247814d0c6612bc044803d004e0974066910103ce17f40b384430c1e3f7a12ec0271e3a00640b3864d0885090e3198857011200f45ae84751b9e3e1c23680271f720334880838f02ce21247e04171846605c40e5c0db1f56036c46741a789e639520b8c1a70aea072c06b8243011a05c2121c57514ca072a0d3c5750486072a0b8c2b70726035c31a803703ee20cc1e08b59034e0d9c0b8424383ea035a0e5c4a504ba15d45ae81cb162212bc121823307de10f416d840f1b92373c409884311d10b6e0f3846d05b60214020836f0029) (q (ReplayFast.packedGroup 6 0x6341438a9f053a14ac81d429d90fe40cc061903e850f37bc6fd80c304fb21fc6fa426380fa0f648128ded04c62bd4317887f025a11b2131c07d153e409a11ac223046a0014131811702320a1c303904f1e7e00fc13e428780860014016811900fa0a1c47187f2850f00141fa427d916e247c14e426380860294303807d205a117454f9040814b19f4421807d005a37b422e818d1bf602946fa8a3510f508d60028235024219fa11ac0050cfe010c002867d046a098c3888843008640ac0c689d120a5098e03e867d105a21541318843005a40bc22e855d0c7a132c2114263805a05a211ac02d01860fd2111c223000a010c062863502a6181481a822d2095087e10f827e845b023431a802d0242141414f4223800a127a10ac4f9092508160168b470ca102961c580a483a321940d141a78c1a18b415f41a3805a165a0b4c65b114a12ea0a1c5f5157d01862fc81cc800b00fc02180610286007c00d81a7000a36ac2aa81a0800b010c0308143034e068c00d801f000a05a42a5891f1b1236446cb845d0ad6188a0b4c01b003e001400081d1010a16346c48d910aba117431182a7195e0c346ca856502d2365a0e8c12b0342178c00a41a78346006c00f81a70aaa448a0d3c4650036007c0018001224602146c4874709c1068e06a86350036007c07f89d68287050c0d1807d010212e20d1c14300ea01e403e8635002a03fc3404143823e018402181a30e1e0d3c0a181d1034e0814030854b00861c14205821510121e4c014829d1b5508561729141061a188c7864205842a00a41024215869e047c6d58da51b46188c28d830d157508161a7811f0dbe1e543eb880722ae210c3fd82e505ce0c343118eed1dea18f40d4838102bd069e0e88607034e1c142058eef1b5a00a447141a787b2065c0d341d1869e047c095802d01d619f436f880910aa210c3eb82e5228206341868623040a425c0e8883120fd07464a081d0840b19f4421818d005a165c202825f0ae106b609382228347068c03641a7823e13043038dad1dee00a406141a38286018402181a3034e06b438284eb0816124c2e841ad823e19f4416802d035a097c27c840507ae10fc3a1909b210618bc096865b214106b6303909f0a5642e20d3c11f005a165c2028923005a047c2cb840504be181c712909f063642e20d1c061123e010c03081a3034e021431982050c0e06b2102c25f09f2054c559851107ad06b608f81ad08ba14ac7058a9f214d06b6016909721020a9c0b488692139069e38286070342047c33e882d005a04ac00a89d10cba097c20281ad20fe196c84c41a38086047c33e8843105a00b40308597080a248c4e88607080a097c231909d0be642020a1c061011a448a030c14300c202c20c6c45d11c902c630286011ec901860308043016201f403641818ac2241a058c1810162046c36f880708b1060608d802d0f3505b601680291b6101862e980610287008400d889882673a942fe8ea6818702042ae84e680c3018403640b180522772030c11f008600b4030860d0342188c03a808d061a03ac40488ab0fee02c416f80a91ebd02c640488ab0a5602a47aa40618186010c03e867d105a018405885f7026604a44d3814309fa068c4b585bd02da17b41d88b55033d04ce7ae8dbd02663d62058c6330301018602186db101201f4061802d07b20ba4030860105c60d140c681c501ea101416181291312069a030c2e90db620243f4807d005a18cc44382e3061a0d1411a80b10472004c0308204834f0b0443d8570831b184413482a307e20b0a0c0c60705be47ac7af41439042246c7a940c3808618cc33e80c30c22153c016808d064219e2061c181068a1b6c40487e90cfa20b431981430a5606347a986070be6030c18f8f56831b098c21e8281061a09f400980b0828706041a286db10121fa433e882d00fa00b4319808d118a181c190828104c6030c18f814283031b6c404867d105a01f42ef82e522820ba418680c30c22050c2f985051ece12446e141439ed63de46e3813388ca2a7a061c63301622bfc054865d0be63df2058c23713f22ab40cf85d90a7e22c2021c287008602c401a8eaf06de3ed47cb8133099a030c09cc085034104ce14380431f2e0dbc7da811f016200d4757812b02663e9c4f781930a7a3ecc0b5852f0c461ac418685810aca15fc5104133825600d44f780d481870d3c08f84cd0c460d9c1868fa7030215942b080c3027102c601f8043050e02c47d3836f1f6a15847cb834f023e37344a58eaf02663ea409c854b1c8e07a400b8461075214bc404818c82733c5c26680b30dfa0682099c043050e02c47d3836f1f6a3e5c757807f1b9a252c099812b0272005c72389ef116d04e608f884716421b7c4f786d48267047c6e68f17088a04e2058c287008600fc04680b10ae9010e14384a5008604cc0a1883301ad050e1438469050e04cc042838d095e050c021824502460274355843b0272375a0a1c28706de070a099ca65050e085409984af0246053c021862306d20c347588e491b9e0d3c01289150d9904ce08f8215050e0dbc09984af045a10a445388090ab6010c309834f0ffa1c7c172830d13b20a640a181a71d7213cc28441a7895e156c0218613108e005c0d386fb1ca1050e6cd8dd708c20fe2099c215026604ac143804313660b442578eb11b9e) (ReplayFast.packedGroup 6 0x1d143214231824604f2116c2110a3a084c108851d0cae285c0538a4284472cac11386090c5e0a843b3866f146e271a10ac0b90096085410880eb057a147430186570bfa11cc7098e8906020c1c21f8281023e217210ac0b90096084428e8215142e084407582bd0a3a00ac3018223024617f4709821f1d11088e2fe9040843f005c40b421584221474109c5fd0c4908162fe90a883e3036c2e741e982320d8208ac0890229022e04584f48387174c0e141dd802e19a20dec011071d069e2ec81bc827f08cc26640ff827e03fa0acc1fb02b106360fd84ae83170bfc2d24167824a45920afc3c5000905362c780048273107c06b4097812e0012076c47b06ed028e09280a281b318bc347812d03b9015e0918790809711a409c804b00ae12bc7d4404b800a012c24740bd829e03b44df404b80ae25ec05e804b013a0362025c04b07da04e4319812b008e26fc12f84f923d6104430783f315661d3445b8103819a1a62025c0bd00ae04e40258b5d013a3c841af810308762bb457380d682073e8401581030c6a0f1c3898afc820700ac7de807f01f5012e02583ed017a26fc36380ed800a18d404682b7089a0e4c5ac821e8097107c1f680bd01ae01fc01589bf087e0c0c06c829b08c20d241c3883b0f6243ac0658ab10c36012c6e940bd87da02f4076814f0d8d03b61f68303029e035c08180ed0bfa375400c8f1e820726fc21f807f0faa162453c883f03861f5c40384a50ff60d3c173812502bd03ee3ca884310aa0d1a07cc9c90ae6141a075c041048902fe23081e8810f04843aa40578272040c02b8005091d015e02b80bf0242021c16e40bf82720fb402b80c700fe1174016874716ba01fc05f40c980fe053205fc14d0385015e02b83ed094a011c0648fc10622048c023868d046618ac7dc86291006213406f8345017e03e2064c2330c5604b202bc4a507da032402b8fc31f82141418884c680af0fb40f68feb15a607b40468123005a395407d8e5500ee08cc317802d04be0e14202890b1bb620f407580570db903ee3898f24819308cc4d786c6818f0e0c119405987ce05a202bc4fd061a00b400687a50d921ecc079805707b6016c02c821303161c240634057861a01dc00b800d0f4a03cc07d80c90426075c50280568273036c4bd8005046604e43168167008e15bc7c685af1199059e11981390c5a0fb40a9c68f09d216bc2fd85370b2207e42988547131104e61198005094a054c0be8f87046618bc0168fc1031a1a5403e811f234213a4205883102ce0f9c78c8139003220b41ea84530506373a0c6cfbb046618bc3018fbf0d1e0772070c34f01bd029631984a6808718b407084390e32111c166401f91ae368a002c0a5000a007c7568043031a3e641198a3503e10636002801f014a010c11981a70cc5029600f80051f3600fc0218005003e3ab401682330eb23e64090845d0aba22443888fa4803f007c0028468809b00b4026401f800a029400f80430d8e054e1f684e90925029e03f80a6829b117449c40a78926048c22e82a8803f00140a6801f006a010c1198a1504a208cc31782a70562188405387690bb617143448364814b010c0028233014a001400f8043046600d43ac414d8086001428741399c92007478c40ed9ba6006478e40a5834e0fb2043c45d005a021a00fc01f00860014119803f0271007e00f80050d5a005c002814c810f141449986b4803f001400f8087014a374408f804308ba01fc00288c2814b010c22e807f005a00140918a85117a3772043c043000a08cc43f808702461662043c043003e117403f8005010e230c6e84087808600b400f807f0f0a43fc002823310fe064411983830ccd007e0218005010e007c7e18fb71c92373c091807712e22024091803f008600141198623061a237200fc005003e01dc356401f800a047c021823301d62024306808d054e160c0768269052e0d14167801e810f010c01680050466021c7db8e4900ee0bac1c18fc0810f010c0028233023e02940758809010d029600289b2810f183404682a70b0603b41348297068a237c00fc23105c900160368005014a010c010800300021bc422e86050c020fac3a38f64800b0014052804307b2021c00f81b2800b18c4052801f000a054c07f81b282a7090c0d940a5882601b40218205014a1bc406283ea8187020489886a516421dd44d240a580da010c0a980a508ba01fc01680c3023618040c682c0814b01fc01681230149054e0368005042a00d409c8152842b010c01681530c021bc416183eb07c226bc175867882a7054c08f804308860fac59481a282a7047c021802d02a6181430085d30f363d920a9c0430de20b0c1f5863102a608b433c4169905a21540b441d1847e40920c6c7471eb1030e016807f014b1e1436490ff01a2118a026c07f08ba2a12002c005009a006c343404d800a010c0528d9f005201340c68ecd0102030c76784330816068476a838b05ad030e0408d9f00520484061855d1daa040431781531db106360268043000a031404686351b3e00a4767812102a63b6428282d90ab2226c3ca404d800a0132052c0050086088c11a807d005a0634205843310620684052811702323cd416b8f3c814b0f64205843303422bd403e81d1014a2a7c81f418d831a048408c9025042a3cda0c6c07d005a19f4421826308ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15627c8069126d002e03580490096220c00540338926269426b883f22ae1272005c00b00d6012402580ab00aa002e019806b0092012c0518a7f047e175c2b6837d1656002c11340a3814600cc035812b01f204142fe8f0903da3bca07cc12b00d601240258033023e028c0938211031603e42fe828281f30f642e5824501f1049e1838281060210fc093885d09fe172c74541279c2a07b470341058092012c08285cb1e0103e670e813d1d25028e03580330092012c108851d014608fc34885d70ada1d8c53640a380d601240258211006614743488301060e0c2404684470f46028c10684d506820ccc0b086ed0ec61122051c2f5024d00ce01980a300d6012402580ab80d2122a051c03300ab01ac024804b0422062c245403380d60124025863306fa01540348a7f1656089c1a9812503260e140198399014609bc3de827880ab047c0358049009608440c58055015604c416688ef01f21fc4404831101be270c1704131842201ac024804b0316172c07cc3d9048a033e86985ff217d02f63018f0881570154108806b0092012c0c585430b96033a02ac21100d60124025818b01560b34108806b0092012c0c580ab00aa1574108806b0092012c0c5869106fa0f6405e82e705ea049c007801301f20f5c1ea84b1095615240ad40f98c66135c27b89190ea60d1407c4127824e082c46f8260824f18cc144839706da165205ec21100d601240258125050d02ae035804900960e0c108818b023e02ac05e8a17215a428c2d58e08817b01ac024804b11de202424984d708ba1a44108802f0d6a13f427b818b06fa18cc3a98125050e0b9c0aa82e105c60c341a2818314ce09fc4e48a7a815708440c5847280d701ac05580bd00c20f22079c213047502fe572820f0f461f9a05ec06b09d60f5457284ab024e036c05e841d017e0e22075c8b910561fea05ec06b09d60f5457284ab017a13ac07540bd80d62b9411a8515017903ae22a85a102cd02fe06d8549124502f627580bd1246133c20d81f8817b106422383d0815701ac41887c080d7084405e82970e8202f40fd8215053a02f40fd82150dde04c4055806b017a07ec10a847301e608ec090802b0ab602fc15b80eb058102fe0c685ff219e02fc70d418da17602fc7074131815602f40fd82150dde035c05e81fb042a11cc15b80f3844608ea035c0bd03f6085437781f3017a22040c680ab03f60854035807f0056048407990c11c3e3a54120801702620772079c2c101f6005c116406b8056416c8148e7b1c0a4214293812300ee005c07982410d2e0d7403541f3817a22040c680ab03f6085437781f30446430470f904d04623a52111c0c90246122a0f9d0291cf6048c03b82230192117486081f31c3d088e702813d2109063605580bd06fa07ec10a8a7f0446035c15b8121031a0a84064848b0b963c22150d04d0b96435a0c6d0290b96424a055c0bd03f6085414e8211017a0c04226830701560634140843f03f608541608121045a2174377422d9c1e17fc70d41d59c5e363c74285ab1d1d06361808447060e0b4c144808d061218d41be8a7f031a08d41cb82270bb22b0c13181d4831b145c32940bd831a1f042808635011a26fc1b8844b04be13e429b8801042202f4116841d0bb2151c24a85310d86173417c827104f718d415089cd15dd08b64df844b04be13e4400808d0422106c3a2827108f226bc19e804283ab1c3437686970c2a465a0c6c18d0de208b202ec05d04f506360ea822d0f820b444df843f04be1014370818d0c0a0b7483142d188020b4216ec02f0102058a168c9bf087e097c20287410886070c2ad82d104a2180416e8edf08b60f8c892842085bb26fc21f825f080a0d243cc883b21d62ac411e864e85a3156c3a081250ac6010403a84270c0220ec41f835921d637c45248ed083ab08b40ea86f7045a07541688601211a409c4d4908b0622048c16e845f20b10b763a08ee904be101430587ed01d6380c73c823d03b90b460ea857104590aae01580271b45075611682d10f8213e415584930c020f640ea8ef085570f641558385001e065a155c9a904be101427c84930c0a0aaa168c22d153a0b4411689a902b2104a16bcdf70c0637ca155c7411da636a41558f0884a300ac12842ab847a0aaa168c3eb0459033e067907a859b3bdc2ff8ef085833a4415fc5ff1d090ade83985ff20cd0aa600b8518853f010430589d508de2c1c53b429da1460a0e2ff90ae847743542ff90c0845b012c280804b042a08ec3e081d5080212bc7dd86d90492375210ac211042a08b414b8282850f0a1c106429780d2062a143c4c909a90a0e3a089f084a300bc565422d845a1f040ea804a845b012c044912d025617f434c42158172012c10a822d04a1098e23c82a10ce50946131806904a109162fe86030489098e108818b04a3180c2fe8657048b285c52185cb219108b610a80b9009608b401b80d70ca620cc0fb83070756145a116c22d011a158a121c85d1c2508b6108818b08e608440c586970a4e084c11685fd0c06430c1cf90c8845b084432b818ba2ee232c0c582cf0e49085605c804b042a08b4108851d06fa090c5958a7f044e11cc180830915862b5c11a86ed0bb21c32121c47306020c1c21f844d0502180c32b85fd214e3a245548e12847f08d41e983d709ee1d1211ac44b088e) (ReplayFast.packedGroup 6 0x1c0c4f586bd0dda08e439184db009d03c614488df0415016e01787850f4e101c1208a9f0fc203c402d42098b9600dc4d485fd211508165958a0900bb0224319805d01cf0a3407341f583ea00bc48181f500f600bc0c6811b003a00dc34982190302081450e405d80ba083a102c9a9040907d60c0818d005e00dc10489a903ea17f4743821388b615ec41d883f21fe455c1f188a5093908260fa85cb0bfa3a2a0fac5fd1d0106664ba843f01022a3c21385611d35063651d89530302172400e802f00f617f4819811d05de21a410c84988303072c01b4171810a179a09cc28f0dd503e65958aef118a2a1c47f4071860e0a241468301089603e403880e6817b111c21582e480e30664038403786a602f431a83c902e204e405e800b01b60c241808307006e10fc140805f0302063408e81f50bfa3c1c42e8e1a83eb090c77f418d940642ba0c0ce890bfa3a420b8c171023a04e406d80bd00160c241808307006e10fc140805f056e0d1c42e829282fb006439440ed8056265a02fc0db0c6a017c23b847501da2b6a0b8c13901b6049a043c34f0abe0474043807d0dbe24b43eb83a48273041415b8139017a00bc08e817c80e3095c3a2807082cf0cfc10441398272049c0b3817103020ada0b3c02f02cd060608d80bd02fb0c040b9c307087e0a0406e4171817a408c736802f02df0c04183843f0502046406e41398bfe04e43019066827302f4017813902360c04183843f050203743018e848273180c81e40dd803a01e452a40bd817a002c10888c714fa1f241bc830513ce0dac0b98107140102f623980bd01ba05bc245811b056e00740b890af20e604e4124834682e30adc03d848b0bfa041409c8347024e009c10f869304262124864416f817a0374017817102360adc03d801d02de1a4c2b3801d00f642bc0c6844106c242e20b8c02f207239b4824811d00f600744348219102e4154827838320ad037600580bd01ba17fc3e5812709ba041409c8347004e18f206ec6030bfe122c176811b005e02f400587cb056e01ec10c8b3b125a19441a280dd09ba18f206ed0ad064e3bca05ec473017a002c10888c714fa0c141b587dd02e502f605e848b0236036c0b881f502fa041403d811b005e086406e823082e302f4245811b01b607d40be817120f2059c1a782c082e301ec08d802f16761a4c36f88430fae05c422090d5069e06020b8c4270a9a0d840b890d882fb036c73b802f01021a4c0b78e9d02fa3a5a12dc43f01d5059e06d816684631a4c12d41678056009c77189911c010376220807b0c66046c005802f04322cec349800d105a210c3d484630fa20dbc16640bd8c0617fc245811b01b6002c05e87c3057e041403d802f04321a4c0b340bd8c060bb408d80db017a07d4739807b01b641dc1a7812900a20d9c49640bd8c060bb408d802f03ea08c403d8219125a0ddc31780dd01790dde1a790d084633a540408230817b206449686c90f0a0d1406890ff064e118c05e437181020d821b7c281101a282a12dc25b21a506360c690b683a3046c0e84369803200746c94367805e00ac7704365803221a21adc5fd20d90b46168835b1b790d8608c86c901a222e219ec20f067a08321afc21709090d768d8819e85ab0a3c0428a0105aa02ba191c02f00563a8216dc02f00563b920fac01d056d044616d83d2806f00dc0fb841503ea23dc32583230a8a01cc088435b85a200746c5435999861f5c427883f02a90d4e005834986923d943018f68869317fc3504347868e384c3018e0e868f17fc2fe8e1a867b091c1a084d4864300742b34109803a042218fc01d002e3702181c98b11e90be61118226821300646c4408381060422149c5ff0cbd0426113829302110bbe40b85fd20890bae22783cc85cb0f5c1ea841b0b6d0b8674785fd1d0d0b7e2fe8f4285bb3a042fe8e8285b31d5c83741e3a11a26bc86641bd945606f40f1817715ba2482168c019002e38e210cc07b02dd074e10c81d284b70e0c867416f88b6096c0b742cd9e1a0e0c78842c98d2a001e094800685831584059425b887e096a15bca2905810aae71685fd1c5d08ee091823a855317f473c42a18bfa3d6214ed0470bfa40fa143c09115ba16f401c83ee850717f471d427f8f2a21541a787f90abe135c4d642778bfa39c2137c1210475091620e85d90a7615dc449423b82320d6a118c34f046108d65268ad1095a19ca098c02f026108c608f892c845b048c34942238512082c1648276842b0bd4264820c83f30ef411381e103e702240d581c709520dfa0d2c02b0556035c76d418d870642d20c5c67b20b1059e29c90ba82c30a4c105413d8bfa4182073c36d01cd04c60158edc8207048c25e406b824600bc0d282d8801701ac48f806b009204c4025812b001600f404481030029002e098800b00d601244bd413180d604c41088055091504c6035813102c2067409e416189e229da09ec7410279056e01580271b5104f609e813100d6035c108805508e605840ad802b0e5d0586013815b824e069442a884302ab1f54265849c827b01ac1088055027a033e06786030bfa4322098c211026201aa0a0c077055104f603589770c1e0844098c05500160412093ca170539041652182b681f317640a04059805e0162055c6310f75002e3a0800a80ab1a3402a40a38bfa3822034cb150415)) (q (ReplayFast.packedGroup 6 0xe5c11386b715861bb2065c06f012211f419382ad16560aec11a40bd860e0a3418084470c6a0234504839704c602be1e682e4814f074c0a9408394121a3c4ba84e903a602f415c85690d76224c2898af880b7016c00581ef01d600dc00582110106035c047408380b602bc00580eb01e200dc7a288831eea03dc7ad80a701063a9a057c0eb01e2016c00580cb110617f40578f6c8197032c07540f78412068a075c0eb01ae036c078805b006e002c10880f71c7a3d6c6e0807b063e048c013869302ba3dca07bc0db001608ec07b807b0016042c09e8027021104f601b800b042217f4349815d1ed5042e0058017021317f46df40eb81e2016c01b800b01d63d1401781091eb6172c7b989a904263dba084ce3d00f62a3c06c8f6e81d7016c00582df01e2002c02d80eb006e00bc08485cb0bfa3dac4d482131ecd042600582a081ef002c14140eb81e2016c01b800b0d1e25d4274843f07aa12ac22a8b310b3e224c36086bb0b820b9c36b80a901ee03ac7a540f7806e25d427483d509562cc444984550b821a3c2cf86bb0dae02a406c8405087e016c005802f031a209c068819900f6058c21385611ef503c6005805b01433cec005866a80b7002c02d80d7006e084404780f100b6035c05080270aad0286085805b0142035c07881090016036c0e8869300f20aa473d40a18016016c06b80370422023c02d80f1006e03dc34680a1080503de08580f10806016c06d80f1006e035c084800b03a20f64108805d01ee0694135815c81ef0bf417b808901ee0c7444682f882170efc078c0f100b6035c06540f18102042c0788019004e016c06b811b006e002c108813d02ba062c34990be8317036c08d80270032062c34989031d15062e34990a882bb1a2c05080f7061a221c173833c827b006408d80270f261fc402d80d701b600dc00587df0bfa228418680f70ace42c207bc68b0c1e126c29089a9014203dc37486f30686161c0c140f180b6035c085811b01b603c46c68e0f1c0e0074220813d1c2a0c4428c8da70dc615743ea858914f220e426b84fd0f520f5c49e87d108aa16842cf8b310c8a274a09ec0370d16183c24d85210142115c2718e1681e3016c06b810b023608440058037027a05742fe8d8f1c3a0074188869302b619d40448e19031618cc07280f113d60ccc3968685068206fc4cf86171341062e6c78e1f0ab606061a785c682bb036c051413d8d16183c24d85211352028422b86e9067a0b9c35b83d7087e10942fe883f1166387a085c05b01ae036c0ae82f3004e159c085405b827a062c09e805b03020efc20185cb08e1068e347897509d2068c15c83d514121f8c35d405b80b6220c09e818b03ea04f402d80370016082414787c9010608e419680fd043242140e290871dd241ec437863b03be157c54c4219805e17f48478eeb145a21bc558861922e1082634587dd12ea13a420582b9081e0a3c10487c880bb1a2c107805d09a907d6440805a827b016c441813c82bb0064179413d83ea086409e805b02ba02bc16c422d869e134a0aec0850f92231c173821102362804111834505c62024116815d0e0108b600c86a88433016c09e81f5001600dc14780850f92231c17e820904722204017811b04220864057824300fe23bc32887f1101208b459d42439df2084c78740af806e1f2446382fd051e021400580ae845b0ca414c8852815f0b9c057806704b60f4a10cc8c705fa1f240428a0107660d54111420989d20f5452780ae83eb016c041c0370016231c17e87cf14fa1f2410880831401068e4ba84e908a6114412283d4827b0dcc02d800b11021f2411c813d0f9e1b9447787f115620a7209ec05b019700dc0058211011f1f2446382fd05a9020e1d9808280bb1c0c123405b80ba023c82d802f011e0174005850b1cf640a408d813d20fa4214389909500f200dc814800b0a1639ec09e907d0b96424c4d4908f005e1b243d9805b1dd628b42d585e103460a6c06587351c09016e005850b005e1e4c3f88037011200e402d80e51412381209ec18d0e4220b2047c13d011e017401b901f1ce6007403d81f520e2159c01383671bfe2824072855d20ee0d3c27285c709a6135c83a82e707ae1a2c15c86c083eb017409e8e7300f60074047901f096e00dc005862f135241d4188822d004e0d9c6ff8089152e0c9c5958a090e5a0a341b683550aba077c1c881bf133904f6017808f00ba04f419085cb005e00dc74989a904263a3a09ec02f023a00dc734801d00f6086443490471352412a047c05d011e04f401b81cb20c504f6017811b006e04f400e807b0d26086459d882d031a42c44d490ac831b00dc347897509d209644cd413d9d0603647478081151d023e02e901f006e39a403d802f206a03642ea405d80ba023c2fe905881cb0224072405d831a04f4047811b00ba09dc00e81f500561bfa0fac07b006e1e541048843135207d202ec11b006e09dc00e807b0882154c01385fd1bfa15740df87d51656282441f805d0fae41bc118c34f03710826349835a83eb02542fe81c4827b023c0c0813c81b313a416480d881cb03c402e408f831a06040fa811b0552039401782090bfa421c04781c51dd21c2c14d88750caa18e431d80dc811f00dc2e5908b0d160074017811b0112023c3898079211a240431984fd0dba0c34078805d05ee) (q (ReplayFast.packedGroup 6 0x200c06f40a180b6010a048c0f100ae1824021809100160282065c00b01610246005803701223dac3008f248123048c017800b006e17d4048805902d201d4044880b0f2a07f4025409186221414091802f0bee08745c187f10fde0b9c3528807111212ec25f80df0d9e1b4426b83450dea1a8c38b88d90d7e3dfa02bc043001600dc3058057030e3c5a02bc04301e2182c304809100ae121c305804900b60ba43008a4520de4164404855b0d4a040c26b825b07ad015e048805701e2047402180370c1618240258fb31f4e0c9c04f83451f2e02f606f84df101102460218037012200c402540578c1602f454e8043001600dc078860b0c123ecc7d58fa71b9a111401382411f2e020402b40bd808600dc023814301220a1c02540918c162a72021c0430c1a123a039cff70c023e12021c60d01d20c4c30480910c1a01cc02140918c1a125a039c60d0122032c03991e50ada0b943a283d3088e0f3424b40738bee1f9403980bd01ed01ce05e807302161d9411f410b80e619944a7918f088e0f3c5b0800f0026151452340738bee1f9407b85f5021208fc08583b523ca044427d91e7088e15140398ad102621ccc099c2651192082a098c8611372083a085c5f70bea1cc42cd8a6c8213175c2b68a6c81ef0f541eb82e5083609cc2258738819718340748312812303a43068313012218343f280a584523972048c10901e218243068091060202940658d9d1d9600a400b807910d10296016843f0fca0c1c046828905020a3442e80a502de36d4092821481d303c430686090c1617d407b900f1fee402c2828a79088203a207bc60d0c1603dc078860d0c12168c2fe8505104a213487f81911d8e213c66180810aba0eb422b878100a10426306860b02033fdc07bc5fd1ff103d614b849681e3183403584d081df00dc7d5804920dd03a61e48e5c812318340704031855a0c9c218808d00de11f404882ad00621cac3398a2301d1038608f81211fdd03160fd814d104502be2af8180814f18047fb406b806e0b0a032c3e50876159a02dc41300b5017e15a8395038d01762ae810080b700dc25240538f8200de02d898100b600dc02e80f700be002c029805d01b601947ad8123006e016c31a8a2f1ee638f418f8dc1004e01e4349406580ba00dc02d80f700ba00dc02d808b00b601740f8805f0016014c02d805d006e18d45178335062217f40998e3b1b7e047c0a0405f8216017602d80370c6a023402e80530016029c326867700be17f47a2806b1ee5017e02d800b0c9a3d0c0f68f6a80bb014c02d80370016084434589af00be019479d8f451eca3dbc01780c500ba02bc7ad8ea71eea119414d808310521fbc43883e30c4e2ac2041c34f0abe048c8ab881e80cb017c02d803701f20a345048b2b044e2b0c0468635072e26bc00580530d16084402e8309015e020c19186ed04de0384335864d0bfa3d0c7b68ea508ca0a6c2af834f00ca18dc4378655047221c410686b71095019638e8065113e135c29940e18bfa3d9a02fc00b00a6016c01b89af0422017c7a28f651ede37042d5805d1d4d017e029800b00b600dc31a808d042201741658307014e10fc140826f02120a0c2fe885d1d49014e01b805b00a6022c02d8053006e03dc029805f004e00ac02d81f11b4e17f40ad405f80be016c31a808d01e2046c0b982ca80bf016c029803700be022e33881f70279017e045805b00a6053c01b80f70612017c0708e8f1d0a38bc0f48d8e81c3016c0298037061203dc02f80f102fa17f40778e2c8117014c06d82dc80a703c402d80370422014c098808b00b60c041838281087e03d408d87d10f5a201c0a985fd20ea038483b4153a0da038483740f580b60c041838281087e03d2098c0a90c2a02f63468307051a0a24180844b088e023405282f713d60d0435f84ef079a11ac25a408b80b600dc31a80a7011a014c078811b0e360b7402c843480870c0415c8307051a112c223808d011617dc021847908d60f3424a8acf0d860bdc13d408b860e0c0422382d3017a0a342258635011a17ec19e82f715f20e5c13183cd0a61014e078811b00b600dc108868b06020c1c21f828100ba014c04580af04a20372045c05300b60c041838211006e0174140843f0c6a029c078811b011604c42fe836701b904c607a8edf20de00ac38940f5823600bc06e408b82620372029c211006e016c02e868b135e03c408d871b005e022c05781d502a60b8415585fd08ca0a6c6c683e101ea013c3c28053167102be183828d05120c042238635011a28241cb836d0e661364057415382fa0752045c05b006e18d405389af01e20b7438d802f04220174005808b055603bc2fe80871d2903be0438e8c8117046c17082ab08ca0a6c04587c31d2a0d3c001819a8117046c2fe8e8d069e157c0018875114e2572001c55f00061f6435283df03710176183828d05120c0422584470116017415c8a09034e089c07785b681e3042c078413d833a0f3453b410b801600dc02d80f706020c2402f8307050210fc06d826f12da1b9442e82f281ef07dc47b841505d503c6078837281171a2c18084470116039417b83e881e300bc02d83070502002c180843f006e18d4053826f01ba25b2077c08d00620cdc0f280eb877a03ba02ec301088e0ae40d38307051a0a241848635011a017420e82f707aa) (ReplayFast.packedGroup 6 0xc54181876d045608bc0998594813704a404b8113024a05740b8401f8252025c08982a502f6243c0ba824b022a231c1b58b2c801302ac1ec8009003e01e6094809700ee18d403c842f015a21f44f84079802604a404b863503820c1c146811302860c045638aa5061228d40928355072a0ec4561816903060eec04d401f801204a41ec80ab0286028c0948097024a045c0898077060e0c04140843f00f23a0c7ad801f1c1101e651a80791cd238bc7478659026e3a4a03cc55f0252025c0898125022e01e418f80d11b823a9c0be86591ee5034603c81170fa203740df87ad00521f5c1188df2814704a405583d90012050c04b8125022e044c1838301050210fc05185fd1eea387c00f8e9481473db470b8e8d003f00a406e4009815604a404b8125022e002407e808101463d8c8558113003e383422d8148814728d405190c70bfa4342051c9ff014643342fe90d6814704a404b81130cb205b410940098252025c0898129001211c40048557005204a404b812508e6057405185fd20523d443898e7a81473d3c81387131cf1020e3458082801304a405581df07b2045c040856101a20024324845b014627fc10989490052135c1eb83d50956152420e85d9159e0d7c4a38b9d031e1a7c1b140a3834204a405140098012007e0948a3509d9002606880ab07b204a408b8a350222060406480090a0a115c53c843f07a60f5c202854101b2107400f84b3054a1202088c129012e2b1c51a812503b614b432c82a3049a10343c685670a5600a46d540d18252044c04b40ab8222034405584730252025c009887d027b2b1c319813c835f18cc009820f041a0b3c126813c81a3034409481af09da21fc0948126835f04a406881a10147028c0d0845b022e17f40d78081153d06be00c875e834304a43be8e07003202042c940d181a227fc06889d1042600a410d40d193a2004400980d103420606711898500521902068c0d10a0a28d453c843f02f200a41ce40d193a204a40688181022237e46f789ff04fa0b5a088c0130252044404b40ab8252025c00880130155034606881818252025c00886330302039c1df40ab815618c407340d1825203440d79033206e21fc2ff87b6835f27440d780d1024a02040e390510bfe21fc82a41c78052045c2fe886900323cea0d7c029024a045c8218f3901020d92068c1250c92116c0e381af08b6071c014840707c6209c068857a838f00a4094811720661cfc2038081003229d20d7c0291e7206bc81f415d879205740d6c5f507fd044e00981130211052600c8a9e8287025c0a18148833f0a3418b414980261134584843710bd044e12787c881ab00847ba40b98c02159c846406580ca04fa059c34f016501de03b8635079200fc07340778172023431a81c106020c2417880770226026c2ec8307051a0f240848ac7083a035443e825f0786067c11383951586060a06ac08d0c6a0704180830905e20f2408480b900ee044c04d85d9083a0f5432591a707ee0f0c5618395030605243a4409b95ba12343d0407786020c24178808d0c6a02e41e48109035a072c06a81c70c6a0f2403b830705020c0421f809b03d30d1c00c8348838f045c3a440d5804604a406a407780ee0ada04dc6c90f560adc04d834682ab44c43528154807700ec002415387f6054c0e341e592261a7448841d5875e0e6c12a41d385da16a20e8c1cb092d071e00e8d86834f072c24541a592ea167c37341a380aa1dda0cec67306161a6a0cdc19b1fea11847fd419b88ca11748014199818a08cc7c24173952e0c9c1488172803f00a40b68dab1b4a007c6d741918bfe07120afc15f060906361128278831700dc024804a83030f240a6417d805221a20b9c05f06a9046609081191e59059e0bf818914b20cec0b34169855e1cda0b1c013001e2d4c0bf416186760cfc1064153808a00641fd4113811a0a9c2c1815304d22b5c1aa406f80de15e4145844d022609b20aec87d065e05820adc02113d9054e0a682a70c1a26d41954109849e24fc106815f06620a9456640b39eca02cc74240e7958e02341838301088e0054088837f01ce04241b6842e82130c241d8824d10fa08ac10683310676060c35983a30211039e56380e7054a0d5c1268175045d04461278111127e0834152833104a5011e01b8046828302747c7413d878604c61a885b2806b0444042815f049e00d45638ac514be099c5308226822324fc441815e81bf048c06f410b85660012034c24f00d2064c18c81e1161d03663c18a1e818f03a40638037009208cc01b841f01b21f02063c049006e08cc025811f018e010c044862b23d6199c02c8598818f012401b80c681e3010c48440e9806e012402580e901e2105c01b804901b60334005809d1fa503c6024803701d2002c09f40e9806e012432480a1006e012402586750e1e17f407740a180963eb433a8fda812300dc0e1405780163aa2021c5f70c1203c4021805701220284074810b0c0200bc07b85bf0042012408e90cd0c0e4324040827e821703c402180570122028407480f7009200bc30481430c0243343898e8a81ef0ba408e8a4511aa2022074c043006e012c07b80e900623ee207bc043006e012c050805701e218240748fd7064e0d142ae83ca81d3010c01b804b01e20284048811d00ae1824193834501be00dc2f440df8c52)))) (q (q (ReplayFast.packedGroup 6 0x4e0e5834880232b1c3088316801318440cf4003800604a40358009000604a426840038006007c02c4003800600240928011016e035c009806300be007c0048f8c80c7007c004805f11c200240018011016e035c0928013811e04e2008c01f0012018c189800301ae0d6409281530ace1574008875d004a17940098065107220fc3d49157104a127427e84d7127a0f5c341843f166211542cf85a10f7e01cc0df87d113a618fc4e740658faa11043df40138006002402f806301ae019c00f8313092e397c33081bf024a054c2b380810aba1d7401285e5022e21640db901903ae0394493816113d60ccc10b837b03050046004801f024a054c2b3855d0102000c0948011022e004c02189d5053e1ff48f287db00ca179408786b91b6a361c0df862f036e1cb405d88d080cf007c0018009024a012c0a080658a52120c0bb892680c7007c004812500be000c0a7814100c60a041834063803e002400180a500c62414180843f0fa21eb43eb88592022022c24b4063803e002400185fd0cc20c0421f87d10f5a1f5c42c84970116406202fc083003f000c0928129006e007c05b8047037a012c02f80630402079c15e809280c7017c01b80030252007c02381bd00960244092806d016200ac043405f806e000c094801f008e06f402dc4130095007e02d801f0102000c01b81250de2018a00fc00301ae00dc092801f00be018e025867507b9017e30080491c063d3c8468027069e056a00fc00301ae0f6400880e9003e056430787fd1016017c30088fd08b2385a02fc01b0491007e06b8037024a012c04e8675058e0192001c01f0006031200fc0770006002403883130aba020404d801f1106231c17384d3069e1dc200fc0030012029402f80770006002403883130136007c031852b0186159c2f28809114e00a4033875d0aba125c1028a090ee20d3c3fd871d12de0b9c39e84d70d861b045678aa080cf000c03c4063800600240388313003e000400e82131269017e001800900e20c4c00f805f0bca1174019405f80ee000c004807106261574040809b152e0a2419383450c5e004c15689bd0252010c2fd888109a60b9c10683a700be0d543938a390cdd017e3178013055a26f419380110762017c0f081f900ce018c25180ea80ef000c00480710626026c00f812900262534025823309be010c31782ad064e20242fd89bd068a074c24b88f101e20eb41aa845703c22902038c09b003e04a4038804b006208ca038c003003e002403885e5005a18d41e48009014a05bc03b40718006007c0388009024a18d41e480a5014e17f479880a31bc9029e00489051bc6028e014816e80e318d41e480030012029407c82810006002409280a71e620c04038843f01464062053c0f905020c04038843f0bfa000c00489052022028e3e8913f10b1026e001805980121312001c01f024a04a40098037005e026c025823300620c9c1a280031f323c542b3825d091239140838f9d019a05ca001c0370136012c094801f046600c43178125022e004c02c800301023c647e089a907063efc4ab8fc2800700dc00f809b046618bc08b801300b2012c1938345025200c409280a31e323f041c18002814700dc00f809b046618bc08b801300b2012c1938345025200c4092855d09a6031c00188c11e4a187c4d48f228137007c01781250092104c04d80810aba159c3028203045a035204dc413003e026c378863501fd026e024802f006e049430086050386157c059408383f600242474079801201de0928f3100e717f44824003805e00dc08b8b110796000c2b384670dbe3f0c7e080831f7d000e08b8003026a04ec0dc91bd0205000e08b82e309a620240018fc2803f002400f80370201007e094801f0012049403b80a70252049400f807300ef012c018813e80e726dc00f80770abe01ca03bc0470a6901ce00f83b7069e0ba422c84a11012135c3ec8801120e263200fc01f0362007c092811700e601dc0258f97027e27bc07483271f6a0d144ab80bd1f6226a47d94077936e04940c380810aba0a541a7860101dd01ce0048072803f00240928117002600dc1898fed1e563fe40aa8809003e083c17382e30ff60d141fe8ffc803f00dc140828f1cb211043e887af0fa900260948097024a045c08980a3001213cc30986cb1022101411c801f013601e405580ad0bfa02bc03b80d103ba3a2c7468e6702d639e2068c011136238546f8816b1c0502be7528f031da23c040578e2c815b028c03c809b0252025c0898a35024a1e344f98113146a01dc05685fd1c2102b608b802503ba159c73e40ab8252025c40882390d96101408b85fd1de23a040ee8e0680f3026c0948097022628d40928117015602b406880d900f23a0c70481dd1de5036674a8f0b03ba387a068cdc11d4e077471e40ad822e37cc76981dd1cd102ae7478e1903ba3c1203cc34f0abe01e403b80ab0e7638744ad909281570d3c0b585c71cf501e678485c71c5d00260518129012e044c51a800900f241dc83189e320e237fc80f855f12ae0d3c839815d1ce61c4c2e3802520ea19647704079814604a404b8113146a002409281170bfa4074830906920de37f47a1834f00f2157c4ab801920b241ac4ad815d1dbe39c432c85c720d9028e0098129012e28d4092801113a218cc44181af027a039c1d8824d10fa) (q (ReplayFast.packedGroup 6 0x6a000c007024e00040798077001210b40028015001e006c52f81710abe002437c802d002600a400b83c1068d00663e68278802b001400d801521ce231c00c4015803600145638015003a089c1258032803b003c1d883048033001400d80090df2004c007801d00ee11cc0148369009a0062004c6f90002001c016800500362b1c00e807703be157c01288c721ce083c106810d051a1d3c12584730012019c014861303221f1a004c077000a006c1078009041a0a34125847305460934383855f02a2157c00e81e50a061f1c01440258df2009400a808505ce157c016801d00521f1c30184610f8a3a3a014c00f0691009603b84728003001400d8013001e0074441803500021be400cc347004a0d2400c87850f4e0adc1ba8104802f433c71086c51d2d000600d89d1006a00040038013003a033c1a3817d024d00060028883000e00b400d8013001e007403b80010f1a0b444e8873b0f0e11ca003c00f002e07a4002801b002a02cc0168017010a036c009800f003a01dc01d828d04ce010c142822f0bee09340038b5114ce13f415b8347020a21cc01481c5105d010e00d8005158e010618a8319044d00ee002801b002a005c06d8013003a083c17380410bea09d411b830d00760d1c01481048083003c00b800515120d7400d880d041602cc13c8221014900b600d8005158e18bc1538623005a083c1d08278805b006c30682a70da60014563828d005a089a019ca890662099c11740138066010408d800f0025010600781a704dd00ce007826e802300440048862802f003c002801b015e02448738a5f02bd003e002801b158e003c042809f051e02cc05a81c9002e0bd409e8227035a29aa00bc8c70009003e002837d000a003c00b801b007e2b1c11382a3063227640cb8005001e006c5638017044e0a8c01f831913b2026c0c980110066007424582b7019e049c0828347023e21aa00bc3b9032a026a007c00f000a0bfc245811f000a006c0848ac705ea0bec11382a305fe0b9c00e801700da17d457d4017868a0b8c00a88090046005c3c9400f8066006c0028ac705ea0bec11382a305fe003c00880410bea184c18c8069045e081c13c83950106022c0b1852303b2176c8b5404187fe006a00bc2b7002e0d1a01dc887091500ce019803f003500ce0308005006602fc002801b040e08ac0e64033800a006c1fb82a3041e09e41c886a70d5d00b600d862f05610016002801b012e036c08580c5027d001600d80050112025c01d8704803b006c03a803f0029006e00d8041003a01dc189802d0acd006e24b848f00361dc44418041003a0f6403b831300860a5c0a980910bca01c40194043892e006c03187708037010c0e880e100b20154000801b0082007403b83130426379a02ac49700aa07440708881052e054c02cc041003a01dc02c831280ab006c02081d101c2125c00e83d900ee0c4c039862f00aa016604880c90bc901560008ddf025a37a4282851f02f1006e00e80290086006c00b801900aa012c0538e4280ab010400e8077062603d4719888104263cca021c1d101c2010400e80770626013402885e480830744268401d82020104062801d00f2012a00ec10100ee035c0e884d10202010c06685e5003a01dc18980551b6a054c012856680ab015402c81a30ee1015608080590ee201ec02a849680f70074798405980b2040400e80f51e61016603b83130202007406685e500861ddc14b89db1b6a38cc012821e808701dc18980cd0bca01fc00e81d1010a0a3c3e48797110629f446389a30ee20b9c0ab843f09a204bc41f8261100e088c1a285df1fe617f407a8f2e803b01dc189801d023a03342f2807f0086021404980b71106008c3b8876b01f5010e00e80cd0bca010c03b805901ae1d7202cc07706260064012855300b2110418d8e6080b30c6c809401d803a074403b80cd0bca009406b8de0803b074404c8e5b003a01dc189807b0086402406680590bca1e542308843012a401a04cc0850082005202cc12b03a20462021c0590cea0744021812b11021fb472d8de105a202643b880bb03a201dc1898441200d02ee2f2802500ee0dc4189409980c6125a02cc6750bca0744021812b0fda016404c80251bc9026644081d100861fb40a980770ace0c4a02cc12b1102074402187ed02a6047403b83130cea179403f862f00b203ec3b880630eed016603b8313004a361c220801d00ee0c4c03d811d0aba06fc2a987d500b220e441f82810f521f5c04c8907036e0d1405d8a0b0bc900b6011802d0bca01e6044801480ef01e40e880768007000c0b34069800601a2028c00300a103360018416817b000c32940b7800622da059c003144902be0018a1a815b000c5c540ab8006440a053c00322d9029600189f88147000c540409f8006051204dc0030b39024e001878a8123000c04f408f80060612045c00302fd020e0018188802b000c00a407780ee01e4268407780ee01e6001894480ef131403b843f060101de00181470006023403b8015024600e42f28307050218d41e48079014a21743ad40799cba21746f14077818a12dc02580310a020502039c097033100d601a800480bb020402e407183362d3a004c2890011015e0c5805680db0f0c0a6406787620752032c18b05b5018e0e580f080bf000c323405994b6109a00fc23d0cd9) (ReplayFast.packedGroup 5 0x244009800702ca005c01780030ace0082001c0010016004c006801d0c0201140468003064a003a010c001001602440098007001a007c00e8165002e18040178ee9010e02c2003c01f001a007400080bd0012001c00b832508b200bc40480870a36017c715401381220004005801f0092007400980bd0012019405c40138122004c00f8001009200740068165002e0194300856701e603dc0f140138002002c024801d001a048400380570c5e00ac03e814b002604b47c0401f80020084065400d801a007c01080010016169a00fc00d000200dc0258089001602ac244400d803a000401b800d0096022400580ab002a02746e58f991f42009c33a801700ba00947d2400d803a00cc04081210052000420f8035002e035c07686df0fae07ac00687a50f2a215459087f10696154c00f8825093a18042d68cef1da200b46f84035803a00cc2ae802902421e7c06940338afa00e40198035002d00e6014807d01a500d6000802f003a0484005863510d20024302904b025a127a019c001001600642be402d88120302014c089000202ac0168029004e1a1a016c00100160054040857c8053180400e8121001a1ea43ca884300020124014802d002e15ec3028005208d00b6000800b007a19d405b830f000d00a6000800b002a15f200ec011003900960008037009608cc1c180058c5e022405580a70009007603580008037029c73d4019829e002200bca9d000200dc028804a802b00440188008802700dc0058f7f0c0e3c9a002c2ad000a0ab404481ab00720b140ce40118396004a004c0110c6a001c0008009002a005c54e81cf082617c433c40178022000401b809d11da028200ac009000200dc0258007002200542f88a9d002e19e200ac03700b5002600080370032002400a401981460064302809d1bad00662c58dd4802f18d40008037145e1f0200ac001008e00dc10882708023004c0e58011000200dc19c82328027014c0004011800e000401b8233005e011c00780110e26070a008c001006e16c2007c1b30013023431a87ba800f000401b80b10d55001607181f2800702b46df4001803600fc00d8005158e000443e80090022000c31980a90262001c0c6820a800f01dc00d8001000a002400880030152184c43e813d158e220c346800f051a099c020822f040e001c35f86bd16a2023c04585c3034a130a008c00500362b1c1278a5f0416027c1338041045d002600080050022006a001c0050036000443e800f158e000c14682270546010457d822f0bee081c1238007868617ac047400380360014563800110fa083c17e82270546003c0208019072a000a000c0010166))) (q (ReplayFast.packedGroup 3 0x12a003c011000200dc001804b008e028c01881f10ae9000e000800b0006001c00a800900de18041f080010016001c00c8003002a094400e800d003e012401b8b211012070c22c80b0800f0004005801f001a00740908007002e003c378808102b2183c07d80b100460ba42ee400f800e005c00080490f6a00340ac860f0c0a18041a64007803e000400e802f0ace001c38a8000800f001c00e800d000200bc00f86050c02003c192808700363ba2007c00100163d42003c00d069e00742af8001003e00bc09080810c7a06a42a9834b01861b7c49685250b0a229c3eb81ff0ee606ec0da804e80070004005801f003a) (q (ReplayFast.packedGroup 1 0xdc001804b003a00340058009002e04fc0128327068a00147e080df1f71001600080370006012c0058009027e003406380048013000401b8003019a) (ReplayFast.packedGroup 0 0x70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38633 : (runProg 6 (evenMask 217) (s38633,get4 s38633 0) p38633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h13 h50 h66 h75 h77 h85 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7607 u118 118),(R u1 Z3 1)⟩,⟨(R u50 Z899 50),Z5255,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1815 u97 97),(R Z6006 u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6853,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),Z3831,Z7800,(R u13 (R u1 Z212 1) 13)⟩,⟨Z1095,Z5417,Z1095,Z1095⟩,⟨Z2021,Z6198,Z2021,Z2021⟩,⟨Z2866,(R Z7016 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z377,Z4865,Z377,Z377⟩,⟨(R Z1354 u89 89),Z5652,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2200,Z6572,Z2200,Z2200⟩,⟨Z3081,(R Z7161 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u75 Z560 75),Z5107,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1574 32),Z5794,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),Z6713,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7292,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7701 u89 89),(R u1 Z43 1)⟩,⟨Z967,Z5284,Z967,Z967⟩,⟨(R (R Z1892 u33 33) u53 53),Z6050,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2644 50),Z6878,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z277,Z3868,Z7817,Z277⟩,⟨(R u85 Z1178 85),Z5499,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2050 48),Z6230,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2961 50),Z7044,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4910,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R Z1408 u89 89),Z5686,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2235 75),Z6604,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3133,Z7211,Z3133,Z3133⟩⟩,⟨⟨(R u13 Z619 13),Z5135,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u96 Z1607 96),Z5831,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6739,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3339,(R Z7518 u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3668,(R (R Z7720 u89 89) u116 116),(R u75 (R u65 Z129 65) 75)⟩,⟨Z999,Z5332,Z999,Z999⟩,⟨Z1934,Z6100,Z1934,Z1934⟩,⟨Z2750,Z6915,Z2750,Z2750⟩⟩,⟨⟨Z310,Z3886,(R (R Z7836 u116 116) u118 118),Z310⟩,⟨(R u32 Z1218 32),Z5548,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,Z6398,Z2110,Z2110⟩,⟨(R Z2997 u114 114),Z7098,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z483,Z5007,Z483,Z483⟩,⟨(R u96 Z1457 96),Z5720,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z6640,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,(R Z7246 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u13 Z677 13),Z5166,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1652 96),Z5859,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z6759 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,Z7544,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3759,(R Z7776 u116 116),Z177⟩,⟨(R Z1040 u116 116),Z5370,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1993,(R Z6152 u118 118),Z1993,Z1993⟩,⟨Z2827,Z6967,Z2827,Z2827⟩⟩,⟨⟨Z345,Z4808,Z345,Z345⟩,⟨(R (R Z1278 u17 17) u57 57),Z5584,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2159,Z6444,Z2159,Z2159⟩,⟨Z3042,(R Z7140 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z511 u66 66),Z5067,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1531 32),Z5751,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2315 13),(R Z6672 u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3248,Z7276,Z3248,Z3248⟩⟩,⟨⟨(R u75 Z767 75),Z5202,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1787 u33 33),(R Z5930 u116 116),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2477 112),Z6811,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,(R Z7560 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,Z7614,(R u1 Z9 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5260,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1839 u34 34),Z6016,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2612 113),(R Z6864 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3855,(R Z7805 u116 116),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1122 85),Z5430,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2026,Z6206,Z2026,Z2026⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7024 u116 116),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z382,Z4877,Z382,Z382⟩,⟨(R Z1358 u89 89),Z5661,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2214 u11 11),(R Z6580 u116 116),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3101,(R Z7165 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z564 75),Z5114,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1578 32),Z5813,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6723,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R (R Z7707 u89 89) u118 118),(R u1 Z92 1)⟩,⟨Z972,Z5291,Z972,Z972⟩,⟨(R (R Z1897 u33 33) u53 53),Z6072,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2648,(R Z6890 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z287,Z3872,(R Z7821 u116 116),Z287⟩,⟨(R u85 Z1188 85),Z5508,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2065 112),Z6370,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7052,Z2965,Z2965⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4916,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1426 32),Z5696,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6612 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3145,(R Z7216 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R u13 Z628 13),Z5141,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1631 32),Z5835,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),(R Z6743 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z7532,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R (R Z7724 u89 89) u118 118),Z152⟩,⟨Z1015,Z5339,Z1015,Z1015⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨Z2787,Z6951,Z2787,Z2787⟩⟩,⟨⟨Z322,Z4755,(R Z7840 u116 116),Z322⟩,⟨(R u96 Z1232 96),Z5561,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,Z6416,Z2121,Z2121⟩,⟨Z3006,Z7103,Z3006,Z3006⟩⟩,⟨⟨Z489,Z5053,Z489,Z489⟩,⟨(R u13 Z1476 13),Z5733,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2286 112),Z6648,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3182,Z7263,Z3182,Z3182⟩⟩,⟨⟨Z714,Z5173,Z714,Z714⟩,⟨(R u96 Z1656 96),Z5863,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z6793,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,Z7548,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z187,Z3763,(R Z7783 u116 116),Z187⟩,⟨(R u85 Z1072 85),Z5381,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2004,Z6160,Z2004,Z2004⟩,⟨Z2832,(R (R Z6987 u89 89) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z349,Z4820,Z349,Z349⟩,⟨Z1315,Z5594,Z1315,Z1315⟩,⟨(R u98 Z2170 98),(R Z6504 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3046,(R Z7146 u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u75 Z543 75),Z5071,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1535 32),Z5765,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,(R Z6682 u118 118),Z2332,Z2332⟩,⟨Z3260,(R Z7280 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z777,Z5225,Z777,Z777⟩,⟨Z1796,Z5956,Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6816,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3495,Z7565,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7622 u116 116),(R u65 Z25 65)⟩,⟨Z936,Z5264,Z936,Z936⟩,⟨(R u98 Z1845 98),Z6024,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2616 113),(R Z6870 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z3859,(R Z7809 u118 118),Z261⟩,⟨(R u85 Z1129 85),Z5473,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2032 48),(R Z6214 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),(R Z7028 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z403,Z4895,Z403,Z403⟩,⟨Z1375,Z5669,Z1375,Z1375⟩,⟨Z2226,Z6588,Z2226,Z2226⟩,⟨Z3108,Z7170,Z3108,Z3108⟩⟩,⟨⟨Z591,Z5122,Z591,Z591⟩,⟨(R u96 Z1599 96),Z5823,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6727,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3325,Z7498,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R Z7711 u89 89),(R u65 Z115 65)⟩,⟨(R Z984 u81 81),Z5304,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1911,(R Z6080 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z6903,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3878,(R Z7825 u118 118),(R Z295 u66 66)⟩,⟨Z1192,Z5529,Z1192,Z1192⟩,⟨(R u112 Z2073 112),(R Z6379 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,Z7087,Z2979,Z2979⟩⟩,⟨⟨Z473,Z4931,Z473,Z473⟩,⟨(R u96 Z1440 96),Z5700,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),Z6620,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3152,(R Z7222 u118 118),Z3152,Z3152⟩⟩,⟨⟨(R u13 Z637 13),Z5145,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u96 Z1644 96),Z5844,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z6747,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R Z7728 u89 89),Z159⟩,⟨Z1021,Z5357,Z1021,Z1021⟩,⟨(R u98 Z1963 98),Z6136,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2807,Z6955,Z2807,Z2807⟩⟩,⟨⟨Z332,Z4763,(R Z7845 u118 118),Z332⟩,⟨(R u96 Z1241 96),Z5565,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u97 97),(R Z6426 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7122 u89 89) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z497,Z5059,Z497,Z497⟩,⟨(R u85 Z1501 85),Z5742,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u13 Z2304 13),(R Z6660 u116 116),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R Z3208 u118 118),(R Z7267 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z720 u77 77),Z5184,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5868,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),Z6799,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3441,(R (R Z7552 u116 116) u118 118),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3822,(R Z7787 u118 118),(R Z191 u66 66)⟩,⟨(R u85 Z1082 85),Z5394,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2010,Z6177,Z2010,Z2010⟩,⟨Z2836,(R Z7003 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z353,Z4830,Z353,Z353⟩,⟨Z1329,Z5606,Z1329,Z1329⟩,⟨(R u98 Z2177 98),(R (R Z6512 u89 89) u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3050,(R Z7152 u116 116),Z3050,Z3050⟩⟩,⟨⟨(R u75 Z547 75),Z5078,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1549 96),Z5779,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z6692,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7284 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5231,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z5974,Z1800,Z1800⟩,⟨(R u112 Z2485 112),(R (R Z6833 u89 89) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3505,(R (R Z7582 u89 89) u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7626 u118 118),(R u1 Z37 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z5269,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z6034,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u50 Z2640 50),(R Z6874 u118 118),(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z269,Z3863,Z7813,Z269⟩,⟨Z1148,Z5483,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z6222,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4901,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u75 Z1403 75),Z5681,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2230 75),Z6596,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7207,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z599 75),Z5131,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1603 96),Z5827,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6731,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,(R Z7514 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3661,(R Z7715 u89 89),(R u75 (R u65 Z125 65) 75)⟩,⟨Z989,Z5311,Z989,Z989⟩,⟨(R Z1920 u97 97),Z6088,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u50 Z2746 50),Z6910,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z300,Z3882,Z7831,Z300⟩,⟨(R u32 Z1203 32),Z5541,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z6390,Z2084,Z2084⟩,⟨Z2991,Z7091,Z2991,Z2991⟩⟩,⟨⟨Z478,Z4971,Z478,Z478⟩,⟨(R u96 Z1450 96),Z5706,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z6630 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3156,(R (R Z7242 u89 89) u116 116),Z3156,Z3156⟩⟩,⟨⟨(R u13 Z643 13),Z5156,(R u13 Z643 13),(R u13 Z643 13)⟩,⟨(R u96 Z1648 96),Z5852,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6755,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R Z7540 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z163,Z3716,(R Z7770 u116 116),Z163⟩,⟨Z1036,Z5362,Z1036,Z1036⟩,⟨Z1980,Z6144,Z1980,Z1980⟩,⟨Z2818,Z6962,Z2818,Z2818⟩⟩,⟨⟨Z340,Z4775,Z7852,Z340⟩,⟨(R u96 Z1247 96),Z5580,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2140,Z6434,Z2140,Z2140⟩,⟨Z3034,(R Z7126 u89 89),Z3034,Z3034⟩⟩,⟨⟨(R Z506 u66 66),Z5063,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1521 32),Z5746,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u13 Z2311 13),(R Z6666 u116 116),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3233,(R Z7272 u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u13 Z738 13),Z5190,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z6803,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,(R Z7556 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3827,Z7795,(R u13 (R u1 Z199 1) 13)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5413,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z2017,Z6182,Z2017,Z2017⟩,⟨Z2841,(R Z7010 u116 116),Z2841,Z2841⟩⟩,⟨⟨Z359,Z4848,Z359,Z359⟩,⟨Z1349,Z5641,Z1349,Z1349⟩,⟨(R u98 Z2182 98),(R Z6524 u89 89),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3074,Z7157,Z3074,Z3074⟩⟩,⟨⟨(R u75 Z554 75),Z5097,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u96 Z1559 96),Z5787,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u77 77),Z6702,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7288,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5242,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1811,Z5994,Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R Z6837 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R Z7600 u118 118),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7608,(R u1 Z4 1)⟩,⟨(R u50 Z903 50),Z5257,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1817 u97 97),(R Z6008 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6857 u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,Z7802,(R u65 Z221 65)⟩,⟨Z1114,Z5423,Z1114,Z1114⟩,⟨Z2022,Z6200,Z2022,Z2022⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7017 u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z378,Z4868,Z378,Z378⟩,⟨(R Z1355 u89 89),Z5657,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2201,Z6574,Z2201,Z2201⟩,⟨Z3082,(R Z7162 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u75 Z561 75),Z5108,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1575 32),Z5801,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),Z6714,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,(R Z7490 u89 89),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7702 u89 89),Z88⟩,⟨Z968,Z5286,Z968,Z968⟩,⟨(R Z1893 u33 33),(R Z6060 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2645,Z6879,Z2645,Z2645⟩⟩,⟨⟨Z281,Z3869,(R (R Z7818 u116 116) u118 118),Z281⟩,⟨(R u85 Z1185 85),Z5501,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2058 112),Z6232,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7045,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z426 1),Z4913,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1419 32),Z5692,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,(R Z6606 u116 116),Z2236,Z2236⟩,⟨Z3135,Z7212,Z3135,Z3135⟩⟩,⟨⟨(R u13 Z620 13),Z5137,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1608 96),Z5832,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6740,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3341,(R Z7519 u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R (R Z7721 u89 89) u116 116),(R u65 Z130 65)⟩,⟨Z1005,Z5334,Z1005,Z1005⟩,⟨(R Z1946 u34 34),Z6102,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u50 Z2751 50),Z6946,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z318,Z4733,(R Z7837 u116 116),Z318⟩,⟨(R u32 Z1219 32),Z5551,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2113,Z6400,Z2113,Z2113⟩,⟨(R Z2998 u114 114),Z7099,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z484,Z5028,Z484,Z484⟩,⟨(R u96 Z1458 96),Z5727,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z6642,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,(R Z7259 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u13 Z678 13),Z5167,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1653 96),Z5860,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z6760,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3418,Z7545,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z184,Z3760,(R Z7777 u118 118),Z184⟩,⟨(R Z1041 u116 116),Z5374,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1994,Z6154,Z1994,Z1994⟩,⟨Z2828,(R Z6984 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z346,Z4816,Z346,Z346⟩,⟨(R (R Z1279 u17 17) u57 57),Z5585,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2162 u34 34),Z6446,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3043,Z7142,Z3043,Z3043⟩⟩,⟨⟨(R u75 Z539 75),Z5068,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1532 32),Z5752,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,(R Z6676 u118 118),Z2326,Z2326⟩,⟨Z3249,Z7277,Z3249,Z3249⟩⟩,⟨⟨(R u75 Z768 75),Z5203,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z5934 u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6812 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3462,Z7562,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R (R Z7618 u116 116) u118 118),(R u1 Z12 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5261,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1840 u34 34),Z6018,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2613 113),Z6866,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R Z7806 u116 116),(R u65 Z233 65)⟩,⟨(R u85 Z1124 85),Z5448,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2027,Z6208,Z2027,Z2027⟩,⟨(R u113 Z2921 113),(R Z7025 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4878,Z386,Z386⟩,⟨Z1359,Z5662,Z1359,Z1359⟩,⟨Z2217,(R Z6582 u118 118),Z2217,Z2217⟩,⟨(R Z3103 u116 116),(R Z7166 u118 118),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z565,Z5116,Z565,Z565⟩,⟨(R u32 Z1579 32),Z5814,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),Z6724,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,(R Z7495 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R Z7708 u89 89),(R u1 Z100 1)⟩,⟨Z979,Z5293,Z979,Z979⟩,⟨Z1899,Z6074,Z1899,Z1899⟩,⟨(R u113 Z2718 113),Z6893,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z289,Z3874,(R Z7822 u116 116),Z289⟩,⟨(R u85 Z1189 85),Z5513,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2067 112),Z6373,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2966 50),Z7082,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z459,Z4920,Z459,Z459⟩,⟨(R u32 Z1430 32),Z5697,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6614,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,Z7218,Z3147,Z3147⟩⟩,⟨⟨(R u13 Z631 13),Z5142,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R u32 Z1636 32),Z5836,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6744,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7533 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z153,Z3697,(R (R Z7725 u89 89) u118 118),Z153⟩,⟨Z1016,Z5342,Z1016,Z1016⟩,⟨(R u98 Z1955 98),Z6120,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2795,Z6952,Z2795,Z2795⟩⟩,⟨⟨Z323,Z4757,(R Z7841 u116 116),Z323⟩,⟨(R u96 Z1235 96),Z5562,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2128,Z6420,Z2128,Z2128⟩,⟨Z3009,Z7105,Z3009,Z3009⟩⟩,⟨⟨Z491,Z5056,Z491,Z491⟩,⟨(R u13 Z1478 13),Z5738,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨(R u112 Z2287 112),Z6652,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3184,Z7264,Z3184,Z3184⟩⟩,⟨⟨Z715,Z5179,Z715,Z715⟩,⟨(R u96 Z1657 96),Z5864,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R Z6795 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7549,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3764,(R Z7784 u116 116),(R Z188 u66 66)⟩,⟨(R u85 Z1076 85),Z5389,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2006,Z6162,Z2006,Z2006⟩,⟨Z2833,(R Z6988 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z350,Z4821,Z350,Z350⟩,⟨Z1316,Z5596,Z1316,Z1316⟩,⟨(R u98 Z2171 98),(R Z6508 u89 89),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3047,(R Z7147 u118 118),Z3047,Z3047⟩⟩,⟨⟨(R u75 Z544 75),Z5072,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1546 96),Z5767,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2333,(R Z6684 u118 118),Z2333,Z2333⟩,⟨Z3261,(R Z7281 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5227,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z5958,Z1797,Z1797⟩,⟨(R u112 Z2482 112),(R Z6830 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,Z7566,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7623 u118 118),(R u65 Z28 65)⟩,⟨Z941,Z5265,Z941,Z941⟩,⟨(R u98 Z1846 98),Z6028,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2617 113),(R Z6871 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,Z3860,(R Z7810 u118 118),Z262⟩,⟨Z1133,Z5476,Z1133,Z1133⟩,⟨(R u48 Z2038 48),(R Z6216 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2933 113),(R Z7029 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z404,Z4896,Z404,Z404⟩,⟨(R Z1385 u11 11),Z5671,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2227,Z6590,Z2227,Z2227⟩,⟨Z3109,Z7202,Z3109,Z3109⟩⟩,⟨⟨(R u75 Z593 75),Z5123,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1600 96),Z5824,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6728,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3656,(R (R Z7712 u89 89) u116 116),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z985 u81 81),Z5305,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1912,(R Z6082 u118 118),Z1912,Z1912⟩,⟨(R u113 (R u85 Z2725 85) 113),Z6904,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3879,(R Z7826 u118 118),(R Z296 u66 66)⟩,⟨Z1193,Z5531,Z1193,Z1193⟩,⟨(R u112 Z2074 112),(R Z6380 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,Z7088,Z2984,Z2984⟩⟩,⟨⟨Z475,Z4932,Z475,Z475⟩,⟨(R u96 Z1444 96),Z5701,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),Z6624,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3153,Z7223,Z3153,Z3153⟩⟩,⟨⟨(R u13 Z638 13),Z5146,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u96 Z1645 96),Z5845,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6750,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z7537,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z160,Z3704,(R Z7729 u89 89),Z160⟩,⟨Z1023,Z5358,Z1023,Z1023⟩,⟨(R u98 Z1968 98),Z6138,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6956,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z333,Z4767,(R Z7846 u118 118),Z333⟩,⟨(R u96 Z1242 96),Z5573,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2134 u97 97),(R Z6428 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3031,(R (R Z7123 u89 89) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z498,Z5060,Z498,Z498⟩,⟨(R u85 Z1507 85),Z5743,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u13 Z2305 13),(R Z6662 u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R Z3210 u118 118),Z7268,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z721 u77 77),Z5185,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5869,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2467 48),(R Z6800 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3443,(R Z7553 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3823,(R Z7788 u118 118),(R Z193 u66 66)⟩,⟨(R u85 Z1083 85),Z5404,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2014,Z6178,Z2014,Z2014⟩,⟨Z2837,(R Z7004 u118 118),Z2837,Z2837⟩⟩,⟨⟨Z354,Z4833,Z354,Z354⟩,⟨Z1333,Z5624,Z1333,Z1333⟩,⟨Z2178,(R (R Z6514 u89 89) u118 118),Z2178,Z2178⟩,⟨Z3051,(R Z7153 u118 118),Z3051,Z3051⟩⟩,⟨⟨(R u75 Z548 75),Z5083,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1556 96),Z5780,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2343 u77 77),Z6696,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7285 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5234,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1801,Z5978,Z1801,Z1801⟩,⟨(R u112 Z2487 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,(R (R Z7583 u89 89) u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7697 u89 89),(R u1 Z38 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5274,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z6036,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 Z2641 50),(R Z6875 u118 118),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z270,Z3864,Z7814,Z270⟩,⟨Z1167,Z5484,Z1167,Z1167⟩,⟨(R u48 Z2045 48),Z6224,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z7033,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),Z4903,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5682,Z1404,Z1404⟩,⟨(R u75 Z2231 75),Z6598,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7208,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z606,Z5132,Z606,Z606⟩,⟨(R u96 Z1604 96),Z5828,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6734,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R Z7515 u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R Z7717 u89 89),(R u65 Z126 65)⟩,⟨Z990,Z5312,Z990,Z990⟩,⟨(R Z1922 u97 97),Z6090,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2747 50),(R Z6911 u116 116),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z305,Z3883,(R (R Z7833 u116 116) u118 118),Z305⟩,⟨(R u32 Z1209 32),Z5543,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6392,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2993 u114 114),Z7092,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z479,Z4986,Z479,Z479⟩,⟨(R u96 Z1451 96),Z5707,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R Z6632 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3157,(R (R Z7243 u89 89) u118 118),Z3157,Z3157⟩⟩,⟨⟨(R u13 Z644 13),Z5157,(R u13 Z644 13),(R u13 Z644 13)⟩,⟨(R u96 Z1649 96),Z5855,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6756,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,(R Z7541 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z164,Z3719,(R Z7771 u118 118),Z164⟩,⟨(R Z1037 u116 116),Z5363,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1989,(R Z6146 u116 116),Z1989,Z1989⟩,⟨Z2821,Z6964,Z2821,Z2821⟩⟩,⟨⟨Z341,Z4778,Z341,Z341⟩,⟨Z1255,Z5581,Z1255,Z1255⟩,⟨Z2143,Z6436,Z2143,Z2143⟩,⟨Z3035,Z7137,Z3035,Z3035⟩⟩,⟨⟨(R Z507 u66 66),Z5064,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1522 32),Z5747,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R Z6667 u116 116),Z2312,Z2312⟩,⟨Z3234,(R Z7273 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R u13 Z739 13),Z5191,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1770,Z5883,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6804,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R Z7557 u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3828,(R Z7797 u116 116),(R u1 Z201 1)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5414,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2018,Z6184,Z2018,Z2018⟩,⟨Z2852,(R Z7011 u118 118),Z2852,Z2852⟩⟩,⟨⟨Z360,Z4851,Z360,Z360⟩,⟨Z1350,Z5644,Z1350,Z1350⟩,⟨Z2185,(R Z6528 u89 89),Z2185,Z2185⟩,⟨Z3075,(R (R Z7158 u116 116) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z557 75),Z5101,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1560 96),Z5788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2347 u77 77),Z6704,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7289,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨(R Z1812 u97 97),Z5998,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6838 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3515,Z7601,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7612 u116 116),(R u1 Z5 1)⟩,⟨(R Z904 u17 17),Z5258,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1818,(R Z6012 u118 118),Z1818,Z1818⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6858 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3852,(R (R Z7803 u116 116) u118 118),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z1116 u21 21),Z5427,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2024,Z6202,Z2024,Z2024⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R Z7022 u116 116) u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z379,Z4871,Z379,Z379⟩,⟨(R Z1356 u89 89),Z5658,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,⟨(R Z3099 u116 116),(R Z7163 u118 118),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u75 Z562 75),Z5110,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1576 32),Z5807,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),Z6717,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R Z7705 u89 89),(R u1 Z89 1)⟩,⟨Z969,Z5287,Z969,Z969⟩,⟨(R (R Z1894 u33 33) u53 53),Z6066,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2646,Z6882,Z2646,Z2646⟩⟩,⟨⟨Z282,Z3870,(R Z7819 u116 116),Z282⟩,⟨(R u85 Z1186 85),Z5505,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2061 112),Z6352,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2963 50),(R Z7047 u116 116),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4914,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u32 Z1420 32),Z5694,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z6608 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3143,Z7213,Z3143,Z3143⟩⟩,⟨⟨(R u13 Z621 13),Z5138,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1628 32),Z5833,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z6741,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3351,(R Z7520 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R (R Z7722 u89 89) u116 116),Z141⟩,⟨Z1008,Z5336,Z1008,Z1008⟩,⟨(R Z1950 u34 34),Z6104,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u50 Z2752 50),(R Z6948 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z320,Z4745,(R Z7838 u116 116),Z320⟩,⟨(R u32 Z1221 32),Z5555,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,(R Z6408 u89 89),Z2115,Z2115⟩,⟨Z2999,(R Z7101 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z486,Z5030,Z486,Z486⟩,⟨Z1466,Z5730,Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z6644,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3179,(R Z7260 u118 118),Z3179,Z3179⟩⟩,⟨⟨(R u13 Z679 13),Z5168,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1654 96),Z5861,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6761,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,(R Z7546 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z185,Z3761,Z7779,Z185⟩,⟨(R u85 Z1070 85),Z5378,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z2830,(R Z6985 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z347,Z4817,Z347,Z347⟩,⟨(R (R Z1280 u17 17) u57 57),Z5586,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u98 Z2164 98),Z6448,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3044,Z7144,Z3044,Z3044⟩⟩,⟨⟨(R u75 Z541 75),Z5069,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1533 32),Z5760,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R Z6678 u118 118),Z2327,Z2327⟩,⟨Z3251,(R (R Z7278 u116 116) u118 118),Z3251,Z3251⟩⟩,⟨⟨Z770,Z5211,Z770,Z770⟩,⟨(R (R Z1789 u33 33) u51 51),Z5951,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6813 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,Z7563,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3564,(R Z7620 u116 116),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5262,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1843,Z6020,Z1843,Z1843⟩,⟨(R u113 Z2614 113),Z6868,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3857,(R Z7807 u116 116),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1126 85),Z5453,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2028,(R Z6210 u116 116),Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R Z7026 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z400,Z4879,Z400,Z400⟩,⟨Z1360,Z5667,Z1360,Z1360⟩,⟨(R u75 Z2219 75),(R Z6584 u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3104 u116 116),Z7167,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z588 u11 11),Z5117,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1580 32),Z5815,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2363 48),(R Z6725 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,(R Z7496 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z7709 u89 89),(R u1 Z101 1)⟩,⟨Z980,Z5298,Z980,Z980⟩,⟨Z1901,Z6076,Z1901,Z1901⟩,⟨(R u113 Z2719 113),(R Z6895 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z3875,(R Z7823 u118 118),Z293⟩,⟨(R u85 Z1190 85),Z5516,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2070 112),Z6374,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2973,(R Z7084 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z471,Z4924,Z471,Z471⟩,⟨(R u32 Z1431 32),Z5698,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z6616,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,Z7220,Z3150,Z3150⟩⟩,⟨⟨(R u13 Z633 13),Z5143,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1642 32),Z5837,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),Z6745,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3376,(R Z7534 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z157,Z3699,(R (R Z7726 u89 89) u118 118),Z157⟩,⟨Z1017,Z5345,Z1017,Z1017⟩,⟨(R u98 Z1957 98),(R Z6128 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2796,(R Z6953 u116 116),Z2796,Z2796⟩⟩,⟨⟨Z326,Z4760,(R Z7842 u116 116),Z326⟩,⟨(R u96 Z1236 96),Z5563,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u97 97),Z6422,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3018,(R Z7120 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z492,Z5057,Z492,Z492⟩,⟨(R u13 Z1482 13),Z5740,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2295,(R (R Z6656 u116 116) u118 118),Z2295,Z2295⟩,⟨Z3190,Z7265,Z3190,Z3190⟩⟩,⟨⟨(R Z718 u77 77),Z5182,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z6797,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7550,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3820,(R Z7785 u116 116),(R Z189 u66 66)⟩,⟨(R u85 Z1077 85),Z5391,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2007,Z6164,Z2007,Z2007⟩,⟨Z2834,(R Z6989 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z351,Z4822,Z351,Z351⟩,⟨Z1317,Z5597,Z1317,Z1317⟩,⟨Z2172,(R (R Z6510 u89 89) u116 116),Z2172,Z2172⟩,⟨Z3048,Z7148,Z3048,Z3048⟩⟩,⟨⟨(R u75 Z545 75),Z5075,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1547 96),Z5775,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6686 u118 118),Z2335,Z2335⟩,⟨Z3262,(R Z7282 u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5229,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,Z5962,Z1798,Z1798⟩,⟨(R u112 Z2483 112),(R Z6831 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3501,(R Z7579 u89 89),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3613,(R Z7624 u118 118),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z944,Z5266,Z944,Z944⟩,⟨(R u98 Z1848 98),Z6030,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2626 u116 116),(R Z6872 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z263,Z3861,(R Z7811 u118 118),Z263⟩,⟨Z1138,Z5480,Z1138,Z1138⟩,⟨(R u48 Z2039 48),Z6218,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),(R Z7030 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z405,Z4897,Z405,Z405⟩,⟨(R u75 Z1394 75),Z5674,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2228 75),Z6592,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3115,(R Z7204 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u75 Z594 75),Z5126,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1601 96),Z5825,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6729,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,Z7500,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R (R Z7713 u89 89) u118 118),(R u65 Z117 65)⟩,⟨(R Z986 u81 81),Z5306,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1918 u97 97),(R Z6084 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z6906 u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3880,Z7827,(R Z298 u66 66)⟩,⟨Z1194,Z5537,Z1194,Z1194⟩,⟨(R u112 Z2076 112),(R Z6384 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R Z7089 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z476,Z4939,Z476,Z476⟩,⟨(R u96 Z1445 96),Z5702,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z6628,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3154,(R Z7240 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R u13 Z639 13),Z5147,(R u13 Z639 13),(R u13 Z639 13)⟩,⟨(R u96 Z1646 96),Z5849,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6751,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,Z7538,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R Z7730 u89 89),Z161⟩,⟨Z1027,Z5359,Z1027,Z1027⟩,⟨(R Z1974 u118 118),Z6140,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6957,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z4773,(R Z7847 u118 118),Z334⟩,⟨(R u96 Z1244 96),Z5574,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2135 u97 97),(R Z6430 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3032,(R Z7124 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z501,Z5061,Z501,Z501⟩,⟨(R (R Z1515 u77 77) u89 89),Z5744,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u13 Z2308 13),(R Z6664 u116 116),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3211,Z7269,Z3211,Z3211⟩⟩,⟨⟨Z723,Z5186,Z723,Z723⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5870,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6801 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,(R Z7554 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z194,Z3824,(R Z7789 u118 118),Z194⟩,⟨(R u85 Z1084 85),Z5405,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z2015,Z6179,Z2015,Z2015⟩,⟨Z2838,Z7005,Z2838,Z2838⟩⟩,⟨⟨Z356,Z4839,Z356,Z356⟩,⟨Z1347,Z5625,Z1347,Z1347⟩,⟨(R u98 Z2179 98),(R (R Z6516 u89 89) u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3052,Z7154,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z550 75),Z5084,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1557 96),Z5784,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u77 77),Z6698,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7286 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5236,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,Z5980,Z1808,Z1808⟩,⟨(R u113 Z2511 113),(R Z6835 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3508,Z7597,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3617,(R (R Z7699 u89 89) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5277,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1869 u116 116),Z6046,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 Z2642 50),(R Z6876 u118 118),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z272,Z3866,Z7815,Z272⟩,⟨(R u85 Z1175 85),Z5487,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2047 48),Z6226,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,Z7034,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z415 1),Z4904,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u75 Z1405 75),Z5683,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2232,Z6600,Z2232,Z2232⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7209 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z611,Z5133,Z611,Z611⟩,⟨(R u96 Z1605 96),Z5829,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6735,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3335,(R (R Z7516 u89 89) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R (R (R Z7718 u89 89) u116 116) u118 118),(R u65 Z127 65)⟩,⟨Z992,Z5328,Z992,Z992⟩,⟨(R Z1923 u97 97),Z6092,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2748,(R Z6912 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z308,Z3884,(R (R Z7834 u116 116) u118 118),Z308⟩,⟨(R u32 Z1215 32),Z5545,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6394,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2994 u114 114),Z7093,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z480,Z4992,Z480,Z480⟩,⟨(R u96 Z1452 96),Z5712,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),(R Z6636 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R Z7244 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z671,Z5160,Z671,Z671⟩,⟨(R u96 Z1650 96),Z5856,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6757,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,Z7542,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z174,Z3756,Z7772,Z174⟩,⟨(R Z1038 u116 116),Z5368,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1990,(R Z6148 u116 116),Z1990,Z1990⟩,⟨Z2822,(R Z6965 u116 116),Z2822,Z2822⟩⟩,⟨⟨Z342,Z4779,Z342,Z342⟩,⟨(R Z1275 u17 17),Z5582,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2146,Z6438,Z2146,Z2146⟩,⟨Z3037,Z7138,Z3037,Z3037⟩⟩,⟨⟨(R Z509 u66 66),Z5065,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1523 32),Z5749,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u13 Z2313 13),(R Z6668 u116 116),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3235,Z7274,Z3235,Z3235⟩⟩,⟨⟨(R u13 Z740 13),Z5192,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1783,Z5887,Z1783,Z1783⟩,⟨(R u112 Z2475 112),Z6805,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3452,(R Z7558 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3829,(R Z7798 u118 118),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5415,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2019,(R Z6190 u89 89),Z2019,Z2019⟩,⟨Z2864,Z7012,Z2864,Z2864⟩⟩,⟨⟨Z372,Z4854,Z372,Z372⟩,⟨Z1351,Z5649,Z1351,Z1351⟩,⟨Z2189,(R Z6532 u89 89),Z2189,Z2189⟩,⟨Z3077,(R Z7159 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u75 Z558 75),Z5102,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1561 96),Z5791,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6708,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7290,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z897,Z5252,Z897,Z897⟩,⟨(R Z1813 u97 97),Z6002,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z6850 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3528,Z7604,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R Z7613 u118 118),(R u1 Z8 1)⟩,⟨Z920,Z5259,Z920,Z920⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6863 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7804 u116 116),(R u65 Z227 65)⟩,⟨Z1121,Z5429,Z1121,Z1121⟩,⟨Z2025,Z6204,Z2025,Z2025⟩,⟨(R Z2890 u118 118),(R Z7023 u116 116),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z380,Z4875,Z380,Z380⟩,⟨(R Z1357 u89 89),Z5660,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2212 u11 11),(R Z6578 u116 116),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3100 u116 116),(R Z7164 u118 118),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u75 Z563 75),Z5111,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1577 32),Z5809,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6718,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,Z7493,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R (R Z7706 u89 89) u116 116),(R u1 Z91 1)⟩,⟨Z971,Z5288,Z971,Z971⟩,⟨(R (R Z1896 u33 33) u53 53),Z6070,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩⟩,⟨⟨Z283,Z3871,(R Z7820 u116 116),Z283⟩,⟨(R u85 Z1187 85),Z5506,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2064 112),Z6366,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2964 50),(R Z7048 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u65 Z441 65),Z4915,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1425 32),Z5695,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6610 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3144,Z7214,Z3144,Z3144⟩⟩,⟨⟨(R u13 Z622 13),Z5140,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1629 32),Z5834,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R Z6742 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3352,Z7531,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3677,(R (R Z7723 u89 89) u118 118),Z146⟩,⟨Z1014,Z5337,Z1014,Z1014⟩,⟨(R u98 Z1951 98),Z6114,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2754,Z6950,Z2754,Z2754⟩⟩,⟨⟨Z321,Z4751,(R Z7839 u116 116),Z321⟩,⟨(R u96 Z1229 96),Z5560,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2116,Z6414,Z2116,Z2116⟩,⟨Z3005,(R Z7102 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z488,Z5031,Z488,Z488⟩,⟨(R u13 Z1472 13),Z5731,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2285 112),Z6646,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,Z7261,Z3181,Z3181⟩⟩,⟨⟨Z697,Z5172,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5862,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6762,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,(R Z7547 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z186,Z3762,(R (R Z7782 u116 116) u118 118),Z186⟩,⟨(R u85 Z1071 85),Z5379,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2002,Z6158,Z2002,Z2002⟩,⟨Z2831,(R (R Z6986 u89 89) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z348,Z4818,Z348,Z348⟩,⟨Z1307,Z5589,Z1307,Z1307⟩,⟨(R u98 Z2167 98),(R Z6500 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3045,Z7145,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z542 75),Z5070,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1534 32),Z5764,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,(R Z6680 u118 118),Z2329,Z2329⟩,⟨Z3255,(R Z7279 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R Z774 u77 77),Z5217,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5954,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6814,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3488,Z7564,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7621 u116 116),(R u65 Z24 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5263,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1844 u34 34),Z6022,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2615 113),(R (R Z6869 u116 116) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z3858,(R Z7808 u118 118),Z247⟩,⟨(R u85 Z1127 85),Z5459,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2029,(R Z6212 u116 116),Z2029,Z2029⟩,⟨(R u113 Z2927 113),(R Z7027 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z401,Z4882,Z401,Z401⟩,⟨Z1362,Z5668,Z1362,Z1362⟩,⟨(R u75 Z2224 75),Z6586,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3105,Z7169,Z3105,Z3105⟩⟩,⟨⟨(R Z590 u11 11),Z5120,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1582 32),Z5816,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6726 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,Z7497,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R Z7710 u89 89),(R u1 Z104 1)⟩,⟨(R Z983 u81 81),Z5303,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1905,(R Z6078 u116 116),Z1905,Z1905⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z6896 u118 118),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3876,(R Z7824 u118 118),(R Z294 u66 66)⟩,⟨Z1191,Z5526,Z1191,Z1191⟩,⟨(R u112 Z2071 112),Z6376,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z7086,Z2978,Z2978⟩⟩,⟨⟨Z472,Z4926,Z472,Z472⟩,⟨(R u32 Z1432 32),Z5699,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),Z6618,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,(R Z7221 u116 116),Z3151,Z3151⟩⟩,⟨⟨(R u13 Z634 13),Z5144,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1643 96),Z5840,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),Z6746,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,Z7535,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z158,Z3701,(R Z7727 u89 89),Z158⟩,⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1959,Z6134,Z1959,Z1959⟩,⟨Z2797,(R Z6954 u118 118),Z2797,Z2797⟩⟩,⟨⟨Z328,Z4761,(R Z7843 u118 118),Z328⟩,⟨(R u96 Z1238 96),Z5564,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),Z6424,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7121 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z495,Z5058,Z495,Z495⟩,⟨(R u13 Z1485 13),Z5741,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u13 Z2302 13),(R Z6658 u116 116),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R Z3206 u118 118),(R Z7266 u116 116),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z719 u77 77),Z5183,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u98 Z1749 98),Z5866,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2461 48),Z6798,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,Z7551,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3821,(R Z7786 u116 116),(R Z190 u66 66)⟩,⟨(R u85 Z1078 85),Z5393,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z2009,Z6168,Z2009,Z2009⟩,⟨Z2835,(R Z6990 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z352,Z4825,Z352,Z352⟩,⟨Z1327,Z5603,Z1327,Z1327⟩,⟨(R u98 Z2176 98),(R (R Z6511 u89 89) u116 116),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3049,Z7149,Z3049,Z3049⟩⟩,⟨⟨(R u75 Z546 75),Z5077,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1548 96),Z5778,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R Z6688 u118 118),Z2338,Z2338⟩,⟨Z3264,(R Z7283 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5230,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z5964,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z6832 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3503,(R Z7581 u89 89),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7625 u118 118),(R u1 Z36 1)⟩,⟨(R Z957 u17 17),Z5267,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1853,Z6032,Z1853,Z1853⟩,⟨(R u50 Z2639 50),(R Z6873 u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z267,Z3862,Z7812,Z267⟩,⟨(R Z1147 u118 118),Z5482,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2041 48),Z6220,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2942 u89 89),Z7031,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z406,Z4900,Z406,Z406⟩,⟨Z1395,Z5679,Z1395,Z1395⟩,⟨Z2229,Z6594,Z2229,Z2229⟩,⟨Z3121,Z7206,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z595 75),Z5127,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1602 96),Z5826,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6730,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,(R Z7513 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R Z7714 u89 89),(R u65 Z118 65)⟩,⟨(R Z988 u81 81),Z5309,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1919 u97 97),Z6086,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2745 50),Z6909,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R Z299 u66 66),Z3881,Z7830,(R Z299 u66 66)⟩,⟨Z1199,Z5540,Z1199,Z1199⟩,⟨Z2083,Z6388,Z2083,Z2083⟩,⟨Z2988,(R Z7090 u118 118),Z2988,Z2988⟩⟩,⟨⟨Z477,Z4942,Z477,Z477⟩,⟨(R u96 Z1446 96),Z5704,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z6629 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3155,(R Z7241 u89 89),Z3155,Z3155⟩⟩,⟨⟨(R u13 Z640 13),Z5152,(R u13 Z640 13),(R u13 Z640 13)⟩,⟨(R u96 Z1647 96),Z5850,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z6753 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,Z7539,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z162,Z3708,(R Z7731 u89 89),Z162⟩,⟨Z1029,Z5360,Z1029,Z1029⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R (R Z2813 u51 51) u53 53),Z6958,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4774,(R Z7848 u118 118),Z336⟩,⟨(R u96 Z1245 96),Z5576,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z6432 u118 118),Z2136,Z2136⟩,⟨Z3033,(R Z7125 u89 89),Z3033,Z3033⟩⟩,⟨⟨Z504,Z5062,Z504,Z504⟩,⟨(R u32 Z1520 32),Z5745,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2310 13),(R Z6665 u116 116),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3222,Z7270,Z3222,Z3222⟩⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5871,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),Z6802,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,(R Z7555 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3825,(R Z7790 u118 118),(R u1 Z195 1)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5407,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2016,Z6180,Z2016,Z2016⟩,⟨Z2839,Z7006,Z2839,Z2839⟩⟩,⟨⟨Z357,Z4843,Z357,Z357⟩,⟨Z1348,Z5627,Z1348,Z1348⟩,⟨(R u98 Z2180 98),(R Z6520 u89 89),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3054,Z7155,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z551 75),Z5087,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1558 96),Z5785,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u77 77),Z6700,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7287,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5240,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1810,(R Z5988 u89 89),Z1810,Z1810⟩,⟨(R u113 Z2512 113),(R Z6836 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3510,(R Z7599 u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3618,(R (R Z7700 u89 89) u118 118),(R u1 Z41 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5280,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1871,Z6048,Z1871,Z1871⟩,⟨(R u50 Z2643 50),(R Z6877 u118 118),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z276,Z3867,Z7816,Z276⟩,⟨(R u85 Z1177 85),Z5496,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2048 48),Z6228,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u50 Z2960 50),Z7039,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z4908,(R u13 (R u1 Z423 1) 13),(R u13 (R u1 Z423 1) 13)⟩,⟨(R u75 Z1406 75),Z5684,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2233 75),Z6602,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7210 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z617,Z5134,Z617,Z617⟩,⟨(R u96 Z1606 96),Z5830,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z6737 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,(R (R Z7517 u89 89) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3666,(R (R Z7719 u89 89) u116 116),(R u75 (R u65 Z128 65) 75)⟩,⟨Z993,Z5330,Z993,Z993⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2749,Z6913,Z2749,Z2749⟩⟩,⟨⟨Z309,Z3885,(R (R Z7835 u116 116) u118 118),Z309⟩,⟨(R u32 Z1216 32),Z5547,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6396,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7094,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z481,Z5001,Z481,Z481⟩,⟨(R u96 Z1456 96),Z5713,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6638,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,(R Z7245 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u13 Z676 13),Z5164,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1651 96),Z5857,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R Z6758 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3412,Z7543,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z175,Z3758,Z7774,Z175⟩,⟨(R Z1039 u116 116),Z5369,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1991,(R Z6150 u118 118),Z1991,Z1991⟩,⟨Z2823,(R Z6966 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z344,Z4793,Z344,Z344⟩,⟨(R (R Z1276 u17 17) u57 57),Z5583,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2158 u34 34),Z6440,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3041,(R Z7139 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z510 u66 66),Z5066,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1530 32),Z5750,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2314 13),(R Z6670 u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3236,Z7275,Z3236,Z3236⟩⟩,⟨⟨(R Z749 u11 11),Z5198,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5926,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6807 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3454,(R Z7559 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,Z7799,(R u1 Z207 1)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5416,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2020,(R Z6192 u89 89),Z2020,Z2020⟩,⟨Z2865,Z7014,Z2865,Z2865⟩⟩,⟨⟨Z374,Z4860,Z374,Z374⟩,⟨Z1353,Z5650,Z1353,Z1353⟩,⟨Z2191,Z6570,Z2191,Z2191⟩,⟨Z3078,(R Z7160 u116 116),Z3078,Z3078⟩⟩,⟨⟨(R u75 Z559 75),Z5104,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u32 Z1573 32),Z5792,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6712,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7291,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u50 Z898 50),Z5253,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1814 u97 97),Z6004,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6851 u118 118),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3533,(R Z7606 u116 116),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38633 ok38633)
