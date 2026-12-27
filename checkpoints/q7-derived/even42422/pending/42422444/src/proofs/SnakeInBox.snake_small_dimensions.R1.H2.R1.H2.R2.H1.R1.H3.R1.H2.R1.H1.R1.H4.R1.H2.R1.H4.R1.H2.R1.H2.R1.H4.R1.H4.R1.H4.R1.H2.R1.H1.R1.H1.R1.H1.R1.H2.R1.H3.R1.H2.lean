import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23248 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1134999473396146216) (lf 548875) (lf 548875)) (node (lf 3288703017) (lf 9372081028500401651824) (lf 3288703017) (lf 3288703017)) (node (lf 51132995624981) (lf 11140382740) (lf 51132995624981) (lf 51132995624981)) (lf 140754602934462)) (node (node (lf 10671497359) (lf 7379400270195359711248) (lf 10671497359) (lf 10671497359)) (node (lf 8120639541) (lf 141297310679060) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 11006754852) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 981886983952629915) (lf 6862945485923151052828) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 13154656324) (lf 2105535) (lf 2105535)) (lf 1810649) (lf 3359063)) (node (node (lf 100067236446375) (lf 7527172396562072010796) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 8560172030501967134728) (lf 1679437) (lf 1679437)) (lf 138555110105300) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 954863182198366262) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289668611578937106466) (lf 891801246032773128) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1098999269854716114) (lf 16375513108) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3285391)) (node (node (lf 7674638256168252850316) (lf 7600959357463881646096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450035) (lf 882787998994300950) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869901) (lf 135251071254566) (lf 6241869901) (lf 6241869901)) (lf 3391789)) (node (node (lf 17044242358287) (lf 8043699236229295472668) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412161093) (lf 141300532625478) (lf 46734412161093) (lf 46734412161093)) (lf 1621361844068098088) (lf 3309923)) (node (node (lf 97318121824421) (lf 9297996782744185028662) (lf 97318121824421) (lf 97318121824421)) (node (lf 61029271330887) (lf 82472767504396) (lf 61029271330887) (lf 61029271330887)) (lf 139654621749462) (lf 981863889644314640))) (node (node (node (lf 1197971795471335435) (lf 927853678659469347) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 1098981675520925860) (lf 725164211797442572) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415303) (lf 115458787917846) (lf 135804250415303) (lf 135804250415303)) (lf 3457291)) (node (node (lf 1252047979033067543) (lf 6420223625954293252120) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 747687708901818404) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 127556503011396) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 6715425577628246376478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468220762757849154) (lf 1157559260223012968) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1639378441600868428) (lf 3506545)) (node (node (lf 8560118009301034123400) (lf 9298086856935755857978) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965261) (lf 9529622542) (lf 7583965261) (lf 7583965261)) (lf 9445854497302812360920) (lf 963853888912908312))) (node (node (node (lf 112160656195725) (lf 1135026961187029059) (lf 112160656195725) (lf 112160656195725)) (node (lf 135802102669479) (lf 1157516373229092878) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 10335666202) (lf 5973401673) (lf 5973401673)) (lf 3326229)) (node (node (lf 7969822190145161576584) (lf 9372026936926361485336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 1044926383820439590) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 134154512400466) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 1315075283132653602) (lf 9150566932148176764958) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 119310502125765) (lf 1044909887320129544) (lf 119310502125765) (lf 119310502125765)) (lf 140753663492304) (lf 3449251)) (node (node (lf 11611185293) (lf 9372062994310682837068) (lf 11611185293) (lf 11611185293)) (node (lf 50033618231379) (lf 9530359822) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792886373586534460) (lf 927828389891694622)))) (node (node (node (node (lf 1368201) (lf 819750794189783086) (lf 1368201) (lf 1368201)) (node (lf 7583703081) (lf 10805583994) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 127550328553492) (lf 48933972254741) (lf 48933972254741)) (lf 1056889)) (node (node (lf 13892837519) (lf 6346391609265000529936) (lf 13892837519) (lf 13892837519)) (node (lf 12416639157) (lf 270356) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 945846089083928612) (lf 67626072694811) (lf 67626072694811)) (lf 3309861)) (node (node (lf 15944730714125) (lf 7600842270470639566876) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 141300398391364) (lf 2105533) (lf 2105533)) (lf 1777873) (lf 3318163)) (node (node (lf 22542605918217) (lf 9372080991117006307372) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 127552476479496) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1135043461982617780) (lf 702640711203520528))) (node (node (node (lf 1188989886728962057) (lf 1116992771199623222) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1482805) (lf 9127862280) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 127550597431316) (lf 52232641470535) (lf 52232641470535)) (lf 3350935)) (node (node (lf 46731190542357) (lf 9372080975723843518480) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325083) (lf 10067386390) (lf 12819325083) (lf 12819325083)) (node (lf 6241820701) (lf 1098987168514752562) (lf 6241820701) (lf 6241820701)) (lf 3162419)) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857246274) (lf 17248698450) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 136905372803241) (lf 3309929)) (node (node (lf 128105521160359) (lf 9150512902146787754038) (lf 128105521160359) (lf 128105521160359)) (node (lf 122609439662223) (lf 9395650572) (lf 122609439662223) (lf 122609439662223)) (lf 1144050661371592886) (lf 1134986279256350736))) (node (node (node (lf 42333143932939) (lf 1080977167783411747) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098981675520925860) (lf 1157532865769537548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164807) (lf 134150485868566) (lf 135804116164807) (lf 135804116164807)) (lf 3293453)) (node (node (lf 14429905047) (lf 6715425574329711493144) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 11006910500) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 135253084520516) (lf 8523604059) (lf 8523604059)) (lf 3506497)) (node (node (lf 270365) (lf 9371765731446508404766) (lf 270365) (lf 270365)) (node (lf 14430101703) (lf 141303619682414) (lf 14430101703) (lf 14430101703)) (lf 69826572574799) (lf 3277173)) (node (node (lf 1532077) (lf 8855419042361449857082) (lf 1532077) (lf 1532077)) (node (lf 7583965201) (lf 78073513017358) (lf 7583965201) (lf 7583965201)) (lf 69827377979483) (lf 1143997876692082712))) (node (node (node (lf 1171471) (lf 1144046255204073507) (lf 1171471) (lf 1171471)) (node (lf 855785096552431766) (lf 9529729038) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901717) (lf 7231871364596804927524) (lf 8120901717) (lf 8120901717)) (lf 3293463)) (node (node (lf 50029859676187) (lf 6715326497336932417564) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 409633) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 15570157672) (lf 778333) (lf 778333)) (lf 3391821)) (node (node (lf 98967590600869) (lf 9372080983420424912926) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107132035269) (lf 7231862342004387381256) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 3187075)) (node (node (lf 1433647) (lf 9298140911126400680014) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 82466727706644) (lf 120410953392339) (lf 120410953392339)) (lf 140754468700348) (lf 1134993975838007326)))) (node (node (node (node (lf 1630351) (lf 1080959575597277230) (lf 1630351) (lf 1630351)) (node (lf 16174686383) (lf 1157503178686709768) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 13288128532) (lf 119311307530437) (lf 119311307530437)) (lf 2105593)) (node (node (lf 9346855575561) (lf 6420223621556246741008) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 141302814277652) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 107763280150566) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 85837127663781805736280076) (lf 9371765730346996776988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 13288874054) (lf 1450145) (lf 1450145)) (lf 1712289) (lf 3473761)) (node (node (lf 57727112241161) (lf 7896026217641687826484) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 135249057988616) (lf 121509793800333) (lf 121509793800333)) (lf 66528440148023) (lf 810727101253836816))) (node (node (node (lf 11342651529) (lf 981886979388497978) (lf 11342651529) (lf 11342651529)) (node (lf 64324987412517) (lf 141296371859464) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641372183) (lf 90170020102166) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 1243039680132481045) (lf 7895909108658213191704) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124061) (lf 141297311383574) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 901170) (lf 14832853205) (lf 14832853205)) (lf 3309875)) (node (node (lf 86441664234464075638292494) (lf 9372026939125384740892) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 13691846853) (lf 1319022) (lf 13691846853) (lf 13691846853)) (lf 136355549880488) (lf 3211631)) (node (node (lf 101716168319113) (lf 9371909859828724056118) (lf 101716168319113) (lf 101716168319113)) (node (lf 122059751022734) (lf 115458116829196) (lf 122059751022734) (lf 122059751022734)) (lf 66528306077785) (lf 756688304778575896))) (node (node (node (lf 42334217805837) (lf 1135020364117164099) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 9396297740) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 90170288537626) (lf 122609976533143) (lf 122609976533143)) (lf 3408145)) (node (node (lf 48929945346069) (lf 7896026202248525037592) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341791) (lf 91270270042150) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 13288439878) (lf 6375989279) (lf 6375989279)) (lf 3195205)) (node (node (lf 1319069) (lf 9371783745845017919518) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 630578715964833800) (lf 48933166964805) (lf 48933166964805)) (lf 1648386740367253582) (lf 3228023)) (node (node (lf 59926672416805) (lf 9372026955618059157562) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448465) (lf 91268994875406) (lf 14027448465) (lf 14027448465)) (lf 1702429936701104218) (lf 927827290380328988))) (node (node (node (lf 43433863553039) (lf 1144052852273938467) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 945833995731091470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 90167335862308) (lf 8120901657) (lf 8120901657)) (lf 3473689)) (node (node (lf 32437673615371) (lf 7600770212876601507868) (lf 32437673615371) (lf 32437673615371)) (node (lf 516153) (lf 141302814277682) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 901228) (lf 1056857) (lf 1056857)) (lf 3457359)) (node (node (lf 1368103) (lf 8043618178033072422952) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 7231871349203642138632) (lf 128106595131529) (lf 128106595131529)) (lf 1675407239156768852) (lf 3391869)) (node (node (lf 11142328850567662002214) (lf 9372081009808703979598) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14631469267) (lf 1107967979624251412) (lf 14631469267) (lf 14631469267)) (lf 115457138711704186634747966) (lf 900812289283219496)))) (node (node (node (node (lf 1122313) (lf 1116991671687995444) (lf 1122313) (lf 1122313)) (node (lf 11879653521) (lf 1157516372826439688) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 14093533204) (lf 134704470319301) (lf 134704470319301)) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 7379481334988652527632) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 1157516373765963798) (lf 16711622825) (lf 16711622825)) (node (lf 122060556427418) (lf 127554489745446) (lf 122060556427418) (lf 122060556427418)) (lf 3424553)) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 565315) (lf 1044943976006484038) (lf 565315) (lf 565315)) (lf 66528037642313) (lf 3162467)) (node (node (lf 57727649128457) (lf 9298113875234985246772) (lf 57727649128457) (lf 57727649128457)) (node (lf 120960037978252) (lf 675616911396077580) (lf 120960037978252) (lf 120960037978252)) (lf 1684415537855774774) (lf 900799095143686160))) (node (node (node (lf 900812294652559497) (lf 1080973869248479299) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593222676) (lf 88519813840904) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 8560172038198548529174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211529)) (node (node (lf 47830836387863) (lf 6862900447727854010392) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 10335035418) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1108000964973576242) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 105014032031895) (lf 8043537107742221467678) (lf 105014032031895) (lf 105014032031895)) (node (lf 47834058006599) (lf 17248993398) (lf 47834058006599) (lf 47834058006599)) (lf 68727060930637) (lf 3408241)) (node (node (lf 6789194545579406164104) (lf 9372080996614564446262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465229) (lf 134149814779916) (lf 5436465229) (lf 5436465229)) (lf 136905775554793) (lf 918817891967852568))) (node (node (node (lf 112710479126669) (lf 1080981565829988419) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258007) (lf 88520215658510) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 108861986488346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522833)) (node (node (lf 84628054252200188107194376) (lf 7600977376260437671960) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341879) (lf 11140382753) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 13288554566) (lf 17114587355) (lf 17114587355)) (lf 3162439)) (node (node (lf 319523) (lf 9371864810638310735902) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 675614712372822024) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 3342711)) (node (node (lf 11068532865974057410572) (lf 9371873840927309676616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948553) (lf 108861181181966) (lf 16174948553) (lf 16174948553)) (lf 68727329366109) (lf 783713199668355102))) (node (node (node (lf 43433863667727) (lf 8043465042451602014224) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 1098966829294845966) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 9002902910864219226148) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 10404369013426366930954) (lf 8855148809891132719132) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564861) (lf 141303753916466) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 16509747310) (lf 1827033) (lf 1827033)) (lf 3293523)) (node (node (lf 1324087980348203042) (lf 9372026945722454507560) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8560226109437932765320) (lf 9127215112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104933028053) (lf 3539325)) (node (node (lf 855780697969049742) (lf 9372081014206750490710) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327403610195) (lf 891802890870751252) (lf 64327403610195) (lf 64327403610195)) (lf 140204310257855) (lf 954855485616971816))))) (node (node (node (node (node (lf 141841429446666) (lf 1144006672785104936) (lf 141841429446666) (lf 141841429446666)) (node (lf 3288702993) (lf 9372081032898448162936) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158341) (lf 1044926379994693652) (lf 64327135158341) (lf 64327135158341)) (lf 2105473)) (node (node (lf 11745239183) (lf 7600761199080276983824) (lf 11745239183) (lf 11745239183)) (node (lf 3825541145) (lf 141298384551956) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 134151425392676) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 119859250954395) (lf 8043537106642709839900) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 13154394180) (lf 1548473) (lf 1548473)) (lf 1810641) (lf 3408215)) (node (node (lf 1384489) (lf 9371864818334892130348) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 882780301137838088) (lf 59928820162629) (lf 59928820162629)) (lf 138555110105268) (lf 3539327))) (node (node (node (lf 1188972293469110281) (lf 963870381587324982) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1378131176279400482) (lf 1157533965012746248) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1098999269854716100) (lf 16509747220) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 7600977371862391160848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67623924949019) (lf 1157533965952270358) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 11141070886) (lf 8389369947) (lf 8389369947)) (lf 3457325)) (node (node (lf 34636696870935) (lf 9371864809538799108124) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953868503918762827842) (lf 1157559257941311558) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1621357445551554600) (lf 3342691)) (node (node (lf 101716168335525) (lf 9371846809433940754486) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 84671790792716) (lf 61028197523471) (lf 61028197523471)) (lf 139654621749430) (lf 1080943082922598416))) (node (node (node (lf 1155085) (lf 1135019264605519939) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 88520081686540) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 127553416003606) (lf 122609976631495) (lf 122609976631495)) (lf 3490059)) (node (node (lf 1252047979033116695) (lf 6715371531134182948888) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 90170758414372) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 13154222148) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 7896017198347805163550) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118211393167559) (lf 127554154348648) (lf 118211393167559) (lf 118211393167559)) (lf 1639378441600868396) (lf 3539313)) (node (node (lf 8560118009301034107016) (lf 9371873833230728282170) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436448785) (lf 1044913185855012878) (lf 5436448785) (lf 5436448785)) (lf 9445854497302812229816) (lf 1080947480969371672))) (node (node (node (lf 112161729937549) (lf 1117024657037197379) (lf 112161729937549) (lf 112161729937549)) (node (lf 135802505322663) (lf 88520215904270) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 134150754304026) (lf 8120901719) (lf 8120901719)) (lf 3162391)) (node (node (lf 972878685320454280) (lf 9372080980121890029592) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325179) (lf 1157559255793827878) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 135254024044626) (lf 17114587343) (lf 17114587343)) (lf 3342663)) (node (node (lf 1315079681179164706) (lf 9298140884738121613342) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 128106595147973) (lf 82472499068936) (lf 128106595147973) (lf 128106595147973)) (lf 140753663492272) (lf 3473785)) (node (node (lf 97318390243469) (lf 9372081008709192351820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1522263958689046594) (lf 134149948997646) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 140754468896988) (lf 963857187447791646)))) (node (node (node (node (lf 1630345) (lf 927837185984806947) (lf 1630345) (lf 1630345)) (node (lf 7583703057) (lf 725156514947497992) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045589) (lf 7248166932) (lf 64327672045589) (lf 64327672045589)) (lf 1056881)) (node (node (lf 13892968591) (lf 7379409277394614468624) (lf 13892968591) (lf 13892968591)) (node (lf 12416639145) (lf 1318932) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185298) (lf 9076743930354720194596) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326245)) (node (node (lf 51129237069845) (lf 8043591149838238384156) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515697) (lf 1157559257807093828) (lf 1515697) (lf 1515697)) (lf 2105561) (lf 3375457)) (node (node (lf 57727112241189) (lf 7600959373956556062766) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504204) (lf 9127690248) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 2023543) (lf 711647908310794256))) (node (node (node (lf 10268844169) (lf 1135007169977540662) (lf 10268844169) (lf 10268844169)) (node (lf 31339638579221) (lf 945844441561317384) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003847) (lf 134148204101652) (lf 65426781003847) (lf 65426781003847)) (lf 3416479)) (node (node (lf 46732801155093) (lf 5829873772398985314328) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637210) (lf 17248206870) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369933) (lf 14093533234) (lf 8389369933) (lf 8389369933)) (lf 3195187)) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 17248878696) (lf 117111747322053) (lf 117111747322053)) (lf 132506789159081) (lf 3342697)) (node (node (lf 128104447402121) (lf 9371873831031705026614) (lf 128104447402121) (lf 128104447402121)) (node (lf 122059751022790) (lf 76973196328972) (lf 122059751022790) (lf 122059751022790)) (lf 139654554370230) (lf 1134986279256612880))) (node (node (node (lf 24740957921293) (lf 1080977167783411779) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 891801246301208588) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 135249997512726) (lf 118211661586583) (lf 118211661586583)) (lf 3211535)) (node (node (lf 963870386419859607) (lf 7600869289869380583448) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564735) (lf 1044925284308811812) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 13154336836) (lf 6376087583) (lf 6376087583)) (lf 3522881)) (node (node (lf 270361) (lf 8043618172535514284062) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 141303753916526) (lf 117661570236615) (lf 117661570236615)) (lf 69826572574767) (lf 3309941)) (node (node (lf 1532079) (lf 9150566947541339553850) (lf 1532079) (lf 1532079)) (node (lf 14027448525) (lf 82472901722126) (lf 14027448525) (lf 14027448525)) (lf 69827377979451) (lf 711654507528044572))) (node (node (node (lf 43431850270731) (lf 1144046255204073539) (lf 43431850270731) (lf 43431850270731)) (node (lf 1107989974287311014) (lf 10805690382) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385241) (lf 91270471270436) (lf 5973385241) (lf 5973385241)) (lf 3326231)) (node (node (lf 32437539397643) (lf 6862900449926877265948) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819226783) (lf 1318962) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 134155988795496) (lf 778329) (lf 778329)) (lf 3440973)) (node (node (lf 11544101029) (lf 7379481348182792060968) (lf 11544101029) (lf 11544101029)) (node (lf 114912455598217) (lf 90169080578056) (lf 114912455598217) (lf 114912455598217)) (lf 68727597867093) (lf 3219847)) (node (node (lf 61026184060967) (lf 9371927887421373104206) (lf 61026184060967) (lf 61026184060967)) (node (lf 119861130461395) (lf 891795194289242132) (lf 119861130461395) (lf 119861130461395)) (lf 2089087) (lf 783718698635870248)))) (node (node (node (node (lf 1368215) (lf 1116988373153112110) (lf 1368215) (lf 1368215)) (node (lf 11879686313) (lf 141296371138568) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 1044943972181000212) (lf 134704738771155) (lf 134704738771155)) (lf 2105585)) (node (node (lf 82208726765350394861289480) (lf 6420241635954756255760) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622745) (lf 17247862804) (lf 12416622745) (lf 12416622745)) (node (lf 122060556427474) (lf 8560172046994641551398) (lf 122060556427474) (lf 122060556427474)) (lf 3260711)) (node (node (lf 85837127663781805736230924) (lf 7379535384781250838556) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 13288611910) (lf 2105521) (lf 2105521)) (lf 9445732885817342951584) (lf 3490145)) (node (node (lf 26940786647049) (lf 9371765743541136310324) (lf 26940786647049) (lf 26940786647049)) (node (lf 120960239378628) (lf 9127804936) (lf 120960239378628) (lf 120960239378628)) (lf 69826975031351) (lf 819734300642795536))) (node (node (node (lf 13490266249) (lf 1080966172666970147) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412501) (lf 88519813742600) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 91269531746326) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 1243039680132513813) (lf 8043483061248158040088) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8389107771) (lf 1157559254720086038) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 16375513138) (lf 14832853197) (lf 14832853197)) (lf 3326259)) (node (node (lf 86441664369572614550798350) (lf 9372080982320913285148) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14228717765) (lf 2105454) (lf 14228717765) (lf 14228717765)) (lf 131957033337000) (lf 3244399)) (node (node (lf 128105521160357) (lf 9298140897932261146678) (lf 128105521160357) (lf 128105521160357)) (node (lf 999913480378695822) (lf 127552744914956) (lf 999913480378695822) (lf 999913480378695822)) (lf 113643749955258445950812216) (lf 783709902542848024))) (node (node (node (lf 9887652997286160605194) (lf 1144027563506122787) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 34638307680295) (lf 1157540562351046668) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 91269800181786) (lf 135804116066455) (lf 135804116066455)) (lf 3440913)) (node (node (lf 31337759301641) (lf 9371765728147973521432) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341883) (lf 141298384650278) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 13288456262) (lf 8523603999) (lf 8523603999)) (lf 3260741)) (node (node (lf 1319065) (lf 7600959365160463040542) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 76974940848136) (lf 57729259987013) (lf 57729259987013)) (lf 1648386740367253550) (lf 3252619)) (node (node (lf 59927477723173) (lf 8855355999663247949896) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432137) (lf 9529868302) (lf 14027432137) (lf 14027432137)) (lf 1702428837122097210) (lf 981870486714081308))) (node (node (node (lf 25840603750411) (lf 1144052852273938499) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974220062870) (lf 1157552657113350158) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384981) (lf 107763145932836) (lf 14564384981) (lf 14564384981)) (lf 3490073)) (node (node (lf 50029859659787) (lf 7822131141761518780444) (lf 50029859659787) (lf 50029859659787)) (node (lf 516145) (lf 17247862834) (lf 516145) (lf 516145)) (node (lf 729121) (lf 16375513196) (lf 729121) (lf 729121)) (lf 3162451)) (node (node (lf 30239724216359) (lf 8043681228427855724584) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 91268592222216) (lf 128107132035209) (lf 128107132035209)) (lf 1675407239156768820) (lf 3416479)) (node (node (lf 11879702695) (lf 9372026969911710318676) (lf 11879702695) (lf 11879702695)) (node (lf 14631485651) (lf 82471559544852) (lf 14631485651) (lf 14631485651)) (lf 115457138711704186634616894) (lf 918826688061136936)))) (node (node (node (node (lf 22541666230281) (lf 1135006070465912884) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 88519813251080) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 15570108436) (lf 134704738771141) (lf 134704738771141)) (lf 3219847)) (node (node (lf 79724190736521) (lf 7527055287578597376016) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 88520752775190) (lf 16711622809) (lf 16711622809)) (node (lf 120960977617050) (lf 11140956198) (lf 120960977617050) (lf 120960977617050)) (lf 3457321)) (node (node (lf 990895282853224602) (lf 9297996768450533867548) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 1157552660871446598) (lf 581699) (lf 581699)) (lf 66528037642281) (lf 3195235)) (node (node (lf 89462576903014139050622984) (lf 9372026952319524274228) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 990906280989720716) (lf 76969169551372) (lf 990906280989720716) (lf 990906280989720716)) (lf 140204444672215) (lf 918813493921341456))) (node (node (node (lf 1006739467) (lf 1117002666804314179) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 725157614727577612) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 882787997585014806) (lf 119311441748167) (lf 119311441748167)) (lf 3293449)) (node (node (lf 47832447000599) (lf 7379409281792660979736) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 10805788698) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 134148204101682) (lf 16980353237) (lf 16980353237)) (lf 3522871)) (node (node (lf 105014032031887) (lf 6862963501421172195358) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027664488512367419458) (lf 2105466) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 68727060930605) (lf 3441009)) (node (node (lf 8560118009301034123428) (lf 8043681238323460374586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436465225) (lf 135249326424076) (lf 5436465225) (lf 5436465225)) (lf 136905775554745) (lf 927825091356811288))) (node (node (node (lf 112711552868493) (lf 1117010363385823299) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161703) (lf 141296773791758) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061472918) (lf 115459056353306) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178773)) (node (node (lf 828750302635278472) (lf 9371864807339775852568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228243487) (lf 11141390374) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 127557442535506) (lf 14967070879) (lf 14967070879)) (lf 3211591)) (node (node (lf 417827) (lf 8043735266125826129950) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 738665108095533064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856946281) (lf 3375481)) (node (node (lf 90673421238059478307602444) (lf 9372026963314640552008) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399313) (lf 115458251046926) (lf 14027399313) (lf 14027399313)) (lf 68727329366077) (lf 783713201077731358))) (node (node (node (lf 9961448981879765196810) (lf 5829873768000938803216) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8120639543) (lf 1157560353694859278) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 115459727441956) (lf 14564368585) (lf 14564368585)) (lf 3490077)) (node (node (lf 102815008792731) (lf 9150296715071022415900) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 891820489163980868) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 999534) (lf 1827025) (lf 1827025)) (lf 3342675)) (node (node (lf 11745435815) (lf 9372080988917983051816) (lf 11745435815) (lf 11745435815)) (node (lf 8560262138234951729288) (lf 1044909887320375304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104933028021) (lf 3359103)) (node (node (lf 3288719405) (lf 9298239996915272777818) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369429) (lf 11006148628) (lf 48933972369429) (lf 48933972369429)) (lf 140754603131102) (lf 963862685005930536))))) (node (node (node (node (node (lf 1171593) (lf 927836086473162787) (lf 1171593) (lf 1171593)) (node (lf 7583703085) (lf 17247862817) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 108856349179924) (lf 46734814781461) (lf 46734814781461)) (lf 1056895)) (node (node (lf 13892722831) (lf 8043483056850111528976) (lf 13892722831) (lf 13892722831)) (node (lf 8120639529) (lf 10804936724) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 135250937036836) (lf 16711884953) (lf 16711884953)) (lf 3227941)) (node (node (lf 119859250970779) (lf 7379472334386467536924) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 1044942876494856260) (lf 1548465) (lf 1548465)) (lf 2105565) (lf 3391835)) (node (node (lf 26940786663461) (lf 9298140892434703007788) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625468997) (lf 108860778528776) (lf 59929625468997) (lf 59929625468997)) (lf 136355885252788) (lf 684626310546522128))) (node (node (node (lf 1188989885655154697) (lf 981884780365242422) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1378133375302656034) (lf 9127075848) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1761367) (lf 999444) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091610) (lf 10066599958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241820749) (lf 13153894450) (lf 6241820749) (lf 6241820749)) (lf 3506477)) (node (node (lf 52228882915351) (lf 8043735265026314502172) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459208065542299714) (lf 1157560357452955718) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1621361843598065704) (lf 3178857)) (node (node (lf 92919941079177) (lf 9371864823832450269238) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920488879407095878) (lf 90169349013516) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 1144050661371592886) (lf 1080943082922860560))) (node (node (node (lf 24740152582155) (lf 1144026463994478627) (lf 24740152582155) (lf 24740152582155)) (node (lf 134152768102564) (lf 141296639819788) (lf 134152768102564) (lf 134152768102564)) (node (lf 135804653068499) (lf 10067214358) (lf 135804653068499) (lf 135804653068499)) (lf 3522827)) (node (node (lf 118209782161559) (lf 7895963151853741735960) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 11006148641) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 13154238532) (lf 6376087639) (lf 6376087639)) (lf 3440961)) (node (node (lf 1318945) (lf 8043591150937750011934) (lf 1318945) (lf 1318945)) (node (lf 13893181639) (lf 141303619682412) (lf 13893181639) (lf 13893181639)) (lf 1639371844329504812) (lf 3178869)) (node (node (lf 12550791341) (lf 8043735281518988918842) (lf 12550791341) (lf 12550791341)) (node (lf 7583965257) (lf 78072573493262) (lf 7583965257) (lf 7583965257)) (lf 9445854497302006923448) (lf 1116976278525206552))) (node (node (node (lf 112161730035853) (lf 1135039055815114787) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802505322647) (lf 141296774037518) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 135250265948186) (lf 5973401625) (lf 5973401625)) (lf 3211543)) (node (node (lf 1269787) (lf 6346391615862070296604) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1157560355305472038) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 14093860946) (lf 14966972575) (lf 14966972575)) (lf 3424585)) (node (node (lf 1315079681447600162) (lf 9371927861033094037534) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 110514274869385) (lf 84671522357256) (lf 110514274869385) (lf 110514274869385)) (lf 140753663295664) (lf 3506553)) (node (node (lf 103915460010125) (lf 9150548944137946316878) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157712302146) (lf 135249460641806) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 140754468896956) (lf 981871586225709086)))) (node (node (node (node (lf 1237135) (lf 963865983540813870) (lf 1237135) (lf 1237135)) (node (lf 11879702701) (lf 1157502079175065608) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 135247849472020) (lf 64327135043605) (lf 64327135043605)) (lf 2105599)) (node (node (lf 927837191354318991) (lf 7526983229984559317008) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 1056788) (lf 12416639129) (lf 12416639129)) (node (lf 12765696389844770185242) (lf 1107975676206366756) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3162407)) (node (node (lf 51129237020685) (lf 7896026204447548293148) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515681) (lf 107762945048644) (lf 1515681) (lf 1515681)) (lf 1777825) (lf 3408225)) (node (node (lf 26940786663433) (lf 9372026949020989390894) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 9127706632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69827109511255) (lf 756683906732064784))) (node (node (node (lf 11342585993) (lf 1144014369366499382) (lf 11342585993) (lf 11342585993)) (node (lf 33538661834789) (lf 1044923633363648520) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 84672461881366) (lf 47834326425623) (lf 47834326425623)) (lf 3449251)) (node (node (lf 46732801187861) (lf 6715317487938654404632) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 945838393777602582) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 15570108466) (lf 6241755165) (lf 6241755165)) (lf 3227955)) (node (node (lf 52228882882575) (lf 9298140883638609985564) (lf 52228882882575) (lf 52228882882575)) (node (lf 116561924391109) (lf 1319020) (lf 116561924391109) (lf 116561924391109)) (lf 136904835670185) (lf 3178861)) (node (node (lf 97318121808009) (lf 9371900852629469298742) (lf 97318121808009) (lf 97318121808009)) (node (lf 999913480378695822) (lf 107761535320076) (lf 999913480378695822) (lf 999913480378695822)) (lf 2039929) (lf 1143993478645571600))) (node (node (node (lf 42333143965709) (lf 1117005965339246659) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 9395511308) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 10067329046) (lf 135804116164759) (lf 135804116164759)) (lf 3244303)) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 141298250907684) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 115462009143366) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 270353) (lf 9150422816960100646942) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 10805526638) (lf 1646665) (lf 1646665)) (lf 62129856700463) (lf 3342709)) (node (node (lf 12483674284) (lf 9298140900131284402234) (lf 12483674284) (lf 12483674284)) (node (lf 14027448521) (lf 84671925010446) (lf 14027448521) (lf 14027448521)) (lf 68727731871803) (lf 783712101566103580))) (node (node (node (lf 25840603766799) (lf 1135043453861691459) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287310998) (lf 9530515470) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901705) (lf 891802890870865956) (lf 8120901705) (lf 8120901705)) (lf 3408153)) (node (node (lf 50029725442059) (lf 7379409283991684235292) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325167) (lf 1056818) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 135255500439656) (lf 778321) (lf 778321)) (lf 3457357)) (node (node (lf 12080971941) (lf 7896026211044618059816) (lf 12080971941) (lf 12080971941)) (node (lf 128107668906181) (lf 738665113061720072) (lf 128107668906181) (lf 128107668906181)) (lf 68727597867061) (lf 3244411)) (node (node (lf 61027123585063) (lf 9372026966613175435342) (lf 61027123585063) (lf 61027123585063)) (node (lf 119861130461395) (lf 10066509844) (lf 119861130461395) (lf 119861130461395)) (lf 69827243729007) (lf 810740296400142376)))) (node (node (node (node (lf 1630359) (lf 1135002771931029550) (lf 1630359) (lf 1630359)) (node (lf 11879686289) (lf 738678858701897736) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 1098987168514752532) (lf 121510330785989) (lf 121510330785989)) (lf 3162371)) (node (node (lf 82209907429036952849072140) (lf 7379472327789397770256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 17247879188) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867162) (lf 108862791794726) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863)) (node (node (lf 103914386186381) (lf 8043618171436002656284) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105505) (lf 17248600134) (lf 2105505) (lf 2105505)) (lf 23757078562) (lf 3514795)) (node (node (lf 31338833158153) (lf 8043618184630142189620) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362968211596) (lf 9076743914961557405704) (lf 114362968211596) (lf 114362968211596)) (lf 1684415537923153974) (lf 819734301515366416))) (node (node (node (lf 110512261177481) (lf 963880277192015939) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325524299797) (lf 141296371875848) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151174) (lf 10066739222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707)) (node (node (lf 1237015) (lf 6198817661073102192664) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1157560354231730198) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 16509747250) (lf 16980353243) (lf 16980353243)) (lf 3391797)) (node (node (lf 86441664369572614550765582) (lf 6715371534432717832222) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14228750533) (lf 16375881844) (lf 14228750533) (lf 14228750533)) (lf 136355079848104) (lf 3285391)) (node (node (lf 128104447385737) (lf 9372026953419035902006) (lf 128104447385737) (lf 128104447385737)) (node (lf 122059683840142) (lf 9396125708) (lf 122059683840142) (lf 122059683840142)) (lf 113643749955258445145505848) (lf 819738699561877528))) (node (node (node (lf 9887797121271134789642) (lf 1144027563506122819) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 30239992635415) (lf 141296640294924) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 10335174682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297)) (node (node (lf 84628054252200188107210772) (lf 8043618169236979400728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 882796797234806822) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 134153707094086) (lf 14967070935) (lf 14967070935)) (lf 3293509)) (node (node (lf 1319057) (lf 8043681222930297585694) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 639585915219591176) (lf 40136939708425) (lf 40136939708425)) (lf 1648379043718479918) (lf 3277175)) (node (node (lf 59926403915789) (lf 9298077857433082495048) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948557) (lf 1098956382189010958) (lf 16174948557) (lf 16174948557)) (lf 2072701) (lf 1134992876326379548))) (node (node (node (lf 43432789794827) (lf 6420151563962208682000) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655861) (lf 88520216379406) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 8560172045895129923620) (lf 14564384969) (lf 14564384969)) (lf 3277083)) (node (node (lf 50031738740763) (lf 7895918118056491204636) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 7382384673) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 16509747308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195219)) (node (node (lf 1324083581899038754) (lf 9371846801737359360040) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 8560262142083443769540) (lf 9002758780282980319240) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1675405039931916340) (lf 3473789)) (node (node (lf 12819226791) (lf 9372081013107238862932) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 10334978068) (lf 1744981) (lf 1744981)) (lf 115457138711704186097745982) (lf 927833887449874467)))) (node (node (node (node (lf 40133852274697) (lf 900819985864613942) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 882794046778015752) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 884756) (lf 134705007206597) (lf 134705007206597)) (lf 3227907)) (node (node (lf 6493974569610265067656) (lf 9371765723749927010320) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 141297310908438) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 11140972582) (lf 122060489244826) (lf 122060489244826)) (lf 3522857)) (node (node (lf 990895282853224588) (lf 9371783744745506291740) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 680003) (lf 108862456561734) (lf 680003) (lf 680003)) (lf 62129453998121) (lf 3228003)) (node (node (lf 89464347826477860678582280) (lf 9372080995515052818484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 9395404812) (lf 1695823) (lf 1695823)) (lf 140204444672183) (lf 927820693310300176))) (node (node (node (lf 1812045835) (lf 1135017065582231619) (lf 1812045835) (lf 1812045835)) (node (lf 134702859460773) (lf 141296639574028) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415315) (lf 882787997719232534) (lf 135804250415315) (lf 135804250415315)) (lf 3326217)) (node (node (lf 47832447049751) (lf 7526983234382605828120) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 10335821850) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 108864805060676) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 8191075032088930599054) (lf 8043555122140730982430) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468216364308684866) (lf 1157552661676752978) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 62129722466349) (lf 3457393)) (node (node (lf 8560081976655523119240) (lf 8043699252721969889338) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7583965263) (lf 9396240396) (lf 7583965263) (lf 7583965263)) (lf 136905775456473) (lf 927825091357073432))) (node (node (node (lf 112711552966797) (lf 1135024762163740739) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 1157507577135939598) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 127553684439066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277077)) (node (node (lf 972865490711134344) (lf 8043708241229526974488) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341855) (lf 11141128230) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 14093746258) (lf 14967038159) (lf 14967038159)) (lf 3227975)) (node (node (lf 1351717) (lf 8043744273325080887326) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 747672307484491784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 111225898279995991730552880) (lf 3408249)) (node (node (lf 11879686309) (lf 9372081006510169096264) (lf 11879686309) (lf 11879686309)) (node (lf 16174948497) (lf 127552879132686) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672658288700) (lf 819741998096760862))) (node (node (node (lf 9961593097067841052682) (lf 6420169578360718196752) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825639465) (lf 88520216494094) (lf 3825639465) (lf 3825639465)) (node (lf 16711885013) (lf 127554355527716) (lf 16711885013) (lf 16711885013)) (lf 3359007)) (node (node (lf 102265185861787) (lf 9297870667660967264284) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564849) (lf 1157533969039278148) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 16509780086) (lf 2105567) (lf 2105567)) (lf 3391829)) (node (node (lf 12282306727) (lf 9371765739143089799212) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443769480) (lf 74774173073416) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905641074869) (lf 3383707)) (node (node (lf 3288719377) (lf 9372026973210245202010) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 1044925280483049492) (lf 51132995625029) (lf 51132995625029)) (lf 140754603131070) (lf 1080956277062393896))))) (node (node (node (node (node (lf 1237129) (lf 1135001672419401772) (lf 1237129) (lf 1237129)) (node (lf 3288670225) (lf 141303619682337) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 409620) (lf 64327135158293) (lf 64327135158293)) (lf 1056893)) (node (node (lf 11745353871) (lf 8855139796094808195088) (lf 11745353871) (lf 11745353871)) (node (lf 8120639513) (lf 141300532297748) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 11006853156) (lf 1794139) (lf 1794139)) (lf 3260709)) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1157552660737228868) (lf 1548449) (lf 1548449)) (lf 1810593) (lf 3490139)) (node (node (lf 31338833174565) (lf 9372026947921477763116) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 115457848393736) (lf 59928551661581) (lf 59928551661581)) (lf 138554908508340) (lf 684626312694005776))) (node (node (node (lf 1188989886728896521) (lf 1080963973643788342) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1378133375436873762) (lf 10805641224) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 48934106587207) (lf 1108000964973576212) (lf 48934106587207) (lf 48934106587207)) (lf 3326211)) (node (node (lf 29139004497941) (lf 9372026932528314974224) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107355) (lf 10805755926) (lf 12685107355) (lf 12685107355)) (node (lf 8389369941) (lf 13288128562) (lf 8389369941) (lf 8389369941)) (lf 3457327)) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463588810818) (lf 141300532723782) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 136905372803273) (lf 3211625)) (node (node (lf 128104447402149) (lf 7896134305132256542774) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858267791) (lf 91268860657676) (lf 114912858267791) (lf 114912858267791)) (lf 136356019486902) (lf 1116971880478695440))) (node (node (node (lf 42332338626571) (lf 1144026463994478659) (lf 42332338626571) (lf 42332338626571)) (node (lf 134153036538020) (lf 882794047046451212) (lf 134153036538020) (lf 134153036538020)) (node (lf 122609976631447) (lf 10067230742) (lf 122609976631447) (lf 122609976631447)) (lf 3244301)) (node (node (lf 118209782210711) (lf 7379481339386699038744) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 11007172644) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 134153572876356) (lf 6376087631) (lf 6376087631)) (lf 3473729)) (node (node (lf 270367) (lf 8043600158137004769310) (lf 270367) (lf 270367)) (node (lf 14430052551) (lf 10805526636) (lf 14430052551) (lf 14430052551)) (lf 1639378441399271468) (lf 3195253)) (node (node (lf 1433773) (lf 8043744288718243676218) (lf 1433773) (lf 1433773)) (node (lf 5436416017) (lf 1098956382188765198) (lf 5436416017) (lf 5436416017)) (lf 9445854496202495295672) (lf 1134990677303123992))) (node (node (node (lf 918828892453732493) (lf 1135039055815114819) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135801968320663) (lf 882794047180668942) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 10335764506) (lf 5973385289) (lf 5973385289)) (lf 3277079)) (node (node (lf 32437673631771) (lf 6641539521041959993372) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 141300532297778) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 15570141288) (lf 17114587295) (lf 17114587295)) (lf 3457353)) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 6125057697579801018376) (lf 128106595147913) (lf 128106595147913)) (lf 1153054011328954544) (lf 3539321)) (node (node (lf 846773498580074636) (lf 9371909873022863589454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522266157846519874) (lf 9530458126) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1153060609204125884) (lf 1116979577060089886)))) (node (node (node (node (lf 1368207) (lf 1080959575597105187) (lf 1368207) (lf 1368207)) (node (lf 11879702697) (lf 725157614459142152) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 13153894420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105597)) (node (node (lf 1187857) (lf 8043492064049366286352) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 115459526115348) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 11140481062) (lf 121510733439131) (lf 121510733439131)) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 8043600157037493141532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 13288128545) (lf 2105529) (lf 2105529)) (lf 2105553) (lf 3440993)) (node (node (lf 31338833174537) (lf 9372080992216517935150) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 134149546344456) (lf 114912724033677) (lf 114912724033677)) (lf 69827109511223) (lf 783705503086960656))) (node (node (node (lf 13490069641) (lf 927843783054671907) (lf 13490069641) (lf 13490069641)) (node (lf 29140480991253) (lf 1157552656710696968) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 7231862349700968775702) (lf 65426781003799) (lf 65426781003799)) (lf 3482023)) (node (node (lf 1243022086335823893) (lf 6862891440528599253016) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124077) (lf 1157552657650221078) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 884786) (lf 8389369885) (lf 8389369885)) (lf 3277107)) (node (node (lf 52231030431767) (lf 9371927859933582409756) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561924391109) (lf 2105452) (lf 116561924391109) (lf 116561924391109)) (lf 136355549880520) (lf 3244397)) (node (node (lf 128104984289445) (lf 8043744286519220420662) (lf 128104984289445) (lf 128104984289445)) (node (lf 114363102445710) (lf 108861046964236) (lf 114363102445710) (lf 114363102445710)) (lf 66528440393833) (lf 711652308504789016))) (node (node (node (lf 42334217707533) (lf 1135020364117164067) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796951) (lf 10805673996) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 9076743922658138800150) (lf 135804653068487) (lf 135804653068487)) (lf 3293455)) (node (node (lf 13745439023113) (lf 9297969744653746339864) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341807) (lf 1157559255659610148) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 127556637229126) (lf 8523604055) (lf 8523604055)) (lf 3178821)) (node (node (lf 1319071) (lf 9297996769550045495326) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 135250735743094) (lf 44535120453701) (lf 44535120453701)) (lf 69826438094895) (lf 3211639)) (node (node (lf 1417261) (lf 9371927876426256826426) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 90169483231246) (lf 16174948559) (lf 16174948559)) (lf 69827243499579) (lf 927827290380066844))) (node (node (node (lf 43432789811215) (lf 1144050653250650179) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107986675685179542) (lf 17248141326) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973286937) (lf 11006263332) (lf 5973286937) (lf 5973286937)) (lf 3424537)) (node (node (lf 50031738724379) (lf 7526983236581629083676) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 2105394) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 15570255976) (lf 761945) (lf 761945)) (lf 3490125)) (node (node (lf 12081004709) (lf 9371765736944066543656) (lf 12081004709) (lf 12081004709)) (node (lf 119310502109321) (lf 747672308289945608) (lf 119310502109321) (lf 119310502109321)) (lf 66528305913909) (lf 3277179)) (node (node (lf 61026049777679) (lf 9372062995410194464846) (lf 61026049777679) (lf 61026049777679)) (node (lf 14363033811) (lf 1044917583901540372) (lf 14363033811) (lf 14363033811)) (lf 69826975227999) (lf 819747495654899752)))) (node (node (node (node (lf 1630375) (lf 1144009971319816227) (lf 1630375) (lf 1630375)) (node (lf 16174686381) (lf 747686057956655112) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 1107994367903711252) (lf 134705007206611) (lf 134705007206611)) (lf 3187075)) (node (node (lf 82209907429036952849072136) (lf 7600833256674315042832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 141303619682324) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253867162) (lf 115459861659686) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326247)) (node (node (lf 121506572230797) (lf 8855274910680699322396) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 1157540566243360838) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1908841) (lf 3539297)) (node (node (lf 57727112224777) (lf 9371864822732938641460) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960239378572) (lf 78074720927756) (lf 120960239378572) (lf 120960239378572)) (lf 1684412239320891446) (lf 837748699420712976))) (node (node (node (lf 110512261243017) (lf 981894675969933379) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 1157559253780561928) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 107762206408726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3178761)) (node (node (lf 30238650343447) (lf 6641539518842936737816) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 88520753365014) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 999474) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 87421577519247) (lf 7895963155152276619294) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 16510099574) (lf 1630279) (lf 1630279)) (lf 1117024664621220008) (lf 3309935)) (node (node (lf 128104984289417) (lf 9372062982216054931510) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 9396142092) (lf 1712209) (lf 1712209)) (lf 113643749955257345633878072) (lf 900803493189935128))) (node (node (node (lf 95118293082253) (lf 1135023662652096579) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258023) (lf 1157559254048997388) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 107762474844186) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490065)) (node (node (lf 84628054252200188107210760) (lf 7896107267041817853976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 1157533967026012198) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 135253218738246) (lf 14967070927) (lf 14967070927)) (lf 3342661)) (node (node (lf 303139) (lf 8043699237328807100446) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 78074452492296) (lf 57729259986953) (lf 57729259986953)) (lf 1648386740299874350) (lf 3309943)) (node (node (lf 11068316686594672459788) (lf 9371864833728054919240) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432081) (lf 107761669537806) (lf 14027432081) (lf 14027432081)) (lf 68727732084845) (lf 1144000075715338268))) (node (node (node (lf 43433863536651) (lf 7526956208386795044880) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655849) (lf 141296774529038) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 108862657576996) (lf 16711885015) (lf 16711885015)) (lf 3391773)) (node (node (lf 50031738707979) (lf 8043492070646436053020) (lf 50031738707979) (lf 50031738707979)) (node (lf 96718788214909369626001440) (lf 141303619682354) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 16375513198) (lf 1827037) (lf 1827037)) (lf 3277139)) (node (node (lf 1324087979945549858) (lf 9371864816135868874792) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7969930299079227113608) (lf 891787497708077064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1675407238955171892) (lf 3506557)) (node (node (lf 11745419407) (lf 9372026971011221946454) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369477) (lf 747687700647411732) (lf 48933972369477) (lf 48933972369477)) (lf 115457138711701987074490430) (lf 927833887450095656)))) (node (node (node (node (lf 40134926016521) (lf 927841584031490102) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 1157532865501102088) (lf 32439284441139) (lf 32439284441139)) (node (lf 990910679573217476) (lf 901140) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260675)) (node (node (lf 7674566190327676371080) (lf 8043618164838932889616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67624059232307) (lf 882787994900373526) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 134151559610406) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 141300532609094) (lf 1613893) (lf 1613893)) (lf 66527500509225) (lf 3260771)) (node (node (lf 89464347826477860678565896) (lf 8043618185729653817398) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028331806791) (lf 1044912086343385100) (lf 61028331806791) (lf 61028331806791)) (lf 136905775308983) (lf 954842291477438480))) (node (node (node (lf 1812062219) (lf 1144024264971190339) (lf 1812062219) (lf 1812062219)) (node (lf 103366442524836) (lf 1157507577001721868) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311441748119) (lf 108861718052886) (lf 119311441748119) (lf 119311441748119)) (lf 3358987)) (node (node (lf 1252030385236410391) (lf 8043492068447412797464) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107381) (lf 17248239642) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 115461874925636) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 7379481342685233922078) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762355195970) (lf 141302814310504) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68726792233005) (lf 3482023)) (node (node (lf 8560118005452542083208) (lf 8043708259921224646714) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465169) (lf 78068681179150) (lf 5436465169) (lf 5436465169)) (lf 136905775456441) (lf 954846689523687448))) (node (node (node (lf 94568470151309) (lf 1080983764853276707) (lf 94568470151309) (lf 94568470151309)) (node (lf 93696104730989123407757334) (lf 725164211931660302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 10335649818) (lf 5973401685) (lf 5973401685)) (lf 3293461)) (node (node (lf 972878685320454294) (lf 8043744270026546003992) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325111) (lf 17248337958) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 14093762642) (lf 17114587351) (lf 17114587351)) (lf 3260743)) (node (node (lf 29140078370853) (lf 8855419026968287068190) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 9126969352) (lf 114912455614661) (lf 114912455614661)) (lf 111225898279994892218925104) (lf 3424633)) (node (node (lf 12684992677) (lf 9372026965513663807564) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 9530343438) (lf 1728595) (lf 1728595)) (lf 114852675792889672121417788) (lf 837756396606275614))) (node (node (node (lf 9961593105863934074890) (lf 6862891436130552741904) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825639449) (lf 141296774627342) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 11006738468) (lf 14564368537) (lf 14564368537)) (lf 3473695)) (node (node (lf 119857371906203) (lf 9371657643955939688476) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564833) (lf 13153894433) (lf 1564833) (lf 1564833)) (lf 1826977) (lf 3539285)) (node (node (lf 12282355879) (lf 8043618180232095678508) (lf 12282355879) (lf 12282355879)) (node (lf 8560262142083443753096) (lf 107761266884616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104664330421) (lf 3408255)) (node (node (lf 7583703087) (lf 9372063014101892137072) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045651) (lf 90167335747604) (lf 64327672045651) (lf 64327672045651)) (lf 1153061708849987774) (lf 1116985074618228776))))))
set_option maxRecDepth 524288 in
private def p23248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26dc301831506cd0e2e307860d13720af42578613136a0f24105814d0c2226dc30183150ad611a41b3c5b70eba1d7c315862d0cee194c3878111012a13d4072812900d2364c4a4412f8c1a184c4da860f137214ec4be8b090136006430889b70c06142c2828315061e0c2418f832b135a15ac23484a7025e145c2db875d0c561bf420780e311a602a46db412f8c1e18344dc832b135a18444db856b0c2626d404d80190a7625f4189830f0386059c2c48b410ab62d2204dc60d0c2226dc30989b50c1e26e4287850b06260c3c04d85170a3625bc0978a3106fe070c29d853912fa26940b3832b132616242b68a36825f183430989b50c2226dc04d851b12de183c4dc8dbd006e00d4469889d02960f2409789a5095614e40ec80430132194431586e9071507663068613136a183c4dc853914aa013458f412f8c1a184c4da8611136e026c28d896f006a227401b88d31b8236f42878505025e0e6c19581d906ce25f40258b1f9b4624421b3c60d0c2626d430889b70a3625bc30783130612079c6d381670b110766307860d137218444db89ad0ad6184c4da83130612295452b853b0b1225f40b381e6825f183430989b5079218444db84710296183c4dc80430132194432986550c5618b431786770d4219bc363871101ae04bc488805d12fa14ec15d81d8825f02d4307860d1372180c27e8315060212bc15e84f502220bdc09780e5027e252204dc60d0c2626d430789b90a1e141404d8539134a2c241b38dbb07252c263068611136e142c18a830f050e37046d843678c1a18444db89ad0c1e26e42b583670b0228da1b3c60d0c2226dc4d684690c1e26e42b586030b6e1d8c317869b0ebe18b43298613136a026c29c89a50a7625f4287850506260c246de83670736079c1b8815d1682067c2c4816712dd0d9e021805b113a05346dc409b8c1a18444db8613136a183c4dc860314622cfc1b383711b7a026c39d862d0ebe370458489ad0ad611a42db4b098c1a18444db8a311b822cfc1b3837116122c7c1a6882d07ea36fc231833f064e1b6668c86d89b830a14143896f006e234a6dfca31167e0d9c1b8860d0c2626d46de809b0e7618b43af8611136e180c28585050b6e26ae2b484228137183430989b50c06143c28284fd0abe0f041de83c9134a26ac44e839b01360eca6dec209041625bc01a889c9b77183430989b50c1e26e419589a50a7228c41b88b3e9b730f2404c4db79222017408e4db58ee61dc26d9cdaf113a006c6d8c0e311a536be28783150626016c0524da18d121b5638486d495ef36bc4c94acf8ada2bdc6d08ace9b4f183c30689b90c2226dc4d6856b1b4d36be0b382489b5b0c946d5c5150d9e36a63b487189b4f18341848505062a04744888a97061e369446980a70486264a6d2c50b062a0c3c06f800701c5368e2828315061204726d0c22f152d187e1f380030dee1cd430f4d65804e1a3431bc7690c6d1a5e34b8d65067d367e11b81649b3b183427185129b37084c0b381b89b33118c304827b05aa16446cbc2f70b6a365638986c494930f4c5244d93860213f40a04d9182a2046a6c7c4f50be61dec3854d8b87de1252524c32b06ed254e26b8d8b12a5159e30983d90acd291e5238a49062d363630985669b1712c425983348d871b0c17b498b8ab615524a9c3cd1b16144a49fc95300e201bc49f495392a601b44c54d899b120bda6c5c3610759350631987168ccb350433247138c5a1d7a377c6310e2613d2352c4ab0a7e076c1c686a50e2a1bba6c4c6c10ef71df43bd4d878ed619926c2c7730d69360e0e0801706f9360611c82f70d6a1dcc3614d7f8a5a171a35bc1531af2142c18b4679822608e433c87610d6d35f60b382c30481036e0a980da9af7053c0a988b49ab7356c3324d7982a603826bbcd5b0d1d19363a9864c8bef18142fb4d758ee61ce23b6c7530ed935ce1b1834a8e03078402f46f98efa1c02312c6f90aee18943a5472d8ed21cb26b8cd4902e935be38d85149adb1a4c333c7350ccd35ae38486e09ad334ac34646298c521a5a6b3c6970682359631486e29a77186c18d86db0681192e3b5864a82f3056469d81789ac71b8438486949ac31abc3108d5f8c3e000a6aec6db1ab71dac37a4d598d9e185c30ac6150005355e36787690d5134c60ac8d308d1718a434543e5863a0f926aacd190de5015601e80549a23000c68881648cb71da432d4d53830605aa6a1c1591a85354638486f89a9f14541f2871f1a9b1cd437b4d4b86c614ba6a4c5150d1e1dac38d4d47863a0f9c1138d458df21c243584d4383de05e26a0c76b0d5534fe0ac82571a43145469082269a7b1844306830f060216842d1844d04d134ee347861b0d56089a69cc109016534de68286aa9a6b088c355861b0d1e05da699c255156934c612b82269a5f1c7c28a4d2d8d5234ae3b486809a53349469085149a4f1844307830f061208fc2c14d2584620892691c2330a2a0894690c71f1a3f1cd43574d1d805e028a68dc59113dd187630e80029a331da43674d178c22183422485a09a2b05e4686cd0d0d1d344e28a87210c47189431180029a231a043b4861480ab042402a4d0f86821b6c686c61b0c3318640014d0b8a2a0d04684c71b1a0f1dac36d471d8e3a1452682c76b0d1d340e18d8b149a0305640bc422182b6088267fc15b0445) (q (ReplayFast.packedGroup 6 0x238414384710296180c189830f03fa081c101898d12f2261c0bd80fb01b2284c3398007001618c4540876503c2265c0dd858b0a2e16d2097c60d0c26229c30889ff1b4a238414384710086183c500850b0a0a0c4c18789a30032007400d89db12f2211c28b82b9037203ec4c380630c3615a42b5812f13e5186e307860d0c26280415d815d0c2227fc6d288e1050e11c402186030b6e1d7431586a103ad03ee00c830f06261834309801b12f20ae40dc815d003a276c42385170c2227fc14384710c1e280430180fb1b36266c2b6861b04710ae6309860d09fa0c54180800f002605ec52d8143131a01b44b340fb8c1e18343098a010a0a0c541878309057a0ae415989311336274408d8d9b01f6003c0bd896714b601b44c649a38296036404c866f0ec2194a4cbc6130c1a142c27e830f0602116c13889f7017601724c9c6130c1a143c18a83130692002c1a389ed0146276c453801d00de28424c1c60d0c26143c18983150146229c35dc4fd077e0eb44f646338ece097c31986ba8d731df435c497d89320fca4bbc315061e142c06f49758eca229638a86728d3b0af408944ab8d3a12ac57e8357160d2276309860d113a1464452489d8c26183444e89da8677146c19d496f89ea02544a4871092b319bc3b0870e929318bc32a49238cfa04ca488c77d0cf9236e355874f8ed61d3a469c2a31a411bde0ac8d348d3b12ac1ac869c8483184c307860d04821bdc50048a58a3e25e244ec51b12e92116307860d0c22280c3098a010a1e142c1bf89dd0a32007451745918c22183c3068a030b2227e237bc53d13111a8e4c7854d13e10906309860d04811a7e189830f06120c0400480130d6d1a761aa8b1a8cf3184c30885370c1a27fc470897913b6147c0108a2e8cb32be46998ae4848314e429f898680af090402b8d268c3716dc35a87730eb90906306860f13c6015c30889e1061e0c241208acf132d157e1b8833080cf183430989df0c1e278c184831300ae079c4c1853b159a0c3c549806715e513a631986588677006c5174067847e08bc4cb405780ae05ac0f08066840b0cec0edcd090a29015e033804302ba183430889e10c1e278c30989df0c06015c4eb83c50a32076c4c18167132e15b4102852f16810816308860f0b05076e102853b0576076c2af8d750d41015e3068057006a186c45240578c1a18444f0860f13c60c3c18480570ad215b4121899682630034051405780ce010c0ae86110c1a278430789e30a160c54187861b114a015c4918065095e0af40b38997050204c4053869c8263052433c40578a1e0c4c18a80a300d2019c021815d0c1a183c4f1861313be180c2858505061e0c2402b8983040a14ec15d8a051462076c34f86a30c6a18bc33e877501c62a4c08d85e111b6033c07284e9156204c409b89588c37023c44e806782ba184430689e10c1e278c30989df0a16141418a830f0612186c28c851b13ae25dc42288a500ce053437b8167132e0ae408e892311a6038c46d80a7152a156c54948d38502006401b88db08e2029c06c82391b0a19b2423c50f0a160c4c18780331b051bde306861113c2184c4ef861b0a32275c28d8977108a229430789e30a0a0c5418489830a76295402586f680cf183430889e10c26277c30d851913ae146c4bb8845114a183c4f18505062a0c242b6899702ce260c03386f6908b143c18a8313006a029237bc11d1245186e595860d0c22184c28283150612047449185310c1a186c4cb8b2b0c1e278c30989df0a1e0c541898167036a260c05280671149186e308860f0452160c3068845108e186c28a46af84ae017230dc71b0c361b6c34787190c2e1b3c308860d13c2183c4f1856d140e0ae45958845108e184c4ef850f062a0c4c298852f030606d40d3834d014a2b8c452817502ee082c1928d9916160cfc1b18b2284471abc37b82230b220f8a39ec7190a291ce633b87730cd91bb6317873c8d3b038c46d4067820e073c29d804b00ce2952255ca23143e0d4c51743c18b6e0d743b1873f0dcd0e36189830f000a07021b3c15d04910bd6309861102ce14da104c6330d3907660da816a80bb184c308805d0a5e183430989b50c2226dc02e89a30a322caa04dc50f0a0a0e5a02ec50f01360064285836706fa145c469831f0c1a184c4da805d134a0f0430789b90a7212ac30889b70c060c3c18481d900860e3437486ed0c5618bc39c87750abe0bd410282090bc225f44b785690ada2bda44ec1e100c50766306805d134a026c00c850f062a0c4c05281d91139234e04d80190a16143c1bb83678c1a184c4da860f137201744d285390136006427e831506260c3c1848301002200541a381430d6e2ac44d889490172234a02ec09b0032184c308850f0a1601741b3832b0a620dfa1b3c60d0c2626d402e896f0136006430789b90a160c5418783670a7636cc4be43678c1e18344dc8611136e26b42b589931689017602e8367168a24444c9c6110c1e1602488c50f0a0a0e2e195839286cf183430889b70c1e26e428585050ad215ac4d6812f8656108a02ec09b0032183430989b50c1e26e4287850b0a0a14ec584897d1b5e2274097839b06fe010c02e851712220e2c4d6899313560d9a4c9c09b0032183430889b70a160c5418784711b610d9e307860d13720af42578613136a0f24105814d0c22) (ReplayFast.packedGroup 6 0x1414189830f06120c042db85b30bc214541cb87190e3e015c30b862104821b3c0f3816712f2227428f83270376295c5238419148a088c52941bb8102141428783970376015a087c149021d08e604480b50c26183428284fd062a0c0411c41c3811202d430686130a0a13f418a8301038608e6072813f12ce03a416d41c38c1a184430989ff0c1e280404480b5057a12bc2858315061e070c2348149050e02a4087c0d90e72043a0ebc089016a25da0e1c0df11c10226044809b8102026a044c0890102184c30683130612015c0f389870482014452a40898102143c28283970c2618343078a010c2227fc1878309011215a42b68243133506ee309860d047102260dd862b0ee219dc307860d0c26280415e84af0c0617740e1860f0c1a184c50082bd095e052404083090602044407282ab011229120e1c60d0c26015c0eb81c30473013401788a683af18343098239057209244cd80a703ad0b6e24c89fc8573070c309860d0c2227fc44e8537000e2aba124c1bb0c561dc4307860d0c26280415e84af0102180c287850502ce0aec2b482490bc108e60ae81bb0c561ad4307860d0c26280415e861113fe08e44cd82b90ad20aee187830904850ae630686130c1e28040dd862b0c2227fc15e86b502ba08e44cd82b905ea059c44e8a908573183c306861314020af40dd862b0ee212bc30185e10102143c28282498482019e1cb8066847315b414082388387184c30681bb0c5609244f986770572070c3068613062a0c3c28580e311c2029c4cd850f0626020405288a713b619e415d81670096261a15cc60d0c26143c189831501020294453860f140212bc0a485050d3a0134033839b0656276c30686130a1e0c4c18a8081014a229c285830f01c6284c00e88e084931834309850f06260c5404080a5114e1bf433b860f140212bc0a4861113fe14142b5846905721a74207804d063e092215cc6130c1a142c18a830f01520ae215dc60d0c26143c189831501020294453850b061e283400e82b981c623820e1c60d0c26143c18983150102029445381bb0c561ba43078a01095e070c18f832b00ae01341e1838883871834309850f06260c5404080a5114e142c282837703860134124c39b00cd070e00a8a3e8377183c306861314020af40a480810c2227fc301850f0a16141418a83130cda1d740dd899b1b4a2384238828701ae035400c80a9014a27cc453801b003a25e44ed81c302ba059c4c3804b04920dfc15c84228493080c18f832b00ae0f0c35241c38c060c4c18783090492070c15cc5690a2e16da0ddc60d0c2618444ff866d0376075e6d288e083770a040a48471014e0352097c73f0d35046e0f0816a81f7184430784190b01024e3b0866e81171b1417b408985462742043cd9505ed020630686131b4a23840438089001a2aac3068613010e369447080890102259c007800d061e0c0415c40898c1a184430989ff0a1e13f418a8313061e0c040518007001200bc0168143113a14dc4b382b9155d021e306861306260c04453812f010e006400280070016002401989db078e022428b808b03f22632045c60d0c2613f418083150286259c30889ff1b4a238414384710296010c30181fd00da026452e8653132e18b42c5875f0b6902263068613114e04bc043803313b60f1c004801906260c3c0dd815d0c1a184c6d288e10296010c3078a0103c2261c15d820303ae026435087730ca1021e097860d0c26229c6d288e10c36021c4ed801d0112284451186130c1a143c27e83b3146a0e8c4f640898c261844007852f0719021e09780fb0c1a184c453861113fe3694470828708e2052c3078a010c06141418a830f0612211c28b899300d20034007808913da0efc049898d010e259c268808b05e6080c4c38d9b133615b405385b712621d6c08d863501ca248a045c60d0c22184c4ff8da511c20a1c238814b0086180c1878301012a194c317862d05ae022a049c60d0c22184c4ff8da511c20a1c238814b0086180c187830103fa0254329862f0c5a0b54045c75f00ba16d42c582708113264c0078069025e211c28b860d0c26369447088a70c3603ec30889ff050e11c40a580430c1e2804301850b0112022c4b3898d05b607f43178095012613b41e180cf00ae04d4524867d13e618d42b5875b0b6d18be30686110c2627fc14384710296183c5008603061e194c32a862d0c5e1d7c36385b705ee15b415d899b1b36261a4c9c60d0c26369447088a7025e186c28784fd075a04bc3068613114e27b44c1898d00e229ba4c1c31306021aee0bd81f88c37184c306861109fa0c54189830f060200540088017028607044b389930a5e27dc1a280b913da01bc52e412f8c1a184c4538da511c2052c02189790036081c09786790c3618b4329809901260efc03489ed068a260a30dc20700361834308861313fe0a1c238814b0c06143c285866f0d321d7c06b80b50c360df428b819d0b6a05c42c589968c37184c30684fd062a0c041a2801113da28440a1806f12cd04be3068613114e25e41038da511c2006c30889ff050e11c40a5804309fa0c541878301000a001c00580090286259c09780990ca618b433780d7057302dc134805c825f1834309850f0d7503ee3068613114e03ec09783bf078e27b44ed83450a1e13f41d540fb8c1a184430989ff1b4a))) (q (ReplayFast.packedGroup 6 0x2a721bccd4902ed0dd62f6855686bb1dac398433b8e46145218ac60f00ba267c2e489a08057173c2e6802a86270c244f585cb13d10c26307860d137e270c2e489c085eb25fc2e5898485e7153c2a6805685b7226c451807911190b260ac8d708577214c28a42b993aa260429d89d2842b24fc45040e1829202a414180d881430854050403180620382146c3dd043a028a142c3790a120dea138c2c90bd109261e583ac84830f4c25985128473182c2ae422387b602820ebc60f052a15ec2e1411d82a204720e1c2bd0bbd0316062828d005905fe27b84fb072d044623a84dd079a144a052c14d009a12b40894089846208dc6024083850e11c427a895901a900b623c80de805700ac0028083061e0c24306860f0a160224282842313ea1844501802d0c1a183c18a830f0a16038c4718083005628dc54b80cf001a2aca044c60d0c1e0c54187802b001a142c00280e111c6003c052808910e221cc30986110602044412582710a6214bc0988183069a10940bf81c3025a2a640678a1883872a8c0678a2282ff2a0c543812d8d2e05da088c60d0c1e0c54187802b001a142c00280e111c60294044861113720444308860d0a1613f42d1845a814b0294096860f0c1a184450180570a1e142c28c851b13ba25ec019837c825b004401540a581062d04307860d061e0c24548824315e208cc4ce40898c2618446a54085850a067a016c56f04862672015c0830c1e18343088a0300ae0c5428784fd060202144ee8519014a00640058007028625a40168b4114e62abc096808911c600ac454806f076627c2044c1470c1e18343088a0308da015c28c83c50106180c285850509fa0a1c05c89f908b6162c2da875f0ec61d943b0873f0e2a1c3c373867309ea0d7406c840b063e108c4fa402d8c1e183427e8301014a0024005850f062600b445483b303f20222052c60f0c1a02144ee83150a1e142c27e8313061e0c0405188a9014a005c00a80e10286238c4b4801d142201b40fc898e814b015c307860d0c22280c04289dd0a322cac306860f0a1e0c4c18a80a311520214309861109fa0c0429b83b30d760226307860d13e2015c4c7854d0385021628784fd010a183430780a511520c4c18089f1011205fc00981f90387183c30689f1131e01c453b417f8c1e18344f88089014a22a418a84fd0602050c4b4806f14ed03ee38a8656814b0c5428783131a390226307860d00ae184428584fd06260c042a6898f03f21a7c0bf8013002e238c4dc85a30111020e307860d0c22280c02b86030ad203ec28b8da511c6052c14384710b6e1d7c3b086530e7602940218083005a22a410583c90aba026400e801b13ba25ec0e189f11306088a0e1c50f09fa02161a283b2805b184c30883150a1e0c4c051802f005a14da041c0a50086183c3068611140615a46d288e3050e03ec28b860308e216dc3af87610e76194c0a5805700d206ec4548083010a263c4f881ff077a15342ae41bb84160f2404a40a58c1e18343088a030ad23694471828701f6145c30184710b6e1d7c3b086530296015c18a850b0a0a0c3c184811d12660294454820b079206ec0e180690022003c04a80970096013400e801b1312278c4ee897b1b3629242c441c380ae183430780a51152082c3018611140615a46d288e3050e03ec28b84710b6e1d7c3b0873b0792157428784fd06260c040e181d7002a004c1d981f90d45088e2a6898e83af075c0488a5b019e29720ebca3d019e28fa0e1c60d0c1e029445481bb00ae0f241848505062a04744998611140615a46d288e3050e03ec28b860308e216dc3b287150ce61d7c3b0870f029613f41808a11141a284c06b810d016a13d40a1812d12d106ee02b820b0c06183c3068611140615a46d288e3050e03ec28b84710b6e1d7c3b083c90ca6052c18a850f09fa0c4c1808019001600240038005012e050c1d981f912d227c403c898e814b0c54287831303760292098c6110c1a1682044c45b011103ee18a860f0c1a1844501805709fa0c3c1808da511c604c40048007000a050c4b480fb13ba146455780b704d226e207dc131000e002c307860d0c22280c02b850f0a1613f41ba803301f625ec22a851b038504c6306860f1b4a238c3088a0300ae0c54287850b062604c44ee884706fa25ec008833b014622a2098c60d0c1e36944718223063e184450182870ad2015c30183150a1e0c4c28c81d71522007406788a902622aba111c60f0c1a0c54287850b06260dfc42289dd115212ac00880a283af0f1428c846d0781070e58d8b3d155e10b44fc41118b4a0222087c36506610226307860d0b2202244fc409b8e2a19ea044c0bb15690206040892f123a03d447f40818102254407489ce810303bc073896480cf015c2ad8b2e80af184c3068505062a0c240408057023a24c202bc0810c1a184c287831506260c3c1848301011202d403380a50d6e229c470809b00ae013450680cf1479019e040850f0a0a019c0a4860f0c1a184c50084af057a08e408781110102143c18a8313009a229c0ddc0050141043e307860d0c26280425782bd003208e40eb88e10c2227fc2388287021e06ec2b480a70576266a0ddc67b0c621ddc33b862b0eba18343098019038627cc0eb88e10c1e280425782bd047218444ff8471050e043c053899b010221ac43486030a1e) (q (ReplayFast.packedGroup 6 0xf3c2b146e19ad60cfa36ec55b0a451b6e07f8151022e144a367c40707c51b3612c86a68d970dc419946c987ea0f92363c25d01851b161b283328d8306240b046bf87960cc235dc25d1a011ade6c380c28c5f18bc2f241db83b60cfa35ac3f506691ace199833108e612e428946af8a6614bc14c847707891a9e1188cfe8d4b0d341fa83328d47062416446a1845205ba34fc353067d1a761ab833e8d37073c6a983810a7a0cc41a685228ca3194428a469986620cd41a683f50d2f0cfc347cd5d07c51a0606086671abd19f6311867b8d6233fa33cc23b034605b2055ccff01560f8a33bc23319fd19d61eb80a28ce717a4354466f87220cd2336c2290b0919ae1aa833e8cd3065c0b04661880e08cc32fc3e31a8a33fa32ecd2d02c9196637787808caf17542ac85408c5b18b42e24655863a000a328cd5107c519260ad8d228107052c04140e188d60382018c2970061070e30381c28c2318446bf432986320ca22dbc6090b6d16d630485b48227052408945f38c0a17ca2fac6050be917c630285f086470c64191432786320c9a192c319064916ce30485b282c3055c0b0433f86360cfa0b1c15702c502660a68098812b053404a40d98296036206ac14b01a9035e0a580d68bbb181c2ee45c18d9a1702245c7150915191e38a870680071afc00146458d7e1aca321c6bf0cd5190635f86608c7b1afc31e463f8e1219a231dc7090cbd18e638486488c631c2431d45c38e7e170a317c73f0de118b639f86a68c4f1d8437246178ee61c12020c77d0081184e39a87488c1f1cd433a460d8e6a1972300c7530e5d17fe3a986468bfb1dac39345fb8ed618e22f4c7690e89179e3b487248a2b1c8428a44f58e2e13d22f2c71109e9178e38684f48b8f1c2c27a42f78d920bda2e2c6c705ed010631f80408b87190402045c18c8a0102245c6430081000e313800287cf181c26485c90946122a1f1c31d07c5051e18e83e68267051c0994097829a025a2d4c15b1a4908960ad822482ef05640bb417582b205d21a0c31b068104d60a381348493135c12442718c1e09c2050c1550141088e0aa8222805b054c01641bb829a06ea2d2c1571b3d164623d8a488b1f0a446cd4565852235f204fc155013d02760aa809c81470554051411982a204620a1c14f028504fe0a7813e8ac7184c2b245618c26158a287c6130ac1038e0a980e281bb054c06e40df82a6037a285c6110b8d116e30885c4878b18442e143c38c22170209ec14f027905060a781408783183430043bd8c1a17fa1dac60d0bf90ebe30685fa86f7183c2f4433d8c1e179a189c60f0bc90c2630785e2851b055414640c582a603120cec19d05e70bdc36282bb8ec21a620bec2f709ea350436541378d820bda098c2f70d9a1b2a033c3b509f60eba015c0670056184430685a30c2604dc0988d030c22019c30685a3049600ac3098ad702b214c40c1837882631844033860d0b4600ac3098131026f05f429841318c22019c30685a3049600ac09884250c2614bc298834d03060c22033c2bb00260c3c180826d09fa143c17983b30a16116c09b806716710bce00782bb87820c6c01586130c22143c27e83ab0a5e14c41a6818316760bcc1e1861716660cf436d86e10ed61c2438d869515de056c15d8ae50c5e05d2184cadf00af0c6c02b42bb8c1a17b415d42f396660c04187826b001a2ce41bd805d0bda2cea096cd070d05015e0ac812c80572c54308860d0636015c01585a1084a34f4007813706821b6c3b5871b15de056c28a417982b6351a015c05700561844306850b09fa168c2d0845504ce2b7a02bc0571675019e31686110c1a0f1202bc02b1666143c27e83ab15be142c007813700ce109422d8b2b0636015c2f68af902b6342a033cb330056143c27e83ab15be003c09b81791656194402bc6110c1a143c285805713de146403389d882f305e4187830104da18b459c41798c1a19444f341378c2e29ba033c00706f900ae59d8b1500ce05c469e85a9166605e428284fd0926143c1d5802b0c2e2bbc53781370a0a13f4249860d0b222afc2c782a30a92273a015c30900560c4a0bcc1711a7a18c42d486110c1a0a741de82f315de05e412585a2877b0a740ac86110c1a145438d876b0db616941a081ef084a00341de8a648627183c30683128ca317b459c406796762ccc59c85ed00ce2caa327c09100fd16a6308860d0a1613f4187830104d211542d445a58c22183436d868f06821694680455d849610942ae46358e12193a2f0c1570bc118c618d831d162d18be57281ef169518b6308860d0c5a346c02e462d8b1a164c4d4462b8b5e165a2d2c42504961692310c7350ea905960ab81648c371cd43b743c5878a279a30bcb3307462c52113c15b044d180e18d833c8bc3059428a8da90d01177e2f68b328b232ca42448abe87870f0c53f4315862a00ac307805d062a172c4d9458f8c26183c02b89fb0b9627222c4c5d70ab6219a2b7c4ed0db9122e24585f30e0e1c543c0455d8636359c68044ed8ea61cca268cd050da112ae0ad8d2088d3056c46943c186020c3c1358b21164e2c9456b83c115cd102e1518178877b0ef42d243c5934e163c4f2437b86f62a6432c825915a50f0e180830f04d629dc5308a7b14ca0f062f686ae826f04dc08243bd849634821c6c31b1a1d0dee32c825704ba) (ReplayFast.packedGroup 6 0x12dc08e478b87460d4c301445d84160f2411c445988ba13e422c462d863232f21ccc48907c9079627b85030761078e0f181e5048d0b2e20181f787c6355419341f388ee0f0a0e5c637004d066e21683e282d3264c4328017033621940e581f30ac20b2c0fb897902b6019c0ff81c702d20e6442082c5064312fc1bd42cb90ca072c0fa81f312f21e140d1899d048d07fe5e981f199620e8c65341cb82b632c419089930f0a21944bc81df03ba07c40ff819b0ac2072c0ad82cb0ab632b2165c15b196e20cc42f8223896a0dea0ffc2e913020ed20f8c993033625e419081dd0ac207840ef88650012072c3c2815b002e060400781a302ce02740338247059607c4316822305de07fc4078baa83ff056c048899b16fa07fc5bd462d82b62f4a0ffc55b109107c60ad81590f1e1e5c3c887a30f3a1e4c0ff82ad0c16153413a81f115ea18b2190c1cd039721944bc81c902d606844bc81c910ca072c1908291057e066c3c2815b0ac2091c1718017001e019c4078cb0864307240b789788447088c3f087d90f15088e111878f00f21e72111c06d0fb2202a0e2c1dd0389066e4bc8865034e0c8429888690a66120408d878502b625a440281810012003c009801702d605b46bc806703ba071411182470596098c17482e70e22075c2be879b1352066c5e987d913591e6e033815b066a0ddc281811d033632bc5e987d90f361e8c29c87a883371e7441788530f9e21243fa87bb029a082c1588605033525a64bc8865034e071c0b5432192f22194427878512f221940d381df03ba071c2b18181001214241ec83d50026259c198816d051e091c6bc82630e2215f40ad8b79180e30d465280cf064121a60d3829502d907160ef81a7038a060416f816d0512091a432c15b02b2323a419c83310d2172c4324817880625a2407c8171366203c2a788489367152c2a4880a902f214c434854d102d26c6240847d0665090626a82408a8b156c2a249ad8f1e01e43c547d980e201bc3ec49ab8bae15da2f1c5e30bb926a6260811c934f12f408e429182de0a440b549a586b20c924d0c1e102360a440b7499d82b605646478979132e05ec402499b81222ddc1d18b7c932f05ac161816c909f069c0b5480583be073415f816e87332014424853b109d0e561cc85030729210640288490a7a21024c9c15b195d263e27183c08e6f1cdc4c5498d8c7a1b5a4c4c3cb0761261e1aa8324930b13641e04483819e00a201bc483006d260e1a9832687bb0b1c12342f3920a03020cdc15702b2006c14182f3033508761ee821d0ac5090623a824093030984123485f90be21a42e78832818f0b9c063897b89c2050a4bcc15702b631ba4bbc40d064d259e0d385348f0b056c0ac815102aa2b444b387010012290c50d87850122003c531478582b60564568800914362a140aa81530f0a033c0098a9a875b0d0c1d64969865235541f2496782b6055c56149659ad61ca24acc3d90a1d04f6270813c92a7030c1a089058c861b8a3b9c15904aa1dca3a4c47708b513ce27784f109e6172c1698748914711341f746118532184244ac2810ada16ca440c2c706f51216242829b01c51efe3df804d00a222523dfc905009e22023dcc1910a4a228c0bb40df890a037a3dbc4850a150c863dc87b706421efa359c4b309720fc2015c02b0d651b6e01586da848300ac120411180560442289c02b12a50c5e0158512848f00ac18b4245848e0c0c1224957925e258a48dc0e91235254601d8622927b15dc1f28d510e9524ee1938da102c524ce0c1816c92630c64689492189a60b746c7437986f20ca2458cd6f0bfa1b72456c8f5016e22c22efc8e9017222b2282c92112ae039c4de44fd91ca24f4077893a892b0fa424a437982ae36aa18ac15906f10c3e0c88174860324d44b680b91185017612a8cfe805700ac00b802b00222cec0158a6f002a2bbc56f850509fa0c3c1808aab04d2095402e8493062a0a7411386ab1a0a350c599405d80ba00ac68b85df167124be4e680e7125901fe325807e924709a42d1491d88060c9a47fcd2f11c7347c67f427384e60c9a470c1591a92350a102c58d04091c1638285468cff252433f48d3846e058a3bec77d044922a60c581611ad205d2453c175114718a439548a1849633fa392c1830e4921c60ab8870913b047407f489b9ad6180a446c1ef02e921c66d583268bc736d42f1484782b61452422c25509551df66a283e48d071a0c68281768ee734340bb47718c7a1b8a3b7c6d90c051dae1a98dac8ed30a3c22d4763896212623b0c2110ac505061758140806f00dc14b80e28ebf11ec239834a8ebb156c38285448eb70d34299475588560d023a9c4e307551d262ee8db50d851d1612b81768e7f09740bb473b884a1af61fa83ee8c8f191c35e4739866a0fd42bb4305860a0c2c121473584b2089a399c25719fd1cc60b5818302e91cbe1ea8d8c8e5b11fc06f4727842e158a392c22902d91c8e12b872182ee060c373471f8c421a4a373c6e702d91b1e21786c68e3710ac19f471989720e5a2facd890be91c5e14881c08e2b06cc11dc23b02d902861eb80a08e230a3c1e242739b420582137c27305f609ba387c35306491c360c881768e170d8c198470988320cd2383c29907891c16396873c8dfb10641f746f19ab20c92374cd6b06811b9e1148cfe8dcb)))) (q (q (ReplayFast.packedGroup 6 0xf1a052c5690af224bc25785dc8137055444f8207041625c406989c88097025c0aa814f028a054409a84a701ce0ac4447804b09d613c4277846b08ca11bc238895b12ba25544b0809b01b2020405281d70262081c10589390be2257a0ebc50d029e0a0c13f8939128a15f430840a58a1a0c340a787830ef217cc2c583c50ad215e405240d989fe0bfc2cd83bc8137053c0a882cd05a6251c2b280808097053c25380e702aa223c1588135061a05140a88307013624e400d82070506075c04085cf12be182c1e48205059a251c2b289610a36012c4d18099014e194c4a28713057616dc042856906cd012e14182070036053c0a883070622010c025810909fa03640f3867102ba04bc04242058506081c00d82f70a5203ec2ec41d7826a0a0c0aa814f01ce223c103801b0562051428883110c0a0b4c29482f7021203ec04c83c90645026e0a784a701ce05544478135012e05140a883070a0e141404d82f104f20a1c13f894712c22514069895f0792159404081d70b16167c4ae84cf0be61e04377820508b715ec19e41d7829e054407385650102055444783c905621434186814503ae116c388820512c6145c2b48b4f0bba1dd43bb86ed0dde17bc22e456589fe0bfc2ce83bc8137053c0a8809b05a6103e040811389fe0bfc1e040eb860e141c1bd409b894e039c0aa814f111e1444188809b04160c8a04dc4a701ce14140aa814f111e0ac409a80970a1a0514098808b05ee1de404980fb078e255408989450136258430885690af60814052c5dd12c5026e25380e7029e044c4a2813502aa223c0a285050562022c04982f701f60f1c4aa85f112be026c09886ff0ef21f940758785060e141c2b2833d0ad215fc4ad84a90149044e0a284a701ce1414158808b012604d4053811301b1029605480a50de2103a2b2c4a70562039c04b814f02a208144b181c30bba15b429d8569128a159427e45f18a220c442958d8c878f00741e380d90bb3042404c4505829e182c304895f01a62582089c14f094e039c28883110226182c191c56312bd044e253814f01ce1f943c2813502aa223c07580030dae00744aa80a70562025c0a2815105ee026c05285050226256c191832b1619044e28885070952044c02183968a53006c103879b01b1129e283830702a2129c1bd892c894f053c0a888f705a204d415984a712560a1c238860702a20554442814f11ee025c27f81450a220c4417f8b470a520ef404084d30bb2145c6c689290416156c2fa45d9829e054447b84d30c0e055444281450b9e24a410583c9026205f43b385d90b6d173e28883110ac514a6303815102aa22140a285110b1614a428b85b50ece04c4101820b120e1c9c49445298b16025c5a3860702a2055444281450a220c446c68b431252082c28d853b0262240c48387670b6622542b485651215129e1598607029e054447b82d102aa221409a80970a1a0c340a28511062214a40408b470b9e363422d850b168624a42c585690ab6082c2f8877f0f0636d409885dd04fe129c485857d1249173e04b815102aa22140a788f70b1a28e400e801b123e14b4481458d800a001c53e8121156d14a627f82ff077a053c0a888f7026a025c0a9859d0b36243c06580b7156d025e27f82ff0782025a1dfc14f02a2253407489188757053c0a8891a85eb053c0a88153115e03a445c42398376042406a420581ce12bc4b14135829e05440a988bf01ce22ca04bc507060e0dec0aa814f02a2144404085cf129e227c04b81350406082c17a8727139104d60a889150a0e0c1c1bd89cd095e0af40a7894b09a60b740a988d502aa227c30281450a220c4409a82f702621e0c3b385f70b1608e44e48d8d0a2e08144e5852713760f1c237817c840b054448a8507060e0dec4e684af029e252c269815311aa055444f88310c0a1e140a2858d08e2271c37785b7078e0efc2eb89bb040a26fc1a18b1c84730514098874302a623540aa889f0a1a0c341e4845d02fa145c238845b139504d60a7894b09a60b740a988d502aa227c302850d061a05141418279050e09fc4b8899f1396265406989c9079204d422d89690b16167c4e285f7138e117c32c41358a2e14b411c89bb0e8211bc37740d38a220c442948d8c812f141c183837b029e054404085cf129e24544e684af057a252c26982dd02a623540aa889f0c0a13fc0a285110622158c4e4820b079215244df83ab076201a44ab85e50b8e05f44a48911012e034c09a495788ca11bc4e383431375173e0a781510b9e172c4ab494f829e05442e4891b9236253a0edc31b06a6076a4b4c2950afa142a432c03f0005107620d841d062d217e0ac800290a712cc1cb484989ce0ef2420c411066520ce20283e486f30c641bc482f897e0c22407c71d09da262a405c31d1a9d1fd61b185328fc334ec37a47d98fb200ec01f8a408fb328ec01e8a5e8f9f0a741124661885a095433047bb869a1e760c185348e03358c301465d8f3a05540a7815114d600ec01f8a4f15761c0456380fd053a2bac0aa815100be073c545822f0cba08923d4c22f04491e7627f85070f3a12623d1c5b90b051e760078151029e03f414e800d15d6000456d8845154d1c162eb87048f37024c04547978b7214d23c9cd61044d1e461e085a28f1f0d641a98a20892b12c426a8494896f12240a3411d81fa) (q (ReplayFast.packedGroup 6 0xaa40e6476b846626aa3b2c93302ed1d260ad8d4904aa09e43928176852b161c2c082950e91025e2ea80968e87095468a4741846631e2395c3c10b5519f612a867c8e230afc121470f84ba303237fc2550f251bc611982788ddf08cc45046ed83d2262a375c0cf016119c61ac84828a8f060c33843a986b2151a1d3c3a9074e0c5a0abc15712611b6608380b28d8700f45cb46b78d2a05da347c22904f118be12a8d42874b18bc1d246878b4e0ba44c7468584b2034a313c28f0a15182e30586090a41176631386ea8293176411340af8292052c05740e981d225d406b468386361daa33ac25517d919ce6b585048ce334ac2f84659846e32ea329c1d50b4919462828d5d0335192e32d86a886cf17a41b3463d9a5a0892316c407033518ae1a9857e8c4b0e1c387461f8806260a308c05d1a6e176a03ec64b00f9181e35882248bef06242fac6830be117ce34a8d008a47156c0c888a70a450aee2068237057517c611781628bdf09540c485e38d06058a2eec18b02c5176e0c585cc8bb31adc35545cd84aa05da2cfc18b0db9167620182c681c3100c07040f18dea05e46c380f10185150630085408b3708cc05843ab8546082a102c205075516361aa89768aff1014193457b86aa100c294457988f203722b6c3550c0515961aa82f08aa7065c0678359024a26340144547832e120a29fc42d068114ee21687e1033514e6202852d86a614a619386d90a09149e1a98d2b1a32179c0b0870f0a7a148a282c42d067d107e239841e89fb13dc280845489e7017c03184c11b2113c626b876289df017c33a806489d70a5428544e982a2055402f44d38c2615da267c6310d11132e2eb85d2899305942a386010d09130e6a283e2895f0d5449d44a991b618aa253c6e3067d128e17685a285bf0b7c123449d9322250405c88c88937126c4a180b71199126e05e80bb116d108e1f7842307e5125e175814288b7116c5e3822f17a903ee0b180fb08b62f52211c4b1084512360b1846f91c61a1a235c2ed0781117625a830888b708c411b8bbe881f19cc2bb43c99a320492070c23107c603843798d2b1a32059429f8328878f0a6428543bf86aa0c9a1dec42b04e10eae3448162871706240bb43678b5a15d2191c25d02ee1c7c31542f58c7a1caa178c76f064d0b766bb83e285af361c060405d84620172169c4d1064d0b1e11882bb82ae0c64697833b06f2184c34585770a7e059215bc1bf06750ace0c5835312750ac612585a68537092c143c5ad0b4d0a0e1aa8189127509fe24b804a84f3056c47f4271863a1942040c14b010108e60ad861e8417055c694420782b62192102c1570c4506fe18d885e81d311c407441bd837e0c2c0de41d786da2102018c1530061070e1718984837711f44b4419f85de21220a2c31b0c5904d6240861082630a6c3db40df8536037a097c4bf110104ae26182708253100c38d842b0d1d04961ac832682470b1c089c4bb06f503ee0b18231045e2f1a077c49d09ee126a076c407101503ae219833e81d30a1c2da40e78b8a04bc0cf40e1846218941f140d98bd215da06ac44907e5034e2f68598814b128c2e6848c813716e429740998b7214c204bc2290b0d020e1ae8552809705440a7810100962aea040c28708e2365a025c09902a2012c04180f502aa053c077887b0b9e23e41e4820b0c16054c4558097060e1444283809b067a23f425182b3022602041698b470a7223bc052846b08de23cc1c588ec814b053c0a98151115614340a285c702fa1dec13c82870be623a447d858b0e21026e04c81510096020c07a8155029e03bc43d85cf11f20f24105860b02a622ac04b81450ad203ac47e84a3056617743bb86ef08d6119423888f311ea23ec2be80d911ce020413f84f28133012c0a8814f09fe0bfc26483c10101020e025814f02a2020c47580ed0fbe1e1468940838a0e0c1c1bd815502a2012c074887f0b9e245c1e4820b029e044c04086050106132c17a8097028a0eac2518b47169a156c5a18099077e0a1c238817d0dde176c3b285b6813305540a8887f0b1a28e400e801b122614b4480408382a2053c16e840e8097012c28883110106158c4e4408382a6012c46a80991396026c0a8891502aa227c0a7894b028a0c1c283808306f624ba041c20b08e20a1c15e8083025604a409282f701f6229411c4083857a12bc1e4820b08e20a1c0be84f5024e048c27481bb0212020a04cc09b0096054c46a8151122a055444f814f1296025c286830d028a0c1c283813101320a0c13c827f12e2267c4ca80d30aca272404083c909a6029419e83c50c2224bc2c589bb095e11bc49040a582a623540a88915029e252c0a285690afa15ec4e2892f095211ac2f1409b812e282204cc04b026a04c404d815311aa054448a8155113e053c4a580970a1a0c340a283070a0e0c4417b86c3011603ec45280e71b6a0aec4dd80d512e2006c07089c5014a0cf4285892f0a2e149c25781c3033e27240ae83c90a7602644bf804303cd035602581350262026c0aa889f012e034c06a83c9139104d60a7894b02a20b7416b80810aca267a098c151009624540a7894b060e141c15b82bd132a116c49740d582a623540a8891502aa227c0a7894b0a1a051417b86c3114a36d407389bb0c2202944e284a908d602a40be812501a9039e45280fb08de) (ReplayFast.packedGroup 6 0xe4c1558061053a0e6a030cb0105561f6432e867b15d60c6437f8adb001e29ac0308b2d149e00241c3890102a6055443b814f117a003c27f851100de0ec446c439b829e054407e42ab89fe0c1c28382ff05560e6a33dc04d154d18ce345833a8be71ed434045cf87020cc2274c03f11cd129e18c8495864e0ece36a851487371264025438d8312058a030c15502a20182026c04d15d50ae62028270844308843c78ae084d725ac448801d118108860c481911595085631185f2809f341c445404d802a2c44186822100da00540268007002618cc43e865d0636053c17f8153009e1094065824b04d6228c1fa862300061a5436b832715aa2c143868a1c809f088400a804d000e18cc43e865d009d0326311867a809b001c43e822100da00540a781530026003406480cb084a11341f485110a1a0ddc32e84ff061a0c1c283831105fe07e41d985cf0a6614bc0dc83c504461304274839b042a0ae41c687bf009a1252064c01300da088428684ff061a0bfc064826b084616e41e085a0892b0d54533446f845e11ba110c06d092a0d3400a84ff029e05442838153001a129c3bd841910fa0fa4065824b11e2126430180fd0dbe0a7468f8907044121f6025830705fe0aac3ecc14f02a203fa3bdc06d07e21dec43e83348ef7053c0a880fd0ef5013e18d804e8ef713fc2838498894f01b424a834d063605540a7815114b2129c20c832b14f21dec35886230cba018407f87d88ef708cc036814f02a619dc112824b053a23ec06544a7863601b4186814f05fe054c451877b00061b8c19f8425094e032a3bdc65d07e112560a7830705fe054c444889701961dec24a8332912f2224009806d09fe0c3428382ff04d611344be489388320cca444c14f02a203f4441c33110fb07240aa81510a22141c02f8396895f100c257487b831205d2036c6b700d91efe50783a31465129e009826a85b70d8c199427f80061bea036c4ff04fd014601080b0809f000c253404d82aa053c026809105b501360aa814f00da01340278051111201e4449404f82aa053c0a8887d00f221ea026c14f02a2013c037804d11c901b63df804d00d91efe0aa8151112e014444142b9861a0c1c18882ff1416292c1aa8a46842b08540aa8151147629d43df82b8917722ec05e88d6920f2bac54582331669240651380cf151518ce480863315f5240e0d381808f7316bc3dc49018c662c141ab8a1c91ff188447748f196220e8c59848758042007c43a406d829e0544484806d11e123f630180030dc523ee1f4804a8d6f13fc0a781510a0e124c07f416982d21ada47cc16912a1239e0b488e6877b05a41de477f82d21dfa15bc169056d0f260b483c88d0705a434148f782d2344237bc1690ded076e0b481da81db05a4076470582d21c1247ac1691a25202e0b4880a901f05a440748b182d222c23aec1690eb91a060b486808c3305a430c461582d2185230ec1690c3923ce0b48d5e867705a419d48ef82d234ba39ec1690e791c760b4871c8a2b05a428a488b82d235ba001c16900050e360b4838c8f1f065c0c88ac0842b05540a782148c4705a431146338f1e28b41aa8b18842b24fc10a889900f2222a10ac155029e08522dac6330b6923b610981c0805b0a5c016447f88fe0372475c4b908410f760b6816f03420f722abc3570a4a259419f43138746155a111c31304460b7c1bd476788f211fc1f744c182ce161a104c2090ecd01661eb805909820e5a474c1e1039906b60ee81ad02d51ade4a886b685bf105c1f8428985120b7a473c31d0c45127624d849c91c712c426c831691ab326c6488387174d23260d088c884fb0ab413e48cd897a3642464c1dd02d509f613e81368ec31d841f748b999fe1aac68380ea890312041e148b789620fa420f48b3896211cc26a83168fbf09dc0ce476186660cd412083f082b3056401d87de8c9f07bc327474386aa062402b46f78636188a32ac3d90ec1063e0ac8654831b063c0c68d80847305bc37b816a82b700445f3414982b61d0a07bc70d09a2049207ac3d90e4d03ce2028c0081e310b412a80f501e203dc079814881eb0954216815b1abe08e407a86fe8cfb056c33e48af836a05b2158c42505611cce00b8cd88aab155439948a7801e2f3a452c0cd0195228636f86e31a3e1d6e3148722898710ac26147339a0e3414301875b02e903d633380f5018503c621680f1028d130e26183e30dea1bec68286450eca1cca44fc3530316015a44ac34d0b5a14d2390c2550e411d96114821f0ec9130e21584c31a61223e216827182d209c22b1c3d50ac522162d185a709be11aa440c5350ac7086c2b1487f88560f8a432c2290165174e2dc8580812f347c30d8225012e174a2e8c5ed0ba1217e01d8ba89093086405143af89be0eba418cd5b07c51d6e0c1875a8def08a40c186f68fcb0964217865e8aab15642aa47e19aae19da3efcd0d1a851ede06780c08ccb199467f479b8306120a3c9c03f17b51bfe0ad86fe8f0b060c08d427f85fe141c18382ab04fd1e0e0c185f08f03021c2d9464789be0f02237c46f0be10a9632382a48d0f08a42c243fd8d0e168216ec6bb085e0b721fbc3fd07ee05f2336c5ad0cd91dfe697862101a51dee155804a87930c641e4873c8b0b16e42c2477983c205ba3bbc5b90b411dd62dc816f0247161409185828edf))) (q (ReplayFast.packedGroup 6 0x178a197c2e907e50c061aa891c84c315d4166821584f616d2050c38f065d016e02d80a0837f133419c8461086d030e1eb809e80f311d422a4077835216fc29882610caa259a03ac31b00ea0c0406189530cce01dc4794075863606fc371834100f201d410a41bf8c5206fc0398d0091f716bc47f85948927104c21e83ea815702ac0604203816e12740cb818b09250116022820312dd23c61c8832e8c7b08bc31e85f0918f00ec47948998c6617c2143c425050d158e20382708a5f14d42b1852e910306444464875910214ba135c26b10ea226400d88c691cb1d1412b81830b2a16b429b42e98b721ddc2d382e91309238e11888d888f711ec11048df87960eb43b044dd896605fc24c4395872a0e5c6c684b90d950eb626e83ac91bb16e404c853507b20dda46cc19702c5235e18d88fc8dd30c6c37440f1863603c2462c31b11dd06360c4818c856f0c6c15b48c38b72160416285849183169c26f85a287b708841f9403587b600d4424467b86ae064433d869c917f10b40ed427f863a09fa04dc3310eb2026c2dc84fb110122ae43b81e289fb341c455833e88ef16ac2d184fd10ee138423b806c917b09545cd48ab9a0a361c060802102ed22460ea86c08e830e8c67840818c120202381c44100d903a612a825701d102263a08ca9011231b230bc6170e051d063a0822f046230523a0c74117f1211e18e88e7108d0f7618e8ce2874f0e9c44883dc8efb12cc26a806c8bbf1df42ef80bd017622aa45cc87d1702062c5b846578ba6195c04d48b588920d2a207c40f04491b8637086468e5b1f64393c49100d9139e1ea8726852700e4149872c88fb11f427348b38256160a179c433019e0d5c17980ea915b0d8c297847d05b50afe15f83748b9f0d342e74897863623d2175c2eb12f522460c481971805222600b801504dd220e1cd8be890fb2da463a819118d10e9e5b083a716b515ce118873d0bd215ca43cc47507a611142e984bf00d921de27d850908a921062408841078506e62dc809b0a6a086c0dc4831863a1cf2407c1ef101d14ee1d1853a8ef70c743bd482d88320fc2323c31b0a290b8e2d385a305c6191a3ecc3f307e21f3e22187bf882a01b23c7c33506660f4c1cb47718166041c3e781028eb30ccc04d83d502a91ba628a83a30dd11b1e1ea802a8cff10bc41886c68cc712e40364281869a0092104c6370cc5021628f846d0502082404246438c861d6218bc353062d15be12c88b884c3068c13081808847097418042bf8ade0d0203ec03b012201f430c41338892108a04ac0950cfe04ca0e2c2bf0389052e266846502960eec19c84378b8e1be421b476189ba00aa39ac36308920d2c16d80a907e51b6e2dc85850976160a13fc27f07c5192e67f864b0dd51afe477861b09951ade0b7816b0452060c37586a509051a061c3898685df0bbc0ba42198432027233dc77100510b8607f82e10205197612b87b88cb315d4302c5e90e7917ce27f8c4b0896335a27fc449089a30fa177c071004d04fe177813e805f0f6c01780a2876b11d41a184fe85db07bc2f68809105a0bb41da45b789ae0ec22b3c2570be90b4610d82d089cf0db41994281850216da168c52b0acd04ce168813285c30b840a1413f89ce04fa289c3d300d902de28980b7118a02f446140b7816e02e44b64513926e22d405d89348a2311141f9450d89ca2622283c41100d913fe1e6837c89e30c6c027871a8963097421980c089272dbc5ba823116cd10766248c31046230d21eecbf703222ff21d3c18b16b90e6e12a825717e10c5e02786028623121c081430d984208bc6594307860e08bc32c4307981608c461540a989ae12c4208817900da02a435f43019a0235b406142ff89ce0bbc1e040ab8d561bd405540838ab6020c44542d986d20cc2155c3ef09e20fca144c419048109b6198838f0055091e0ba8d630681012e02583dc8483012c3b042218096238a0f1c04b11650716025828882f3012c1d34155809610720a9c04b03c505460258240829f012c0e2402b809600aa088c04b022102a60258512814f012c6ce406d80960c5a030c04b048d017e30282d9011501361d9832880970184155815502a2017c0a7804d0a2213fc28686db090e012c18d8aeb0c461ac407e829d03c22a2c3d48ac680c301842888507072d018603682ab009a01840a781510fb203f4243829d00960c6c31186b115d608943848906809b0aac0a781510cba03fa025c04b16220aac030800b084a0134186814f02a20c1c17f80170d6e03f413486fd0486029c1b18882814f0c3418881c1060205b4110404b96220aac025867b009a0c3417f815300161f6432e80a712022bac3e08449166e09b412c85f2814f19ec030804b05561f6432e839b053a188c3588aeb0e6a089459b890708921bf2025c04d0a1a13fc02584550022029c27f8507092629ac0aa815310f2053c45f84ff0a2201bc1d888dc814f013427f850d0096115400589010cf5012e27f85070926012c14e867b009a0c340a7815105fe054c46f895d124e02dc4d7826902f2033c05380a900121a020bcca8f02f22a123bec8ad12190c06180877d0cf508861108a2d142a062c50b43018cf6053c0a983008efb1df405e80bb1af51df633d814f02a6231405b89368cd30754334477b809e14fa340ca2b0efa286a030c5110a0e) (q (ReplayFast.packedGroup 6 0x3fc3e7801700161fd438184510a6a156410e85ad063a339466e8c97170e338c620825d1202165c05080330ea217242a040ff866612e4239806d09c21d840f1831d0636333466c8cd11126111c071830919aa30fc00285d717b221443f4806f02421eac62c805901fd05162ad8cde81a330740ea8b9c818311cc3df40a18f42007441b40338f5a20fa018c06f084500b60508031005a1054120402d81a20c6c01880330182004461f8b85005a0a2418d8cd1124a336209ac4ff1891038e18d835b187d0346006803281830014019402d806211e414b80c1026a038c068800b005a111c4784135852e11e40718031005a113418d80c1028a2ebc09a8240828b112c01640c1819a00c418c8425028a332c2258449186e3324662890b01a6190c06040338066028618c8031028a1124664844b186e060c050420986360e92050c319199610940a283190b3100ce1da800b076a00c421d82090f9e0d7c225802d0832105418480a10066086426484b50a261e7c3ec84ff019e1abc0f9846f0f8a16bc67e85d719e91abe1af86ae8fb31f1c00e883c8f3f0d7c2ec86af8d5e0f5419845d997262e2c2eb8b9103e6247c5c445138f561e1c27f80cf1726175c5c544ff988a175c62644c997c62e3c5dc84a101221e1a104c031076a110c225843b014200cc0c184250d8a0864199834d06c60d7c036829509020cd425f802d04122e3c5dc8c21094213fc3c34209899212d410485131711082627f8ba1177608245d4451397222d8c5bc8259095113fe0488be517962f4c104c2590411132648b879e896b30746128b9d16be2f042eb8388852b0a5425a882c894331245c780cf184111be6778ce70bae33aa227c7c710da1eac41e8867003a14645c443b580620ed4120443f8636334466c85d50bae0a5466a43b5863600cc5d78bd919a2336405080310832105466a83090bae04d45c28219071302443d541358636334466c8031083233542eb8415061204d4175c31b19aa335c1b88481121104d618d8cd119b200c420c8cd50bae304425d8331036a0e0463b81d5046e1322050c03106361124222844d087a13fc66c8cd117b2028420c841506b6335403683090bae0dac19888df07ae21443d5806f00e20bac3f440a1848200c2019c03106320c6c0198449088a113421e84ff19b232f46688bd9087e33542eb80d106b624a4281830910ae02841b483b5006a04d442887ab122a01c4175c2eb10290d6e18d8b8519a2336466a85d7063232f420a847f0612248460840d1863600c42248cd119b2111421e8319197a10fc66a85d709fe11340218019089e0fa420a806d0612304401683b7071e0dac43087c7108620f406884a106b617641c4444f86360c6465e891b121e0cca21fc4190e12246c2898332806700c418d844f10c600cc3ec800b18ee11bc223843f11e30a2447889289213247c66748f1871e0dac2af84ba88df0c6c66b8183187e0c6c6088ca704b211ba3ecc44f0fb2218a019c44f10c600cc3ecc00b028900ce2278863036a00c40198333066211cc20c83e9071e1f6425d486380620c6418d8b8516fe10ec221892b11e1113e018844f124e10ec221890910c623c6478892f80da24b61c7833091e310544784863889e0c64665803110c6249a484c031089e249c2258183063210941a6892b1992242461b492b888610ec1af8929923601b2493c01900620c6418d8cd9197a334466b8ccf125211d41be8503071e1c240f98cd50612249a494c31b063232f4018828909770c6c6678cd719a20c6465e8cd903e633542eb85af10da0c2425d84bf0659249e2eb891f8b5e21b2227c03103060c6418d844f19b232f46688cd71236247c1368333088e30440168419187e033c1848cd50bae1f1a48fc319063632f40eb8425069a0da40368447123e30fa492c30919aa30442eb8921819e1f1a48fc31b194e09641048c109237105433749099216303c104c7b70412120a227c0310886113c48447578eae18fc3db49098632332c0188863889630dc6648183084a166666285ed0b3220e600b8c908f5b00743d6444f86c609b21d7c31d19c633741d78ce4806300c4220844f005a0c7460c8b871882033c671831b199a005c64b825d04de1ed2227c31d063600546664441863a0c6c0058ccc875f337c1d7855b0bda21aa018c31b063a3334229844f088200c2394c4bf0b0216b429287290c62120c60c40318632178c18e8c41063633340058347002200c40158331170e0f5c1c7890918311fc628185090842244a28fc51f10c620ec28e87fe8a3f147c3f885190ff9147e28f851b1071246609087dc922b245403789178f4e15ac3d549158fce15ac3f4491386be0cca381c44f0e0524461b18874921f0dac036490d863631646088baf023204243e546658f6e08bc332490b863209646524909920e2422135cb53176e2e5c5d381ef04d524260678786920f0c745d88b8701222f6a254c4a90ced240606086430b2d22e613886a509e1036620680d90e79226e32383a3113521f63db8d5b0d9d1c7e45c887d1202065c649437f89f213541bf834a8b33097439f871f0b3124060c4887c834306840d1806091ff08f403043678b420d9c39e48eb866623ac19848fd8a0a1a940cd45e3863a32fa2dac03f112d15d62f680828aaf2364096869c88ab065c2ab443784ba) (ReplayFast.packedGroup 6 0x7e016801e8217016400e803108f20fbc208872d00b20f2c1a54109996e175c657406f88f20f4c19583610e4e0fb200fc56900b200c42248033003e0f4c1ea87f503e6147c237401f8ad20164018844900de00cc28183d307aa0f5c3628309107a1fd43d5801f0bb100ce01880a106c600ca037c059089610ec224803109720cac3e7830907aa0f5c3fa800b03e611fc22740598636329c18d806f005a00c402c882d19aa042418d8229046205b463b410986363364018801d00b220b466a8cd10bae304405183f507e1028e2bb840f0e960a7431d809f8db2040a037c3f300b30c6c653831b006201641448cd480b300c404f83ef0ad201bc18d801d19b212441ad8249162600c418e83f50656137c608838f0466334422e8baf00b2175c3a5883d10ba214431d859b016602ec086814a80df01bc018809f82a20fa4199406f863600c437e8cd5182219dc11986a90bd20fbc02cc31b19b20fd40378576803b0c6c00e809f00623044264831b003a027c01880590656329c62c8cd9054608cc11286ad0eda028c24383ea81470c6c2658cd080b3027c18d801d18b200c437e8cd51822016465383ed07ea3364119831b0546103c037c5d719a10166018809f0dfa028c00e810909b60c6c66c835b0492335462c8bd916262c3c18e8c1119a211742eb883d10ba21443f483bb00de04840df87ab021601643ea41098966137c6c540a3803a0c6c018838f175e0f5c1e584fb0a0631641ad8bd91822046408487d10f1201bc038890d02821f3204fc35b063600745ec80310146334466c809f0066140c27d83d7093220b41848cd5086a175c5c287ab10a201bc003813d0fd1027e18d801d19b2334462c835b17b200c41e9847502a202841b88b85105a33542eb8127072212fc5d7809f0711049e18d8cd919a233542eb806d0612138422387e9024230fa00ec031003a049c1e983630141049e1ad8031002a007409e8449005a00cc28183d50fea224c0f983090a3e2f7462e8c4308de0862051c03106b60f2c1d68032803b0d6c17683cb003a16dc06a401d80620bb41e5835b002a00741b1800b002e1bf423c85b70a1a0ccc0eb80a708fe222410483c505f60c2c181829903f2028c19088cd0a66139c279826b024e2f045e68bcb0212177a104c9110061049e1048c651846049c5dd401d85da0f2c1ad8015003a0ec427c800b01b90076176835b002a00745e5898906b62f945ee803109f2139426b83af07862f8c2d7847c803b002c00e4291989602f4148401d85da0d1400e41e59712033c60d40bd9896310c2d78c48803b0bb41e5835b0062005437e80170762143427c84e3078609bc00e87c90f6a1ebc3e08593017a312a00ec0310dfa12840f2835b1896310c6198b63032216bc41d87ff003a21243d342ed85da0d2a0f2c1e51722033c61141e586461f8c13781e48647048405c8b6518a6317441a802106450bb6018832b07dd0826137820905da09743ee882301721ed2176cc8f18a6096448c420984de30d46268c471866095c17641e5817602e43ee40c599d22e346588cf70cba3272018c03107960d6c0f28392806300c418c831d197e031423c8392818f125c0a182e71011031618c8031063632f401cc3d3069500c618c831d197e0c6c65e844b186e1124664802d084a0d6c5eb8c0f04120f2c1e983d7002e324401880c7018a00e45bf80cf07ce1e1a018c25d103e1e54038803084130c6418e8cbf063632f421d835b17ae0e4c3be849f09720d241a38319063632f418e8cbf089233242258c37194a09646658aff1606005c648826f103a207c410882505da0eec23384c704110d2618c831b069232f226fc4b90a0d11ce18e831b08e511f642d87c501721f9a1adc31d06360d6c239c01119990d6e239800d00220d6c18d8ca70832335460883f5187e0c6c23e8255001e325223ec2330636192c23e44c98dfa33521adc35b07dd12ee6758b8f19e6327c2918cf688f312cc25c83ec86b7003418d835b002230fa1adc01106b510fe28f843e86b711cc1ad847906b6140c1c7878e896b033c3d8447988e611e4019447d800a2e121adc419000a0d6a23cc15107e111ce18c84518636004465e4435863633640168cd119aa0c242eb8434887f11bc22744358f5620f400fc01f1001108e2a7854d10d50f9e3d7806f0f790ed618e831b099a10d2162c88103223592097c12f06f60b140b7412782120c743e587d70fa61f5409383e6875f10641f543a584660df612a864a852f1e943cc85190f4d0a5623e8910852321bc42d8593105108760b782910e21086609087e8814300cc23a80a106fa0c7418d8ccd04321114359806c84330c6c1958151063a333421f882d105e0baa050c033065611d401686c50142110c224844b00da12fc14a88410af2086410e8b8908de310c4908c1a843b08742ec8191002e32841378c33191e16bc12c8828843b2e3c0c88017193d08663fc88010ffe1ec42b584a0814300cc19586c5069a00b418e80a1002a1c0c25f8b8719b6339466e8c4103c6200439485d719c1078e0c880ff802e325a050c31d19b6143c1d74033805a0c741998473097201b401980a10f9e005c381845119b6325c6718c4104ba143c28f8769104e207428e87ee81430c7418d8ccd1126111425d4033866612e4239806d09be078c1c0802d084a))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc19887470bfa10541848843039e1a6c038816b0a56333a01cc02d063600d4031841919aa304400e81650ca6073c0328bae806f00d4144831b005a3044016831b006e334466c8cd50bae329c01a823300720a8c62c806307ea0fa40514063803a0cd201cc02d06363354653823319a233642eb801d0d6a103a01bc037006a1bf41f983ef0822088401c80598b42189c2d54039805a0c6c01a83f3006e0fbc208841500da124462c8cd90442007437e801f0abe16ac125803904ce32542058ca68073038c01a4037806a0fbc01b801d05b100de1fa83b7006a1bf4016831b199e01641e6836b170a00dc01c81bb02da31dc04481970fd900e6016831b003a00d460886fd19aa162c5898b0f003e00e464a8191061e1fcc3ff87fb0fee1a5434685b1099a0ed431d8d2b0df2234c2e38c77095a21940b640378636333c2848c1119aa007c1e38039192a0c3c01b869280730c6c65385a70466092c133864b187d00de68f8ca70dde169a016c0ff006a00b42248735003a0cd419880c300c500b600e8035007200b407f87cf066900b6053802d06be0d2a016c01d006a00e437e870b0786005c016810f002a037428780a1006e05ac0b68997041a090c17d801103f100de00e8035005a043c00a803901ba1c2c37e83c3014e005c2878245006d028600f87eb102620443d980bd0a36079201bc1210a3e0d3413780a1006e02dc0cf80a910b21f0c05d8826815302a42a4884d0a361fda054c1111005029e01a80a7082a0fbc053801d006a10541a1832c814f007401a8039005a043c00a80dd0152029c2218343061201b41e883cf0fea0f0c21f40a7803a00d4054803902f203fc03680a709ca005c00e803500721c2c1e1802d021e005406e801f04de0a4405b816d132e0c1412182fb03f220343d980b90fb502de05b824502420e9c101849d190608cc63740ff803a0d7c1984037883a02f440c402d806a007401c802d0e161bf41e38331066a0d7c0318017021e00541a6801f006e31146238c331886148c5b140638b4211ec1f94037803a0cc41a6802d0e16043c01a86fd002e0cd420a8015006e060c184801f097609bc050810b00c621743e380bb1055018e00f81750d26347c34685e708de042436e82550cee307201ac473022603fc168803500c503fe00e83190662178a031c31d003a0c6c66683190bc61c2c66d810f08e60434483806301fd043618e801d0636333418c85e30e16337c08687a482270c742208b870632178c18d8ccd003a1c2c18e8cdf02260c6c666801f19b615840f182110fd5044e18c85e3063a0c6c66687f519b6043408c4063803e007418e8063039e07844548c7a8223146c43740c58582044a054c4190dfa04441964071803a210c29e886680df0a8c1124033845e304200fc06f06363344037831b015200cc00e870919aa0cd420a833100e2007c66c83090bae219c2a6854b10a221cc1e68752815301bc18e831b199901be019801d066200cc062835f00de0fbc1f9801d0066031401c8071003e02a4110842310aa152c42541219932306c63e8b891886062425a40c580660074087803300e203143fa801f063a043466d8b870233078c3fe410d863a336c2ad8cdc818b005c00f831d00220314019801d005a043c38581bd06620d3400f801103d2201419a8015030601c437e8415067a042c0f78be317ba2f7c2c48be682172dcc6198c991936300436e82f50905031664b81ef17b501c6019801d066200cc038836312b101c600e8033066a01c418d8c95018a157c4ac40c58636007c0f78bd900660c746668419001a038a038c01d00660cd400b831b1822003c004801317b2019c5c2828d187e11fc06787bd00e21e1a019c319003e00cc64881ef08a22f5a019c3190636005c65e401f8632007c662403189f60dfa00fc01f0636334a00fc01f00b20d941af834d003a00e4018806f0dfa030c19a801507e6005c11085a119d233dc67c8b8d193a00cc62340c38dfa0d7c01c84810a160a3c19a83db0b5502860628cf880df007422180c10669016600e8330807310441b0832c806709743dc4031803a1c2a00fc31d19bd007618e831b06b600746668bdb002e325c00f81ef19bd007e18e801d19be0c7418d801d199a007c018803305b612e401c8d7306b60ec427c84e300b20f743bb842080b300cc018831d06360074666801f1ae600546208017192e0e7435d869109da0dd4672401f863a007418d8ccd0016007418e8cdb003e01640378cdd014206f464b835b17b6337c0f7855b1022083c4d081c081430c7400e831b002e3332037c01d063a33745c3831b199a078c0a287fc80b300e4287401f863a00745c38cdb06b6030c483801f00b2086c397401f863a0c6c00e801f1999016600e8059063a0c6c6668017003a0c7466d834d170e0d6c4838bdb192e0b1466f405986b6030c00e89070f4a0c7466d831b199a00c400b8799052e14743c681bd05320ccc0e081bb042605ba01cc033063a0c6c00e8ccd079600e2019c31d06360074666803106b600b4019838f07aa0f5c3fa800b19b62e1c483801f83c61e3200ec031003a016400f83d306c60284037401f803e0164018835b021600b42248033071e0f541eb87f5001604645f18bb903e6043208cc419122504366758b8f01220a5a00fc059003a00c400f806f0215) (q (ReplayFast.packedGroup 6 0x169c2d580df027e22ea047cb6518ae316c02780eb011a042c6168c55017202f40d3808f18c6043c07e8bf48217228c13383f3005a16aa046cc53011a30b40008c55018f1d2405c408d96ca02340008c5501d6316c5fa804f0dfa318c11988a307ea0fcc0168366811b2fd4629810b185a315c62a80bd18b6031c046410b98ae000462d80eb11460fd405e810998b20d5424a40eb81d6078c63280bd18b20424616843318aa09640a080ea8213001c07540f784ae186431180c91a0a1ac43b28d3081d7315463280b9017a31645b280eb18a6004c616825908662fd417987b718ba361c0d386ab0dcd03ae05c8b6518aa319405e8c5904ae03ac616843309fa1aac39086950c7e042a075c00118aa319412b80b901d6013c62d86fd18c62fd4119867701921aac6828745001a060c5e6816d132e00ec12189a1174503ae6328c5701ee2d9405e8c5906aa31540098c2d04b203aa07bcc5716ca319462a804f18b6314c12b81f918ba1af407b40eb8866042407541f998aa3194629825718ae2d9405e8c5903f2318c5fa87e10b1907e662d8c5518ca314c5b280bd18b2315c1aa804f07de0fd40fc818305a61d120fcc04f18b60fbc20980b9017a07e429a837707b214c20fcc57d02d905d600083b30b1902e605c81e318b6013c05e8c5918a2315405c83ef07ea05d462e8bf5045e079462b86fd18c618440f9c0071859079615981e38012314a0bac04f18b605d41f783f518aa31441978c630462043414d8144817305d45b28c5518b6314402780bd18b20fbc1fa8bf5045e02e462b86fd082209140df8c53002630b406e864b0496126c09f85aa837f00040c4889881730efc14186d718a6190400980b882eb06ec0048c5118aa31940df8c5702ea318c05e8c5916ca07940f18c2c83cb08c412c84330d9a15bc24686ab00420b5a0f1c013037506fe0dd8009037d070600086f0837f31445b280bd18b20d540278c5b0d7a00ba0ddcc6518a2314c62a825717ea067e117812c8213042436f417988aa19b42ab411d846204b2087cc55034e004c0b68997185a09646328077048503fe0d389030b7214d432a809880af22645fa404f809e109405e8c59001e31843748bcc809f109462d8c53009e317407f8c5500ae318c08e810f18c9015e02b8c5702eb0a2462d405798aa03fc0278c5d017a3164629842506a61a7c44f80570dbe31440c18d1f0dcd03fe07f8c5282a3033c33d410d8002043207fcc5b02a23152027cc53009e318c62a8c5b01fe043e226810e81ff316c62a8151084a03fc632415184ae0954632844d1859052e6838d05067e1eec0bb414580021962096c00104f10486335812d0719013e62d804f18ca048462b8419066a21e41994121809e319405e842518b610f462a844d185a09540908c59028301d40028bcc82430c7c62c8b6511ba0d540c18056809f04846288c5b084a013c1448c56827b033c258404f98aa02f462c800104ae013c5b2868f115d013e000804f0cd5048662d842502423194226843d088a30b462a8255027a315c20c86cb17ea17dc5b2413d8b72316c05e8c590e862d9409e841717ea01b42fa83730f3904f6000868f0b09049e2b38c548243000405e8c59084a315412b833b11de222c31486211a0e05dc2cb833f03062252087c10f185904762548bf4823300043a44113802a30b2088c12509a20c3a084c667021502f605e8c5481ff000408440bd817a03fa07ec23301f9043e0008255021902f600080bd18a200543a48c2c821b1bc45fa410b8f6e2fd2084cc670efe318207fc01718a503f6206864a817b002c5b28015185a005c05e40e380021452046c31f04aa1c3462e80cf003231640bb8d0106aa060c04686b10cee318c0478c6501d62414258408f91ba140427c84990925023600081e906aa033c6b586310c7e188c2b68025017e01cc1ce808f023e02345e640c78c52030e000833a817b2fd4629818901860e2c3468d2b0179030e12a8c54817b17c462a40b98dd630b205bc3590a4502a600088ee814f0dbc48740a38796198a050cbdd19d20e8c667407184ae0954625406589b216aa031c0010591014e08e810480730e6c3878882806b1824118822d0f0100be0008870803f0d5c380830e803b000447a401b80021d742e788b080030c6400d8ca50002073c18c831b003632f400f80171922007468086930472347c6398cff045e303a000c3190636006c65e88390632006c18d8cbd0002005461b4001803a0004017831900362dfc05a8035181e033c3da80378ece0372017c3190636006c0058cbc800302d400f83190036007468086931a3e1a3469586950c7205c418d8cbd006a32941378cff044e08a414e802f18ae004406a8bd70922002c0638b7f01fa1b040838c7300021de45d6400180020244029402f8632006c00e801f1a021a4c68f8ca5044e0a8c665402d89b21d8a00ec3190636006c65e8015186e0954652401b805a0c6c668801d005a0c6c00d8cd8803b00b418d803500c6106466a8c110466329a00dc03500c6105420c8309003e00b418d8cd50bae205460883f5006e00742bb881b0e961d3431d868b016202cc083803918ee0cc41758b8501c601944038167041a200400d800d005e1eaa032c01d005a0c6c03183f5006a106466a85d70aee1d343458c110e9618ec05981070072) (ReplayFast.packedGroup 6 0x40014151800217820a0c0010c9104fe00084aa81ff000469f40e9889a0cba070c35d0aa9037e23880e881a70fd412040bd8fea352c4568706812b000431140578002082a027c18b01f9012e118838c806b00d404a800916ca013c05e8c590096318c02b824b04ce30b4216887d17e9015e00080bd18b200d402b809500122d940698183034e31741ab80de809702f462c803500ae02540048b65009e19e4070826704c630b407f81a70342317411e835702de012c32883f5098103fe00080e118aa092c02b868f02d903860008095017a316401a805700122d9407f8c5d06ae034c0c180df8e7a14542f38d6b0a4a0a1c34e40d3806a015c0b581c70301025663280bd18b2013c0418c57017a316401a800916ca0d540278095002614a461640b9885e01ca02bc001009e14546b588ef1a9a015c01a801718b202e447e8c2c8173004c01a40798452037c0cd402b8b4e2304009887700f200aa041c42b117101ce3ab80d280af314401a8c5700ae317c0418c6300e602f462c804f085a038462a40838002315c62f813f017a31640418c5d0a4e1cf2041c13f006a020c05c413f806a013c0c18013185a02f462c80b9117e317205cc035002630b402785b90a6a0d3405c852881d719cc323408383562d941aa8001067600bc34583f50d0e058a02bcc6500ae2d94004803480af013c01a8057085e01ce0098c2c80af000428a8d6b006a19ac00b8c58806b013c5fa8c67006a318c20388310bd2317c2eb85770466315201ac00118a6013c01a807301d6020c02b8c5d18be0b240f480fd049620c42f38c610036156c0e785210b5a0b8c0e6405780ae06d409f40838002319c02b818302d6073c0b6822918a603ac0058c5918aa317c0a08c5d118a1c7413c8d1f0c0205cc0c68c610ab6020c2e5854281d7013c5b2815102f2317441886370cb603ac630418d80ae05b4114822518a903ae0008c5f17ea015c01a801b1162073c1ab86b701d505e6000804f16ca0544633851718be314c5fa8ab918c205040bc8c63080e175c47780fd059209c430981eb0aee15c411a8d9882f3314c0278073006a015c2dc87750136163c1b6836306d2315462c82390496169c460842502aa01b434c84bf0ba5054662981830322317463381418002317c02b803502d6073c0b68229027e318c302810e827f01cc02b813182d6026604c85b901ea14d2087c0010e0a175c1c0873880af000462a8c5318a2043c62e818b00ad043e0878c51006a314c02786cb00160fd462c8c550262318c118813f185a10b412a865e827f001c087413198aa314c087803500e60dc42af8c510b721d6429a88c117ea060c12585f4825310b40a841278b7206e429a82fb051623043c8410f98a231545fa8c53037e2d92039c073006a06ec0278c5318ca3154089800b18b101ce0278c6518a600d45b2810f18aa095c0898c5900e63174090c19101f9044e450811280e700d4629804f05b600541fa8011185a0b7433f8bcd085e01cc13f411389860446352871a821f314c5b28c6518a206240938bf4821b10bc12e87b71ada1cfa084c3a303de091a047c0010c66224201acc53009e315c01a808f02122fd462a800b18b20434631866103e504360058c59009e10140868c5d0a7207ca086c04f03b222bc0da85b90e2a0b0c04c8535042e0d3403085290d2e30b421282650b4d042662b8c51001631640848c63021a315412a81f2821b043462a4109809e31545fa822f080a04b40f2824b18ba16e42d384250d2e0f8c1a686f30a8e14d207bc5b905c5023e632804f18a6315c01a808f0016316462a80b9098503be00080f6811f31440478c5718ca314c62a8257009e31642158bf5045e101432f408f801600d662b8c5318aa00d40478c630002013c5b280ef18b20d541d9891c81df0424085408f806a013c62a808f18ae2d9462980ef18ba043c62c80950a5a30b40c88359024a0bc436885fb1a0a0bbc0068bcc821f2d9462b80ef18ba064407e810984aa044a077c001012a04242dc80ef0217000407e872504f103be12582550b4e114c6164035809e31545b28c5718a631440c4803518c608c425785ef01d7044c62c403598ae31446298b650312315404780eb037a03f45b28c5701d631741ac8189009e162c1ef8ab904aa094c1268c2d002a3164142803507ea05e41f080ef12e500d61ac81890506049408881f704e61b4421381fb0bfa00d429240eb96ca062407580fd80020c52075c5b9009e092c12a85a7185a10942298c5906aa04840fb822901bf0fd42c240c78002062418a40958172013a047cc5716ca013c6328c55012a318c2018077011e316204acc5316ca031c04a8c58818f013c21583550d2e02e62028bf4812b00042b48257009e2ae455e82790956222c1568d050e8a340404782cf080a0632047c04f04e200542178c2c811b0774030404d80020e1c026407786aa04a2027c04f03c6000462a8077018e30b203bc007009f000462d80eb18aa02e4027808d021630b40478bf500ee1bf463182330de2092c2d385ab136204c4275813f093901de0d3807702da265c1448242811f013c0758c5b011a042c6168b65017a316462b8355011e0a145fa80cf01be317462a8001019e0d5418b868303b6222c47a84ab077210c42fd8d870ce2009405f819900d6011c04a40df8496))) (q (ReplayFast.packedGroup 6 0x35664d80f3009902f6322875a805b0044016407384ba01ca020cc9d0bda328a018c40d009900b60168133005a2f4c00b8bd1023200c2016c01501aa30d406a8041002a02f40168c4a817b035400a8017017a30ca06ac041005a00c406a8cb502320d2206ac041005a00c4144835f01aa097408c8cb7196232cc1108cac81ab035400b8c8e81ab00b41af82590512005c6518c9d193e088464c4041827e0cec0ac813f024a010419b82350be60a5406c801501aa0fbc09a8c351892311424383f50152082c1068613043e15da14ac015189508d6092813f068a0b4a0acc32d027f0494018801702b208d465881ef027e32d422483ef195e0fd402680630f0a2ea211ac031024a0bec12a8295064505666528255052a0562092c017066601040188017191e0c1464e8ca104b20c7c09680b783c21a82020c337024a01042f98015186e310c1f7800b07ea0f245b14041808208d46528cad196232bc0f780b6846b00c408c8040816f02dc1a34125808204946588cad196e07bc11a8cae824b010405ec031017a0d1419d40bd84ba02f407180c301fe18a414e86bb1a8607a44748209176d02f609f8cb08083010400b8c911932328422480e30daa0fbc00583f5024a2dca020c0150082005c64e8c331932323c64f83171945010600b8c9d1866323c65185ed04b205e405481f9025a1d3c30d8425045216542d680bd0b0500c60188041179e0c6c39a800b051200545f28b5717c62f2c5e08237002e2f440c48436863700c400b8041005a2f945e78bdd17a2062c06186290e7e04ca018c36100820d6c020831b0512162c018431b86360d8463e8c81050a06440058b6a86c30c6c020802d06c20d7c676818b050a33e21b0c04106c200b41af43618636010400a828906c230d41a28c4686c304fc6588ce90c2233da1afc28900610d6e0168c8486370c6c00b8c6a86370c6c020802d0693005c650431b8692005400b8c8f063630ca108cca30422327a1a4c01719390d1e0058b788637096418d434584ae082a0fbc03f054607da1a1c22f00dd0cf611782a30657089468f80a88607078c061427d845e00fc151827e829309540cf40b585f631aa020c017008202d46408c6f174a2f3c635803b03de052418140b5802e09f419581330656005c05a433b802a311a199c01518650cb600a8c4c8657010400b832b17a20954063800b16ad0cae18f8323976e0c8601d801c863f030c00e8629007618bc5d34159998a2eb40ac8c908083005c0208c8118de0c765e78c6b05f60c0e00a8c308083005c020827d991e32c45e981ef04f90b4e00a8c3484fb323c005821716f104fe12e820a8083005c02080b5026700545e540b5802a002c6198c47059e2d8a020c043002e02d45e88a6d14d22f9c12a812d027e007407e82a3054201040c2827c816b005c18180b5063a04cc18f80c3193a18a4169431f88920fbc1fa800b018618a4317813318022dcc2a98c98863b002c18e8ca105f633e218ec259063632740638b8c8637082c0968319845e3002181ccc519222f5c17dc255041501661af892c805b1cd4016844905121cd400a80d507de1244208830300b20d7c45a83c107fa0bec285410b84ae042a187c1e10617095c11c429583c208e2103c16d11da05ba0e3c1c7030605b411482068267035439a813308920ba205ec5d507e6121c2e84031861e02f414a8d73079e0c2a016c02d00610c5e12c82218bda088218ac3d50729072e01d81ca852b142414a4279802e09e2097c4bf025d09ee1f488aa81bf09ec06f430f8e6a0a2405e844306c61b1c385430b817a2444372830b07890c1606c8132860701b424783ed097a0b8216fc48f05bd045e27b8117091e0b82055c6df1a0e199c05542f5819e008a179c00516c104f609e8c3485e30dc404d42ef80762eba176c03b17590bae0f4806285c70d343cb42dd8516058a16bc5e9033104ce22480d502660fbc28485b70ebd0b4e62385db19d10b462dc87770aba168a070c3a303de0382167c1ef042d0b2601f86c2858b0d5c16241cb81220d5c0c881cb035501d6216825500e90b160c881bc82b309540ac40cb823e032a10dc3a304350446088887e858306242b6835505dd099613283e4848f0624123888c85670a2c46942ad83de0dd2143c2870ad90aae21686e885370964096402b8b7200aa14cc23702a10a5e0cb821885233534054428f880a0492146c8e305171a2c06142879a0e05e2016c2890892035401683ee850b07bc031428389b20162016c02d0822016213fc0950c0d09e60058363024d09ce1fa88a284d7095406340979a9a1b2404b42659a9a066a131c22f19fd092668c81988063112406a82ab00620fba123c0950d2900c63b1800b0061036622482e901a9000600080d88487000418b4235800215d2113c001118d081600082048443000447d421b8002203a10cc0011131085e00086a2842700042b9421180020eaa106c0010d7d01f6000807c8417000447040c9800203220b4c00102d1082600088f8829300040a44207800219f2101c00110890566000815883f300043bf41f780021bfa0f9c00108d1079600088f683c7000410341db80021c120e3c0010ee506f600088b0837700043ae41b9800218620d5c0010c290686000861c83370004479419980021cf20c6c0010e3905e6000888a8007) (q (ReplayFast.packedGroup 6 0xe8c06e4021851205c401080dd998a0c7c5c640218dd202a40cc80e3084a183468f8d2b1ad60fbc30183f506d608bc05787a90be2059467f80b1059a0a7c100827700422dfc5148243033902861448ccb063e2e4a035c03700ee0cdc0508b8719be33941d180e3003a35ac035827d0c06336c65f834d0136004c09f40a181ba041c08b801d00d602841aa80e31ad609f42828013188d028605085b9026e33143748425085a169c1338c36826f030c322833705a600ac09b824b0746098c3bd8bec81430cdc050877b0026310a09bc02b06b6307a08bccf907461dec0098c4a820f13c407183551ad60a440418cc481bb2e341d1877b00262d8a035c0e31ad618c40cb8357004e01ac301407780ee041c5ab8be317ce03945e08a6914da06640e0801d00ae34ac166829f0be216940c9819505ee122c0ea8bde80ef00dc09b817d03ca007401d8077176e03746628cf10576307a06ec10719f608c46788013048a307c2eb828d188e045c0678ce90612075c06e88ce83cb00dc09b817d00ee00dc19b8067074608c40cc81791a56341c0b1860306820084212824507de232c009847e82fb08c40b88a29144a2e4c5c683a30332063402b812d1a5613b414e82a1053e05940b181cf040209dc5c581cd0dda067209bc07719ee2e3c01b83370746019c0bc8d0704fa180c663835719d6004c122830d0942075c06e88ca80ef00dc03b8bdb17c62f8409b8013179504de1188a6914da10b45f3883100ae04b43bd82711a560b3414f824f07420e7c1fc83ff02ca058c100817c80ef079401b821500ee32fc5c3831719bd01de0b88137198a01dc5c6413781c60e8c1188d6b0daa0a44301853f025620c402b812d1a560b3414f816502c6080413b825f04261ae457f8b03026d08566638b8f062e33da109c07716fe28a4512861f03390796165803703ca33745c38ce519be0a342eb889b19b6084c1a685ad04290796009803703ca33c41558c4483cb00dc0838013060205c40f2842d0dd233ec1778c1e83cb31340f28c4686032e341558b628597004c01b8ce1189210b43748cf684c30e8c67b407786aa08c42578301080615ec03b82cb032e1b5c36984270c8a184c2d482610d4d0856297833083cb175c11883a311361ba411f877b00ae04b4109846108560a8410a4107806a041c0f28bd285170d346568c07046e234c0c180210a6a1214465427d874615b2115c31f17ad07960f2803517820cf45f341e5860600d20d4c357032e06f2095cb9306aa332a083c5b5006f0cb400b8ca7002e2f64004801719b2041c0d48b85182208bc0098c3f04fa00d408b8037197a0794667828b0536335c09585b905d208ac2c0428b99a230445c28c3f019e33641228cd50612175c20688cf08fe26620f2c8d9099e0ea201bcc11170a30fc0678cd9051233441228cd50612175c01b88ce83532ebc01d8c11045e06a40f24107802e041c608423f85162362083c0090e6608fc00b8ccd015a334401a8b85199a0bbc66a8375197a038c202822f0c761b546a880b101660c9c41981070042121c081829d0c790dd614b8ccf01c608bc31d8013187e1bac14d83f505b2335a177c22f080e0ab42eb874b081e24f431d829d013f121c04f423f802e08bc04a868902ca2ebc0d4c1d519a10256177809482570fc420982fb0a22237417081a90256045411f87a286230c4440542b9857200541a24373805a2f6a1b7c3590c621b54013804713490db60f58bfe86d7303c18f8b5e86cf0c7c6524365849226921b0c1eb18e10cb60f58c8084b30d54196413f999a337c60c8c4119c608bc12c8433027e1a121afc1eb19110d6e1258262868b32d42178c34865b101401742b985723292174c8b705d10c7628485bd06da21d20f1c35306aa2e2207cc4070b3502b601f82a30912078c473819b0df61ac4307839901f202b4037412184aa048216cc66f0ba608ae461837a83d731bc0f580e7002e0c720acc159020907ae00880e7816a31da000c5d7000102d66408c6f01ce08ac0f58007016a2f3a0f5c0e703d60d12115c0e7068a00240f5cbcf062e2daa073cc6f001a0d1419682d9190e2b245628bfb18d630c412a820302f20c7c18d812d01fa0a7c1508d0506a608ac68081eb01cd0d262198684810b17b412b8745025a34042ca81eb01090b6603488a6816b02d461840c18482104406083f3092224a4136c38f05b1030622280c104d90d161968c7318de321c63f8bfb0512090464183f50152175c11984d2857f10ac0f482be867700ec423407982961aac37a807919fd0cb66408c6f18f60d1419d832d0ef50d1619d8c7b000a2dac1a2800f18d50d16216825509fa05e219dc33b1862001c0098349068a31aa1a4cc6b16d62f3c00f8c7c837300ec07081b8868b05e40708bce86770034618407f807601fa196c3a3179d0c8e1a9831a863f0d5418dc1791a0e0cfc39d84a6862f0d5444d430586aa087a060c369018101ce219807285f711341f9407f812201fc0dc42d384ce00aa156c4070ed50a9e1b8855f05e214bc2de88ea852b0e8c156429187461d52088c6fb022108d601e819a84430d4c10fc405094d08361a984a6803f0e8c0f7801e82d30d5c44d40b984b202e20acc2a7113904fe46d8cfe826b0a741954133823230da092c22f04ae04b2064c1690e4a032206cc291096d) (ReplayFast.packedGroup 6 0x339c3158cdc82530134312840519b504461008bb081df1b540f1832501de0e1c67381ab171503be5da8bb3176e0b145a940c999ea2eec0d08b908143007c02d801d05da04ca041c00505be16e406e80e905d2104c0ac88dd02760bfc0d9892280b7007c652801d020e32bc5d4800503422de2011c5bb0245007e02d8cd100b632bc0118cdd0226020c67a8c45011a33c46738007001a2e2c00f8bde813304bc2c3405b8142016c5d7809906422f6204cc119027d016e05080230192016c0778099011a0cec088409981de028401180c900b6020c089808d013103be05080230192016c077812906762f72094c083001a310a077c0a10046032402d80db06762f84162811916ae03b60038bca81b704640068c47058a001409b40cb823202660068c4a80b7032c66d8cdf00b606e45ed405b801a339466f800300b631045c3825500e608e4671809902ce1dd2065ccdf04b208240f7821481932ec40898bbb011a2edc5d9821b172e04640068ba0811b000c17880030e2a026c2dc83690eea02ac11e83350d32055421288c10eee092c2fc808d047102de0d8823a8143329c00180b7019206b405040c9800602dc38a802302e232ac5bc8897020e003461a80db085a033c0658cb508b209bc12e88d0816f02dc15b8005020d02de5d48023195632b45bc8129039630d4059c00d17a502860da88af0abe1b2c1b8857d062a14da011c289000702840118003173a038c10480111781008e050802300062e7407182090425008e0018c071822000c5ce8b5f183e191c08c863517da00345e0803b0746193a001c023000600c465940a5816e0882001c0030046050c0f08cab195e101c0b78229044232da018c0b700fd008e0018023006233845dc8cc7080a013467940318006008c05280c9081a03b4018823301de067401a80b3070e33440058b8b074a005462240ef8006008c064840d006208cc11140ed99ba01345d84031804600c2064cca5197e332c0f28cc2814b000c01180a5029a00c2059c233081a0ca440b86d7090e19043228770814b329465f8bad080e08cc0ce80b31985008e0118bb9043a32ca011c02301920704001822701de00f420382330152030c0768563023205040a28613017a131423180a50aed03be0e38407046606740cd827f01de09943068d4d0c26166c367857708ca1314052c0a50c2e10e2113c25f003907061198003048903260118ca7003a004408340238006090412781c119ba1984622800d000e2f7c5c5803b0192089c0118d4d0d9d07061198267080e0674059c1e5080e08cc05480ed0ac607040a0860d0c2610a412980b30aee0af415280a484cf0adc12fc03b04b32f6c00681191881093e1208233048b2ec42038222848332ac15b8107001a033461a40038142000a0a1c23300fd000e0a18bb9000608760718119041231240b6c00d17c5050e001821d04660704071825504ae05b4104800302860534099c133001a2f5a10ec01d043a2ed401d8bdf001a0464622421d846600740e0811904ae05b401d80d3189a00345f340d381a608820b6c223174209cc5dd407f83c202a40618d1f0c52089414e807f11d1000e00180a183c2046c10e81830489000e0188cb3195e09041fa81790bf6030c5d48cb719620884050822917a605bc0b68005001a073c0c1800316f230d40ed804705e90536119840d033207040a284a702ea196c1a980df81be02c2053c91b0482053420880a680632ea46038ca5196600c4657405b800a016a122c2eb11d1090e284836911d508d609c805280fb01f416d87190e1508ae4d389a90669088e5da8221177905360a68510833b067411a40a7814e24ba110c5d709a602a210ac3a30e6d084e0028bc0812f122404b420f836a02640ec405b836a076445783710abe1b2c02d829284032e741108bb283e32d640068b5483cb0b5c15641dd86c6026a065c5b901360d3405586b50ca102ae09785910b01020e12a842d0156020c06541ab83220dba0a5c255029506861248680833b183469c4197880a01320cac0e30daa05e46838355050e09f41928741070e2eda0c9c44d0b5505f60ee816b041e07320b9c2c90069053627c84d50505050e0168bd9027f003461f4121801630dc660812116fd04de08c8b62822f054c0b5411197b6044c5f2410f83122e22083c85f17a503360bc80a91a9a341c47e40cb8d2a1ac439040a181520a143098183012305b40b58229039e043a03fc1e90e6101f601687f080f7003c0094045829a0112012c14d12dd008e212824b035618dc0d0864d0122008c19c8027004a05cc06680cb00f5008e125803b035618dc048807f00fa05cc08f88a50045020e6a888fc80ef1444170406b863e2d5a01bc2f90285004e01b80130169019e216842b189500860018066802700240108bd30026008401b8b79066e07c40718d6b0ada3292015c34d0135004e01580370042004c37e84250dd232c2009c021002600da033c6e30221004e19b8cab03e21dec0098c34805700845bc8cb3006e0cdc0f88cb100ce226c06183570d160914145402180ee00ac010803716ae0a24115402b8056008401b8b5717b62f5c12c8bc0805700845e08077004200dc19b806b045e2d5c0968297049600ac5ee406b97b6020c5f2402180ee01ac01b8021014103762dc85811186088a010c2890042)))) (q (q (ReplayFast.packedGroup 6 0xae0218b730182007401d8bd119462dcc19b8c9d009a31ac0068c33017210b465086990b7202ac04d402381c63544316800d186500861908bd08033006405680351936008c021803b017a326401e8c95014e008446b802b1941008e5d3811b0ef208a40118717026a05f2011cc9d174e0784011808300b632540538ca1057e1dba060cc9b174e068464840bf817e30cc64a8bd101e6327400383a30aca2dca052c0a5193502fe5e88c9501e614ec64e4001813232440168c95081a0004114823718d605d42538b7306a622bc64c4001813200046484099813201060208c6a8133323c6518c0101320a240698c9e813308a41198c9f0832026438440bd974e20c400e8d2b012219a463540b3860a3002048c5170122325c0598b731802002c64a8111011a3242048cba700762f440488c91005a0c8c64a4091805a32540028b7306ae328c144800d1802327c64d8c33118a038c30986310f360242059cba700762f440598c91001a326c61980a9031a038c30686010c62327460080cf0d6e073c2a28381008e0a0419840b386b203cc25340a7992a0e8c64e40a380a6040c248849681430bec063824b0326070c0e640138026069c5ee8013030606940de835716ad025e14f822d044901465c28007187d01360ae807b0083323c020804d00a2002c0ae802d00de02161b18279063a23aa037cb7319320a5c600405180a2013664e8c95008201340428ca31936030c323868b0c8a35ac0378c97011a025c64f81e51801025e0ae85b9024e30041a6826305620cfa037cc9b063201bc01a816503aa03045d34085810a326c64b8c9903522dcc046c007019a30ca042cc9b193206646958319047e2dcc0b2828903aa029c5d3406f80de328a026c04d1922021407186d5192e32641a9857f18010216648807f86463262037c34318010136020804d00de324464d8c970b3a20c464f8d2b0b7201fc11487a30b0a22cc06283f5062101fe061864502ca04b411281cf04960a7444281cc80df00d46518211192e006c054404d8a2e01bc0728ad915ba328c64d8c9101860c7c3458645009a327c11880570d4e05940b182a1053e07443ef404d81c635ac64d8add15b2037419783f5084a1bdc1bc802f009a1ba41a085c307060e141a883a10bc901be01a8ca3042207cc2dc80c30496191407b85a3118201bc235822900e7048c0e6404182ba01ec647815d00f601046508c01045e0a6c1994051805a325c0058b73192230040618641045e101410c8051094d01060ae807b1942057403d8c95193a05e41ae80c30c8a1a2c600822f053608940b28c33053a073c020800d039a2f440f4831280b30c7c5b940318abe1b2c1b8817f09721d641218396803f084c5af401b8546025a001c031003e006c603800300b2030c05e80831845016600d8c11173a0164607801b180e307400f80030342030c5af80bd041e308a02cc01b180e304400f800305123064089808d1845007e00f80318036301c08c801517d9007e00d8c1b1822006c6038c1d183e086c06d8bc08037006c00f8031021600b42c582b9195500c600f80030046006c00f802d0062078408d8183002a0c2c1a38cab021a30d2018c01b0216007c00d802d068e32ac6568191021a30d400e800d020d008e01e82db06c61de402c857d10e9006e00d8031003e00b4011801b010a01fc00f802d000600543ba813102ce08e412a8073186d01fe011807f0035021667a8bbb19c6065c664407f803e00b408c8015024201ce5d08c41032e3112011c01b0062006c0118bbb01c6032c1048be48047007c001803d001605c40118229047a08ac008801500e602140e3807f02e502165d08321179501fe00f8255019e0df467f823907ea1aac0e483351226361c42980bf023e0402039c01f001604da00dc01f005a000c1a38caf195632d400d8ca5080a01341e48ba9010632b200dc003003e32c41a38caf03ba32b40c88199003618dc32d81cf002a1adc61a403d805a0b6c1b180150e16106c0bf875908ae028c6b9401f803e021401e8ca7061e335a01ec01f0ef208a403f801f0006046c0c1803d03c207640428cb5196e32c45bc8073186a0284655842b021202ca050cb7905120d9a042c01f000600f4041c05b0b720bf40428779010623a2042c2e50945020e0e280f6807b007c01e8031194d00f601e8caf195a32c410d82c517a601ae0028b78804705bc011820680b71c540a9811702de06bc47f403d8062007e01e801f197a016c0358ccd080a2ebc0268cd080d732f46538cd900062ebc6688387009a038c0c68cd307ea1b543008325069a195c66b825703f210941f7405b807a333c5d7801f197a33441c380e306ca08245c2800517b100f6050805b003e000c15b80ef00d600d401e8bbd054607cc061820301fe092c3228ba1177608942dc82290b4e161436d844d083d01ae001805b056e028407780c30c52191403581ad016e076410787230232077c625806102720aa4029406b803e016c15b80a101de0394094803b010a020c0354085810a2e2c1828cdc810b06840268405170d020e0bc874f018618a4001856902ba05c4041831b063e03240958085171904a607186d51ad629345288b5306aa261c0ca866b0ada129c1dc84a50b82133420484f481df038c07781190222001c1918c428223038c36a81110252) (q (ReplayFast.packedGroup 6 0x2e2201dc033000200b401d8c1d033e06fc12a8b8b000e311201dc51700660004016801300760fd402080c301521904309804b046201240a28c25033e06fc06f404b800230840cf804304aa001c6244049846226aa020c02d006600041448c0f033e095412b8c3701d2332201dc0330002004c020828901ba332c1f78cc9084a331401d86e0808300b401980130186191434580010082010c610804b16bd010e00080c30c8a1a2c3208179045e067c0df85f1056e02bc0b28225049a094c5c98a29171a06140ea81d305460bdc070848a808300043658cc700ba001c61b4033800200b465b8caf008232941448c07196608dc1598221031606241fa8033195901060bc8cb10002004c191831f195a2de4070800517a500ce3658b78805b004c00dc001000602d2009c02d0036004c61f401b805a329c000800318ee0954019812c802700b400980071709004e0168ca70002000c63b80c30d1605e46828189018e21ec360874504aa07a40e78cd7014230fa007cc070002007c001836d184a02a468f81991a562a3404b800f1822002c5af8189018e0074360806302c6094c12680130462006a007c001183e007c001836d001e306c0008c250082308c0bc80e117823414021834d0092003433a404982ee04740c187971841010e075800d17d901060bc8d0700761c6a00fcc19001300b46088001001200e40078c1b1842301c611832f01d216e4212817902962fb2004c009184a307c0168c11031a13b40008295003d00ee1a681791a0a02a4310818d09da17b412b88e503f2156419c855080730004001836d180e02a468f805d001200de5f68021800e2d7a004c00100060db400480010312066469581630462301a004c00100060db4016800f0012304c60a80c7180a095412b8beb01d2305a004c009063e303a004cc1f00120004016800306da008401c800500760dc42af80010d9612e41cb83d50a6606dc0c1852f0b7e05fc144802d000605c40208007006e09ec02182f9055226a40f380a30399010e134872a806f01dc0ac8037134d0106016800302e613741f98205084a116c0848088807706342768bc1184a308c14a8c1080730024000800306da00e4144800116be05e468281991a56062444680fa80730004006803916a22e6445e80c680730664695828900022d7c0c48891060e058a010c001001e000c1b68b9f033234ac010800516c222446144021801e038c5cf8209178500260078c1b00120a24000800306da00842af86cb184a0e041fa8c21183a076c110815f05090086000800903de000c1b6821716bd0026000800306da003c144802100122f245f18bc5177e116c0cc80a9044234ac68f83f502c60174365818903e10026000800306da003c010800516be003448d81d704da01b4000800306da0004063824b001200e2010c00117860bcc00680c717de0954604401383f60004001836d01a2307c544804303de170c2e2400f8002000c1b6818b00c60664695816103f6058c15a804f04ea179c30582d5180e307c544823104ae022c60e871300610026288844500c9000600e800100f60024000801302361de4114800f02f623a414e832b002f00d401f8bd280270004004800f02e5002600088c90012069c08d801303be053c00b806103ea06041738052802f008443480f512cd004e000884f001300044648041001e002400984ef022a005c4d08060802f07d43b740138002002400b8041001e004c01d8bb717662d4c0b48bae80272f7c5f08bd9002605aa020c001001e00040f08009119215840ef81cf013a010401d8bb7176a2ecc5a981bb01c60e046b5804905da09f400b809480930cc400b834d11362eba020cbdd172e2f7c5f0855b03760e1c024804717ae08ac44340218346008201ec00301cd00c62ad818b0b3e148423685b28037006c610402b979600ec5d04023885a0362010c8690a6100660b08c2e8003006464b80230032325c0168c95009a31ac000807e8033008400c8c9100de327c015804080330064010c0010081006664c80e30daa3004202828f0032026c5b94019841a3262000c001192e00645d3802101aa3242010c019174e008401e8c94804300645d380010042325a011c023192100060008055193d006600c80311921006600c8c9b0132327c64b8c01080e00640488c9e8063000464f8055192e0164005803080b3000464f8c8f00b6325404187791802328411484050fca0cca02ac02d192a008c648805503b2016202ac1e11802328c0168c95174e0a2464888d5193a0634061817900b217fc322874f03b222bc10780b7035a073c16182291942323c03080550692089401a8c33053a08d2000cc0100de325c64d8001194501be6008c9b1946079464740218042300201ec043007a01f2015c019005500860108c8e803302345b98023192e029c64780a500222f440378c6b1802006465140a5814e029464c40a7814e01340418c6a814f32740118c97191e02345b98ca1009a31ac6518c0101720064619800d17a1029664a8023192e02345b98357019a05e46198d07001a180c0538bd08137002c64a408d8512325c005808d192902460528ca280b3016464b805b81662dca018c005017d00ae64c80910039008e04c8c9a804300ac64f8023004100ae64d81971922010c1ef802b0d9600c41fa83bd1941) (ReplayFast.packedGroup 5 0x312c000807517c900ce01d80250002003c0038032807b00ec01b802d004a009c006800f000200140338b9100e21994625403b804a0004001803a806f00940008003006e00ee0f58c8c806f002c0128001184600ce0df8b90804f00240128cb90012309c00080031916009c0df8b94804f002400080031916001c0098c4e804b009c012802f801232aa012c00f000204940048001004a009e017800f004e00b4215800102f2341c6c3834103fe003409e806a804f0004017802702f2030c682868b068e2ba45768cb10312031c0c7887b0d820a1416e825104b607ec15a8caf05ee023c245402f80720004092800e803f00fc5f3401b8036007c5bc80090016001c655800f005a10144478c34804f00040018360803f006c0008003003e02d4016800b0002000c00d801f03d62db200fc001003e0664695800f024a08bc2f885dd0306009c202821f009a2e441718b88804f00245c3401f800e007c0138c46803f0004003800b000a00b406186450c52063427680e31ad6000c017801f004e2a946268aa91796025c14882850dd20e8c10581ef0f160c4c6258185030e109c2148603188617ac02f834f05a2024c00783f7083a00ca013c013001d007e0048c410026007a00dc027006e006a017c1ed04a6340200dc03900020624013801b005a00bc063819900c60d3469581e902c2073c01d876f049609c400a84250696263c2d58071068900ee0718d51006a13a41cc815a80730004001832c804f006c0168027002a00a60048c40804f00240008027018e0954655402780120004012c00306bd006e0008003016a0a1c0bc8355000200e400d8249064a12941dc81891a0e17ec682833f058200a4013887b02ee117c26680bb03fa00ec012804702ad00ee0048a71001a2ab200dc355005e006a01cc355094e00de202800e8067030c320800105ba061c06b80b0805b329c000800f005a067c12a821903120142016c03d000100860cc8d2b00020624469800e802705240004009805a00dc01d80330026002401c83550042012c45183f5000e01365c582c7171d00861aa800104ae067c0104039806e0c6c0094009800200cc01d80370026002412a8c49029a00e201dc03b005a00dc01980010026030c18d868b069a002402680710f2e1e0c007404d800200cc0048257002600dc18f803b01d2012e0038b90801300b4019819f001100ee009802d006600dc191831f171200ec0cf8c1a807700cc0008255000e310a01bc033000200b401d803705120126660818b01861a2c2f88c0e806f00b401d8033000201046108c1b0c220a3401b404181861a2c0cf81bf0be209540c58c43000e))) (q (ReplayFast.packedGroup 4 0x173401b824d04a6005461c803317e62a7c5508c3b003200c404b81d1010d00de07e8000806b009c01280150026006c2dc8c370002030c32281791a0a09541018cff1a020a7411481e900e500ce00080390036004c5c1826b1879009e00d8ca5002700240098cab006600340008013007200cc0028069004e00b400781790186007468385fb0d162de46588aed186a0624360877b111e141417a83bb074210041fd80448067004c013802d006607fc3bd8c348067001c009800100722de465882cf17a5004e013802d007200940198037001e08bc01a803b07ea00f40098007005700040df804100862e2a009c001001e004c00e802b05b2010201ec001001e06fc0098005001a2d8a01bc033004e00e4012858b006e038c6a880c30c8a05e4683800f045e067c0a882250496073c14e8035039a00ec01e8147084a16ac23582ff09b2041201ec009005a121c1f0810506820bfc23b826102d900ee0618645044a0a74320809f101500de0618641000208c402b811d059a003c10c8299080e03e40c58185055e02040a24033807200940048001001e06fc02082a7170d009e0128027001200040018084804f004401c800b006600040138219001d00ce000802717a60a1465840278316043a012c027004a32d2013c027004a00dc016803d0066) (q (ReplayFast.packedGroup 3 0x3941a38bd3002e091c658400d8012001c65b800d002230d4011802c801300240008007002600b400a8011005200bc1b981f719c9004e0048cab00120004001835f0012001c00e87931832001401540078012001c00d8013197d001e01c8019004a006c0098c37000e00845bf40198032006c0098cc6804b00640138001002600e400d8255023a331a00cc0270002009400c802d006216e40198255085a01e2019c00f004e00cc00380390002006c00981bf16fd00ce009801b186d00c601380010072006c00980488033000401c801b002605c40138003004a00d406186450d1605e42fe8d050ad2162c005871f0432) (ReplayFast.packedGroup 2 0x2000c1968007000a00040068b93037e3092003c00d000e0a8c06186450f52003a002c0050022003400480070002002c007802d01e202b40764011800a00240068007003e211a006c00100060d84006800701ca005c008889700590046000800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23248 : (runProg 6 (evenMask 217) (s23248,get4 s23248 0) p23248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 44] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h67 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s23248 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4307,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1212 32),Z5871,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2143,(R (R (R Z7219 u37 37) u74 74) u101 101),Z2143,Z2143⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨(R u67 Z331 67),Z4758,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1426 32),(R Z6172 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z7542 u37 37) u101 101) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3488⟩,⟨⟨(R Z668 u69 69),Z5077,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1647 96),(R (R Z6538 u37 37) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2477 112),Z3716⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5464,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1924,Z6842,Z1924,Z1924⟩,(R (R Z2993 u114 114) u121 121),Z3885⟩⟩,⟨⟨⟨Z161,Z4487,Z161,Z161⟩,⟨(R Z1275 u9 9),Z5994,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2185 u74 74),(R (R (R Z7269 u37 37) u74 74) u101 101),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3324⟩,⟨⟨Z403,Z4860,Z403,Z403⟩,⟨Z1479,Z6255,Z1479,Z1479⟩,⟨(R u48 Z2350 48),(R (R Z7610 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3528⟩,⟨⟨Z735,Z5160,Z735,Z735⟩,⟨Z1723,(R Z6588 u119 119),Z1723,Z1723⟩,(R (R Z2650 u50 50) u51 51),Z3773⟩,⟨⟨Z1016,Z5661,Z1016,Z1016⟩,⟨Z1994,(R (R Z6924 u37 37) u101 101),Z1994,Z1994⟩,(R (R Z3046 u115 115) u121 121),Z4031⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z4589,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨(R Z1355 u89 89),Z6042,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2223,(R (R Z7370 u37 37) u101 101),Z2223,Z2223⟩,Z3366⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4938,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z6350,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R (R Z7742 u37 37) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3614⟩,⟨⟨Z774,Z5235,Z774,Z774⟩,⟨(R (R Z1791 u3 3) u51 51),Z6664,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z2755 u50 50) u53 53),Z3831⟩,⟨⟨Z1040,Z5730,Z1040,Z1040⟩,⟨(R u48 Z2044 48),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3099,Z4099⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4703,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1395,Z6120,Z1395,Z1395⟩,⟨(R u48 Z2247 48),(R (R (R Z7464 u37 37) u101 101) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3420⟩,⟨⟨Z616,Z5053,Z616,Z616⟩,⟨(R u96 Z1601 96),Z6426,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R (R Z7800 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3649⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5304,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1846,(R Z6758 u74 74),Z1846,Z1846⟩,(R (R Z2887 u118 118) u119 119),Z3861⟩,⟨⟨(R u85 Z1127 85),Z5815,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2084,(R (R (R Z7148 u37 37) u101 101) u119 119),Z2084,Z2084⟩,Z3184,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4375,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1219 32),(R Z5951 u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2151,(R (R Z7242 u74 74) u89 89),Z2151,Z2151⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u67 Z344 67),Z4769,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1440 96),(R (R (R Z6201 u37 37) u74 74) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,(R Z7548 u119 119),Z2314,Z2314⟩,Z3495⟩,⟨⟨Z676,Z5107,Z676,Z676⟩,⟨(R u96 Z1651 96),(R Z6552 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2481 112),Z3756⟩,⟨⟨Z992,Z5508,Z992,Z992⟩,⟨(R Z1946 u37 37),(R (R Z6857 u37 37) u101 101),(R Z1946 u37 37),(R Z1946 u37 37)⟩,(R Z2998 u114 114),Z3979⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4503,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1307,(R (R Z5999 u37 37) u101 101),Z1307,Z1307⟩,⟨Z2200,(R (R Z7278 u74 74) u118 118),Z2200,Z2200⟩,Z3328⟩,⟨⟨Z472,Z4903,Z472,Z472⟩,⟨(R u85 Z1506 85),(R (R Z6263 u37 37) u101 101),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2361 48),(R Z7702 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3553⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6604 u37 37) u101 101),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,Z2672,Z3799⟩,⟨⟨Z1024,Z5684,Z1024,Z1024⟩,⟨Z2021,(R (R (R Z6984 u37 37) u89 89) u101 101),Z2021,Z2021⟩,(R Z3050 u115 115),Z4041⟩⟩,⟨⟨⟨Z256,Z4633,Z256,Z256⟩,⟨(R Z1359 u74 74),Z6064,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2229,(R (R Z7374 u37 37) u101 101),Z2229,Z2229⟩,Z3378⟩,⟨⟨(R u67 Z558 67),Z4979,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1561 96),(R (R Z6371 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R (R Z7746 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5257,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u67 Z1809 67),(R Z6692 u119 119),(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2795,Z3847⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5743,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R u48 Z2050 48),(R (R Z7052 u74 74) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3108,Z4119⟩⟩,⟨⟨⟨Z300,Z4717,Z300,Z300⟩,⟨(R Z1407 u89 89),(R (R Z6137 u37 37) u101 101),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2254 48),Z7491,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3428⟩,⟨⟨Z622,Z5061,Z622,Z622⟩,⟨(R u96 Z1605 96),(R (R (R Z6501 u37 37) u89 89) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7804 u37 37) u101 101) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3672⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5312,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1856,Z6796,Z1856,Z1856⟩,Z2946,Z3866⟩,⟨⟨Z1148,Z5830,Z1148,Z1148⟩,⟨Z2110,(R (R Z7177 u74 74) u89 89),Z2110,Z2110⟩,(R (R Z3208 u118 118) u125 125),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4407,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1236 96),Z5960,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,(R (R (R Z7257 u37 37) u74 74) u101 101),Z2164,Z2164⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z354,Z4785,Z354,Z354⟩,⟨(R u96 Z1450 96),(R Z6212 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2334,(R (R Z7589 u37 37) u101 101),Z2334,Z2334⟩,Z3501⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨(R u96 Z1655 96),(R (R Z6570 u37 37) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2485 112),Z3761⟩,⟨⟨Z999,Z5592,Z999,Z999⟩,⟨Z1968,(R (R Z6861 u37 37) u101 101),Z1968,Z1968⟩,Z3009,Z3997⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4535,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1316,(R Z6012 u118 118),Z1316,Z1316⟩,⟨Z2207,(R (R Z7312 u37 37) u101 101),Z2207,Z2207⟩,Z3337⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4915,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),(R Z6276 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),(R (R (R (R Z7708 u37 37) u89 89) u101 101) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3560⟩,⟨⟨Z746,Z5189,Z746,Z746⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z6614 u37 37) u101 101) u119 119),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2676 u114 114) u115 115),Z3820⟩,⟨⟨Z1029,Z5697,Z1029,Z1029⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z7009 u37 37) u101 101),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3066,Z4059⟩⟩,⟨⟨⟨Z267,Z4643,Z267,Z267⟩,⟨Z1369,(R (R Z6071 u37 37) u101 101),Z1369,Z1369⟩,⟨Z2233,(R (R Z7403 u37 37) u101 101),Z2233,Z2233⟩,Z3393⟩,⟨⟨Z569,Z4996,Z569,Z569⟩,⟨(R u32 Z1575 32),(R Z6406 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7771 u37 37) u101 101) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3633⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5267,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,(R Z6714 u74 74),Z1820,Z1820⟩,(R (R Z2808 u51 51) u53 53),Z3853⟩,⟨⟨Z1108,Z5749,Z1108,Z1108⟩,⟨(R u112 Z2065 112),(R (R Z7099 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3126 u53 53) u57 57),Z4159⟩⟩,⟨⟨⟨Z310,Z4729,Z310,Z310⟩,⟨Z1411,Z6143,Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R (R Z7518 u89 89) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3436⟩,⟨⟨Z632,Z5065,Z632,Z632⟩,⟨(R u32 Z1628 32),(R Z6512 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R (R (R (R Z7808 u37 37) u101 101) u118 118) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3684⟩,⟨⟨Z936,Z5368,Z936,Z936⟩,⟨Z1860,Z6808,Z1860,Z1860⟩,(R (R Z2967 u50 50) u57 57),Z3874⟩,⟨⟨(R Z1170 u21 21),Z5837,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7186 u74 74),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3233,Z4275⟩⟩⟩,⟨⟨⟨⟨Z141,Z4459,Z141,Z141⟩,⟨(R u96 Z1244 96),Z5980,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,(R (R (R Z7265 u37 37) u74 74) u101 101),Z2170,Z2170⟩,Z3319⟩,⟨⟨Z379,Z4816,Z379,Z379⟩,⟨(R u96 Z1457 96),Z6244,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R (R Z7606 u37 37) u101 101),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3510⟩,⟨⟨(R Z719 u74 74),Z5145,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2645,Z3765⟩,⟨⟨Z1008,Z5636,Z1008,Z1008⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z6901 u74 74),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,(R (R Z3025 u51 51) u57 57),Z4011⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4575,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1333,(R Z6026 u125 125),Z1333,Z1333⟩,⟨Z2214,Z7356,Z2214,Z2214⟩,Z3352⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨(R u32 Z1532 32),(R (R Z6317 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R Z7716 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3572⟩,⟨⟨Z762,Z5203,Z762,Z762⟩,⟨Z1770,(R (R Z6624 u37 37) u101 101),Z1770,Z1770⟩,Z2748,Z3827⟩,⟨⟨Z1036,Z5707,Z1036,Z1036⟩,⟨(R u48 Z2032 48),(R (R Z7013 u37 37) u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3080,Z4085⟩⟩,⟨⟨⟨Z288,Z4679,Z288,Z288⟩,⟨Z1376,(R Z6102 u74 74),Z1376,Z1376⟩,⟨Z2239,(R (R Z7453 u37 37) u101 101),Z2239,Z2239⟩,Z3399⟩,⟨⟨Z591,Z5021,Z591,Z591⟩,⟨(R u32 Z1579 32),(R (R Z6417 u37 37) u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7775 u37 37) u101 101) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5284,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R Z6748 u74 74),Z1834,Z1834⟩,Z2840,Z3857⟩,⟨⟨(R Z1119 u21 21),Z5767,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2073 112),(R (R Z7137 u37 37) u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3175,Z4197⟩⟩,⟨⟨⟨Z320,Z4746,Z320,Z320⟩,⟨(R u32 Z1419 32),Z6158,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),Z7536,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3454⟩,⟨⟨(R Z643 u9 9),Z5069,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1643 96),(R Z6528 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7813 u37 37) u101 101) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3704⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5414,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1867,(R (R (R Z6831 u37 37) u89 89) u101 101),Z1867,Z1867⟩,Z2984,Z3879⟩,⟨⟨(R Z1199 u119 119),Z5862,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2139,(R Z7206 u74 74),Z2139,Z2139⟩,Z3256,Z4287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4311,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1215 32),Z5872,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2144,(R Z7221 u74 74),Z2144,Z2144⟩,Z3264⟩,⟨⟨(R u67 Z332 67),Z4760,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1430 32),(R Z6184 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),(R (R Z7543 u37 37) u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3489⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5083,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R (R Z6539 u37 37) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2478 112),Z3718⟩,⟨⟨Z989,Z5480,Z989,Z989⟩,⟨Z1936,(R Z6844 u119 119),Z1936,Z1936⟩,(R (R Z2994 u114 114) u121 121),Z3886⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4491,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5996,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2188 u74 74),(R (R (R Z7270 u37 37) u74 74) u101 101),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3325⟩,⟨⟨Z404,Z4868,Z404,Z404⟩,⟨Z1485,Z6260,Z1485,Z1485⟩,⟨(R u48 Z2351 48),(R (R (R Z7611 u37 37) u101 101) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3531⟩,⟨⟨Z736,Z5164,Z736,Z736⟩,⟨(R Z1734 u2 2),Z6592,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R (R Z2651 u50 50) u51 51),Z3774⟩,⟨⟨Z1017,Z5671,Z1017,Z1017⟩,⟨Z1996,(R (R Z6938 u37 37) u101 101),Z1996,Z1996⟩,(R (R Z3047 u115 115) u121 121),Z4033⟩⟩,⟨⟨⟨Z247,Z4615,Z247,Z247⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6058 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2226,(R (R Z7371 u37 37) u101 101),Z2226,Z2226⟩,Z3368⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4940,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6358 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7743 u37 37) u101 101) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615⟩,⟨⟨Z775,Z5241,Z775,Z775⟩,⟨Z1796,(R Z6670 u125 125),Z1796,Z1796⟩,(R (R Z2756 u50 50) u53 53),Z3832⟩,⟨⟨Z1041,Z5731,Z1041,Z1041⟩,⟨(R u48 Z2045 48),(R Z7047 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3101,Z4107⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4711,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1404,(R Z6126 u89 89),Z1404,Z1404⟩,⟨(R u48 Z2248 48),(R (R Z7465 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3422⟩,⟨⟨(R Z617 u74 74),Z5056,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1602 96),Z6440,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R (R Z7801 u37 37) u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3651⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5305,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1847,(R (R Z6771 u37 37) u101 101),Z1847,Z1847⟩,(R (R Z2888 u118 118) u119 119),Z3862⟩,⟨⟨Z1133,Z5816,Z1133,Z1133⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7149 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R (R Z3205 u118 118) u125 125),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4389,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1221 32),Z5954,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2155,(R (R (R Z7243 u74 74) u89 89) u118 118),Z2155,Z2155⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u67 Z345 67),Z4774,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1444 96),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2316 u37 37),Z7550,(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3496⟩,⟨⟨Z678,Z5122,Z678,Z678⟩,⟨(R u96 Z1652 96),Z6560,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2482 112),Z3758⟩,⟨⟨Z993,Z5543,Z993,Z993⟩,⟨(R Z1948 u37 37),(R (R (R Z6858 u37 37) u101 101) u118 118),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2999,Z3981⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4507,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1310,Z6002,Z1310,Z1310⟩,⟨Z2203,(R (R Z7284 u74 74) u118 118),Z2203,Z2203⟩,Z3331⟩,⟨⟨Z475,Z4904,Z475,Z475⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R Z6264 u37 37) u101 101),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u48 Z2362 48),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3555⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨Z1749,(R (R Z6608 u37 37) u101 101),Z1749,Z1749⟩,Z2673,Z3800⟩,⟨⟨Z1025,Z5686,Z1025,Z1025⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z6988 u89 89) u119 119),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R (R Z3051 u115 115) u121 121),Z4043⟩⟩,⟨⟨⟨Z261,Z4635,Z261,Z261⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨Z2230,(R (R Z7375 u37 37) u101 101),Z2230,Z2230⟩,Z3384⟩,⟨⟨(R Z561 u73 73),Z4983,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1572,Z6378,Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R (R (R Z7747 u37 37) u101 101) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5263,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6696 u119 119),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2796,Z3848⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5744,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u112 Z2058 112),(R (R Z7060 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3109,Z4123⟩⟩,⟨⟨⟨Z304,Z4719,Z304,Z304⟩,⟨(R Z1408 u89 89),(R (R Z6138 u37 37) u101 101),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z7493 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3430⟩,⟨⟨Z626,Z5062,Z626,Z626⟩,⟨(R u96 Z1606 96),(R (R (R Z6502 u37 37) u89 89) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),(R (R Z7805 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3674⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5330,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1857,(R (R Z6798 u37 37) u101 101),Z1857,Z1857⟩,Z2958,Z3868⟩,⟨⟨Z1155,Z5831,Z1155,Z1155⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7179 u74 74),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3211,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4411,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1238 96),(R Z5964 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R Z7259 u74 74),Z2165,Z2165⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z374,Z4799,Z374,Z374⟩,⟨(R u96 Z1451 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2342 u101 101) u125 125),Z7591,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3503⟩,⟨⟨Z697,Z5138,Z697,Z697⟩,⟨(R u96 Z1656 96),(R (R Z6571 u37 37) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2487 112),Z3762⟩,⟨⟨Z1001,Z5597,Z1001,Z1001⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R (R Z6862 u37 37) u101 101) u125 125),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3018,Z4001⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4537,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1317,(R Z6014 u119 119),Z1317,Z1317⟩,⟨Z2209,(R (R Z7324 u37 37) u101 101),Z2209,Z2209⟩,Z3339⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4916,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z6284,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3561⟩,⟨⟨Z748,Z5192,Z748,Z748⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z6616 u37 37) u101 101) u119 119),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z2677 u114 114) u115 115),Z3821⟩,⟨⟨Z1030,Z5700,Z1030,Z1030⟩,⟨(R Z2028 u119 119),(R (R Z7010 u37 37) u101 101),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3075,Z4067⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4645,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1371,Z6076,Z1371,Z1371⟩,⟨Z2235,(R (R Z7415 u37 37) u101 101),Z2235,Z2235⟩,Z3394⟩,⟨⟨Z573,Z5001,Z573,Z573⟩,⟨(R u32 Z1576 32),(R Z6408 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7772 u37 37) u101 101) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3637⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5269,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R (R Z6723 u37 37) u101 101),Z1821,Z1821⟩,(R (R Z2809 u51 51) u53 53),Z3854⟩,⟨⟨Z1113,Z5757,Z1113,Z1113⟩,⟨(R u112 Z2067 112),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3130 u53 53) u57 57),Z4171⟩⟩,⟨⟨⟨Z314,Z4731,Z314,Z314⟩,⟨(R Z1412 u89 89),Z6148,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7523 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3437⟩,⟨⟨Z633,Z5066,Z633,Z633⟩,⟨(R u32 Z1629 32),(R (R Z6516 u89 89) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7809 u37 37) u101 101) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3697⟩,⟨⟨Z941,Z5377,Z941,Z941⟩,⟨Z1863,(R (R Z6810 u37 37) u101 101),Z1863,Z1863⟩,(R (R Z2968 u50 50) u57 57),Z3875⟩,⟨⟨(R u85 Z1175 85),Z5849,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7187 u74 74) u125 125),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3234,Z4279⟩⟩⟩,⟨⟨⟨⟨Z158,Z4463,Z158,Z158⟩,⟨(R u96 Z1245 96),(R Z5986 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,(R (R (R Z7266 u37 37) u74 74) u101 101),Z2176,Z2176⟩,Z3320⟩,⟨⟨Z380,Z4817,Z380,Z380⟩,⟨(R u96 Z1458 96),(R Z6250 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R (R Z7607 u37 37) u101 101) u118 118),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3512⟩,⟨⟨(R Z720 u74 74),Z5146,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2646,Z3767⟩,⟨⟨Z1010,Z5649,Z1010,Z1010⟩,⟨(R Z1976 u118 118),(R (R Z6906 u74 74) u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3031,Z4013⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4579,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z6030,Z1348,Z1348⟩,⟨Z2217,(R Z7357 u118 118),Z2217,Z2217⟩,Z3357⟩,⟨⟨Z522,Z4927,Z522,Z522⟩,⟨(R u32 Z1534 32),(R (R Z6318 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R (R Z7724 u89 89) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3579⟩,⟨⟨Z764,Z5211,Z764,Z764⟩,⟨(R Z1786 u51 51),(R (R (R Z6628 u37 37) u101 101) u125 125),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2749,Z3828⟩,⟨⟨Z1037,Z5712,Z1037,Z1037⟩,⟨(R u48 Z2035 48),(R (R Z7014 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3082,Z4089⟩⟩,⟨⟨⟨Z289,Z4683,Z289,Z289⟩,⟨Z1378,(R Z6104 u74 74),Z1378,Z1378⟩,⟨Z2240,(R (R Z7461 u37 37) u101 101),Z2240,Z2240⟩,Z3412⟩,⟨⟨(R Z612 u74 74),Z5028,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1580 32),(R (R Z6418 u37 37) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R (R Z7797 u37 37) u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5293,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1840,(R Z6750 u74 74),Z1840,Z1840⟩,Z2841,Z3858⟩,⟨⟨Z1121,Z5785,Z1121,Z1121⟩,⟨(R u112 Z2074 112),(R (R Z7145 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3176,Z4199⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4751,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1420 32),Z6164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2279 112),(R (R Z7539 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3456⟩,⟨⟨Z647,Z5070,Z647,Z647⟩,⟨(R u96 Z1644 96),Z6534,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R (R (R (R Z7814 u37 37) u101 101) u119 119) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3706⟩,⟨⟨(R u67 Z968 67),Z5417,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1868,(R Z6833 u89 89),Z1868,Z1868⟩,Z2985,Z3880⟩,⟨⟨(R u32 Z1203 32),Z5864,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2140,(R (R (R Z7207 u37 37) u74 74) u101 101),Z2140,Z2140⟩,(R (R Z3258 u119 119) u125 125),Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4337,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1216 32),(R Z5934 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2145,(R (R Z7239 u74 74) u89 89),Z2145,Z2145⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u67 Z333 67),Z4763,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1431 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),(R (R Z7544 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3491⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5092,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z6546,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2479 112),Z3735⟩,⟨⟨Z990,Z5501,Z990,Z990⟩,⟨Z1941,(R (R Z6848 u37 37) u101 101),Z1941,Z1941⟩,(R (R Z2996 u114 114) u121 121),Z3973⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4495,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z5997 u37 37) u101 101),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2189,(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),Z2189,Z2189⟩,Z3326⟩,⟨⟨Z405,Z4875,Z405,Z405⟩,⟨(R Z1490 u21 21),(R (R Z6261 u37 37) u101 101),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2359 48),(R (R (R Z7689 u37 37) u89 89) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3533⟩,⟨⟨Z737,Z5173,Z737,Z737⟩,⟨(R (R Z1735 u2 2) u50 50),Z6596,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R (R Z2652 u50 50) u51 51),Z3793⟩,⟨⟨Z1018,Z5679,Z1018,Z1018⟩,⟨(R Z1998 u37 37),(R (R Z6951 u37 37) u101 101),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R Z3048 u121 121),Z4035⟩⟩,⟨⟨⟨Z250,Z4617,Z250,Z250⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6060 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2227,(R (R (R Z7372 u37 37) u101 101) u118 118),Z2227,Z2227⟩,Z3370⟩,⟨⟨Z548,Z4946,Z548,Z548⟩,⟨(R u96 Z1558 96),(R (R Z6369 u37 37) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7744 u37 37) u101 101) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3616⟩,⟨⟨Z777,Z5242,Z777,Z777⟩,⟨(R u67 Z1798 67),(R Z6680 u118 118),(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R (R Z2757 u50 50) u53 53),Z3842⟩,⟨⟨(R u85 Z1070 85),Z5733,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2047 48),(R (R Z7048 u74 74) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3103,Z4111⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4713,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1405,(R Z6128 u89 89),Z1405,Z1405⟩,⟨(R u48 Z2249 48),(R (R Z7466 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3424⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨(R u96 Z1603 96),Z6444,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7802 u37 37) u101 101) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3654⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5306,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1848,(R (R Z6785 u37 37) u101 101),Z1848,Z1848⟩,(R (R Z2890 u118 118) u119 119),Z3863⟩,⟨⟨Z1138,Z5825,Z1138,Z1138⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7150 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R (R Z3206 u118 118) u125 125),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4399,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1229 96),Z5956,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,(R (R Z7246 u74 74) u89 89),Z2156,Z2156⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z350 u69 69),Z4775,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1445 96),(R (R (R Z6203 u37 37) u74 74) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2319 u37 37),(R Z7562 u119 119),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3498⟩,⟨⟨Z689,Z5132,Z689,Z689⟩,⟨(R u96 Z1653 96),(R Z6566 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2483 112),Z3759⟩,⟨⟨Z995,Z5583,Z995,Z995⟩,⟨Z1950,(R (R (R Z6859 u37 37) u101 101) u119 119),Z1950,Z1950⟩,Z3005,Z3987⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4511,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1312,Z6006,Z1312,Z1312⟩,⟨Z2204,(R (R Z7299 u37 37) u101 101),Z2204,Z2204⟩,Z3333⟩,⟨⟨Z478,Z4909,Z478,Z478⟩,⟨(R u32 Z1520 32),Z6267,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3557⟩,⟨⟨Z742,Z5185,Z742,Z742⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R Z6610 u37 37) u101 101) u118 118),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2674,Z3810⟩,⟨⟨Z1027,Z5692,Z1027,Z1027⟩,⟨(R Z2025 u101 101),(R (R Z6993 u37 37) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3052,Z4047⟩⟩,⟨⟨⟨Z262,Z4639,Z262,Z262⟩,⟨Z1362,(R (R Z6069 u37 37) u101 101),Z1362,Z1362⟩,⟨Z2231,(R (R (R Z7376 u37 37) u101 101) u125 125),Z2231,Z2231⟩,Z3385⟩,⟨⟨Z565,Z4985,Z565,Z565⟩,⟨(R u32 Z1573 32),(R Z6384 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R Z7769 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5265,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R (R Z6698 u119 119) u125 125),Z1818,Z1818⟩,Z2797,Z3849⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5745,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2061 112),(R (R Z7074 u37 37) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3115,Z4135⟩⟩,⟨⟨⟨Z308,Z4723,Z308,Z308⟩,⟨(R Z1409 u89 89),(R (R Z6139 u37 37) u101 101),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2259 48),(R Z7513 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3433⟩,⟨⟨Z627,Z5063,Z627,Z627⟩,⟨(R u96 Z1607 96),(R (R (R Z6503 u37 37) u89 89) u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R (R Z7806 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3675⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5357,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1858,(R Z6802 u119 119),Z1858,Z1858⟩,Z2959,Z3869⟩,⟨⟨Z1166,Z5834,Z1166,Z1166⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7180 u37 37) u74 74) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3222,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4415,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1241 96),Z5974,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2167,(R Z7262 u74 74),Z2167,Z2167⟩,Z3317⟩,⟨⟨Z377,Z4803,Z377,Z377⟩,⟨(R u96 Z1452 96),(R (R Z6220 u74 74) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2343 u101 101),(R (R Z7597 u37 37) u101 101),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3505⟩,⟨⟨Z705,Z5143,Z705,Z705⟩,⟨(R u96 Z1657 96),(R (R Z6572 u37 37) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3763⟩,⟨⟨Z1003,Z5603,Z1003,Z1003⟩,⟨(R (R Z1973 u101 101) u118 118),Z6867,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,(R (R Z3021 u51 51) u57 57),Z4003⟩⟩,⟨⟨⟨Z186,Z4567,Z186,Z186⟩,⟨Z1326,(R Z6016 u119 119),Z1326,Z1326⟩,⟨Z2210,(R (R (R Z7345 u37 37) u89 89) u101 101),Z2210,Z2210⟩,Z3341⟩,⟨⟨Z512,Z4921,Z512,Z512⟩,⟨(R u32 Z1530 32),Z6288,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3564⟩,⟨⟨Z749,Z5196,Z749,Z749⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6618 u37 37) u101 101),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R Z2678 u114 114) u115 115),Z3823⟩,⟨⟨Z1031,Z5704,Z1031,Z1031⟩,⟨(R (R Z2029 u101 101) u119 119),(R (R (R Z7011 u37 37) u101 101) u118 118),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3077,Z4075⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4647,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1374,(R Z6084 u118 118),Z1374,Z1374⟩,⟨Z2237,(R (R (R Z7436 u37 37) u89 89) u101 101),Z2237,Z2237⟩,Z3395⟩,⟨⟨Z588,Z5007,Z588,Z588⟩,⟨(R u32 Z1577 32),Z6410,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),(R (R Z7773 u37 37) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5272,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R Z6731 u74 74),Z1822,Z1822⟩,(R (R Z2810 u51 51) u53 53),Z3855⟩,⟨⟨Z1114,Z5759,Z1114,Z1114⟩,⟨(R u112 Z2070 112),(R Z7125 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3158,Z4183⟩⟩,⟨⟨⟨Z315,Z4737,Z315,Z315⟩,⟨(R u32 Z1414 32),(R Z6150 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),Z7525,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3446⟩,⟨⟨Z634,Z5067,Z634,Z634⟩,⟨(R u32 Z1633 32),(R (R Z6517 u89 89) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7810 u37 37) u101 101) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3699⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5381,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1865,Z6815,Z1865,Z1865⟩,(R (R Z2970 u50 50) u57 57),Z3877⟩,⟨⟨(R u85 Z1185 85),Z5852,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2136,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2136,Z2136⟩,Z3235,Z4281⟩⟩⟩,⟨⟨⟨⟨Z159,Z4475,Z159,Z159⟩,⟨(R u96 Z1247 96),Z5990,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2179,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z2179,Z2179⟩,Z3321⟩,⟨⟨Z400,Z4848,Z400,Z400⟩,⟨Z1466,(R Z6252 u89 89),Z1466,Z1466⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R (R Z7608 u37 37) u101 101) u119 119),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3515⟩,⟨⟨(R Z723 u74 74),Z5147,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6582 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2647,Z3769⟩,⟨⟨Z1014,Z5652,Z1014,Z1014⟩,⟨Z1977,(R (R (R Z6909 u37 37) u74 74) u101 101),Z1977,Z1977⟩,Z3032,Z4017⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4583,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1351,(R Z6036 u74 74),Z1351,Z1351⟩,⟨Z2218,(R Z7358 u119 119),Z2218,Z2218⟩,Z3359⟩,⟨⟨Z531,Z4928,Z531,Z531⟩,⟨(R u32 Z1535 32),(R (R Z6319 u37 37) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R (R Z7733 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3595⟩,⟨⟨Z772,Z5217,Z772,Z772⟩,⟨(R (R Z1788 u3 3) u51 51),Z6632,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2750,Z3829⟩,⟨⟨Z1038,Z5720,Z1038,Z1038⟩,⟨(R u48 Z2038 48),(R (R (R Z7015 u37 37) u101 101) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3086,Z4091⟩⟩,⟨⟨⟨Z293,Z4687,Z293,Z293⟩,⟨Z1380,Z6108,Z1380,Z1380⟩,⟨Z2241,(R (R Z7462 u37 37) u101 101),Z2241,Z2241⟩,Z3417⟩,⟨⟨(R Z613 u74 74),Z5031,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1582 32),(R (R Z6419 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7798 u37 37) u101 101) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3645⟩,⟨⟨Z883,Z5298,Z883,Z883⟩,⟨Z1844,(R Z6751 u74 74),Z1844,Z1844⟩,Z2865,Z3859⟩,⟨⟨(R u85 Z1122 85),Z5788,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2076 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3181,Z4207⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4754,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1424 32),(R Z6166 u125 125),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2280 112),(R (R Z7540 u37 37) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3460⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5071,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z6536,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z7817 u37 37) u101 101) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3708⟩,⟨⟨(R u67 Z970 67),Z5453,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1869,(R (R Z6835 u89 89) u119 119),Z1869,Z1869⟩,Z2988,Z3881⟩,⟨⟨(R u32 Z1209 32),Z5865,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2141,(R Z7209 u74 74),Z2141,Z2141⟩,(R (R Z3259 u119 119) u125 125),Z4299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4363,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1218 32),Z5942,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z2146,Z2146⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u67 Z343 67),Z4764,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1432 32),(R Z6200 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R (R (R Z7545 u37 37) u101 101) u125 125),Z2295,Z2295⟩,Z3493⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6548,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2480 112),Z3739⟩,⟨⟨Z991,Z5505,Z991,Z991⟩,⟨Z1943,(R (R Z6856 u37 37) u101 101),Z1943,Z1943⟩,(R (R Z2997 u114 114) u121 121),Z3975⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4499,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z5998 u37 37) u101 101),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2191,(R Z7276 u74 74),Z2191,Z2191⟩,Z3327⟩,⟨⟨Z471,Z4900,Z471,Z471⟩,⟨(R u85 Z1500 85),(R (R Z6262 u37 37) u101 101),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2360 48),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3540⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6600 u125 125),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z2671,Z3794⟩,⟨⟨Z1019,Z5681,Z1019,Z1019⟩,⟨Z2010,(R (R Z6963 u37 37) u101 101),Z2010,Z2010⟩,(R (R Z3049 u115 115) u121 121),Z4039⟩⟩,⟨⟨⟨Z251,Z4619,Z251,Z251⟩,⟨(R (R Z1358 u74 74) u89 89),Z6062,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2228,(R (R (R Z7373 u37 37) u101 101) u119 119),Z2228,Z2228⟩,Z3375⟩,⟨⟨Z557,Z4969,Z557,Z557⟩,⟨(R u96 Z1560 96),(R (R Z6370 u37 37) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),(R (R Z7745 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5253,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u67 Z1800 67),(R (R Z6686 u118 118) u125 125),(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R (R Z2759 u50 50) u53 53),Z3843⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5738,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R u48 Z2048 48),(R Z7050 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3104,Z4115⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4715,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1406,Z6130,Z1406,Z1406⟩,⟨(R u48 Z2253 48),(R (R (R Z7467 u37 37) u101 101) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3427⟩,⟨⟨Z621,Z5060,Z621,Z621⟩,⟨(R u96 Z1604 96),(R Z6500 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7803 u37 37) u101 101) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3656⟩,⟨⟨Z920,Z5309,Z920,Z920⟩,⟨Z1854,Z6793,Z1854,Z1854⟩,(R Z2892 u118 118),Z3864⟩,⟨⟨(R Z1147 u118 118),Z5827,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z7151 u37 37) u101 101) u125 125),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3207 u125 125),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4405,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1232 96),Z5958,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2162,(R (R (R Z7249 u37 37) u74 74) u101 101),Z2162,Z2162⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z353,Z4779,Z353,Z353⟩,⟨(R u96 Z1446 96),(R Z6206 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2328,(R (R (R Z7580 u37 37) u89 89) u101 101),Z2328,Z2328⟩,Z3500⟩,⟨⟨Z694,Z5133,Z694,Z694⟩,⟨(R u96 Z1654 96),(R (R Z6569 u37 37) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2484 112),Z3760⟩,⟨⟨Z997,Z5586,Z997,Z997⟩,⟨Z1963,(R (R Z6860 u37 37) u101 101),Z1963,Z1963⟩,Z3006,Z3993⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4521,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1315,Z6008,Z1315,Z1315⟩,⟨Z2205,Z7310,Z2205,Z2205⟩,Z3335⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4910,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z6272,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3559⟩,⟨⟨Z743,Z5186,Z743,Z743⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6612 u37 37) u101 101) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R Z2675 u114 114) u115 115),Z3813⟩,⟨⟨Z1028,Z5693,Z1028,Z1028⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z7001 u37 37) u101 101),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,Z3054,Z4055⟩⟩,⟨⟨⟨Z263,Z4641,Z263,Z263⟩,⟨Z1363,(R (R Z6070 u37 37) u101 101),Z1363,Z1363⟩,⟨Z2232,Z7381,Z2232,Z2232⟩,Z3388⟩,⟨⟨Z567,Z4989,Z567,Z567⟩,⟨(R u32 Z1574 32),Z6392,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R (R Z7770 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3632⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5266,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,(R Z6710 u125 125),Z1819,Z1819⟩,Z2807,Z3852⟩,⟨⟨Z1095,Z5746,Z1095,Z1095⟩,⟨(R u112 Z2064 112),(R (R Z7087 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3121,Z4157⟩⟩,⟨⟨⟨Z309,Z4727,Z309,Z309⟩,⟨(R Z1410 u89 89),(R (R Z6140 u37 37) u101 101),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2260 48),(R (R (R Z7514 u37 37) u89 89) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3434⟩,⟨⟨Z628,Z5064,Z628,Z628⟩,⟨(R u96 Z1608 96),(R (R (R Z6504 u37 37) u89 89) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z7807 u37 37) u101 101) u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3677⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5362,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1859,(R Z6807 u89 89),Z1859,Z1859⟩,Z2962,Z3870⟩,⟨⟨Z1167,Z5836,Z1167,Z1167⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7182 u74 74),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3228,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4417,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1242 96),Z5978,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,(R Z7263 u74 74),Z2168,Z2168⟩,Z3318⟩,⟨⟨Z378,Z4805,Z378,Z378⟩,⟨(R u96 Z1456 96),(R Z6224 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2344 u125 125),(R (R Z7605 u37 37) u101 101),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3506⟩,⟨⟨Z706,Z5144,Z706,Z706⟩,⟨(R u96 Z1658 96),Z6576,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2628,Z3764⟩,⟨⟨Z1005,Z5624,Z1005,Z1005⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6893 u37 37) u101 101),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R (R Z3023 u51 51) u57 57),Z4005⟩⟩,⟨⟨⟨Z187,Z4571,Z187,Z187⟩,⟨Z1327,Z6020,Z1327,Z1327⟩,⟨Z2211,(R (R Z7354 u37 37) u101 101),Z2211,Z2211⟩,Z3351⟩,⟨⟨Z518,Z4924,Z518,Z518⟩,⟨(R u32 Z1531 32),(R Z6290 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R (R (R (R Z7711 u37 37) u89 89) u101 101) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3566⟩,⟨⟨Z761,Z5202,Z761,Z761⟩,⟨Z1765,(R (R Z6622 u37 37) u101 101),Z1765,Z1765⟩,(R Z2680 u114 114),Z3824⟩,⟨⟨Z1034,Z5706,Z1034,Z1034⟩,⟨Z2030,(R (R (R Z7012 u37 37) u101 101) u119 119),Z2030,Z2030⟩,Z3078,Z4081⟩⟩,⟨⟨⟨Z287,Z4667,Z287,Z287⟩,⟨Z1375,Z6092,Z1375,Z1375⟩,⟨Z2238,(R (R Z7445 u37 37) u101 101),Z2238,Z2238⟩,Z3397⟩,⟨⟨Z590,Z5015,Z590,Z590⟩,⟨(R u32 Z1578 32),Z6416,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),(R (R Z7774 u37 37) u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5280,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R (R Z6740 u37 37) u101 101),Z1828,Z1828⟩,(R (R Z2813 u51 51) u53 53),Z3856⟩,⟨⟨(R Z1116 u21 21),Z5760,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2071 112),(R (R Z7129 u37 37) u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3163,Z4187⟩⟩,⟨⟨⟨Z316,Z4742,Z316,Z316⟩,⟨(R u32 Z1418 32),(R Z6156 u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),(R (R Z7531 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3452⟩,⟨⟨Z638,Z5068,Z638,Z638⟩,⟨(R u32 Z1642 32),(R Z6524 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R (R (R Z7812 u37 37) u101 101) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3703⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5389,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1866,(R Z6830 u89 89),Z1866,Z1866⟩,(R (R Z2971 u50 50) u57 57),Z3878⟩,⟨⟨(R u85 Z1186 85),Z5859,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2138,(R Z7202 u74 74),Z2138,Z2138⟩,Z3236,Z4283⟩⟩⟩,⟨⟨⟨⟨Z160,Z4483,Z160,Z160⟩,⟨Z1255,Z5992,Z1255,Z1255⟩,⟨(R Z2184 u74 74),(R (R (R (R Z7268 u37 37) u74 74) u101 101) u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3323⟩,⟨⟨Z401,Z4854,Z401,Z401⟩,⟨Z1473,Z6253,Z1473,Z1473⟩,⟨Z2348,(R (R Z7609 u37 37) u101 101),Z2348,Z2348⟩,Z3527⟩,⟨⟨Z724,Z5152,Z724,Z724⟩,⟨Z1712,(R Z6584 u118 118),Z1712,Z1712⟩,Z2648,Z3771⟩,⟨⟨Z1015,Z5658,Z1015,Z1015⟩,⟨Z1983,(R Z6911 u74 74),Z1983,Z1983⟩,Z3035,Z4023⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4587,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6040,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2219,(R (R Z7362 u37 37) u101 101),Z2219,Z2219⟩,Z3361⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4932,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),(R (R Z6320 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R (R Z7741 u37 37) u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3613⟩,⟨⟨Z773,Z5225,Z773,Z773⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6656 u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2754,Z3830⟩,⟨⟨Z1039,Z5727,Z1039,Z1039⟩,⟨(R u48 Z2039 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3087,Z4093⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4693,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1385,Z6110,Z1385,Z1385⟩,⟨(R u48 Z2243 48),(R (R (R Z7463 u37 37) u101 101) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3418⟩,⟨⟨(R Z614 u74 74),Z5042,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),(R (R Z6420 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7799 u37 37) u101 101) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3647⟩,⟨⟨Z894,Z5303,Z894,Z894⟩,⟨Z1845,(R (R (R Z6756 u37 37) u74 74) u101 101),Z1845,Z1845⟩,Z2866,Z3860⟩,⟨⟨(R u85 Z1126 85),Z5813,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2083,(R (R (R Z7147 u37 37) u101 101) u118 118),Z2083,Z2083⟩,Z3182,Z4211⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4757,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1425 32),(R Z6168 u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7541 u37 37) u101 101) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3464⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5072,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z6537 u37 37) u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2476 112),Z3715⟩,⟨⟨(R u67 Z979 67),Z5459,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1870,(R (R Z6840 u37 37) u101 101),Z1870,Z1870⟩,Z2991,Z3882⟩,⟨⟨(R u32 Z1210 32),Z5870,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2142,(R (R Z7211 u74 74) u119 119),Z2142,Z2142⟩,(R Z3260 u125 125),Z4303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23248 ok23248)
