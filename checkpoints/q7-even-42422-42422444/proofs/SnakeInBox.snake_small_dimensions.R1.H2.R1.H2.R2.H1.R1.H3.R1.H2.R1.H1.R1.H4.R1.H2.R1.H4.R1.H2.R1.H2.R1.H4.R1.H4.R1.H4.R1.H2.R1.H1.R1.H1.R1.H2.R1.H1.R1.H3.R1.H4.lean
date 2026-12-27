import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 3825639449) (lf 8855355999663247949896) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003799) (lf 1126035154961088526) (lf 65426781003799) (lf 65426781003799)) (lf 66528306077785)) (node (node (lf 12080873624) (lf 7600833256674315042832) (lf 12080873624) (lf 12080873624)) (node (lf 12819325087) (lf 141298250317838) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 9224173762259030786074) (lf 6241869901) (lf 6241869901)) (lf 1056889)) (node (node (lf 270365) (lf 8043618171436002656284) (lf 270365) (lf 270365)) (node (lf 57730333745223) (lf 14093533217) (lf 57730333745223) (lf 57730333745223)) (node (lf 194620672196642) (lf 111055641034790) (lf 194620672196642) (lf 194620672196642)) (lf 3309863)) (node (node (lf 130854635831471) (lf 9371846801737359360040) (lf 130854635831471) (lf 130854635831471)) (node (lf 61028197556295) (lf 1157560360539963508) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 909824986230341682) (lf 1974385) (lf 1974385)) (lf 3293523))) (node (node (node (lf 1006739467) (lf 837756396606275614) (lf 1006739467) (lf 1006739467)) (node (lf 33539064487963) (lf 9372081008709192351820) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 11945787414) (lf 8120901717) (lf 8120901717)) (lf 69827243630651)) (node (node (lf 10330573028833030774806) (lf 8043483061248158040088) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056817) (lf 141297579147286) (lf 1056817) (lf 1056817)) (node (lf 16980353181) (lf 9076870025646728658970) (lf 16980353181) (lf 16980353181)) (lf 3326211)) (node (node (lf 10773132750418740527108) (lf 9371927859933582409756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 17248977012) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033337000) (lf 135251876560946) (lf 131957033337000) (lf 131957033337000)) (lf 3309875)) (node (node (lf 16174686377) (lf 9297996778346138517550) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 115458116829196) (lf 5436465169) (lf 5436465169)) (node (lf 2056439) (lf 1107993268392083524) (lf 2056439) (lf 2056439)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 1117009263874179107) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126003273486450842) (lf 9372081014206750490710) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626206978131) (lf 1107993268392067094) (lf 67626206978131) (lf 67626206978131)) (lf 68727732019261)) (node (node (lf 120409073901723) (lf 6862900449926877265948) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105505) (lf 10335035418) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 134151425392676) (lf 14967038159) (lf 14967038159)) (lf 3457297)) (node (node (lf 128104984289445) (lf 7379535385880762466334) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388921925) (lf 1157536168062566468) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 16375513158) (lf 62129722466349) (lf 62129722466349)) (lf 3178821)) (node (node (lf 11363464596172608782372) (lf 9371864822732938641460) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1728595) (lf 311310) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 9224416983027188301898) (lf 16980549845) (lf 16980549845)) (lf 3244399))) (node (node (node (lf 43432789794827) (lf 5829855753602429288464) (lf 43432789794827) (lf 43432789794827)) (node (lf 16980091061) (lf 137449759055994) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 1125984577425555482) (lf 121510733373595) (lf 121510733373595)) (lf 69826975227999)) (node (node (lf 17044242358287) (lf 8043555121041219354652) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391109) (lf 141303082745894) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 9224480012531250675748) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375389)) (node (node (lf 130304812884133) (lf 8043735266125826129950) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629963) (lf 1157555959674814538) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129856700463) (lf 129757942218856) (lf 62129856700463) (lf 62129856700463)) (lf 3539273)) (node (node (lf 65424767508503) (lf 8043681238323460374586) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368595) (lf 1107983372787269646) (lf 14564368595) (lf 14564368595)) (lf 1684415537855774774) (lf 3309943)))) (node (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 8120639513) (lf 8855365006862502707272) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 945840589646282774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 113643749955257345633878072)) (node (node (lf 116560313417880) (lf 8043618164838932889616) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819226783) (lf 1056782) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1071941381092065306) (lf 8389369941) (lf 8389369941)) (lf 2105593)) (node (node (lf 1319069) (lf 9371783744745506291740) (lf 1319069) (lf 1319069)) (node (lf 128107132035269) (lf 15570108449) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 134148203790374) (lf 62129453998121) (lf 62129453998121)) (lf 3457321)) (node (node (lf 3288719401) (lf 9372026945722454507560) (lf 3288719401) (lf 3288719401)) (node (lf 52232104501263) (lf 9395421196) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225898279995991998988336) (lf 1125997771565350962) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359063))) (node (node (node (lf 5033287691) (lf 1116991671687872547) (lf 5033287691) (lf 5033287691)) (node (lf 67624193450011) (lf 9150666037728258162766) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 14093533206) (lf 8120901657) (lf 8120901657)) (lf 13946297033705294348346)) (node (node (lf 17044376608779) (lf 7527046284777389129752) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564849) (lf 10805100566) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 801730896981180452) (lf 8523604059) (lf 8523604059)) (lf 3482023)) (node (node (lf 12081004709) (lf 6862963501421172195358) (lf 12081004709) (lf 12081004709)) (node (lf 99740291233317385855918146) (lf 17248993398) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255283307) (lf 115461874925636) (lf 8255283307) (lf 8255283307)) (lf 3506485)) (node (node (lf 11289668611578937106466) (lf 9150485876150976970798) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965257) (lf 134149814779916) (lf 7583965257) (lf 7583965257)) (node (lf 2056371) (lf 1044946171204288582) (lf 2056371) (lf 2056371)) (lf 3260771))) (node (node (node (lf 112711552868493) (lf 1080983764853276707) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124061) (lf 9298276025712291807322) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195859) (lf 137447141326870) (lf 67626341195859) (lf 67626341195859)) (lf 114852675792889672658419772)) (node (node (lf 119859250954395) (lf 7822131141761518780444) (lf 119859250954395) (lf 119859250954395)) (node (lf 614467) (lf 1157559254988521498) (lf 614467) (lf 614467)) (node (lf 14966972575) (lf 9076599815166644076580) (lf 14966972575) (lf 14966972575)) (lf 3227927)) (node (node (lf 15637881001) (lf 7896044219945569435678) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 1157560357318737988) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 127556905664586) (lf 139104396091597) (lf 139104396091597)) (lf 3293509)) (node (node (lf 12685058227) (lf 9371783759039157452854) (lf 12685058227) (lf 12685058227)) (node (lf 1522266157712302146) (lf 13556596750) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 9224444021117626990696) (lf 139104933028021) (lf 139104933028021)) (lf 3441009))) (node (node (node (lf 9961593105863934074890) (lf 7895891089861657165840) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228341815) (lf 9395511308) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356811) (lf 111061009776666) (lf 138003676356811) (lf 138003676356811)) (lf 115457138711701987074490430)) (node (node (lf 52228882915343) (lf 8043564128240474112028) (lf 52228882915343) (lf 52228882915343)) (node (lf 14228750533) (lf 11946696754) (lf 14228750533) (lf 14228750533)) (node (lf 2105567) (lf 13556596774) (lf 2105567) (lf 2105567)) (lf 3490077)) (node (node (lf 1062946280693858444) (lf 9298140884738121613342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 1157559258746617938) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438094895) (lf 137454523727976) (lf 69826438094895) (lf 69826438094895)) (lf 3260747)) (node (node (lf 65424633258007) (lf 8855364999165921312826) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 127550328717326) (lf 16443416787) (lf 16443416787)) (lf 140204444672215) (lf 3424633)))) (node (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 16711622839) (lf 9372081006510169096264) (lf 16711622839) (lf 16711622839)) (node (lf 122060287959250) (lf 1125984577425457174) (lf 122060287959250) (lf 122060287959250)) (lf 9445854497302006923448)) (node (node (lf 47832447049751) (lf 9372026932528314974224) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 141300800765966) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 9224281848650087874586) (lf 8389369885) (lf 8389369885)) (lf 3195139)) (node (node (lf 319523) (lf 8855355975473992138780) (lf 319523) (lf 319523)) (node (lf 15638012101) (lf 15839010924) (lf 15638012101) (lf 15638012101)) (node (lf 1621357445551554600) (lf 107764085456946) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506477)) (node (node (lf 3288670225) (lf 7527172396562072010796) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491851) (lf 9002704739286475030540) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192074417) (lf 9224471013028577312818) (lf 132507192074417) (lf 132507192074417)) (lf 3391835))) (node (node (node (lf 42334217674763) (lf 1116992771199623222) (lf 42334217674763) (lf 42334217674763)) (node (lf 138001394393243) (lf 9372081009808703979598) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 16375513110) (lf 14564384921) (lf 14564384921)) (lf 140204578660539)) (node (node (lf 32437673615371) (lf 9371864807339775852568) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548465) (lf 129753177489430) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 97867541135396) (lf 6376054815) (lf 6376054815)) (lf 3178765)) (node (node (lf 1384489) (lf 6862972508620426952734) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 17249026170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 134153572876356) (lf 8255266891) (lf 8255266891)) (lf 3350935)) (node (node (lf 102816619602099) (lf 9150512897748741242926) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 1044912086343794700) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 1107996566926999622) (lf 68727597867093) (lf 68727597867093)) (lf 3211625))) (node (node (node (lf 112161729937549) (lf 1135039055815114819) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107765) (lf 9372081028500401651824) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 1126030756914511894) (lf 50033349713947) (lf 50033349713947)) (lf 139105067245805)) (node (node (lf 10478164998020239958042) (lf 9150296715071022415900) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 42336097181701) (lf 11007172644) (lf 42336097181701) (lf 42336097181701)) (node (lf 778321) (lf 7748542328248197529636) (lf 778321) (lf 778321)) (lf 3375385)) (node (node (lf 33538124849165) (lf 9297996769550045495326) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 129753177489478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168844) (lf 135253487173706) (lf 138554573168844) (lf 138554573168844)) (lf 3227975)) (node (node (lf 16443187381) (lf 9371900852629469298742) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 15972810766) (lf 119861130461395) (lf 119861130461395)) (lf 2023543) (lf 3539313))) (node (node (node (lf 10035389090458612408332) (lf 7895909104260166680592) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228309039) (lf 88520081850380) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 134150754304026) (lf 120410684874907) (lf 120410684874907)) (lf 140204310388959)) (node (node (lf 86441664369572614550798358) (lf 7896026204447548293148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468216364308684866) (lf 17248583748) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105565) (lf 15972810790) (lf 2105565) (lf 2105565)) (lf 3178789)) (node (node (lf 1433647) (lf 7379481348182792060968) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1157554862176436328) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735727) (lf 137454792163436) (lf 140203907735727) (lf 140203907735727)) (lf 3457357)) (node (node (lf 1107989974287311026) (lf 9371909862027747311674) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16443416773) (lf 1044946171204288526) (lf 16443416773) (lf 16443416773)) (lf 17114783927) (lf 3539321)))) (node (node (node (node (lf 13490135185) (lf 1143997876692082712) (lf 13490135185) (lf 13490135185)) (node (lf 12416524441) (lf 9150666036628746534988) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 311318) (lf 5973401673) (lf 5973401673)) (lf 69827377979483)) (node (node (lf 1252047979033116695) (lf 6715317487938654404632) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 499769) (lf 134151224066062) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 9003056027753991962650) (lf 14832804045) (lf 14832804045)) (lf 3260675)) (node (node (lf 29139809902597) (lf 8043744272225569259548) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829174317131) (lf 17248927854) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789159081) (lf 127555295051826) (lf 132506789159081) (lf 132506789159081)) (lf 3162419)) (node (node (lf 16174686383) (lf 9298140892434703007788) (lf 16174686383) (lf 16174686383)) (node (lf 130856783577295) (lf 97865930522636) (lf 130856783577295) (lf 130856783577295)) (node (lf 2023669) (lf 1044942872669372484) (lf 2023669) (lf 2023669)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 981886979388497978) (lf 24740957921293) (lf 24740957921293)) (node (lf 855787295844221082) (lf 9371927891819419615318) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 945853783786012694) (lf 16711885001) (lf 16711885001)) (lf 68727732084845)) (node (node (lf 10404224882845128286218) (lf 6346391615862070296604) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515681) (lf 141303619682326) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 115459727441956) (lf 14967070935) (lf 14967070935)) (lf 3260687)) (node (node (lf 57727649128487) (lf 6863008537417445982238) (lf 57727649128487) (lf 57727649128487)) (node (lf 13826097355) (lf 1157554858552557618) (lf 13826097355) (lf 13826097355)) (node (lf 68726792478765) (lf 14093533254) (lf 68726792478765) (lf 68726792478765)) (lf 3473729)) (node (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 137447140933646) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 1126027458379579462) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3457387))) (node (node (node (lf 25840603766799) (lf 1135043453861691459) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 2105377) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 10335076378) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513899808129212)) (node (node (lf 121506572230797) (lf 8043537106642709839900) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953832472922519257092) (lf 1318950) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1056857) (lf 8707809048879858073636) (lf 1056857) (lf 1056857)) (lf 3490073)) (node (node (lf 97318390243469) (lf 8043699237328807100446) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 135250735710278) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 130855977467986) (lf 1957999) (lf 1957999)) (lf 3408201)) (node (node (lf 1499191) (lf 9371927874227233570870) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 97861232902158) (lf 64327135158341) (lf 64327135158341)) (lf 69826975031351) (lf 3162487))) (node (node (node (lf 12147990681) (lf 7526983229984559317008) (lf 12147990681) (lf 12147990681)) (node (lf 8523341871) (lf 1098966829160628236) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 7748434236359582302234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881518900173848766)) (node (node (lf 999903581619609754) (lf 7527109337371195686940) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120453701) (lf 13556596769) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 882803388063301670) (lf 1777825) (lf 1777825)) (lf 3326245)) (node (node (lf 11142328850567662002190) (lf 9371765736944066543656) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8707854109071898083468) (lf 1157559260491448428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654084812974) (lf 135256305746036) (lf 139654084812974) (lf 139654084812974)) (lf 3162451)) (node (node (lf 135252682399922) (lf 9371927876426256826426) (lf 135252682399922) (lf 135252682399922)) (node (lf 52232641470535) (lf 1071984262045827086) (lf 52232641470535) (lf 52232641470535)) (lf 2039929) (lf 3277179))))) (node (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 8120639541) (lf 9150503904843137646664) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 10334978070) (lf 65426780905495) (lf 65426780905495)) (lf 66528306077753)) (node (node (lf 14228357272) (lf 7895981161854204739600) (lf 14228357272) (lf 14228357272)) (node (lf 17114325179) (lf 10804838414) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 882790194058133530) (lf 8389369947) (lf 8389369947)) (lf 1056881)) (node (node (lf 270361) (lf 8855274910680699322396) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877828) (lf 14094180434) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 115454224416806) (lf 1908841) (lf 1908841)) (lf 3326247)) (node (node (lf 130854635831471) (lf 9371864816135868874792) (lf 130854635831471) (lf 130854635831471)) (node (lf 43435743043599) (lf 1157562559563251828) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 1044932977064722482) (lf 62129856946281) (lf 62129856946281)) (lf 3342675))) (node (node (node (lf 1812045835) (lf 1116979577060089886) (lf 1812045835) (lf 1812045835)) (node (lf 67624059232283) (lf 8855392031758801862734) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 13153894422) (lf 5973385241) (lf 5973385241)) (lf 69827243499579)) (node (node (lf 1261056277933719577) (lf 6862900447727854010392) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 96718788214909369626001440) (lf 270358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 9224443978236673507354) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9372026939125384740892) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081278475) (lf 16509747233) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355079848104) (lf 137450899849266) (lf 136355079848104) (lf 136355079848104)) (lf 3326259)) (node (node (lf 16174686353) (lf 9371783754641110941742) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 127552744914956) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 1126007667170000964) (lf 2023635) (lf 2023635)) (lf 3162467))) (node (node (node (lf 81000834017453136196747268) (lf 1117010363385823267) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1126004372998078618) (lf 9150666044325327929434) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278171) (lf 111055641034774) (lf 51133398278171) (lf 51133398278171)) (lf 68727329366109)) (node (node (lf 102265185861787) (lf 7379409283991684235292) (lf 102265185861787) (lf 102265185861787)) (node (lf 9445588753034933305504) (lf 10805788698) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 135250937036836) (lf 17114587351) (lf 17114587351)) (lf 3490065)) (node (node (lf 12416524453) (lf 7527109338470707314718) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162635) (lf 1157552660737228868) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 16509747270) (lf 68726792233005) (lf 68726792233005)) (lf 3195205)) (node (node (lf 11363716799950966136882) (lf 8855364995867386429492) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 11945787406) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549813) (lf 9003083075740035301450) (lf 16980549813) (lf 16980549813)) (lf 3285391))) (node (node (node (lf 43433863536651) (lf 6346364587667236257808) (lf 43433863536651) (lf 43433863536651)) (node (lf 12684992669) (lf 141296639524876) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139035) (lf 97866870046746) (lf 138003542139035) (lf 138003542139035)) (lf 115457138711704186634747966)) (node (node (lf 34636696870935) (lf 9297933718055750565916) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561924391109) (lf 135250735710246) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 11945787430) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 130303739076749) (lf 8043744273325080887326) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 1157559258209747018) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324303) (lf 130857453863016) (lf 69826438324303) (lf 69826438324303)) (lf 3162443)) (node (node (lf 34638307680295) (lf 8043699252721969889338) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 107756837699598) (lf 121510330785989) (lf 121510330785989)) (lf 17114800375) (lf 3342711)))) (node (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 9150512912042392404040) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1044919782924828694) (lf 135804250415315) (lf 135804250415315)) (lf 136905775554793)) (node (node (lf 30238650343447) (lf 7600977371862391160848) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 2105358) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1098962979258941466) (lf 6241820701) (lf 6241820701)) (lf 2105585)) (node (node (lf 1319065) (lf 8043681221830785957916) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 15570575464) (lf 14027399365) (lf 14027399365)) (node (lf 66527500509225) (lf 135247849635878) (lf 66527500509225) (lf 66527500509225)) (lf 3506473)) (node (node (lf 3288719377) (lf 9372080988917983051816) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 76970511745036) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 8781560004074392862770) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3424599))) (node (node (node (lf 5033385995) (lf 1144013269854871604) (lf 5033385995) (lf 5033385995)) (node (lf 67623924949019) (lf 9298239990318203011150) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 15570108438) (lf 14564384981) (lf 14564384981)) (lf 17114833147)) (node (node (lf 32437673631771) (lf 9371765728147973521432) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 141300800765974) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 90164651409444) (lf 6376087583) (lf 6376087583)) (lf 3514795)) (node (node (lf 1324083581899038754) (lf 7527046288075924013086) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 99739700883462732043010058) (lf 16778215457) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 127556503011396) (lf 7315742795) (lf 7315742795)) (lf 3359031)) (node (node (lf 1378131176279400482) (lf 9371846805035894243374) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436416017) (lf 135249326424076) (lf 5436416017) (lf 5436416017)) (node (lf 1728691) (lf 1062960569982206022) (lf 1728691) (lf 1728691)) (lf 3309923))) (node (node (node (lf 112711552966797) (lf 1117012562409111587) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107771) (lf 9372063002007264231514) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 1071967769371164694) (lf 52232909905947) (lf 52232909905947)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1125984577425514522) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 9224173767756588924964) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 1044936280432255140) (lf 8043618172535514284062) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 59929625469003) (lf 141300800766022) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091565) (lf 129755928952906) (lf 139104396091565) (lf 139104396091565)) (lf 3342661)) (node (node (lf 12148170917) (lf 9371846809433940754486) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846519874) (lf 14093533198) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 9224471046013926146158) (lf 136905641074869) (lf 136905641074869)) (lf 3457393))) (node (node (node (lf 9961593105864873598986) (lf 5829873768000938803216) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4228341807) (lf 10805673996) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 115459056353306) (lf 122610245001371) (lf 122610245001371)) (lf 140204578889967)) (node (node (lf 52231030431771) (lf 6862999529118679597084) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 17248436274) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 14093533222) (lf 1826977) (lf 1826977)) (lf 3359007)) (node (node (lf 1062952877965025420) (lf 9371927861033094037534) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323533) (lf 1108000967859552338) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143666798638) (lf 130857722298476) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3293515)) (node (node (lf 65424633159703) (lf 8043735281518988918842) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368581) (lf 135247849635854) (lf 14564368581) (lf 14564368581)) (lf 140204444672183) (lf 3449251)))) (node (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 12416622761) (lf 8855365009061525962828) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 11006148630) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445854496202495295672)) (node (node (lf 1252030385236410391) (lf 9372080975723843518480) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 516153) (lf 115459526115342) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 8560235090792355086362) (lf 14832853205) (lf 14832853205)) (lf 3219847)) (node (node (lf 417827) (lf 9371864809538799108124) (lf 417827) (lf 417827)) (node (lf 15638143177) (lf 15838748780) (lf 15638143177) (lf 15638143177)) (node (lf 1621361843598065704) (lf 11945951282) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522861)) (node (node (lf 7583703081) (lf 7600977387255553949740) (lf 7583703081) (lf 7583703081)) (node (lf 1071978771065200842) (lf 90169349013516) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9445818464107209818288) (lf 9224480020227832070194) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3318163))) (node (node (node (lf 15944059559941) (lf 1135007169977540662) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015911276699) (lf 9372026969911710318676) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 16509747222) (lf 14564368585) (lf 14564368585)) (lf 16846119099)) (node (node (lf 50029859659787) (lf 9372026936926361485336) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548449) (lf 141303082745878) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 107763145932836) (lf 8523604047) (lf 8523604047)) (lf 3244301)) (node (node (lf 26940786663461) (lf 8043564129339985739806) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 97867339972658) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992209000642732106) (lf 135253084520516) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3375425)) (node (node (lf 12282405043) (lf 9150666020136072118318) (lf 12282405043) (lf 12282405043)) (node (lf 16174948559) (lf 1098955282677547020) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 1126010965704917062) (lf 68727597867061) (lf 68727597867061)) (lf 3260777))) (node (node (node (lf 112161730035853) (lf 1144046255204073507) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094009373) (lf 9372081032898448162936) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 1126035154961088534) (lf 67626072694811) (lf 67626072694811)) (lf 139105067180221)) (node (node (lf 85837127663781805736280076) (lf 9297870667660967264284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734143692805) (lf 11006910500) (lf 46734143692805) (lf 46734143692805)) (node (lf 761945) (lf 8560199067492894195748) (lf 761945) (lf 761945)) (lf 3408153)) (node (node (lf 59927477723173) (lf 9371783745845017919518) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 141303082745926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 138554573168812) (lf 137452510462026) (lf 138554573168812) (lf 138554573168812)) (lf 3260743)) (node (node (lf 12685058213) (lf 8043744286519220420662) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 16375513102) (lf 1744981) (lf 1744981)) (lf 69827109511255) (lf 3178869))) (node (node (node (lf 11879456909) (lf 8043483056850111528976) (lf 11879456909) (lf 11879456909)) (node (lf 4228309023) (lf 945844441829752844) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 135250265948186) (lf 138003407855771) (lf 138003407855771)) (lf 140204310388927)) (node (node (lf 86441664369572614550765582) (lf 8043600157037493141532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762355195970) (lf 573473) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810593) (lf 16375513126) (lf 1810593) (lf 1810593)) (lf 3195173)) (node (node (lf 26941189316623) (lf 7600842277067709333544) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1157559260223012968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191861423) (lf 134156391448686) (lf 132507191861423) (lf 132507191861423)) (lf 3490125)) (node (node (lf 1107989974287311026) (lf 8855419042361449857082) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9003002018649834406084) (lf 1071967769371164686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871) (lf 3187075)))) (node (node (node (node (lf 13490266257) (lf 711654507528044572) (lf 13490266257) (lf 13490266257)) (node (lf 16711622825) (lf 9372026965513663807564) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 4697931798) (lf 8120901719) (lf 8120901719)) (lf 69827377979451)) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 141303619682318) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 9224416956638909235226) (lf 16980353237) (lf 16980353237)) (lf 3285391)) (node (node (lf 10773132750418941878306) (lf 8855419025868775440412) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 58829979623499) (lf 16375513121) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835670185) (lf 129754318340146) (lf 136904835670185) (lf 136904835670185)) (lf 3195187)) (node (node (lf 11879686313) (lf 9372026947921477763116) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 107761535320076) (lf 5436465229) (lf 5436465229)) (node (lf 2056437) (lf 1062957271447289924) (lf 2056437) (lf 2056437)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 1080976068271767587) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065261234) (lf 9298239994716249522262) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564270233) (lf 1125997771565187094) (lf 14564270233) (lf 14564270233)) (lf 68727732084829)) (node (node (lf 10404368998033204142090) (lf 6420178592157042720796) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105529) (lf 135250735710230) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 127554355527716) (lf 14967070927) (lf 14967070927)) (lf 3375377)) (node (node (lf 57728185999399) (lf 7896026205547059920926) (lf 57728185999399) (lf 57728185999399)) (node (lf 14631403723) (lf 1157559256599134258) (lf 14631403723) (lf 14631403723)) (node (lf 59930564993069) (lf 15570108486) (lf 59930564993069) (lf 59930564993069)) (lf 3506497)) (node (node (lf 33538661834789) (lf 9371765743541136310324) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 10334978062) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 1126034055449444422) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3178861))) (node (node (node (lf 43432789811215) (lf 1144050653250650147) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 141302814277665) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 84667093270554) (lf 121510733439179) (lf 121510733439179)) (lf 9445872510601273245884)) (node (node (lf 14832345229) (lf 6862963500321660567580) (lf 14832345229) (lf 14832345229)) (node (lf 11953868501719538221060) (lf 2105382) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 729121) (lf 9002956954059747770404) (lf 729121) (lf 729121)) (lf 3522841)) (node (node (lf 130304007577765) (lf 8855355976573503766558) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849541) (lf 1157540566511796298) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574827) (lf 134154512400466) (lf 69826572574827) (lf 69826572574827)) (lf 3424585)) (node (node (lf 31339772796951) (lf 9372026953419035902006) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262711230546) (lf 909824986230177806) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1684415537923154006) (lf 3211639))) (node (node (node (lf 14295474329) (lf 7600770206279531741200) (lf 14295474329) (lf 14295474329)) (node (lf 8523341855) (lf 1157559254048997388) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 8560090975604278968346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473)) (node (node (lf 122058542678175) (lf 7600896313666168111132) (lf 122058542678175) (lf 122058542678175)) (node (lf 48933166964805) (lf 13557309514) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 945863679390810150) (lf 2105553) (lf 2105553)) (lf 3211559)) (node (node (lf 12752126127) (lf 8043618178033072422952) (lf 12752126127) (lf 12752126127)) (node (lf 1695823) (lf 1108015261510713452) (lf 1695823) (lf 1695823)) (node (lf 131957436039342) (lf 137455329034356) (lf 131957436039342) (lf 131957436039342)) (lf 3195219)) (node (node (lf 3825655861) (lf 9298239979323086733370) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907539) (lf 1126027458379579406) (lf 65427317907539) (lf 65427317907539)) (lf 66528440393833) (lf 3375485))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3506557) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 3825541145) (lf 9298077857433082495048) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 801725399422943254) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 113643749955258445950812216)) (node (node (lf 14228553880) (lf 7896026197850478526480) (lf 14228553880) (lf 14228553880)) (node (lf 12819292319) (lf 270350) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1044919782925189146) (lf 6241869853) (lf 6241869853)) (lf 2105599)) (node (node (lf 270353) (lf 9150422815860589019164) (lf 270353) (lf 270353)) (node (lf 12101532535098593321030) (lf 14093918290) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 129749620408358) (lf 66528037642313) (lf 66528037642313)) (lf 3408169)) (node (node (lf 15973466287) (lf 8855364989270316662824) (lf 15973466287) (lf 15973466287)) (node (lf 52232104534031) (lf 1126035157578367094) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722695729) (lf 1062947375842639922) (lf 62129722695729) (lf 62129722695729)) (lf 3391829))) (node (node (node (lf 5033271307) (lf 1144001175226966046) (lf 5033271307) (lf 5033271307)) (node (lf 34638576115739) (lf 8855401038958056620110) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901705) (lf 573462) (lf 8120901705) (lf 8120901705)) (lf 67627146502203)) (node (node (lf 1777817) (lf 7895918115857467949080) (lf 1777817) (lf 1777817)) (node (lf 1564861) (lf 1318934) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 9224470999834437779482) (lf 6376087639) (lf 6376087639)) (lf 3416479)) (node (node (lf 11544101029) (lf 6862945487022662680606) (lf 11544101029) (lf 11544101029)) (node (lf 58829174300683) (lf 16510099574) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621220008) (lf 13153910852) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391797)) (node (node (lf 1466419) (lf 7600959373956556062766) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 129751768203276) (lf 7583965261) (lf 7583965261)) (node (lf 2023603) (lf 7748542345840383574084) (lf 2023603) (lf 2023603)) (lf 3195235))) (node (node (node (lf 95118293082253) (lf 1135024762163740739) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094124085) (lf 9298239996915272777818) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 127550328717334) (lf 67626206978075) (lf 67626206978075)) (lf 68727329366077)) (node (node (lf 119857371906203) (lf 7526983236581629083676) (lf 119857371906203) (lf 119857371906203)) (node (lf 565315) (lf 909815645750247450) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 137449960325156) (lf 14967038111) (lf 14967038111)) (lf 3522833)) (node (node (lf 128105521160357) (lf 7600896314765679738910) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458688581) (lf 1157554859760517188) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 16778215494) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227973)) (node (node (lf 11363716799950966136868) (lf 9372026952319524274228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 12470404365078758056002) (lf 13153894414) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16443416757) (lf 9076870052035007725642) (lf 16443416757) (lf 16443416757)) (lf 3375473))) (node (node (node (lf 43433863667727) (lf 6715299469142098378768) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091053) (lf 738678858970333196) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 107762474844186) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711704186634616894)) (node (node (lf 52228882915351) (lf 6715398554930970476572) (lf 52228882915351) (lf 52228882915351)) (node (lf 13691846853) (lf 141303753916454) (lf 13691846853) (lf 13691846853)) (node (lf 1827033) (lf 13153894438) (lf 1827033) (lf 1827033)) (lf 3440925)) (node (node (lf 846773498580074636) (lf 8855419026968287068190) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130305886871693) (lf 1157560357721391178) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 134155988795496) (lf 69826438324271) (lf 69826438324271)) (lf 3195211)) (node (node (lf 30239992635415) (lf 8855355991966666555450) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804051) (lf 909834881834975246) (lf 14832804051) (lf 14832804051)) (lf 16712130775) (lf 3375481)))) (node (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 12416639145) (lf 9371873840927309676616) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1071941381091704854) (lf 135804653068499) (lf 135804653068499)) (lf 9445854497302812360920)) (node (node (lf 47830836387863) (lf 7896125277042280857616) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 141299189956622) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1107970178647900186) (lf 8389369933) (lf 8389369933)) (lf 3162371)) (node (node (lf 1319057) (lf 7600977378459460927516) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 15570313320) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098120) (lf 1071967769371164710) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522857)) (node (node (lf 3288702993) (lf 9371765739143089799212) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 84671790792716) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279994892218925104) (lf 9002920932959310135346) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539287))) (node (node (node (lf 1155085) (lf 954863182198366262) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025091610) (lf 9372026966613175435342) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 15838576662) (lf 14564384969) (lf 14564384969)) (lf 16980598971)) (node (node (lf 50029859676187) (lf 8043618169236979400728) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 127554154201110) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 945846087204519972) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 1324087979945549858) (lf 7895981169550786134046) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 99740291179273090748661770) (lf 16778535034) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255299691) (lf 129755526299716) (lf 8255299691) (lf 8255299691)) (lf 3359035)) (node (node (lf 1378133375302656034) (lf 7896134300734210031662) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965201) (lf 137448349712396) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163149123762) (lf 1071967769371164742) (lf 1126035163149123762) (lf 1126035163149123762)) (lf 3342691))) (node (node (node (lf 94568470151309) (lf 1144034160575987779) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094074925) (lf 9298276037806919712880) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 1107996566926999574) (lf 67626341195803) (lf 67626341195803)) (lf 114852675792889672121417788)) (node (node (lf 33537051025421) (lf 8043492070646436053020) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 1125984577896005658) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 7453367401470543560740) (lf 778333) (lf 778333)) (lf 3293463)) (node (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 115459526115398) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 130855440597066) (lf 132507057627309) (lf 132507057627309)) (lf 3162439)) (node (node (lf 16443154611) (lf 9371864823832450269238) (lf 16443154611) (lf 16443154611)) (node (lf 120410953392339) (lf 15570108430) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 9224480053213180903534) (lf 139104664330421) (lf 139104664330421)) (lf 3482023))) (node (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 9396297740) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356763) (lf 127553684439066) (lf 138003676356763) (lf 138003676356763)) (lf 140204578824415)) (node (node (lf 34636696838159) (lf 8043591149838238384156) (lf 34636696838159) (lf 34636696838159)) (node (lf 12027664488512367419458) (lf 13153894433) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810649) (lf 15570108454) (lf 1810649) (lf 1810649)) (lf 3440927)) (node (node (lf 1062952877763625100) (lf 9372026940224896368670) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 1157560358258262098) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538449985582) (lf 134156257230956) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342667)) (node (node (lf 93696104730989123407855638) (lf 8043744288718243676218) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449557) (lf 137447141326862) (lf 16443449557) (lf 16443449557)) (lf 136905775308983) (lf 3473785)))) (node (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 12416622745) (lf 9371900864724097204300) (lf 12416622745) (lf 12416622745)) (node (lf 135254830153943) (lf 801730896981164054) (lf 135254830153943) (lf 135254830153943)) (lf 2056315)) (node (node (lf 1252047977422454807) (lf 5829873772398985314328) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516145) (lf 141302814277646) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 9002956948562189631514) (lf 14832853197) (lf 14832853197)) (lf 3227907)) (node (node (lf 1351717) (lf 8043708243428550230044) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045380) (lf 17248911468) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803273) (lf 111062620389426) (lf 136905372803273) (lf 136905372803273)) (lf 3359023)) (node (node (lf 7583703057) (lf 9371864818334892130348) (lf 7583703057) (lf 7583703057)) (node (lf 122059751022794) (lf 9395552268) (lf 122059751022794) (lf 122059751022794)) (node (lf 9445818464106941382832) (lf 909834881834991684) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3375457))) (node (node (node (lf 24740152582149) (lf 1144014369366392867) (lf 24740152582149) (lf 24740152582149)) (node (lf 138001528610971) (lf 8855419057754612645974) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885013) (lf 16778215446) (lf 16711885013) (lf 16711885013)) (lf 1144052860663316666)) (node (node (lf 50031738740763) (lf 9372080980121890029592) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105533) (lf 130852689133590) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 11006427172) (lf 6375989279) (lf 6375989279)) (lf 3211535)) (node (node (lf 31338833174565) (lf 6862999530218191224862) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860593524939) (lf 945853789087875122) (lf 119860593524939) (lf 119860593524939)) (node (lf 1941613) (lf 137452107808836) (lf 1941613) (lf 1941613)) (lf 3408193)) (node (node (lf 12550840499) (lf 9372026949020989390894) (lf 12550840499) (lf 12550840499)) (node (lf 14027448465) (lf 180238) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 1071984262045827142) (lf 66528305913909) (lf 66528305913909)) (lf 3309929))) (node (node (node (lf 918828892453732493) (lf 1144046255204073539) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107757) (lf 88520082333708) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 90170288537626) (lf 67626072629275) (lf 67626072629275)) (lf 9445872513900345131228)) (node (node (lf 10478164998020239958028) (lf 9371657643955939688476) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 46734412128261) (lf 1157559255659610148) (lf 46734412128261) (lf 46734412128261)) (node (lf 761937) (lf 9002920925262728740900) (lf 761937) (lf 761937)) (lf 3424537)) (node (node (lf 59926403915789) (lf 8043681222930297585694) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 141303216980038) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957301805228) (lf 127557442535506) (lf 131957301805228) (lf 131957301805228)) (lf 3293511)) (node (node (lf 16443154597) (lf 9298122883533751631926) (lf 16443154597) (lf 16443154597)) (node (lf 48933972369477) (lf 16509747214) (lf 48933972369477) (lf 48933972369477)) (lf 69827109511223) (lf 3277173))) (node (node (node (lf 14026940557) (lf 6346391609265000529936) (lf 14026940557) (lf 14026940557)) (node (lf 8523341879) (lf 1157540562351046668) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 137449289236506) (lf 138003407790235) (lf 138003407790235)) (lf 9445881521099733975230)) (node (node (lf 122056529404058) (lf 9371765730346996776988) (lf 122056529404058) (lf 122056529404058)) (node (lf 1468220762757849154) (lf 1318982) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777873) (lf 16509747238) (lf 1777873) (lf 1777873)) (lf 3260709)) (node (node (lf 34637770711055) (lf 8855220874082240544808) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1126027460996972648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773255855) (lf 135255903092846) (lf 140203773255855) (lf 140203773255855)) (lf 3539277)) (node (node (lf 135252279746738) (lf 9150566947541339553850) (lf 135252279746738) (lf 135252279746738)) (node (lf 1761367) (lf 1107996566926999566) (lf 1761367) (lf 1761367)) (lf 140204310192311) (lf 3219847)))) (node (node (node (node (lf 13490266265) (lf 837755297094647836) (lf 13490266265) (lf 13490266265)) (node (lf 16711622809) (lf 9298276018015710412876) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 115454224154646) (lf 5973401625) (lf 5973401625)) (lf 68727732002907)) (node (node (lf 1261038684137005078) (lf 7526974227183351070744) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 466993) (lf 135250735710222) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 9003074042152501477402) (lf 16980353229) (lf 16980353229)) (lf 3293443)) (node (node (lf 10773096719422698307588) (lf 9150566931048665137180) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50032947060747) (lf 16375881844) (lf 50032947060747) (lf 50032947060747)) (node (lf 136355549880520) (lf 130853829984306) (lf 136355549880520) (lf 136355549880520)) (lf 3227955)) (node (node (lf 11879686289) (lf 9372080991117006307372) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9395814412) (lf 5436465225) (lf 5436465225)) (node (lf 2007251) (lf 1071964470836248644) (lf 2007251) (lf 2007251)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 1080976068271767619) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150620029082) (lf 9372026971011221946454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 107756837699606) (lf 16711884953) (lf 16711884953)) (lf 68727732084797)) (node (node (lf 10404369013426501148682) (lf 6641539521041959993372) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1450145) (lf 141303753916438) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 129753378816036) (lf 17114587355) (lf 17114587355)) (lf 3408145)) (node (node (lf 10920940896786848227364) (lf 8043600158137004769310) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14631420107) (lf 1107983375673507890) (lf 14631420107) (lf 14631420107)) (node (lf 68727060930637) (lf 15838576710) (lf 68727060930637) (lf 68727060930637)) (lf 3522881)) (node (node (lf 64324987412517) (lf 8043618184630142189620) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 84667093172238) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 8781695125257353756746) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244397))) (node (node (node (lf 43433863553039) (lf 1144052852273938499) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058221) (lf 141303082745889) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 1044919782924927002) (lf 121510733439131) (lf 121510733439131)) (lf 2089087)) (node (node (lf 8117414157133615939724) (lf 7527046286976412385308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953868503918561476612) (lf 10805100582) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1056849) (lf 9076743930354720194596) (lf 1056849) (lf 1056849)) (lf 3244315)) (node (node (lf 130304007577741) (lf 9371864810638310735902) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1157552661139882058) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 135254024044626) (lf 69826572574799) (lf 69826572574799)) (lf 3457353)) (node (node (lf 31339772698647) (lf 9372062982216054931510) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711230532) (lf 945853783786012686) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1684415537923153974) (lf 3252619))) (node (node (node (lf 14295670937) (lf 7895918111459421437968) (lf 14295670937) (lf 14295670937)) (node (lf 12819325111) (lf 1107974028415385612) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 8707664928194223816730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056895)) (node (node (lf 1318945) (lf 7822257242551085383708) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 13557047370) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 1062957271447273510) (lf 1712289) (lf 1712289)) (lf 3227943)) (node (node (lf 130854635831471) (lf 7527172394363048755240) (lf 130854635831471) (lf 130854635831471)) (node (lf 44535523106831) (lf 1157560360003092588) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788145326) (lf 137455463252086) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3227987)) (node (node (lf 3825655833) (lf 9372026955618059157562) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 1126030756914511886) (lf 65426781003847) (lf 65426781003847)) (lf 66528440393817) (lf 3391869))))) (node (node (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 8120639529) (lf 9371864833728054919240) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 84667093172246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643749955258445145505848)) (node (node (lf 14228553884) (lf 9371765723749927010320) (lf 14228553884) (lf 14228553884)) (node (lf 17114325175) (lf 1318926) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1062934181703106586) (lf 6241820749) (lf 6241820749)) (lf 2105597)) (node (node (lf 1319071) (lf 9297996768450533867548) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321028) (lf 17248698450) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642281) (lf 130849266253862) (lf 66528037642281) (lf 66528037642281)) (lf 3424553)) (node (node (lf 3288719405) (lf 9150512894450206359592) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 9395355660) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991999184944) (lf 1071954575231598642) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3424597))) (node (node (node (lf 1812062219) (lf 837764093187670060) (lf 1812062219) (lf 1812062219)) (node (lf 67624193450035) (lf 9371909873022863589454) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 13556596758) (lf 5973286937) (lf 5973286937)) (lf 13946306041455445885018)) (node (node (lf 1269787) (lf 8043492068447412797464) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 2105366) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 11006165028) (lf 6376087631) (lf 6376087631)) (lf 3449251)) (node (node (lf 12080971941) (lf 8043537107742221467678) (lf 12080971941) (lf 12080971941)) (node (lf 58829979607051) (lf 16509837430) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449976939) (lf 111063828348996) (lf 7449976939) (lf 7449976939)) (lf 3424565)) (node (node (lf 32439284441139) (lf 8855337970971087274030) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 130851279847436) (lf 5436448785) (lf 5436448785)) (node (lf 2056403) (lf 8781560013969997512772) (lf 2056403) (lf 2056403)) (lf 3228003))) (node (node (node (lf 112710479126669) (lf 1144031961552699459) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124077) (lf 9372026973210245202010) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 129749620408342) (lf 52232909905995) (lf 52232909905995)) (lf 114852675792889672658419804)) (node (node (lf 981886983952629915) (lf 7600770212876601507868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 581699) (lf 1157552657918656538) (lf 581699) (lf 581699)) (node (lf 17114587343) (lf 8707664933691781955620) (lf 17114587343) (lf 17114587343)) (lf 3211543)) (node (node (lf 15637749925) (lf 7822257243650597011486) (lf 15637749925) (lf 15637749925)) (node (lf 59928551710789) (lf 1157559257807093828) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845393964) (lf 115462277578826) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3260741)) (node (node (lf 12416622771) (lf 8043618185729653817398) (lf 12416622771) (lf 12416622771)) (node (lf 1522263958689046594) (lf 573454) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 9224480033421971603530) (lf 139104933028053) (lf 139104933028053)) (lf 3408241))) (node (node (node (lf 9961593097067841052682) (lf 7526956208386795044880) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16980091037) (lf 88520081588236) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 10335338522) (lf 122610245066907) (lf 122610245066907)) (lf 115457138711704186097745982)) (node (node (lf 34636696870927) (lf 6862972507520915324956) (lf 34636696870927) (lf 34636696870927)) (node (lf 14228717765) (lf 11945787425) (lf 14228717765) (lf 14228717765)) (node (lf 1827025) (lf 573478) (lf 1827025) (lf 1827025)) (lf 3473693)) (node (node (lf 1062952877965025444) (lf 9150566932148176764958) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323589) (lf 1157554860700041298) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076637231) (lf 135255500439656) (lf 61030076637231) (lf 61030076637231)) (lf 3244363)) (node (node (lf 65424633258023) (lf 8043708259921224646714) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916741) (lf 111055641034766) (lf 14295916741) (lf 14295916741)) (lf 16712130743) (lf 3408249)))) (node (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 12416639129) (lf 9372026963314640552008) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 1098962979258581014) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445854497302812229816)) (node (node (lf 47832447000599) (lf 9371864802941729341456) (lf 47832447000599) (lf 47832447000599)) (node (lf 9371806279240076607646) (lf 10805100558) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 1125984577425817626) (lf 6241755165) (lf 6241755165)) (lf 3187075)) (node (node (lf 303139) (lf 8043699236229295472668) (lf 303139) (lf 303139)) (node (lf 14564270277) (lf 17248878696) (lf 14564270277) (lf 14564270277)) (node (lf 1621361844068098088) (lf 1108000964973576230) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457325)) (node (node (lf 7583703085) (lf 8043618180232095678508) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 6567734521552385032204) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 9224416969833048768562) (lf 132507192107241) (lf 132507192107241)) (lf 3359067))) (node (node (node (lf 15944059559947) (lf 1116992771199516707) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916399648923) (lf 9372062995410194464846) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885015) (lf 15972810774) (lf 16711885015) (lf 16711885015)) (lf 139105067032763)) (node (node (lf 50031738724379) (lf 7896125281440327368728) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 141302814277654) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 1107975676205776932) (lf 8523604055) (lf 8523604055)) (lf 3383707)) (node (node (lf 1324087980348203042) (lf 8043555122140730982430) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 99740291233316286277107722) (lf 16778272890) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960523) (lf 130855037943876) (lf 7449960523) (lf 7449960523)) (lf 3473723)) (node (node (lf 1378133375436873762) (lf 8855364992568851546158) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027448525) (lf 801717704183922700) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 1098989367538040902) (lf 2007157) (lf 2007157)) (lf 3178857))) (node (node (node (lf 112160656195725) (lf 1135039055815114787) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094074909) (lf 9372063014101892137072) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 1126010965704917014) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792886373586534460)) (node (node (lf 51129237069837) (lf 8855148809891132719132) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 11006148641) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 7748515306650433257508) (lf 778329) (lf 778329)) (lf 3326231)) (node (node (lf 26941055082509) (lf 9150422816960100646942) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 141302814277702) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 134153975529546) (lf 139104127393965) (lf 139104127393965)) (lf 3211591)) (node (node (lf 12416622757) (lf 9371873831031705026614) (lf 12416622757) (lf 12416622757)) (node (lf 14698602707) (lf 15838576654) (lf 14698602707) (lf 14698602707)) (lf 1135043461982617780) (lf 3506545))) (node (node (node (lf 10035389090458612408334) (lf 7600761199080276983824) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8523341883) (lf 801729253753634828) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 129752707727386) (lf 138003407855819) (lf 138003407855819)) (lf 140204578824383)) (node (node (lf 52231030431767) (lf 6863008536317934354460) (lf 52231030431767) (lf 52231030431767)) (node (lf 12027664488512367419458) (lf 13154656324) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 15838576678) (lf 1810641) (lf 1810641)) (lf 3490079)) (node (node (lf 8707709976289488437388) (lf 9372080983420424912926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1126015366369067090) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 135255768875116) (lf 140203907735759) (lf 140203907735759)) (lf 3391821)) (node (node (lf 104465954169010) (lf 9298122885732774887482) (lf 104465954169010) (lf 104465954169010)) (node (lf 14832804037) (lf 945866977925742606) (lf 14832804037) (lf 14832804037)) (lf 17114783959) (lf 3506553)))) (node (node (node (node (lf 1646761) (lf 1116976278524944408) (lf 1646761) (lf 1646761)) (node (lf 16711622837) (lf 8855419052257054507084) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 90164651393046) (lf 5973401685) (lf 5973401685)) (lf 69827377979499)) (node (node (lf 1252047979033067543) (lf 6346382606463792283672) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1056831) (lf 129753177489422) (lf 1056831) (lf 1056831)) (node (lf 16980353243) (lf 9224317877447106904090) (lf 16980353243) (lf 16980353243)) (lf 3252619)) (node (node (lf 29140078370853) (lf 8043735265026314502172) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 15973228654) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 115460666966066) (lf 136905372803241) (lf 136905372803241)) (lf 3457327)) (node (node (lf 11879702701) (lf 8855364991469339918380) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065200842) (lf 76970511876108) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9445818463007429755056) (lf 945863679390826564) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3408225))) (node (node (node (lf 42332338626565) (lf 1144014369366499382) (lf 42332338626565) (lf 42332338626565)) (node (lf 138001260109979) (lf 9298140915524447191126) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564368537) (lf 97861232902166) (lf 14564368537) (lf 14564368537)) (lf 2072701)) (node (node (lf 50031738707979) (lf 6198817663272125448220) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515697) (lf 134151224066070) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 111061680865316) (lf 8523603999) (lf 8523603999)) (lf 3244303)) (node (node (lf 57727112241189) (lf 8043591150937750011934) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593524939) (lf 1157540564901183538) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792478797) (lf 13556596806) (lf 68726792478797) (lf 68726792478797)) (lf 3440961)) (node (node (lf 102266796671155) (lf 9372062977818008420398) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 4697800718) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1099005860212703302) (lf 68727329169461) (lf 68727329169461)) (lf 3342697))) (node (node (node (lf 25839664226315) (lf 1135043453861691427) (lf 25839664226315) (lf 25839664226315)) (node (lf 8389107741) (lf 10805583886) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357961242) (lf 8560027925209495666714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345000124)) (node (node (lf 10537361549) (lf 6862945485923151052828) (lf 10537361549) (lf 10537361549)) (node (lf 11953868503918762827842) (lf 311329) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 729169) (lf 9076707901557701165092) (lf 729169) (lf 729169)) (lf 3473689)) (node (node (lf 11068532865974057410572) (lf 7896125284738862252062) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323595) (lf 141303619682374) (lf 130306155323595) (lf 130306155323595)) (node (lf 138554371571884) (lf 129756465823826) (lf 138554371571884) (lf 138554371571884)) (lf 3342663)) (node (node (lf 9002857885867424759972) (lf 9371909859828724056118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 16778215438) (lf 51132995625029) (lf 51132995625029)) (lf 66528440148023) (lf 3309941))) (node (node (node (lf 936845490254913676) (lf 6862900443329807499280) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228243487) (lf 1157554856002420748) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 801725400765317146) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099197104318)) (node (node (lf 999903581619609754) (lf 7379535384781250838556) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1646665) (lf 2105414) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 16778215462) (lf 2105561) (lf 2105561)) (lf 3309861)) (node (node (lf 61026049777679) (lf 9150368779262130241576) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1157555961956515948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654084813006) (lf 137454926381166) (lf 139654084813006) (lf 139654084813006)) (lf 3359055)) (node (node (lf 135252682408119) (lf 9298140900131284402234) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106587207) (lf 1126010965704917006) (lf 48934106587207) (lf 48934106587207)) (lf 1144050661371592886) (lf 3244411)))) (node (node (node (node (lf 109962438312080) (lf 1144000075715338268) (lf 109962438312080) (lf 109962438312080)) (node (lf 1531963) (lf 9372062994310682837068) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 135247849373718) (lf 5973385289) (lf 5973385289)) (lf 68727731871803)) (node (node (lf 10330573028833030774806) (lf 7895909108658213191704) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056825) (lf 137449758998542) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 9224434971037418749978) (lf 14832738461) (lf 14832738461)) (lf 3318163)) (node (node (lf 10773132748219717271556) (lf 9298140883638609985564) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 58829040082955) (lf 16375619700) (lf 58829040082955) (lf 58829040082955)) (node (lf 136355549880488) (lf 134152364916786) (lf 136355549880488) (lf 136355549880488)) (lf 3277107)) (node (node (lf 16174686381) (lf 8043618181331607306286) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 111060070252556) (lf 7583965263) (lf 7583965263)) (node (lf 2007219) (lf 1098986069003124804) (lf 2007219) (lf 2007219)) (lf 3514795))) (node (node (node (lf 42333143932933) (lf 1080977167783411747) (lf 42333143932933) (lf 42333143932933)) (node (lf 1126004373065261210) (lf 9298276023513268551766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 909834881834975254) (lf 1794139) (lf 1794139)) (lf 68727732019293)) (node (node (lf 120409073885339) (lf 6715326497336932417564) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105521) (lf 137449758998550) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 130852890460196) (lf 14967070879) (lf 14967070879)) (lf 3440913)) (node (node (lf 11879653541) (lf 9371765731446508404766) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1157560356110778418) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 15972810822) (lf 68727060930605) (lf 68727060930605)) (lf 3547567)) (node (node (lf 64325255864357) (lf 7527172400960118521908) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948497) (lf 11006148622) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 9076843030437243453514) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3211631))) (node (node (node (lf 25840603750411) (lf 5756068777307456864272) (lf 25840603750411) (lf 25840603750411)) (node (lf 12685058205) (lf 134151224172660) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 1071941381091803162) (lf 138003542139083) (lf 138003542139083)) (lf 69827243729007)) (node (node (lf 1302559) (lf 7600833263271384809500) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 115459526115366) (lf 117111747322053) (lf 117111747322053)) (node (lf 663585) (lf 9224471005331995918372) (lf 663585) (lf 663585)) (lf 3277083)) (node (node (lf 103915460010125) (lf 8043708244528061857822) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1062960573539254346) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 137453047332946) (lf 69826572574767) (lf 69826572574767)) (lf 3490121)) (node (node (lf 65424767508519) (lf 9372080996614564446262) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530437) (lf 1071954575231434766) (lf 119311307530437) (lf 119311307530437)) (lf 1684412239320891446) (lf 3277175))) (node (node (node (lf 14295670941) (lf 8043492064049366286352) (lf 14295670941) (lf 14295670941)) (node (lf 12819325103) (lf 17247158286) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 8781451904489196240922) (lf 6241869909) (lf 6241869909)) (lf 1056893)) (node (node (lf 270367) (lf 7896044218846057807900) (lf 270367) (lf 270367)) (node (lf 57729796874311) (lf 17248632906) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 1126007667169984550) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260711)) (node (node (lf 15973351599) (lf 7600959370658021179432) (lf 15973351599) (lf 15973351599)) (node (lf 52232104534087) (lf 1126029660020228204) (lf 52232104534087) (lf 52232104534087)) (node (lf 139654017433774) (lf 882803388197666866) (lf 139654017433774) (lf 139654017433774)) (lf 3277139)) (node (node (lf 3825639465) (lf 9372062984415078187066) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 1126034055449444366) (lf 47834326425623) (lf 47834326425623)) (lf 66528440393785) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p28676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6434586870aa2089c29a86850d1227744ef867b09ee13c427487850b5e16c42d989d113760fcc03e807f059a0d7416f88ab11ea272c081849104ae0c0c35286e30ffa034432680a708f22764229845516b50c0e342868b13b60ea434489dd0412040c33d84f709d21b4c3ac87e7013e0c0c30384030ba2104c4eb4785844e14d4342868913ba1a2c4ed868713be19ec3c288f50922095c3a0864f053a081c10487fd12f222ac35287c70b1a0ea400e89ca8f0b089c29a86850d12277433d87850c121f9c3f786a50d561ff436c89c9115639de08180a2968706541d6858c93931a1c34289df0cf601ec03c89d1137612243ecc2510c9d1e161048203115601e44dd474184ae1244304864f0fce135e3ff87fc80331a1434489dd0e8225e410383c10d0e089c4ef867b0fb21e1426b801889bf01f445540198d0a1a2c4ed81930d12277410382270a6a19ec09e87070e121a9c35487c90dae163426f83a9075a028c4e58887003222aa26bc67b0d0e1a144ef868913ba089c1e0874112f2081c3ec87850d16276c0c9853509ae16343e486a70e0e04f241ac6a90e1204f23ecc5b10842122430483db1cee1f9a3c2c7410d161a1c2a8833f0aa605341138685106a1a244ee89df106e27443ec83e907ce2dcc5a185b300161e1416e47d98d121a2c28f47858e961be409047498f261d223a0c68b0d0e154c342868913ba277c15d859d0b561e12113c2270b3a1d023c2ce650f091d063a086850d122774343868b13b6141c4bc82bb0aa63994342868913ba1a1c4ef87859d5626ea3a0c5ab044f1a1434589db0d12277428289cb0d0e089c2a985510e820dbc16f86850d12277434589db0a0a272c2838979003a39ac04247418d0a1a244ee868713be13dc27883f31d450fee35686da844f1a2c29a86870aa20cfc342868913ba1a2c4ed85051396141c4bc801d115610a4104801b110e0eb40ca81050b5e1a1c4ef867b09e20b0415a83fb0b8a26ec12880a30da61b5435286a70e4a1ff435f87370386193c324807105461244241802d044e23d44ec89c9017e03721fdc6850d12277421482090d16276c1d68195020a16bc282868713be20dc33d89d10912028c36986d50db21a9435386ab0f0a1afc3cc87ef07ba0f6c03884e10c0a002416c83fb0bc21d043f987d89d5716cc5904ea981a21b8c35286d301453a9e24880d49d4b14043a087f30f453a8e4e885b116413a86164802906593a7e34586870aa13a761e5877f800a1dfc3e186989d3708dc06147038e0638de71b82f29d33145c30948e39d32092c12388e29d33236c12a89069d2f39f439b4e959cf60352740c4e90d0a3a02749c2ad09d203e273cc4e11cf20f72748c4e10cca20243ca4e8f8e4a0712741c3f10109165e1d884bb1d163a0c27f833308660ba21dec68b077a165a746c68b0b2d3a2e249849505d13a2619983949d0f1cd41514e858b0615aa741c3b1072939ce73982a29d0315e41cc4e7f83de16940fb4e098d5a1e82363ce090d8d39f635387e89cf7138437187ff0f2d127e084849f0096037273cc7971cef1ffc3c2479d8d561e742704e7589ca0e523b9c79f0ee539ce399880990162022738c7f50d8d39be3ff87248dbb1f7436e4e6d8a36184a735c19b04ba048c0b24e6981aa07143728e678fd61c9a732c1231cc709740eb4aeb95d62ba41614ad995b22b6c1614e299c521b1a730c1cb01011bee71486fa9cbf1d9c3be4e5d9cb21d4272dc2571ca539663ee86b69caf0f9c69c472d90161cb2334c67d0cd139562d28d429ca719fc24882a301aa1cd4728c7ff0dc5393e341858b1c9b0a8c3e587cd0e71392e3ee87f68faf13843c7880b0f291e260a6804c8f03202c3c4469f8f0216fc34f87d68f771fcc3dd4e4983aa04a2723ce1302551e963d285009c8b1bfc365c7c30d95390e34586870d0a28c42af8a2a9c8305dc5454e3f9c620bc23aac7930ea91a5634a80049c7b37b436e4e3b800a1a7634f869c8d471a8c3814e398e060bd471bc6a30ead1a4e34982c70e9e0bd271ac2cb1c591ad63fa86b49c4f0b1c1c18e269c070444701812e9c670b1c088868b0d12147428f82f702620bc40958e318eaa1e4c3804e2f85960ff4716c2f5079638ae3a78e298fea1dea713c52b1bd11d9e3ee87669c4b16a411c4e2385ba1a3e3a0868f0d1b1a340024e21801604826ffc1111bfd1be635186f89c3f1a2c3438e109c3b0d7c17443c985960f2270dcde50ef1377e0028ddf0241382e0888e0a9c331e4c3c047a98f52140270bc50107921ea63d48e158f861dfa709c5010df61fd43d24e1186ba1542707c2cb079606bc706c7810f261c82705c177025d38263fa871a9c0f04dc0964e058222079c6f8c5011be206ba509c3810b06284a701c6fb0d261c6c0d74e019baa1c6a0d5c1ab0e361a4c37d812c957b079455e4dff83ce06ba6fec7a90a0137ee38c86f18fe61bc26fccdf71be214026fbc1bd03591ac63f986b09beb0f9c0434df3859214ac6f54dd79bae1d9a6f8c7a91bdf1f0c38f4ded8fba1a526f4cde906611dae3c9876a9bd70cbc6f4c6970ecd379e6ed87649bcb1fcc3a04de3859214026f0c0051bbf1bc43f9868c9bbb1e946edc7f50e9d1a5e34b8dd98f4e14026ebc7dd0f4d37563fa86fa9ba70b1c1648b4a9ba304440974dcf822606aa1e2c2cb0789) (q (ReplayFast.packedGroup 6 0x1a6400241ab822206aa39ac68b0d0e1a1439a87e914a1221e2858988906f2d241a38b648f0b141c4c040798d121a1c03d80790b9d1ab6077868b0d121a1c34284f709d20aec15685990b3a167c2a8840f03ee1ab400c8785106e14f452785d7147920de34486870d0a294c2eb8a408fd315044ce47c983aa020400981268e6b1a2c34287348f0b2cfc55e8ae48e6b14f42a1899a8e4b0fc417446c586220b92356cb3905760ab457081ef1566079400c41938d5a1b12077c0ef0e4a3a7c0c947259d3e1a143438a210d16286c4ca853f16290bb617684df9bba1402077c6890d0a287c3458a1b01de260c2838b0f0d121a2c28f80ef81de1a143448a1f0d0e288426f85b30b62270450a812300fe014a26fc0ef005a04543448685143e1a1c5108725111e137c48980530922095c09189c10406040473444df81de3a7c342868714421a2c50d804509bd1c9674f86850d0e28843458a1b0e4a048c4ca853f03aa2de2392c68b0d0a286c1d68195020a03bc01681150d12287c3438a210cf6270412882030f0a22c40e287250e4e1a9435386bd0e6a1b9403682a30f923a9c48947c98d121a1c34282c101ae01ec74985cf12ba039c56447858d121a1450f842904061a1c51082510d16286c1d68195020a03bc01681150cf613a416082ad038a1c9435286bd0da61cd4036809f054603b407d895c81df3a7c15f82b502d603bc342868b14363a7c3438a2109bf265429f8e4916f103be3428689143e1a2c50d87850a0a281c28389830036223c74f8687144216cc2d889c1142a048c4ca80ef09bd1e163c28e9f057e0ad40b581248f0b051c3c247a383e2079c00c4785856a3a7c15f86850d16286c3438a2116e214fc0b589948ebb1e8c280470d8a02375c19644df80fe244a181c6e30ffe1b4a113c6a90f95064e15f82b502cd03be065814d0a7e00e402a8a7680331a2c34486870d0a19ec4ef89db13ba0c0c4e583a9084a14143c288ab0206082400c898d031e14fc2c684df0f910066342868b13b61a244ee83031396141400c868713be0afc15a875d0b6626ec07789cd0a7a2dc40b3868b0d12048c29240ef8d0a1a244ee87851156082408183031396109434589db0752064c016804b009223d44438195044e1af435f86c10d4a1a9c35486e30daa1ce43cd80ef0141064e342868913ba1a1c4ef875d0b6626ec3c288ab04121a2c4ed83031396141421283a9003213ec27882bf056a0de40b782cd022a048c18389790ec2064c09e86ad0e191d76342868913ba1e144558209127e1a2c4ed83031396141421283a900321a1c4ef867b09f613c45bc86090a7a1fb44e686a90eba0c1c3f482cd06f11e1641b86850d16276c34489dd0606272c282842500321a1c4ef867b057e0ad44e889cf00fa01ec4dd88f504a2080c30487850fce05bc35281151d1d273e41b86850d12277434389cf13bd274649f88370d0a1a2c4ed868913ba006434389df131a14fc5bc89cf8b66273a49fc68b0d120c0c28e893e8fd300b4342868b13b61a244ee83031396141421283a90cf6082430487e90d4e1e1408186bf11ea0114443819500e11e1601686850d16276c34489dd0606272c28284250d0e277c33d87410f0a14f44438049139924fe2d788370d0a1a2c4ed868913ba0c0c4e58505084a006434389df09f613c45b8853f0a7a26344e6893f06f200b4024804b110e23d43c28209040622ac4e7c07d137524fe1f8883786060b9c34289d10606272427884fb00321a1434389df0d16276c18189cb127e27341bc802d0d1227742828b710a7e2634024804b110e23d441b8207041225e400988aa93931a2c344851c927f14f41678b448f0b1a1c34289df04ae124434589db075a0654082868913ba19ec1608784906f1a1c34289df04ae124434589db075a0654082868913ba19ec16085b108421e1630487e70fd21a9435386e30d7e1e64069806d09c2029c0748e93127d0c0e342868b13b61a244ee83030a0e005c4bc475980e2161e35f84df8d4e1b5405140ef8d0e1a144ef867b09d20b04156849104ae138406982a301de029c07b893e86070064342868b13b61a1c4ef84fb09e2137c29f853d131a27343ac858706060de401680490096221c47a8105032a124412b82270d7a1a9437180d48eb31a14344875913b9161e342868913ba2744210868713be16c433d86090fda1aa438487e90d4e1afc34589db09be14f44e6853f131a006427d84f1057e0ad43c2822706f205bc188811516e604f42e7812312f1089e0168049110e041411344df8d0a1a244ee868b13b61a1c4ef867b0f0a161c3e486a70fd21d6426f89d10b62108430444df8d0a1a244ee80190eb22dc4188868b13b61e142c387c90d4e1c1c5a28b5305ee20dc1e984df083610a4455801d12f204f400582f305b61f1e6f2874c8eb3081c1048979003a22aa26fc0190d0a1a2c4ed87850b0e1f2435387e90daa297434489dd0d0e277c33d86090c0e16cc3ac89bb0142137a2c3c6850d16276c33d84fb09d216342c3839f0ab20e644e74785832606544bc801b110d1d662e880190d0a13dc2748b53082a100c4eb430380321a1434589db0d0e277c16f89cd0a7a0c445b84227875a01c200cc6850d122774345868709ee13c427485510032089c20d8421084a275c4e889cb05be0fcc2cc8412844f) (ReplayFast.packedGroup 6 0x2014054c79f0dd101160228921121202d446a4045808a254c05689f880fb0b7c1bc40799c9a1632022c0af015625aa00cc6850d121a2c5278019124601f402280791166040c33d842912f2174427b84e905760ab40fb84151369011603e804505821a1434584fb09d20afc1568077153603ec448896d00b2265203ec6850d160064491868714a21a2452785b10b6622c200cc6870d0a1a2c528825709221a2452780ef146603dc00c88b3085202a200cc0f700321a1c342868b14a2095c2488101008a1a24527867b09f613c415f82b50e5601f44e280d10dca1ba435386ab0e4e20144e6864f022a14d40b7873481ef0064345868509e213a416082ad014e03dc4b680ab015a27f4523863308f903be00c86870d0a1a2c528825709221a24527867b09e213a416082ad0b62108407780a701ee25b40568a4708fa11e430a83c10c962004353838c81df1a14344868b149e10843438a510b62006412b84910202011433d84fb09e2034437286e90d4e1aac3c3880507ba193c166837501de1ab41a78a7a815304041048ea880331a14344868b149e02a451984210d0e29442d88019014e095c2488101019619ec06880830dc6004c00a86a513121e143f382070c1102a600c868b0d0a02a45238471014e2a9c3438a5104ae124408080450cf613ec27b84f103520fcc2d786ad01a20de437485350d56201432741a98d161a1427b84e905820ab407d841112da28f404688b30e560fc44c040a9887e13a415682c10032032c07d80c480330c5c345868509d20b0415680f712da006452380ad015222cc34286890d16293c10484290d0e294412b849102023aa2054c6850d160ab427482c101ee25b425580ad0d0e294412b849102020ad439580d115921b84357878f08b2185430f89fd0b3e08f200cc6870d0a1a2c528825709220404054801911661cac0688ac90dd21aac402898c803302a4342868b055a13a455382c101ee25b43438a510d12293c27b808d011628f400c81a9036228ca0d4c2090852095c24881010d121a1c33d82bb055a0f4c2d88ac901a2173c0e686e3035207ca1c6c78707b506c61e685f3082506a635285d10fce1812054c6850d160ab42748aa7058203dc4b680e1008a02a40d480ef11ea224401d8a6283530c5c3458685066606c451640a9954e038406580a90e561f2454d40a98d161a1442a8853154e02a427d82bf0582011403b889101c2298c01980050d321a6c38f80ab019622cc040808b0372072c0d48a8c83631a1434582ad09d22a9c16080f712da02ac4fe80a901ca03840d887fb0ffa1abc35287770f2e1a1c342868b14a21244080804510aa214c3448a4f0cf613ec16082bf00ee298c5408891000e0e8400284e1071a1a8420d84251c6d06c6342868b055a13a455382c101ee25b4022868714a21a2452784fb09e20afc15a89cf0a6a05bc1bc899b131a06c44e285b315aa055453d498d84ae124433d84f109d216bc2ce898c83631a1434582bb056a075c0d88019011622cc03e801505cd273e55386870d0a1a2c528825709221a24527867b05760ad43ec864f138a16bc0eb81b10e56006404588b28e6b0ddc39a80ee939b16cc10181c4939701f400f49c1892226ee08080d4936b28f42eb80188e131f34384430382060c0a39bc2a301421cdc36ac7eb0da9267639b82a2932b05ec4da48ab9d2e0a8a12ac68b0d0a13ec740857c81db0afc156817a808b1a14344868b149e03b44598209085200b43438a51056a22ac14d825704aa248c4cd80d7093e01140778891074e1d62455c6850d121a2c52780ed11660824214802d0d0e294445584d50922123449180ef0096011c4cd8891031a1d66081875893071b543f586be916328cc03f89c491571a1434580ed116613dc27482c1055a03ec4b688b1130602344558a3c93071a14344868b149e03b445982090852040c016868714a219ec27884e91556027c4ca86d30b5e1a9437187fd1226192c491861501ae11f45508455148d22c6342868b09d20ab416080fb12da1a2452780ed1166082421481030d0e294433d88b106be267451e808d14fe027c4ca86d30daa16bc35286a713061cdc49180d70096011c550899b1122039c0c682a2933b13a427b88aa91631a1434584e9055a0b0407d896d01da22cc3568995011a28f4458833a932b1a14344868b149e03b445982090852040c016868714a22ae404f85b10b661b4c51989c50d4a01fc3718913124522c6342868b09d20ab416080fb12da1a1c5288689149e13dc20883cd08e228cc2d88ac91536038455c472b8d0e1a143458a510d12293c2d885b3146601f44e2452590161caa076c02d0d161a143438a510d12293c0098015116200344c485250f0a25b4448820714b62abc54a819101da038472d8ac701ae248a4c6c47b0c2a192a069ce7b01a5260e33d84fb09e21b8c3fe89130c9e00b429a837893032d5c55c868b0d0a13dc2748b6908220ffc51e4979841218144aec0a30fde1b663cf86d8927f2bc457b82fd161d244e12b80d48fb316cc3ec48878d56040c36c80a28f0b1a2c34287850a0a221a3c2c68b0d0a1e1450746eb8dd61e5247ac4fb05820afc03b46c18daa1fac3cc46a98d521b02458c4e905820ab407d48ab882a168c20846eb90161baa181c0a3060603523edc7f50fb5223e1158df08fd3))) (q (q (ReplayFast.packedGroup 6 0xcfc17247ff9cbe0cba3fac3c71c360b72363cdcf0d8e025a3f9c7230ed91fae32e85da8fbb11441e547d987060bd23eac0d7010d1f4e2c482270f2d03de21380f68f9b040474a46e187561b821eec10307b9034608080d08e8319fc3a047c38d0225e23dec1011ca51ee62ac89748147108c051409f8206027a1a9c48706a51a9633f86a48f631a043ec479f8202244a3c9c6891d311d7e10681ee8e7f1a2473642d7858a0b5a16ec2c505b9182634086088c0f1a0430346658cfa1992333c67d0ccd198e33e866285b70b1416d42d9858a0b62302c6810c09192633f8648823b043c08e42ef858e0bba179c2c705e504860878120823f043c08f411b821e046a038c10500e101b6082806c8b1b1a0c2c6409d82060272050c1030141192e33f864a8c9f19fc32746478cfe191a326c67f0c990cb6164832c865f0b24197432b85920caa194c2c906510cc616483308b131a0c2c447138e7e1c4a398c79f0ebd1bbe3cf86ee800b1cc400247238e621c8a367c7310d9d1b363c986cc8a671f3429947718f9a1dc238bc7cd0e2d1c3e3e6870e8f171fac3c5475b8fd61d6a3c8c7ff0f211dbe3ff876e8f5f1f0c3ea46df8f861b7a3d5c7dd0f791ace3ee86b28f431fd43d8479b8fe61f4a3ccc7f30f5d14ce3dc85328a031eac28044e18f4213823cbc79b09c11e563cc84e08e771e5c27047398f2a1382151c73b05451a8639c82a2800b1a8400246918d2200124dac68b0d0a15da1e3c2cb078d0f2e16583ca81e303fc078406f820a01ba4d8c1131bed06b608981ac825b0444096412b822204aa17ac2c705e903ce07f80f292ff14b44bf46c189761b02356c6870d591b0e34386c280ef043403b41a9820a06a24d7c683168526b61098e649353158472140dd8212037207dc10701f5165634585948b271a2c2c9465b8d0e196a309c6890c2519e634286788c231a24308460f8d12183a306c6890c1903d608380f481f3041c07c46778d0a19da33ac6850ce9196634386588caf1a1c32b46558d0e195224fc263093d1c1e3f587068e7b0a8c2708e090e79269606b80c88e671ccc151499b85461cfc39e49998222381a4cac5310a52352a4bfc5271ae1061616383fd12fd05fe0bf82a903090c160138304931b00ac4c5c3471be5261e0148e268adb14b42b6480b858e261a38ac80b0e2926261af816e930f04441c649818226383a4bfc44f1c5925de3448685003228bc2828a0c92eb1efc1c08a9092e70064345868713d2186c51549718a5214b45bb496f9bb61c6a4b6c5b7147d257620182f48eef17ec2ef45098d161ddc284850b0a0e2822284c68b0d1228a42848a0a924711c419e4921858e0bd4484c5df0ea61f7e3e187de91ab043c71047f98f861fe2459c68b0d1225cc4d88507135d1eb634487ac8eef1a2c34487769163235459447bf916622c45aa47ad8f5a1efc4bb850512e123d656d81771631235658383fd15ed22d631c80ee91670e1c1c58b4a91630e0c5b041af822606ba3a7c7f50e9e0bc616382f09127149c6fe4891858e38e46e846db8d161a1436d488f858e38fc6e8471f8d0e1a1438f86eb13e218644f747c18fba1f023fbc4511c5d1c7e34386850e3e27b234bc6970fed21560898df08f5b1a2c34487ac825f04bc34ec0050d3a1c02429c113111d1ff628080050d3a1eaa3f3ca2f1362157c51447358d161a1439a89ac8f9708ac0b88e028f7f141c28489a88f5b26cc4ba850b134d1e9e16382f50f4700143a787f50d211e3e3d483ca8f0f384c096478596520afc15682bb056a2b643d18aea8eef26144c3850512fd15b632f856c8ec31a2c34489b1135e14144d24735944e157c512472b8fea1efa393cb810b3a2db238fca370c3628e2381c7ad0a011bae311861f01dd15a64c7861b133115862b4856100311ba63d38de28dc70444723405d80b6017449946db934a28342af8a088d6f17ec590430581c201ac0028ded0d6d028e0808205014503de051830501ee1b6a370c18d00721d6203bc19d00ed1b0e13386588d830ebc74446af876e125427f458b8d06162a356c5cd0936195a355c687042e172430746a7833a05aa352c2570c991a6e27184e706ed1a6621684c1076213fa1a9c2cf07460d4a2f9c4e10dd603ca2c3c54f05d1027e20e808d013d0356082803b091e0352210c10104a600e406a441b800a38f405c43dd841210a41d4c4e10d82027a1c6c70302590b0608282090852161c0374207840e04f20d8c35f009d03de39f876081df1a1c342868914a6006433d82c109f613dc27482ad01ee28441d48505084a03ec4b781b1152a2d3c557838d116a003400988931316065402d820714620e642ac858b0f961f343f680ef0c0d0e3607f86870d0a1a2452984250032141433d84f709d208240468a41082a17444ae860681df174420180ee8363272407bc38d0362156400c86850d0e004444983ad032a04143448a530cf60b0427b84e9055a005c00a80fb131622d44b78507040e10a42c587cb0f9a1fb436b86070142174407b438d8d0e1a14518838d00320e7c34286870022224c0ca81050d12294c33d82c109d20ab400b80fb131625bc283805b0b1601bc3e783db8f3e1b0a1c6c6870d0a006415f82ad0ab215840c189b8836313ec2748398835306541d6806c81ef0234077c4151481034624889130c9e) (ReplayFast.packedGroup 6 0x175442a8b3a8007000c71346418a12166c2d08b790bf62df2001c0d305ee000c19f82e515fe10961a38af081a714ac57f400395fe0b2428282f70a06000c6fe8e15127e0b9c1e983c907ce2c1a001c5090d1613ec2788113000620ec197837305ce1da41e98e150792034c1f38b3681a72c1c2ce85a50d6d02fe17b85090d1619ec27d84f109d218544ff80191c4e14a43dd861b0c3218fc3208639106e2144212872706e620f450b883b13ca11dc23e8501017e0304053876b1222256c25b8ded020237ac1948025073a034a393c2e713662c845ad868b109237f470a83d30b3a1c9c1fa83c5160d1c9e00c868b146a174c2cc83c90e4d26ce30a84f109d211dc2ce8b2090a31424345868909f613c42748a43143211dc53d8372906f0bdc19f82e515e2389c28182f7067e0b941a38b408f77389c29489ff0c2a0bdc345868709e213a415a82ad10a2213c50e8477148a1bac3ae89fb0f76151419f82e513661a2c34384e900321a2452684f7106e174c2098a3a943b1a1c344868b13fe2934427885105ee389c29485a30b3a1d743dd8545067e0b9441b85fb16c60d1c5a349ff943a142458a85050c7227fc30c8b210c2a0ad41568a4b0b3e08ea525c61509e213a4525859d08ed27fe30a84f109d20ad41568b210b3e167411d847713fd292632f85da943b2bfc282861505ee1424344868709f613c42748a771c4e150450e837305ce38b423b8a49089e2c1a716c3d30d0e1a2442b8531059216743ae879b0b722c8253bca771c4f142458a4a778d121a1c42b85310592389c2a3ca770a8d389e19f834705ca2bc2710c12302cd387e0f388909c1f002c16e4e09826e04aa703ce1b078d380e1bd8890910f221c0d647b78d461eda6f5c2c91bd52b860988ae096b70b2c1648b5b1bdb16745b14a4b8d121a1c524861b13e927fe344868514961bac4ff48f591ea2c626f1cde505b52e0e19f82d88e6b1cd42c4450981da14225c0c9fd05e92d763aa82f0969705dc0954a25804e38ea4dbc3f3011126a626b873a8fcf044c280455d8aba1a2c34486850fcd269e22783ca92ef079442a49738016047247acb310cbe2ca2459c55b0a011e16594865f0f09221e70683c88f7f1bcc6ea812c8f731e84289450984aa142458c47ad8d3a04b23b0c7bf0ec11d3e37889d0865b0cb43a787648ec323d471945098a12269c6f68e4115ee1ee47194509934e2bfc12a850916311cd611388108a1314241c08af68a13142412a88f515151b6e36a8e768a1313ec12a84e9134e0e4c28486db161e005c4594561910e0a8a284c9a709f60954274839305ee2bdc1c085090ec22c3a284cb0f09f6095427489a7072626a457b838105ee1eb43458689056a0ab428489770abe28a42b08735166225cc4d9c5a504751cd61c082f712ee13dc2748b290ba617ec32f87351706167420745618d121a2c514868709ee13a42a885530b360dbc2d385a11cd6103c4e18a250b66174c5c0455d8ac21a2c3448685136615744db4b4196ba2d2c17e8b408f5b378c27b84fb062a095427489a707261eb26f1c255163126ae1b28338934f380c6f184f709f6387c18a825516321eb649f86da8a131eb42b085088db71a2c34286db0ac2269c2ae89aa9c071a2c3448687057e0ad42a985510a3e0d940a381648d6f1adc5944df785fa0b646f8c7c705e137b615f82bb056a0ab456c4de389f613a412a83989bc315d433c42118422184212fc1050f2e1e5435486d500de0a7473b40dd81ba097c042426384c605aa6eec5fb0a1d375e17b8520982f17e42ef4b779c320f2a5b9c38106592dc61fe82f4955f25bc6e74aad955e2ab41614b6d8c96135c7434b6588020f1a5b0c1e702592d5e0ec885496ab07ac0964b5383d206ba53aca7514e60b0a5a7c5fb0a252d261ec85be968b079c6e74b438bf616ea59fc13102552ce61dc8e8c95cb067c2c94ae18372049a56dc1e7158f04b40988ac695ab051c0934ac98fbe1bfa563ca5d024d2af62c0851095731914241873c949f10fc5274a4188022902559c3fd05e52aae7398666954f1d9c19743bd877a06840cf812480ef0eec03b4aa186220b9a54dcdef0fd12a566f0811c952311fc16e4a8d8422183a4baca8d009d07e61c1897483eb07e415381f492eb25d41784a8d84c6059a540c0b500d529fe1fa82f294f70f9c17341498292183a53bc7bb0eb9275e06b89a5018a020c0438231046a041c4eb468f8d1e0b62531c3830eaa0bd252ec1b91b9d1ba619687670dd108de11b89a494b70cc4529ce5f079129463aa82f2949f087c4d240d9818a042406c84fe948f07a450f4a4183d6026251fc2f705ad28f6104873c89bf137c51cc38105e928de1c082ee946707ac6e84a319ce20262377c6ef054528be26f82f2945b0cfc513c3d305d11c3616483470e19288621f83ca943f06f46e74a1b85ee28561e982e68a17177c285812c94230bf41794a0f8bbe176c33e8275138a199a4bcc9790a0128361c1832d1bce0bd2505c2e505d20bdc1e98a0785e627f671583c693f3025c36587e893e338ec4f7c7211b9d27a611882350585277e21e808493bb0ff42008c1693b70f1c7068dce93b306f46e78dfb0241275e10a82c293a3001c08e49cf8fb6177a4e6c25b02d527261ec83c6938b1e7440949b981ae014a4bcce19078d25d6196891385ee)) (q (ReplayFast.packedGroup 6 0x4245388b5915522b7420081eb005d2aee1fe83ff15752cde19c833f021a04240d88b07087e2bbc5908b1c96632c1c2d284f309d60f042d08b29963211ea590c00113852c66084810705660aac41b487b80422a1a02bc10d020e017c031805710f52c5617b81310a4500be442802f11e12c1e5838a86961f0434084804c960f2bfc0138ac308e22c0a57fcafb00522a1a57bc10d0212013a578c02515f52bae1b78aee953718e42a34a8b84ae192a53bca9b035d296e6f1874c94b306e40444a4d82c604a2525c1cb024d291622983ca82db21f4045886882d305a4158816c94870e0c3d34a3b8416049a51bc52f16e528d60ca83ad0b15260e10484290142260c0374a2b86820d143ca4a29899603ea511c2c50592365250ec453079105860b0815b048128660ac815f0481173e1e38e1b05b5161e2c385ce942f0d245cc4a13885e1832504c3ff078d28161e98082940712ec1cc4a0181ae030a4ffc36502c601424fdc5f9124127a64f489fb070e0e2c6c049fb9b160e0c6c349e997be2f641c08bda93cb044c0888ce293af0bf416c49c387b222c24dfc4ff0c690a1e1438674833315dc2bf81991d1926d625c8243085a10ac17349b385d20cec17284330976124c1d88242930b12e44c249a3889e296a4d0c9a90c95262622783c88287073c0a1812690b7049412e81268e1f1c3c397484386ba2622417c4c71bc1176641788430bb2216a39fc5fb0e7e144a4b8c44f12e1264617e82da930b10b415d49718662397c1e542118bce08424b6c19b04b6090247ac10f15a2044c57488b38212042c73048b185ba386c1e4484f87fe38d241bc23b01851eb6084810b0105095616382548d5b09842a486ad05d11eae2a9855504c21ea624e86568f1f0ecc2b981990b291e1617e851105e21cfe3aa87b48dd7131407a46af81320bd4367875681f3130412140c1850212fc06080f88d330b246f4468b822207943d646898bce2a32343c42b079a104a26dc4d309b2136c30d826f16d91a1610d873e8b67080c2d986048b2f0d7419c454584ca153c32c45098cb213fe2cd865a89f711bc19d44f786de0b92274c58f06960a2c2bb434b8b1e15ea161c58f0aa9000e00189d681b3000c06c42bf800627a215dc0030d5d0ad60018698855b000c2cb4243800613fa120c003058503be12082a5048503b607081e91275000e57b800301da13ec21f834b056a0ab434386850c6a0cf41bd821f0b362c8415d82bf15d6169c58380ef165213dc27483fd081e14243a982f48a131a243438def1c2a06b41e385b512d913ee2848b1501da169c583834b0f5603bc16588b115ee0f2c70a8dfd0a4e2c644da837b1c690d2e2d480ec81df1684076c68b0d0a03bc076857881df2c64077859f0b321e1459840ef96422cc41a580ef0a1220da1a5c509162a23d42d287ab06960b2c598850912e21ea41a588f50b4a166459884fb0a8a18e459d86190c360b2c28489710d121a141e583f516ae17da27dc8f50b4a1eac58c834b05962cc427d898513221bac3c788b289f723d42cc84fb16611eae15f82bb056a0ab40898aea8f1f0fd45bb45458f1e000c58c834b05962cc428489710d161a1c4278dd90f561f042a2856b132f0cfc1bd83388f1f26441fa898516621bac58c834b059614244b8868b0d0e157c427878e932323d434286890bee169415682bb03dd261658c82b5055a23d42d2823b0d161a1c15f89fb0abe05f44d0434b86962c1c2d188f486972cc428480ef069616642d18b690c722d9a1a5cb070a122c542ce834a92fb20f44b4495b815a241a4a9c0211c7524fe4d089a30c32267a497c35f0d8924a60988126922312dc13d8e9091bb09ec33347f587b21fd23b0c76105b922d6465808b113d226645f808d1131214640486669093243c4ac80ab13c511ce23980c4907720ec46e4787917224bc05789288ec3043c752438d82221e1a001c2bf05760ad4156800315b10956088840303d60e32001caf7000603b454582550ec1000e0018b0e907f07946e7483d93ee02ac48f483b815a24aa41bc63916291eee22883c88e4f00ac198471f80160b6235bce7d0f2919ee1ec82da8c8b37f4301cdef1b9d18060888e131c15157637888d489f718e459044f188e20cea212c9491272023c45143938c32254a1a5cb3111ea22d4590434386be0ce2176c52b0dd10066322873c80071a2c34280030aee13ec2748394800713ec2748393084a0bb457f8e271ba6000c2788af716320d2c1a1852b0a121a2c34486870cf60afc15a85830702006441f8a291456180c30085430b6619144cb89c31bb21e940b381230f82376c4c28e85146e062413c84af14b21cf2278c68b09e22bdc5098b1889e32bdc34586890d0e2c642c18381145228ac50485b105be288a212c6b716410bb60018e2709f613c4284837309ee140c18a86b715fe2c8421285090d161a2434382bf056a28045028a030aba16cc283899105da26fa35bc59d09ee13c427482b5055a16642cd859f081e22c4598847704761c7a320c3f105cd15763458687140214fc50242ed9c4225f2069c5d305d9000e345868509f613a400183950aed000e15f82ad000613ec2748393163206042ae40bf8ba21992001c0030b4202fc5984003817e2cc46e98003087e141400c86870d0a18d410f859b0b5219040698b290bf6) (ReplayFast.packedGroup 6 0x82433f8107119a03f429e884909121384331c0e50141122627c810909fa122448b864385be0c52258c67f021204344398107119a023c27580fd09fa0af41558b7f096219d402284b70c86140c746891b032a160c5554643820e042446684b70cfe043443980fd0cc6246c0ca83ad13361cf43f886430c11198e0838109119a12dc33f810d10e603f427e82bd0b261564333880f1026205473e899b0c12062c32188e90f3a15cc1d08914896319fc084810d10e6023c08380fd09fa174425885030c0e1f943f88809133606340c5819511c223a448d8ae50ae215643318044896317440478b7f0cfe0424086887301fa13f415e8e8d16ea246c0ca85070a7e266c46c88e10fe218142d985af11da16944d640d38c6e034c31a84b08c7b172c48b44b1811e042408388cd080f2a7c0708abe81a713e427582b90556034c0f6c6750b36183a069c1070212233430b85eb11e6022c552408f89d60424155861501a619d40f685eb0bd2101c2588617011e02ac48c88f301222a92047c107127a258c0478aa48963041c08584f30566185432c810d01fa042427e82bd129622244fb8901115a27b44e3867f0922095c048841d096207f41398ab10c722adc3058e8d13e606541d6873c880f185427582ab0cea174433b84f30566196408380fd02161114229844d04be0a5c453867f0c7a02b431f8425129210743ca878b080d18f60838109118223bc47f808b03fa1074203878d07f6028212fc107021218f20f6c0d309e60acc30a8659020e04240f6825f0c7b02d4057861f11a5097e30a84eb055619d42e88677021a0424472825f0c7a18fc056886d075a0e84481856f11f518f614b8429041213cc15986150cb2229c33f844d088a043407e810909fa0af42b4879d0a061fbc74686050c7a1cf444d80ad10da0654481489b821a041c43b81951299097e27982b30c2a1964453829709d60aac33b85590cea174444d825e91cb041c084894f015a2412453c1070212256a44dc10d021218fc056827710da239c1d68571120518fe086810710ee0eb41d0894d0ade251214bc1070212042c44d80ad1145097e14a8293052e1134222810701fa042427e82bd085215a43ce85030fde1f3c74686050c7216244a680ad120507b630a84eb0556034c33b85590cea174427982b30cb2043408380fd09fa0af408581ed1d1a1fb431f894b111227dc45689f513e619fc12b8209085206541d6825f07f6266c07180a08c7f043408380fd044608a430b80ab12ce25a443f863f12c91fb608680fd0212042c480891f123a21cc450891b044608a431fc67f041210a40ca83ad1336097e3f887d10c0a18e42c441ed8c2a13ac15580d30cea174433b84f30566196408381090a06097c1158223045218fc0f68525923a02ac4b341ed8c2e174408680fd02121a0410484290c0e1f943f687f10a4a089c4cd88a70ad224fc05584b5096203944398915123207b40c585750bea239249fc559021a041c43f8a35031625942b88932914f156408681070d6e02ac43f8a35074225942b7895e8d6f1564086810910e628d41d0891b0ade245231fc4f30566185432c8107021219a448f863f162119a6055849112d1185e08381090216229c05588a08ad31a0410484290d6e181a12fc559021a041c07e81090216252c44489f7120222b44fa867f0922082421486070fda1fbc1138a3513e615bc4f384b507421e72069c4f30566185432c810d020e042427e82bd0216011433e8b6d16d2252c44489f7120222b425b849116ee034c0c681950322062c2b489f312f624fc5728e8d0a2e14642b989f513c2279c21483ab00b6097a069c109120213cc15986150cb227dc2488257020e252c25b827b021622b408688890cfa03f427e82bd16fa0a8c4cd88150fe219a42e88bd913e63a3428180d313ea14544f083ab084e1cf2069c109120213cc15986150cb227dc2488617020e252c25b810b115a043444488390cfa23d407e84290f3a18241d583a10c72034c5a84bd981fa266c3e8810b115a043444484f905720eb451a873d0a0610a430889f496fb041c4a584b704f6042c456810d111219f427c82b901fa08140fe8209040225ec4e389f5137a2de44f983ad16fa18445b185d10bda27ac33489ed082e27125bec5030a36162c4f087cf084e1e725bcc4fd057a145c7464b7789e60acc30a8659020e04240228b6d16d213f415e85590b2627cc2af893f16e70af4155817c8ddf01bc35486a081e7022c0fe86ef01e52db608381090c46186c4be4b69820e042430c895b92b6254236ecb410eae0bc205dc6dd017528be16382fd145d2d9e2cd867496c7085c2e5861296b710dc1f94b57804e00125a3c35d06752d0608880048a7314e42df4b3b84ca2cde0cb816496630cec1d7833c965312541bb4b078f421bca356c163149a0dbc2aa86ad0aad2bfe1f382e88e3b1c743be81ad079206e455dc3d3010d26d624a82e7076e26d23b0c2c50ec12aa66ec87c11d092a0e1658e1690f713f4279837315ed00be57f810d021200bc199804f10f51a4e349877a80af05544e8402f805e166c2cf84f309d62c1c1e08b28805f00bc02b8a8690f721ec535402f887e2c1c5988b37021a042c0178abb07961dec6ed8dd505e60bdc00f81310256299c0108a82805f0aac15c81f7078213e4275840f021a)))) (q (q (q (ReplayFast.packedGroup 6 0x64c4df8658832700640478635080d034e15984f3137d0066069810d02120174056886d0956023c27c82b901fa13f415e81931206164c49f856f0962239c47d84ff114e062c02c83a1152e2a7c33f866b0b362a743078a9911ca17f42ff80188327042402e80ad052e023c27c84eb05720aac0c985690b0623942f588ef01162afc33581ec8b07043408480ad10da239c02c83ad032a1a0c255829701fa10a427f80e68ad3017405680d309d60aac2b4419381a6017405684eb0556064c2b4c6790ba2160c47284ff00ba0a5c2148209021a0424056886d075a065434180d3095603f415984f3057a15a439e879d0a0e1fbc46b86050b5e196c45388e304a23884475458389d60aac33c810d021202b443683ad032a1a0c2558297057203f415984f3057a17ac2f488ef11fe022c0fe8ab1083a2ad42c18aad0c16196c55b8ab9114d064e0868109015a21b41d6868309560a5c07e857511f6016c27f819311ca17ac2f488ef11fe022c20e85f2832710a40c944ff82120acc279848308fe241c47e82738b82196a0c9c10d021221b41d681950d0603f4073c4e1032601ba069c10d02120174056886d052e041c14a827b01ce038c13b8273008a239c477893f0bd6240c47283ad13050176083810900ba252c38389f301a609ec13b8045127e267a069c10900ba2404083894b09fa0af438389f30b2612c441e82570922156408588ad01a627d4214820909fe0434444808f01fa237402284b70cce204c40a879d13360e840c589e70ae6267a46ec4fd057a164c0868889020e252c07e893f0ade267c4f3818b096a0e8439e480f896e2372383c10b00ba22b406989f50852082427f8109120204344448107129603f40ca83ad0e0e03ac06687588e0f042c456810d1112041c4a5866381ce038c4c140eb81d60eb40ca873d0546033c1ed86d90352038405040eb832a03aa245c1950852082412b848b01d703ac07287368917095c24883ad032a10a4104873d01c60f72069c4ff00ba042c45681091202043444481071296023c27c82b901fa0acc279891f01a608140fe820112f6271c4de8b790bd627cc02283ad096e122c32d860f0d0a20f42e889e10922109c488448b821622b40848901020e252c07e85af0b9617244f5883d0916108c4d044ff80ba041c4a5808f02120acc279867f14c213fc41e40d380ba249c48f80d3021622b40848901021a2224083894b011e13e415c80fd056613cc15e82a31d0e26741ed86d9123a135c38389e10cc625ec05189eb101e196c309883d0a06145424886a5027a27cc08a83ad0a7e01c44c7802d02dd198e02e8927123e034c0868889011e2de433183ad13e5249e083894b021209ec13980450bd6271a48fc10900ba2404083894b056613cc1278257137a256c41e4663821622b40848901020e252c27c80fd05463a1c36c84d7123a2784342880f13d6122c21186630e79247636c890b884e39da407c5af0b8e20f4248864a81a704344448191032a25ec5bc89f280bb023c086810701fa042430b80d30156092443f805d099e13642698423083a109c214896112c625544b382690bd20114384878b133606440ca8927121625923c5c4f9020e08141008927126e172c342470989f20ae40838815100e19942e8860f0b5e171c48f45e989f213ac15c82ab0bd207b2134c107021209a4137893d040f17ac022405d820e034c055810d10fe092430b80fd0212203c4938191040a2474022805d12ca1a0c1d6878b04d224f42f589670a0e1d641028191020e042415982bd005a00e43c38e7702de1b5c08a8709040d1e2e102878a80bb0434083887f01fa13f415e85930ade24fc4af8933074201741358a570ddd247630b8205021a041c055887f049203f433e826f0f15203e08380d30156043443f8617011e03f408482b309e6203c48e829303fa0824100893d12ce24dc5bc8965075a17ac02286610ba217b44b184af0cca204c3ce866912b7172432d4661820e042405585eb008a043443f83ad049213e415c80fd0d561844546866912d218d428185af170a192c4018805044e1e743308a348bd713e427582ab0bd62d9c546491d81a602ac083808f02122474135826904de24cc49e804516e6256c27582b9055619d42d481f092b719ac596493f89fa0af42b88592923b034c055880f021a041c43f808f01fa042415984fd09e60af448e818b032a24cc4b28593121615642b9857112aa257c02289bf075612cc32c86670cd2271248fc64b12d1247607e80d30156203c124899d0daa39dc30b490b89fa0af428c8e8c901f041c341868112ca2de44b347e587fe0f2a3c6c5c90b8e02223c5c1910ac1034e08480d30962247a35bcb171616160c58844b189e60acc284448989d60aac2cc8b6681a7041c08488cd04da0434439861709fa18dc12580d3123a082421484b10c6a122428186b7031a062c0ca88e111d2246c2b88ae48d6f18dc31a8429041219fc084810d10e6041c46684eb01fa0aac4cd87330fe21f4438a86070ba219e42ac86b71c9e246c2b78571122a23a402d8178891318dc1048429096218d433f8109021a21cc27580fd09fa0af41558e8d123606541d6899b05461fc436c84890c0e393c2e885590cf11226403808f091219242fd85a116f5122608482bd09fa3a3448d85051216043443983ad0852) (ReplayFast.packedGroup 6 0x6541d680788cb3042408688731202031c00c818d032a23842a585fc8c9715245b44647874e00ec39d876f06a116ce06386350032166c2d78535020e0424085858b008a1e340838109118209ec255810d10da13e415c810b114e2da424186470ff6200c40482270cca17443088503135e16cc48146358032166c2d780c70a6a13e415c810d020e042408580af016a21ac2c580450c4612a4137860b11a6092c32487fb1006202411386650ba2184428189af0b66233a305c10b02121e322ffc1070212031c2cd858b008a233413686170b5e03f41118b6d0456172447682011d0e39bc0e145fd820e042448d80ab12c917ce2cc85c28b9b081403880cd1335170e27c82b90c22043408585b38a2e164e28a801e8b1713ac15585990ce91496063852513e9160e0638107021225f22b4c26f0cc91586700812c8a4b041c08485248a7f031c0838109138e24e405688ee8a7b06f434f83c68a131e6c2df450787fa282a26dc6350b4220ba258c58f091218ac2a840c7820e04240638ac28913163c2bc4393832a1622139c195075a1f4a0f6c4291479052e32f85e081a70d9419d4019820e042406380191585023e0a38124811314a454d407d87fa387a02ec05d0c3e186c4b5405d8726252a00cc4f90572043408380fd02120acc279810b011e017400c80b5015e2254435807d119e1a0c0ca83ad03da02242ac814b008a034c13786590cce234c40688111012120c12584d7044e1ce4325858b085216bc281861311a1052e044855903da042402e8019016a043408380af10d601f446783ad0d0603f415984f304f2052c51a87cf04e61e720a5c05d003202d40578279011207b4084810d020e21ac03e88cf075a1a0c04784f9057203f415984f3057a140c24485d10cd619645bf88d30906092c29f873b0f2a1e1c26b8e7d0c9616bc30988d10a0e16cc45b88bd0246052a244c5030212041c085889509f20ae415984f30c222344104848904e7120c23f88d304e62322244c27902120434083886b075a1a0c085889501fa157a044c1ed0212017400c80b5021a041c057886b00fa233c1d681950d06042c44a808f09f20ae415984f30112196c469848304961224022826f0962107421488cb11a2179430744b1820e042c084889509f203f439c873d101207f41048665117e23442e88a8c891313ac155840f8cf2101e2d0867684f30424083810b112a107421488cb0bd22342044c1ed0212017400c80b5021a041c057886b00fa233c1d681950d06042c44a808f01fa16bc04488d30906092c32588050f3a108c20e84291192232c46885cb0bd222f4022820109b502262d781ed0212017400c80b5021a041c057886b00fa233c1d686830216225407e80890b92173446888c9041210a423f87951cfa182428186b68113042408585c1011107b602e8019016a042408380af09d60aac25284a911960114203810900ba006405780b5020e0acc27981ed0496091446988bd0b86196a0f6c01900ba02d40578107021212a402284a7118e15d445d826b0216225425288cb0bd2234410484cf021a21ac03e88cf032a1a0c0b7c0fd0ac101f602e8019015e02d4083810909fa0af42c9807d0952129c022856f118d01f602e8019016a02bc0b7807d020e042425888d3090619fc086810b01fa13841fd81ed04f223445bc801e84f3041c085810904f222520f6c16f020e0424085889503da234413cc2091ced05be083810b021222542138429118607b4468407d8032041c02e80b5015e042427e82bd0b2612c4469824b0cfe1564086886b0216225404780fd09a20e841d588c7118605bc2b981ed008a22ec468826f03160824555401980ba023c086810701fa042415984fd09e60af414b8019118221dc244807d11ca082420784d1075a0e844a689450b2605bc2b985090ab2011449888a704f2062c12b8aaa881f017414b807d11ca10a407e81070212006446084850912103c02284a90a79157e27f84e0881f122402e829700fa2394214810702120064460848501fa103c29ec4e1041213fe1fd8e76881f0174083801909d60aac252894909fe103c2f78674881f19ac27c84eb0b4e103a27fc4eb0556101e2f7867882df13f415e856f0b2501f6244810700320174084840700fa05bc25284a9129217a40224489820e006408482b309e619f433f804512a2122432d407d820e006408488c100ba0a5c27c82b9084610742138947129225042f4804503da226c03e84ff0c22184c5b185ed0b8e24d449c88a704a2080413a87bc89ff07b444d8107129a101c0868877057a0aac281807107b61f3c2c585590abe05f4498407d820e043443b8109118213f4279802d007601f44a141ed89fa0af40f64407820e043443b84fd057a0eb41d5894d128207b628a8e8c82df0174083810900322304242829701fa1e7439d84e1100a1c2c72883fb02de25345bc89250327081473b416f80ba041c0848019118212140868877052e023c27c82b9056613cc2c0819503da16bc32d8613114e140c352853d0a7e250c3c38407128e064c08381091182095c0b7802d138105be15984fd09e60af40b7837902460b7c2904407820e042446082b3057a16dc3cf8935005a05bc08a8123124a081409e41ed820e042446082b309e62a2c4a8865b0b92064e49a82011ced006600c84f30566)) (q (ReplayFast.packedGroup 6 0x11406780d5019a240400c85350ab215cc40787350bf903ce084810700da2334086887309d60aac0b7891501e601644748575080e20ba079c06d0212160c0678107099a2404125867f019a2334136810b1142043443980fd01e505be084806d0b06033c08384cd1202092c33f80cd119a09b408588a1021a21cc07e805b01e703cc47985eb01d7149410486ee81ab160c083810900da240406384eb0556185430d863b008a19d42cc8b1c819f042403689010b06092c33f80cd020e2334136810b1142043443980c701fa033c30d80450156245402d84b501e607b447985eb0a4902ae30a84eb0556041c08480c70b0601b4480861b008a19d42e886770ab202ac2f187ec819f04240368901049619fc0668107119a09b408588a1018e006429a84f9057203f432687fb100a201c404899b03fa082410088f30a4a23b42f58045096e19943ce85d1084618f430740cd821201b44808107119a09b408588a1021a21cc06380190a6a13e407e84dd09aa0e9c1d683a1109217f448a854d0a92160c47180ab0c9a201c4cd820503fa082446c88f30a4a145c10840ab818e13ac08381090556185430d80a9808a15bc33b406d818e006429a8107019a185c05580a901aa033c149822904d21494214806d0b0619a435286db100101b606380cd0c2e02ac05480d5019e09a42928429020e0424137804504d624cc086887f0492006429a84eb01fa13f407585fd075a05bc3c3854f12b200ec24781a90f9e0f6c3b9879d00da0d441c2831712be15d41cb41a9821a041c43f83ad057a0aac1c9817d8ab205f20b7c3ad0072055c38883db00e103ae083810d10fe04242a4854b12b2015401d8a6a81ab043408380c7019a02ac43f801902121a0c33f85fd12d215242a5895900aa00ec52a40a9821a041c06380cd015621fc27582ab0316065449985fd049e043408380c7019a02ac43f81950bfa0064084818d0f0e15344ac854b0cd2160c124853500ba1a9440280a901a9033e08380c7019a02ac124861701fa042415984f3019e133c269841d084610a4213896312c214944aa85e90f1601144cd87090c2a2db42e38656819f041c06380cd0156185c00c85350212033c0fe8209040224f429289370bd6011406885830cd22db435288050ff6202407584af12c617b42e186610bf903ae0868107018e0334055887f01fa1e741d686650bfa17442e140d189f20acc27986ab0b92168432b40cf818e0334124816f0c2d033606380190572043408380fd02120aac085894b115a2224066842101a20a7c2928681085206a42cd858b008a09ec25b80eb13e6136428180cf13ce1e3c4cf8599031601642cf80f303e214fa067c0fd018e041c4a5810d1112042c456829f0a4a1a0421480d1019a042400c81a90b36162c022827b01d627cc25b84210a6a0e8402d80cf031a263c2a5858309221e74402864e819f1a8439e86a9019e01b20d4c10b115a0a7c29284290d020344066810d1112041c4a580c701fa06a44f98195075a198c07541a9820e252c06384eb02120aac0d4827b04ee01144cf824f8ae2103a0d4c10b115a0a7c29284290d02034421080cd021a222400c853501fa042427e82bd09b2140c2ca81a91336093c403898f007229e402a85490b06124432741a9821622b414f852508521a0421080cd021a2224083894b018e006429a80fd021206340c5898f133e06a42a685710b06278c02284910c9e0e9c25b89a889b31a0429a87410c1227dc3f8854b133606344c7429f81a21084066810d1112042c06380190a6a13e415c80fd124e0a7c52f86130a0601e44f987930b250a7e063892701a21084066810d1112042c45681071296006429a80fd0212166c2c580450cfa17cc4f9819501d6266c2698423100e27ac32785c713ed034621080cd021a222408588ad020e252c06380190a6a03f4084829f03fa0824100853f0a4a26f42f58045096e13642e485cb0b0627ac24884230c9e0344402803900761e744c78849075a15344f944d9821622b4104852503fa14fc27c86888843042c45684f90b5e10840fe82090a7e1a242924421821a22242e6898f031a033408588ad018e03f433584d909a610a421085250152249c151466b821a22242e6898f0072063408588ad0cd613543ac466b821a222408588ad0b9a263c01c80cd060517362d780cd021a222408588ad020e252c063801909f20ae40d485830cfe1244127829d032206544bd89f30f26153429289e308520e9c01d89bb0f9a1b94072848b8daa0282127c1a90b0612440868889020e252c00c853509d613f412789f30a9a278c1d3803b09161aa43b8806d06a2016402d8317133e279c2b983968917043444480190352160c12789f30a9a278c06686e701a9093e248867f019a0434444810b115a041c4a580c7003214d427c82b901fa042424583ad0a4a184c4938503135e1f3c3e8822707b6266c2e681fd12f614fc34285eb13c2011421384b70f2d06a6066810d111200642a5854f13e6278c01d848f03521b9c4dd41a9821a22241d68195003214d427584fd0d521dc411381a906a216241c383170ab20e5c4f340cd818e006414c829b04a603341278257131e26f44fb854b13e6043444483ad021622b400c853509f201c43ac83db084610a43e789eb0a4a16342818b628cb7193c1d389a880f3) (ReplayFast.packedGroup 6 0x33c1d383ad12862534068c54d0f0e094c01c830280df017403680c7003213ac155806f0c7e103a037c297020e04244608485041210a4340853501fa0acc27984ff100e1384226806e819f031c03681070212011405f84a91182121402e829708521a0400c853509f213ac15c80fd056613cc155810b0f3a201435288a70cae16842d485a707ba07cc2098424817f0acc27986150cae2da2051c3ad0abd022e27e82bd0ade1652037c6a5114e18ac32b405d80da031c00c853509f20ae4086810701fa0424085806f015a121405788771146253c02e80a30d0a184c3c989410a06022c4a684270d0626bc3e7891d0f3a07f425482070a7d028e02e806d018e01bc0568107015e253c24280190a6a042427e82bd0b5e166c2c5860b008a229c2548b6904ae193c3fd880901460a5444d86670a2e15642ca40a38b5e01bc063806d015e02b4083894f0c16229c12b8485003214d43278803044e1fec40481090b36162c0228b6909520174086887709f20ae405182930cca174430885030a2e022c2c6894c814716bc03780c700da02bc0568107129e182c4538257090a006429a864f100a0174083810b114613e415c891d1282146c055405d80da031c03780ad020e02bc4a7810b1146043443b8485003214d415c80fd02120aac4928205032201742d7859b0b16182c02288a70cfa095c3278801100e1b54733899b014609d44a3853f0b9624d40e181a503dd0176063806d00de02bc0858107015a043443b8191129e006429a84f9057204243078613011602fc038803900761e1c4a1854f114e178c2f385e50b4201742128abe817f041c0868877057213e4309808b0a06042c4518191040a1afc1ed86d50f9e16344a6851512162502045c3ad0756253428a894080df01b406380190a6a13e415c810d0212033c2d98613011602fc14b886d01aa01bc1d683ab1206145447b406f821a042443688d70322034403740d5821a042443688d7040a041c46082b909f2184c281853501c2016447380d5120626bc3e786d90139035615e82ab0b1e060a068c10d021221b446b8191040a0ae427c86130a061afc1ed86d50f9e16344818515121623da05fc2b909f201b42d986130a0602fc2e880c7021a041c084810b016a034445b80d50b26233a06ac10702160424063806d016a2254086886b003214d44d787c50f9e202406a8279008a188c2b440d58db2064a045c0c700da033c15c84f90b66184c28180190a6a022c34280d511ea043408380fd02120a5c436881d1182240c47b80b309561a0c0ca83ad135e109c3e783db0e621e740388307090211fc0048e2281ab0ae427c806d0b66184c28180c7003214d447a810d020e03f4084810b016e02d4435881b112a233c4618683032a0eb44d784270f9e089c1ed873100e20c1c00480050e9603443cb84811521034603680c7020e042425484a5008a17a446540cf820e042447280b511a102fe03684f9057216cc307408b80da13e415c8109011624142d98792811701b406384f90572041c08480b511a218d43c9406d818e13e415c810d021201b44808873017e06440ca88d90bfa022c29287930a2e02ae2cc86108117006403680bf018e0424480810d10e606542fe86590b060634470854d121e12341d3819111b20a741508107119a042c450853501fa0aac21480ab0142022c07288f30f3a1d7c40287b1036623b2055c06d017e19642c18109021a21cc0c688e10032031c48081950bfa1534487848d074e0a6c1508107119a14d407e86d30daa135c3ca864d096a02ac48a40cd81c203a41d440bf820e042403688cd0216228448080c7017e033407080cf0532091447680d10a4a10a4050810900da033408388cd021a21cc02c88e900b624540b78901018e011407580e904da1b4440480f2819f041c08480c700da02fc06688cd021a21cc02c88e900b624540b780450cfa03ac07480e1120209b408588a109f20ae407e80cf0a4a0354399899d10121b5433280a10ba2108c30785c7122d05be15e82ab0aea0602079c2bd055605f433340eb821201b408388cd019a031c07080bf120209b408588a101fa0acc27986150446195c2c580450cfa17fc29280cf8852082439b40cd817e0334084806d1202031c08388cd04da042c450810d10e603f415984f3019e185411186570b16011433e85ff01d5033e05f80cd021201b44808107119a09b4086887309f20ae407e806f07b6033c07985250c1e0354355859b11da298412282a281e70424086806d10e6033403783db1202041c466826d0216228415c80fd05561a0410489830546022c12288f311da06cc0f940cf821204340368873019a01bc35d880907b6240408388cd04da042c45080c70ba2033c29289830116023407288f3123219942fa8044819f02fc084806d1202041c466826d01fa035407982a3048a033a079c109018e041c33e8a610c56011206ac10b021201b44508201019f034447640bf819a04240368901018e041c466826d021a21cc06784cd01aa03cc022816f00de1aec0d48809017d06a606780d5021201b44808583049619fc08388cd04da042c45080190a6a13e415c80fd0d7a0f6c26b82a30c9208242d7860f0a4905be083810900da23340868873057a0aac02c88e9030201b40848107119a0434439805b122a016447480c701e6))) (q (q (ReplayFast.packedGroup 6 0x26c042429d871e0d6419c429b9356034c1bd8297887e38d214ac7551c320a4e17a829186f6288419e428d9be20b6a13dc2db0f8e0bca050c2fd014109e637d83c684eb39c404b4273863a0f22136c1bd107d09a6529832e84bf14ac1a380f284af026c363425385ba1d2c3a386f90f5e14e4090424f8016043c1628dfd0e0603cc3d786f90b7e150c090424b81c61c0a0d9c31b063e06ca124c00b0a7614dc0908b490f5e1bd2114c44f0a622a0a111c6390f5e2d22108c22b08a62602106c3630485081e23d801883fb06f40fcc22b08a6221a0f8cbd70a522f3a0f6c43f067e0cea0e1c3d9078e1dec3bc8ddb1bca0b744cb82f483671dfc1e441a9805207e20cac1130c89064e2938aa883230b2c4bc418d858a1a3a0c1c1131d3906060148a4282fb043c6fc416f8a561c3207bc10301ed03f60898b5681e7002c3b040eb93660ce2074c0291419039e21386e081cb040c3e140e3858e2d0206ac20d14750346163895c819f12e434340cd851a28a2063c2c7144502fe21c8684815312742a240a389421b0a050c3d901172acc1fe89fc80f3163c28f407185fa1c7a037c38b02ee2242036c40305e501763e086fc80b3125c32b404582c6049201acbe917f20e045f8401989d6041c08482ab003214d4063806d006a02bc05a8059008a01c402e84cd09a2129c463806f11a6092c3268803044e103c084810d020e21ac2ac856f0726233a037c1070212031c02c80450c560acc279806e80e30acc279861504be01be2c5865680bb041c08480c700b2011402e806d006a02bc08580b5112a10a4086886b0d02006429a84eb01fa0aac038829104d622ec045806f11a61934402879d075a0e8446788c70ae2136c33b406f8032017434080c700da00d405780b5020e042c0848895085201c41488059008a09ac45d808b01421c4c14a810d10d614d407e82bd055601bc3cb822700f2231405187870a96233c0be8272814700f40ab407980de14d408381090a9201e4467408b820e042415984f3090611fc46988c90c56170432b4079857a0aac0be858880e3041c08480c700b2011402e806d006a02bc08580b5112a10a4086886b0d02006429a84eb055601c43e880790f0e091c0c680a109aa120c24088d3118a1524467808b0b1102864038535020e03f408484e10c9a01bc469407982120434083886b01fa01e427083a7075a23142a688ce80f3041c08480a080e30174063806d006a02bc083810b021202d444a8209021a21ac340801901fa01e43c380710143120c24088d30a9e2312038c0c70212041c0368035016a03f402e8681015e0434435810b112a082403c878700b2011421480190a6a13ac155807111a6152c467827301171564315867680f3091c0c6899a80e30174063806d006a02bc083810b021202d444a8209085204344358681003214d407e824b0c9a266c4028195031a1e744678787074e1534462405980ba031c0368035015e041c0858109016a22541048429021a21ac34080190a6a03f431184a904de016446984830496193440288070f3a266c1d383ad031a2314467854d0f0d016601a826f00da017406380af020e042c08480b5112a0824086886b0d02006429a84f901fa13f402c848108fe231446485490a9e233c3c3824700f2140c28286431185016600c80c700da00d405780b500de09bc254862300ba041c0858109112a10a434082b901fa0aac39c88090cca17442ea85d3117e232c02c84f909d6104a037c109021a041c43583a7075a23142a488ce80b316ac0f9403580da041c08480c7003200d42cd806f015a162c02284a9021a21dc242805d052e10a4340853501fa01c4323845508a20162038c06d018e01bc05681070212006401a859b0b160114254810d10ee121402e8297041210a4340894301a2041c086887701fa028c4a6406f820e04240638019006a166c2c5804500da2304255810d10da16bc02e8297041210a4340853501fa01bc038890301160a6c0c688db0a9a152c47c865b114d022e08480fd052e04344368107118212ac038890304f603341d380cf0c9623e2038c195075a0332037c0c7006a166c0368445088601662ce8b6e806b0174063806d052e082421486810032043407e810900de12ac056886d0116240c0ca83ad006a236c06684830902229c2a788f8806b0064063806d00de02b4084810d10da022c48183ad032a2074059805d052e0824214853511ea041c05480e100b2016c05088e711f61b5c0b786a9044e011403885890ab600d43fe40a9821a042443683ad032a0b02045c06d018e01bc05684ab00ba0a5c2148681003203f4072808b09c20fec14b8209085239da045c06d018e01bc05681090152235c086886d00ba0a5c10486810032041c1d383a1075623e447d88f70a9a146446d808b031a011413d80bf019d02a600c80c700da02b4072810d021221b4255805d052e0824214868109d6041c07e82ab01aa0e9c1d088f911f6152445380e30c2a186405440e3815a0424086886d01fa0a5c25580e501aa0e9c47c8549114e153447181910a6a033c32680e309162002072c10909061204453854911f103560c880cd819a039a067c10d021221b429a80fd09aa0e9c47c854d0a92238c453899b100e1932037c05d018e01b414b8209085200640868107021221dc460848500de) (ReplayFast.packedGroup 6 0x1d5c6f787f58d462b6a33bc3fd0ced1cde6ed8dd505e21cdc09547f187b2281a2e7c00b0b9d09d673b827486430ffc1908325064e213a190c1130f4e0c840c147ed858a140413987fc8ccf0bf42f384d10e9a10fc6f285148ac70bf46b3452583ca33a2169c3ff058a07a426a82d30f46134424287210ea62d4c05ac6cb016a026226ac3ff03d21c4425980b7016614945a944b387fe13541e5422585fa296c2f34209892228243bd87db1ce20ffc34281e9044a17842ef80970ac612cc10486668fbb0f646a047d38d2632d23e8c5a11a8519de21183c70ef61e0c6ea87230cee2d123e7c72d04591f3617e813710151f1e2fc85228f8b0b14280875507fa0bcc16981908f87079456346778372069c33b442387fa108c6ff47c1804a2e72049c0ff0206024a347c6cf0d461a3a19bc33f06f610fc19b47bf87fa0f1a3dec1d515a90a5e069829713551ec65fe852f17ed1e8e3aa8e19090a0b4c504478f87fe0b1428081910eaa1e3a3cfccc31ade29345d545c7858a00242e3424f8a52093a321c643188d1e564ee81e904211e4e2948d3c8f1f0b4c242478d828e01123c5cd450a6234da3c3cd450a5a34fa3bfc3ff089e0e0471a42d588a200ac1628a8305aa37aa3b9c38103091dbe20082a28c23184471d46bf8d7e14c4651472788a21c9a3b0ce29078d1d7e0888c188e8f14bc68e47458a6230d23a0c58f0a411cde0988dd68e6b293402281ab837204c40d547318a5e3562308c4010d9a38643084711880207a408987e903061b2c6f78099016a2d4a386c1e90802276a343c52d0d0d15ae2c0856a8d3b1a7470547098b362f4a383c1e71c150fee0108b88841308241fd469388021a4c1e346fd82e20d2a349c1e50d250b5616a87fc8ddf38644d346e788f20062372ccf70a5a33c2370cd5f0a5a356236dc02b004e2fba36bcd470a62357a36ac4970aa11b1e3638d7a8da7354c2968d4c8d8f14c46a746c3932a35c21d0c45114a60e8231ac1130c691afe297852d1921120e014848288131e0420441fd87b207f230fc61f169108f61ec8a82840f0aac27982b3047a081a35ec52d18691aee35d85310a5a312a35dcc4f0a5e314235bc7bf02391aae45586048d5330640f48cf48d4b1c8c13646118c222902344c02701c21a243f4469f8b36353a05ec02701c202f43f44697946609e6200827887f739dc1fd88148d271dec3c18dd50e4604b45708b448d1f2904519805f00091a2636580988d0f37f43ef814a8d0b10042118b528d0700a45e0467988aa0cba33bc929025919a60898e130cd119ae0148bca8cd307940ca8ae10259150e08885428ccb08ac662412f83ca04ba32cc10f026e1962331c1e513e118d60f28a7686e3002c31a436b86d60dc2330c02b1a2917ce29585f28cb70cfc38f46598d3a2d2a327c47501a509ce00087491c3209cc16e464b8552059a245c48b05b919262978d6a8c6b043c31a464788ea0cea322c00b1969190e0f28d048c7f1c04096463d858a0d3c0108e228c770f6468f4635858a1ff2314c2c51c45188e228898c817b1b7c05e461b9c321f820f6c1ed05b9186670781ed83da0f2230bc22b1a89184605983ca8beb07a40a545d58a5617521d0c02b07410b0616087830be917561a385d48c1704dc54a460387fe1fd2191c3ff058e1ff428087551c32129c19183ca8a1f1a0c340850e8bff0c841e545fd8a4a06ba2fac3ff0fb917ce2938d4c8bdb026405a81ae8bd70c0417f8e788bd30f640c845e785fa12122f2c2c70f4612122eac02b08a21ffc1ec87ba8a970b1c2a5456f81c215ba2e6c90900d917261ec8a088b8f008c002448d82260b1c24645c3890a38ac50445c19726002465945b387fe0f644fe84848b27044c229822b0a521a5c127458d9bf606b22c5c34f13ad160e1ec89908aeb09b470084e08ae717ec20181e9124115c620181e90d5d0c16163838b02ee0c122b7c403013115a604d80928abf1c046e8455b8a4e1ff22a7c4750679152e75289d68a8b1efc08f4543804e1ff229fcc750a5231ba076c40301d901c617e87570e960bc44cb80708a7714a44294505804e129c07085048a730b1c512453787fa079c0968295852a1c0214bc37b052d138609b84e08a4b28c438d451980ca374228bc2c716ad145619d82fd1705141672e806689ff04c45b044e183ca04b226fce071c1d13763ab87830525136e0f3880a89a30ffc268848489b3346c2938d1c84930f640de824889ab1dec4c08e7109a702c404c44d19c560f2a267c3d9196513361f584b7861e0b8a25ac3ff08a238d2257c2fd1be201c2255c5271aad12a62938d3e894f0ffc17a429787fe0a5a248c3ff0d262822247c33d067210fc19f88b0891b1dfc504448b954e1d12242c3ff05e50dc61b88242890700ac5dd448181ae020a226c3f30f59111612e8166885314bc26f4253979214ac5e7424f8c7218a2124c00b049e09241294425968a108e70683c681b7036c02944218eae0bca106c3590419103e2978bd081f30cf459880f8880f12fc07a43dd851203ea1edc10b021202021d4c11f0c061bd21d3c0c308f90e86228832e872f0b14087870300160b02194c32917a10e4e5e8852d17ad0e161fe8190865314bc5e4431d8926126419d431b868e0ca2181c13705450b060158004854707ac0968ac90eed0a860de8b44853f)) (q (ReplayFast.packedGroup 6 0x177a067c111021e329c0dc863f13ca23d42d481b70b4a33dc093812919ea08644b682830466176462c80cf08a6212a04ec1b913ca043c08981110c3233cc25088570bda0944420807b102e08040e087290db218fc088809d1cee109c2e18ce684f70bf413d463f8c8618fa324c7af0f65190e2d589e48c7f044467546198b3e2792250c4a104ce16a432b431585d20c52130c2610cad116639d879108b117f609f81248a83254c31f42638336098a25aca09090a286c57643a585ee0b9a1a8c3ff15e5063e0138a8480630b1c09b810f00160bf425787850a820bc4146874d1bb6121c378811f049a12d4018818f063e1e920c7c3a5031e0d443ba871302ad036e5878243041a036a2a0c4af0a821e12285c2cb1c75136e3ed8dd51bb60ff40f3850b15650c761fe84da81f30c7407c41fd880207f404c45ed8b6e16c441445cf89da1052122ccff0c7233f20ffc24503fe1cca2c9cdcf0e36376c036458b887218322b3c58f0a4b15542a882650936195a07cc42b01f10ea60128349065d0b4e140823a84af08ec14080c4844326141ad82b5067907b61af82e4838b34bc0bb8ce482730444010869c81ef051c52540e5827203dc0f681c503ca060c08880e50f46081638087210f8503960728c6701ae1f246a082050f26351423a854f027a03141c8823501f508161628855149e08f20f6c0f7001207945ce83ff0f461c0426e8dd10d9e0b4c5c381ed013107160f2813901ee07140c18205022208841ff878f00de0822110c2c502222f1c69e8e0b0952384a102c1e51a7e2f441ff84dd0d9e1a8c16980991ba207b61e980650921071607b800903ca2e745d38b8707fe01ba09cc0f7001600240f280e502720ffc26e86cf0e46025c6e7809b03722e4c0c58c548273191407bc0f70cce04e209dc3d903d904e616281390442024a09ccbc7012603940f28021027235041ec81ed0d461c8c56341398b32350c20082570d2504be0ea812681270b1407b81e50222081433180050fd218d4345812f048a1b2c09b8139027609ac0498ad31d0e07b473783d90389081607b81e501ca32d4633813709c20ea435181b90c320f4c3ea8b9d00422f1a07bc0f7040a09de1ff84dd0d461c8c3e1420581ee09dc1ec869307b234ec16287d1040a351213bc0f71a761ef46a0420583ca2f1c0a38125024e06e43318dcf00421c645ce879b02c616fc31c8d3c831300845c940f781ee159c1ff82c50a4a156426e81e502221b3c3518723000a025c04c80931ba204b46e7820504ee017c0c481bb02f21c5454487328acf0ffc0f284dd0d9e1a8c39180970132024c6e8812d1b9e06bc10282770312091456988350d411496162852507fe079408884dd0d9e1a8c00280991ba2017c5e8452587fe044426e852505a60f4c0c8452587fe079435182d31ba20f4c2b384908a2b0b2c2c9430582220c12286c0090b1514161638e3a896b0b1c36e41db83b6352a1d6c3170d7d0b064da82e883b714ac32440f799ce32d43218bc701ee10044048d4281ef079416282c101ee00840ed4215842a075a0edc3d303b50b4e0f286cf0e460a7e04b829f1b9d0b060f280b101ee095e1e9825683b7079408981da84af07946338b9d01ae1f5404181b904ad076e331829f13f1062e06b8080827b11d44d240f78c32173c26f86cf0e460e8c04b8dcf040203da05bc383096902c607280b107fe04f405b82fd0bce13443d1875308a21c8436585250bd904f607280b102260b1416080b519d1039605883ff022602dc17e85e70b8613442d9874d0ea61d5c169843f1bca1b2c6f785c70bda076c0f285150002179c3a986cb0ea239643a6879907aa0bf419e837b17820ffc070850500d602540c580e50eb20eb428640b7816202dc09e8cec835704a40d5812489ab166c6a0412f822604ba269c2f70cb512ce0138bc684eb04dc35b42218cc62b8434542098a4e2f3a0fcc0271781060e0f28734816f140c058813d016e07e41048503027a051c09381b90d52060c6e742098016044c657879505a61f1410482fb0b8507e605b8503016204f416284d519e904f6162813d016902de2cc80b683071e8c39040b78a0602c405b813d0306051c2d08127037207e41ec8cf283f307e467b41838016329a09ec00b07fe07943d187010e42374409681af1b9e062411081ff027a1c2c38286d91cde07142e485b30ef60bec13a40b78b32134a05ac3ff03ca02d425980b7016617f205ac1e507fe044c3f48183016a18d214fc1b9053d134e058868507fe0f642e4848d0ef61e0c0138e710e46134c0f28bc089a7134c0d74685858a0ffc679811303ca1a245e941fd9ce21dec1e540b1816207f46a1840103d208442cd8d448c870f6432140b19a820f640fe80b10016350c3e98ce6816335041ec81fd058a350c2008685078e1dec6738e71148202c438846638226198a0fec5a103f907b63c1874b03d91df61c8833c8c331e0c3a586188c8709b439087491c3218620fecd450b3208ac22981fd0fba20343be87831c961c8c0d781e50c86093c68447dd8fba08ac0898a1d03f21e0c0dc8723149a06bc0f285c7172d07f611581fd03ca06bc3908e19101b1f7450e41fd995607f468448098b323502214c2c5085115ae2b58736900f19442ab48058b1e1472401c3fd0b9d200617e8d188fff0bf455987fb8ea6) (ReplayFast.packedGroup 6 0x13f4279844d01b60de2226c5c7154a044405e836515de044c239800b00122994414844d14dd11ce57782c5017a0cfc23946bf85fa06322e3cac30046044405e8aef022613e427584fd01b629aa1bac32f0a622cb2088c0bd15de13cc27e811106e908e62948500808301044314165821a042408581c1112e00f442f40b9954a195c36f80b8817b2bbc0b2800b001202f411c875914ca29bc2138aa5089b299c1d3c1e5035508e608681090f4502f60b28009021a042405e804f0eb102f605e823902ca00240058af7074e29920b2caa505660af42268813005a171c35f80e1106e05941d380bd116608e235fc0bd089a191c56145c7817a11343238ac3017a113427d8a93154a171c1ff8af48b8f113419d843f1026008c237447d87fe1832226c47d089a0b1457884738212042c50286be889b109c2e380bd020e04241a4834f158a2d7c4038473089920de41d883683830424085889d021a042c454803910cd02e607080b9038202ea41dc10d020e042441d88c5007221e241dc10d020e0424020803d10d5171e23e85c70eda008c05e81070212109c41f88071c922bec5888ad1069214ac0aa883b065d20fe3d680bd09f213cc2d383f28eb3002c41440bd817a204a23ec10d02121e8c53540bd817a1d6423e4811801212823acc811017a16ac3ac483d865e1db400482c5000902f65778009154a041c08480bd10122c0c062843f005e2bd440dc3ff08dd02f65618aef00120b1440d8aa505660aac11f8a87003210fc05e4837821a041c084892b117200ec43a4835821a0424445899300722432417c1090216225c01d88a8905322cc532481b843e20442d588168177038405d865a902f00642758107021213cc061847a902b14c44b8481185660aac11d81070212030c408481395ee29aa408c10d021220440278a6a90230acc155823b15d2006421f8aa515de2cb456182c5001208ac05e8a868e33041c08487190189203e00386d8901b041c08480c2901311c43ca47158e2a2b8a308c2cb0c21157e30c855e8ffb0ffc26e411b826e046a3f6c0270a151fa66e88e3105e51f763a987df0eed1f4e21f846f859611ba3e2c8711106010444647c39c2a18fa3d9cddb0c351e9e005811e8e3311c423a85d8822304340848b0f0222013a237c75f079508e615982ab08de006438c823888430b1c21047a58c3227ba3d1c42700a91e56083810901891e46084810b07ce020a3c7c35d05c91c2e385811e8f0b28141e447758a5e0e0419642078b42081a3afc0050f05113627c84f30899176658c820789d6081a210c00508410d361a685d88ebb04340848881008221ba3acc4eb020e0424279847701891d0e1ff840316d51cd63ef863e8e530234306471583ca2cf2388c1711c051b9e17880050ead109e38a842708fa169c373447d89d60acc27982ab08f9109e38888b30e32041c084842701891b9e27582b309e60aac3734719820e042415982ab08e620da23ec23f08fa006238ac8b30e231c4415e82b315ee0592389c38305e11c4608982b3057a059c57581648dcf08e4373470b8c321bda2a0c2b3057a210a04ec09d0a811c1604e89528a1702742854703813a262a1c2c09d070910a604e84288bd302742f446e9813a1fb2347c09d0d1d171e04e85c68d0f02743434611813a1842125c09d049508a604e822885ab027416a4623813a188a11ec09d04791a2604e86888ab702742ad463d813a18f2305c09d0c150c8e04e83228dbb02745ab454b813a152a36cc09d1bbd14e604e85388a2f027428b45e5813a179235fc09d1c45141604e85048d6f02745174089813a02220d9c09d0365151e04e85468d5302743fe4181813a060234ec09d1505064e04e81928d33027434c4695813a224a176c09d05d9064604e81908d2702746f54691813a1ba20b7c09d02dd1a3604e86908d0b0274346465b813a1a5232bc09d0fd1190e04e87028c7f02746fe4633813a1d72314c09d1bb1140604e85008c3702743d24619813a38ea002c09d0009183604e87a68837027420d45ed813a261a2ecc09d1be502f604e80bc88a713e408484f30216167c0da85ab136d063604e818c8227044419f82bd0566059408981090f91044e15e82b302ca22cc089810d0212042c1ed8083135a0f4c51f801e82270af4159816511661d2c39187431baa0ae415982bd05562b6455287c315d1044604e82cd058a053419f81090226058c43d811108a611bc3e48b11165a022458e4111859a04441d38019020e042415982ab08e622cc11c4111803213e42758107056613f41558110894302743144453859a0e9e27c810909e6042c1ed808303aa0fca089c11305660af40b3836515f5044e16684fd09e60c5c0898374838310fc10f801882270c5c08984eb020e042415984f30556070421385a704760e9a213c4eb020e0424279847908ee18cc06141c189f213ac08382b309fa0aac00c80d90471044e27c84eb020e0acc27e84f3055616a42d584770032044606c823e821f0fac1f78242819f3864504409d93ca027408780cf03961864088860d0c1e05140934111886a277a087c5a513c902764f2809d0b4a04444f2810f194e18646798cf50bf603dc676409d813a20a44f281cb019f043c0888ca6813b06e404e80870102033c0ec83d30ebe044431f89e50b4a33d420083c70c36))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef458d4351820603fc57983ff012a39c43bd85c916360d4456b8af901ca167c573435180160b2c08180ff0dbe1a34738835101291b7e0148a848d930f641144047820603fc000800914d22a8c5798ad7008e2c0407283ff15ce02542cf8e7116361dec2e4404795e62a14551810501fe0afc3648e5900ce0dec02342bf82060afc203c5a31645011e0818101020a03fc19e89230672101c232815b014a218402388948d870ff449082f5170216d455746498eee02641edc6cf0fc50a1653f83d084fb09f414280c285130f6c14480c2856b0bf415a459383d2164a2e6c5fb080607a42e6460185fa2aca0a0c14102490ace1c1802905660ba22f9c4f51ce906a63aa876b035107f60f481fc8bb310e430745c785961a3214fc6cb1bde0a7a2a5c75f078d15061b786c48a430a94158817a849f14a431f87f9049d146e068896f16a505961f3833b02ca0b9a27ec4c91245059616f816507a113e62fd87b90c35115629884550d2513ce2fd8b430c92144a275c2e505ce0ebc00c4281818a0a04064448b8a6235ea15bc2b1056e075a23dc52b068e152a23cc38102dd11ce1bd833f1bed117e09b87a688a71d543a482f1132e0b6206ec0dd010510c62188082889b0d7c19d426781a2100c3a987df0be9098602c826104ce021a145c28b0ce910f61f182e88877154459d8554884f10b405c4415883e0b3c73c430d861a0b9a140c28101f5104e24c83b70171087621e821d0c1d02fe65a8d3d02aa2e72055c51b015602fa208cca1181a07ac62f43db84b209fc04843a7889e1a4a1bcc58f0aed0dd62cb8b47017a1e3a1b5c35f01d50bbe16387b315650b061ef843b05cd0afe0f58403012d0af621c83b101710aee61b83fd18710ae660d8c1f07fa307215ac7b305e10ace19f8690855b06f43d342ab80320b9a134c51717a9090e16486a88483117c19d423f9a3606f46b642219ba2391404c420d8a5a1802103c30905c907ce227869883c32654361852b1aa507061c18b80834338c417a410f853a117c05c40198032043a07cc01901f1059600c822082c300641b5415b80320832089c0191431044600c8160821b00644c2410b80320b02075c01901d5042600c82be820f006415d40e780320ad205ec019055902e600c824281230064120405b96420f64245404196420f64134403f801209ea01dc12505ca1534290403982b606840924037858a00ce16e8de50c6500be2978698803302f4084810d006e2bd4019802f058e18643908019020e042405c821f00723a6c5528ae916a616845924039807200ec0198af5005e0b1c002876d067e00fc21f837515f500ee00c8809160600ec57a403d87063a8201cca87007204445398a7100772a941ff802f00661f4c01f4039803202f427c84eb021a041c08482b3057a039c404803f082210fc01c803d02d6165c1bd80410122255c465803b10f9010605e82e505ee043408580410122016c434409181222a9202dc1090216227c01d88ae80830b1c0178033154a0234002875705dd00f601c802f00662a9441b804100b61ca401e40e7817a13e427584fd084e0e5441b80e700b60de4020caa5106e0104046810d02121f12020c10d021607040208164807b070401e882e81cf042441a875d007a00ec46f40b9901a0062048c3ff160500e601c802f805e00fa01cc033007200143c180bd0212042c3c88785169900fe3ca80188073078405e4019817a00e427582b309e60aac11f8113003100e656180bd0212043401f81b103e6024427c84eb082a081c01c80b901ce078616587911699039e04884f909d6105401f80bd021204340d881f3040e00e405c8aa500661b743c18791169a10041e383d30f5902e655280e1017a042408681b100660b1c20180b90c1a1084344837b03c2165c083810d10fa042c45282b3057a039c0b5892c80732a9410380e1017a0424086803f036207cc04884f909d61054019810716b229f416380b90f221d0c344887d007600e44ab892d0a8222cc38a4207954a02f4084810d007e06c40f9809100662a3c54e82c7080600142d384dd152503a629580e883e707cc561403f85660aac01f8e25003100fe01f80bc83b717cc0ed40918b4a02420f9c02314d505b63d984a682271e4423d41118f2202f2048c0bd0f22081a01fc4eb09e61e4423c4033817a04240868033006f06c4213804c8067044401b8a6b017a2a9427c84eb0572043408381090556042c3c888b3022607cc209803f0122023444c803310c9044e45980bd0f220e9a048c10d021223c40198884807f2a9408681070212042c04888b5006605b201bc111006e00fa06dc403054500fe08980bd0f2213e4275841101b6042c086801f116600fc1ed4113817a1e4415582b905660af453a8aa509f213ac2088a7107fe044a01bc0bd0222045455282b905660af4155844d006e20a43c88a75080229f41d3c5a10bb100de05e803705be1eb201fc123154a00fc1ff8adf074e2cd201fcaa515ba0e9c5994037821a041c084803f10d600dc462403f821a041c01f803310f1113653580db017a13e427583798f221042089c115154a0ae408382ab105229bc0f78a6703ca24ea088cad1000e29aa06dc10d020e042443e8033119502f60888107021202f406d88091d36114c40b40db82221c6405ec111017a2bbc08984f909d6) (q (ReplayFast.packedGroup 6 0x20e4410849f015a2072073c61718cd028e17382cb058e395a04dc0a301f2042c260809b06b6039c275409b81f203d408584c1013604140a5843d01cd0416215810482970b8c07c409b821603e41d883af05c6028c04d80f48217028c07c814b0856042c19e414b814603e40a583550f0a0cf20a5c3390145031e0cd89cc8147031c24e814b0262102c04b82c9058e36c425a8aa11b52130c2ce8daf08b20bdc00e849b09e6028c52c44c385920b1c04b8dab081636cc31c859d1b5d126e16482c71b5e36c4188858b093512d61f3814a893b168c0a5449b893636a222cc2c7059236a46d880971b560b146ca840b1b66284c22c8dae893717ec42c44598c7217ec42c865509361274171442f8b4e351a20dc2c71a6d103618580b888170b2c16383cf8b4e34e21e6c35b0835052e16482cb1a8d025e04b80f5858e1e8a04bc09701ea03e616382c51a4903d61ae82e901370f3407c409785920b141638d95012e0d9c17482c705920b141f38d94812f052c04d82c5058e0b246ca80f507ea0f9c2d585a705d2168c1738d810b3a36cc1b68db101ce36bc05c84c3188607a404b83cf0d9a17ec3f08da90bea0de46d6414b858a0b1c1648d9501ea052c1f384b505d10f6e1b3830b05c9052e16282c7059236541fa840d0982130c6d88c4307ce0b1c16485ab1b0207a416382c90b5636042d3859d1b6602146d781b91b9e1c6c3ed814b0eee36b41bc8da8879f025c1ed85de81eb10b421582e701e90e6623f845881eb0b1416582c7018e365c07a83cf067903d627280f5058a0b1c1658d970816368461e80c7085610bc21684f10b5616746bf8d9f03d207d416282c7106220b42fd85b11b3220cc2a4851c81eb0b1c1628c830596365c61e840b1b4210bc27a8be3073203d407086b9104636642fd859d1b3d200e0c88a1b05dd090e29582428fcf28dc6f38a38850f17c414347dd97961b74635467582aa2e8222dcd570a52357a1b0c46508b50d5e1b08357017115ee0cc828b0cea15ec1548b388fb330c468f80e519e51f4e17e84528f9f145c26e47c587fa1f623e1c1eb08061f7450847b98a62190a39dc3d90802152a33fc3d91005193616480290c31181e01483830dcd16f62988b9e8b730ff40c78e19148916361c181848abf0ff426e44d787ce0aca1a0c0e105330ffc04c42518abe0d04515873b1cfa135c12886070532080c32685be84a316f42dc82510c99157e33f86810b710886298852f1b9101de1e1832a80c7163446a40618a560d1c280874905ad0126024807680bf0b1c02f822101321abc36580630cad017e163805f0eae0bd403280610abd017e35180e300be374239ac5fb0e6a17723d9cb3106760d8405c47ad81c21c522dac5b50bbd19963328c548c0b0e4405c4591804616422c2c5130a221a04302858511551e8e1658d388f2f0d7c323456183ce15820fec0e103f9171e7048dd50b8d15862b08a1e8e670b2429586428b230554407451f889e1cca0e2c1c51789116e22d80b8892f164428f4261892e0982144c2a9051107061ec81c08dcf0b1c37340bb804e02ea00dc541003511560158454874f14c41d340b5858e02d233cc531134510ce0158678863714ac18d410f88d2043a0b2c47102c90b6e00582da882710cc2094095812a2c020d9c2c90365092e163824a82d305a40cd89748f2b0ffc35b454b8596152a3c8cc7b03ca317239cc4c1098615fa399c7c30795165626084c30aed10c62158430895b39342c4439d895a0e7215cc2b90b2a342c1ff8d0e8b2b10042018d028577079c0f582ba88331f3c39944098596142c3f3439d88320bac1ce84090e71067e0cf85948f0b125425c80b88f0329440c746bf80121afa18ac31115422b540a389ca832f06642bf8ad5011e065c0e9816a80ab0ba417283b10031006e27b836f149a058c022830b061e0c5400d807f00a91dc6022800f13fd01061a38040810f0754043476196ba063a20ac4e708291d7e012875d86921a4201dc147062200ea3acc0d700991cf620181eb00dd194632885528e330b1c35446b18d62379402182dd01962aea368c7810da110561c8819880db01b43aa818e87470e8c243841486a7121c20f87970ee20d4a36fc24d0e79133e65c84cf198109be33e826f10a207fa35cc42d085e201231ec0250d2512d61b683670171106e1aa80b8880f04dc2a243e3859618ca0c9c17703250d461c5849082db0b2c0b642bf87ce0f420c7c2c70a0104161f180b882070a9c15781c7047503fe004863c80cf2bcc023c06706f6011c0c78ac101fe1b7c19e8af881ff0254580847106a1019e0338ae715ae2a8c04a8b0101fe07943578403080d019e04a85ab1601011e56b80ff012a2c045428105008e2be41c180670d721b2c15f8aa282030f4c1e8404782062bb402382c7020a03fc080837b0d1a1ad40338a848203025458089230b4e2b0459581010b562b9a080c10101fe08ac20d4103812a2c040818aa116120b9c17b85a30b5616745918ae71636173455143518dbe2be2081c09507ce2c0204ac10315461c6407f8af3012a39c43bd86cb0ea60d4425a4743890a0bdc50a8a088e53041407f80671cba0bd20f9c53103e51c6657983ff15451c5620087611481179e298838303e50d465518af306a22b3c08180ff07fe02543658e710ea61dec2f385c91612) (ReplayFast.packedGroup 6 0x1cd20c9c07f0325164603f859080c301fc030424f80fe093a27cc07f09f1083603f820c8cff01fc3d2423980fe08e205dc07f0175027603f809c8cd301fc382432180fe0c82331c07f0cc5197e03f8976827301fc09c465b80fe1a3a32cc07f0d0d18d603f86348caf01fc334465580fe1962321c07f0d11150e03f85428ab701fc2ad460b80fe182a31fc07f0db914ee03f853a8c6701fc36c40fd80fe03f2044c07f0111151e03f85468c5301fc345462180fe1a5230dc07f0d19186603f86848c2f01fc32d460580fe195a2ffc07f0c85176e03f863e8baf01fc31945b580fe18a2280c07f0a0115ae03f861a89a301fc30c400580fe0012208c07f10a90eb603f8e0483bf01fc35441958b4206120c8c72b0ad5061662c8c730322077c62a8195078206142d68c6909360eb403f844f0a62190417b8411026e1ee41f1863f0d461e6470a812d0a26175c4d344118c820bdc64284d118150eb603f8c81191e326c0f383fd09b604dc0d0877b0bfe186a12fc2f70c8106160c8819518aa31a41d6859f0b6a097c03f87b90d462d54298861b0fb60f8c3cc838d0dc605c46058c0f180e37742fd818507fa1dcc2c085db06f6104432e857c84bf01fc298863f1c2a04dc12f8c848b6b32946478c9b07fa0c0c6084597843e06da1d6c1950322077c634859f075a147e28f8aa0875b0c446348597075a0fac3024597898a323a1f5c3eb05cd13d619f86c4832b31540c881df032a13d42cb8c690bea01fc30d8dd50c2e266403f86430e4631ec50f8c988b2f01fc62a81df0322065463485ab192e324c3dc81370d462d5460444f583be064462a819518d2167c2ce8c97192631e4298813709e9065603f8c690c42126c1e68c97192a31e429881948b1704c43e3442587fa136c3bd89a6832331cc62a81910b3616a4636813718e21584631419198e6077c62a8c690b16165c2cd8aa107a616a40c884250a560ccc6f782a1098a31da212cc8718fa0ff42124191991632741fe852b0321165e2cd85a9154215041e9859703ce16d40de89db0e1a0ff460345b599162e441fe8007004a152a2cbc6c5067e1504550831118ee2e3c1fe80250fce31fc1f5c3eb02931d040a4880489ff1dec2ff42fb8fb616d20efcc6518e6165c27f8c6903be318417d8c5a8c130ff41d9c6ef031d077e03f8c550b2e13fc63481df07660bec3dc86a3190a04dc5aa8c068a3f0f4c11443b39936323c09b82fd0cfe0c74652859f1901077e03f8c6903be14c431f8e1505f6269c2008c0685f701fc298851e84bf0ff44d341df98d2323c2fa807f07fa2b3456585030c360bbc6ed87db05ee0bec17c82f514720dec1bf8ca30762327c12f83d907ae283c3ce85f90fde0ecc0ef86088c7b08f4638451f87fa147a27fc4ff18e5134e1a4803c85871d0426982c28c6f0d1c01e46058a6214ac64f44ff8b2e13fc62c417d80fe05f227fcc690c0a13fa310c5ab18d513fe63585f518aa16ac27f45dd891201e432e85f90bb913fe03f86430e4613fa30bc1e703d63012302c59d18d517d62988c748bbf002c2d845d387b216c22dacc170765165e2cb8c728b631ba40d984a1064e22c22cbcc590b16315463285a90b36319c1fe8c7118c60f64212c1bd084906560de81e70329162e2d38c6a8b0f07ac1c64549826e0e3228ec349102113fe63882a118c513d60f3838c89e70f4c14f875289d7075472483f10b0d13161fe880289870dbc505438587b20e12260c1d50c82007474144b780fe022431c833f144e16fa25ac6710911128e1ff81e5101512761ff81e513b5126e188864088b31cfc559442d8ff619dc215ca1b1565107620081eb16aa151438086ff1c321f7c2da8b64883701fc0f387a50c3206e438084ff024d10362fc83b2871b01fc1c6403380fe0d3c019440b80fe0652202c6210bc10f7e5a78b070f4d0f361f38aa08767376c6ea82f3162a04b21d8c80506f217e43f5438f870e05ba199c07f0a5618fa165c30f08190b2619f82f70ee900d601a82c91b7a0e0c6da42c987160e1c6d442c783ce079462642c58a62113c31e42c18f263512143c07f0dc509960f281a084031a040de81bb0d5506860d0812c82972eec1c18c68821b2ed46128383184d03d60dc86b080ff01fc07a410b866a0e3c302407f858a0b1c03f8d24820b18dc2a840f98766165a073c22b035901667088b470aaa099402c409b81360cea056c3df096d028e19c833b071e0d8203fc3e700fe0ba204fc495014501fe164841b00fe03e204dc3df06c1025e0738d12811b09740b5407f812e01fc07a892306b60d541af82bf07ce0d8416080dc80ff025c199807f057e03d203fc09b0992131c1c884a30666025c16282c71b3a0b1416382cb1b2e168c6d0807f0b4e197c6d1407f858a0b1c1658d9707a22134423882500fe207c06280ad190501fe16582c700fe01ec41588190402023420e809f0da2101204dc333012e0b1416582c70136365c085810506ad042e162809b058e366c1658d9706660ebc04b85a70b460f446d18da10b3a12646cf8655017218e421a884510b2175c2e98833050e217204dc2cb058e025c19983cd013634e2082c3e107a1028e24c83d081370f7c1e8409781f2026c04b82c706be028c0a68125017d028e051810d085a0f3426280f502ca16ac20580ef058e319c6898617104e))) (q (q (ReplayFast.packedGroup 6 0x154323835f1a4a16a426a405580f63154049805500f602d40058c64816b01ec6338bbb18060ffc02f81eb016917e62fc85f6860f0c1c3ad86ec8127024c2d487850e6a153c1bd8cb1182613ce1ff81e5094e13cc2484785812632d239ac07b01263152384c40b02320e32361c3ff04c918360f386c289ab30940728d128793155417b8abc8127024c26a860d0a9e0dec2d48b990b422eac0f386c30791183603d8b8d09ab024c26a87350a9e0dec30680210b422f540f386c30e1118362a7800706f618341ff83fd04d11cd6049807b17760084003800509ba0ff405a44d581261cd42d484d500422f0a26ac54f06f6001c30683ff0b523082049c0930ee601ec633873f0c8e0d7405f8c2503ca276426a47738b52344a39ac07b0b52318a049cd250ee6002c049800b176e1cd45c547738a6e002c5e38b9d0e6b00843b940b58b4231ca03dc735016a01ea3bac18f052738643aa83fd052502d60218c1301c202d42d08cc28e6b010c5df41a186ba1e3c17482f707a6170c60940998b5232c203dc043196901460f584030341010e2d3807b0086026439a800b00a234a239acbcb0e6a30a2120c59b05b501461af834306ea0cec12084cd08d20b2c05c83b500a11cd625986b38b42357232ac5a91a2d02d62af86cf148102ce3918654813301ec04c80b3016a07941ff84dd0d461c8c09686558232373a059c04300f602cc1af834306760dec21f86119c5e09a62d08c32816701ec6118bb50016145c2af813b1866166461840998086026402ac35f06860cec23480548133010c03d8655013202cc005859081670ffc05987cf178902ce134813b0166347c2b2c5991a4109a62d0826881671d5c3a5813b094e0dec19c833d067e0d8c1ac843f08d2383c05c83d3014a021404181cd019602ec5e9409987fe157c0f586cf0d4615bc04c8dd1178a05c4005861101c61f8428080b30bc238bc32e856506f615fc5e846558d6619542af85a91a22348409d85991a3d1ace0058c228cab145c5da45378b523442299c1e70cfd0f262cd8ba8852b0ffc14a84e0808f1d5470c842a8087010c2d4804700462f0c5c38bcd000e04dc34281bd0e11011e2d48043008e1c1400385a1079105a62d38d54808f01ec02185a9008e2e645d181370a6e05462d08baa808f001c334870102d2266437b8137023e07ec08e81511c1205d40b980570caa008c07180470c2a0c5c2d0855f164e077c29986a082d3008c00380e30b4205a22c8c5a11a65064e1c581928ac704dc02b442b88561efa021c0430b52158c0118bc517862e1c00385a109a22f5439081e7143e126c5e9456380f616a402185630b42008c3628aa107a61acc2c887058b4e2e822c8c35d0b4e166c68b8d570b22356a359c6b317561eb45c446b3800e038c3c187bf1a42123461945639a221cac2b18b9a8c2f169c69445638cd21c842adc5a10b3634cc1508d3089b7001c5c344b388061c32258c1eb0add0f262d38ba11a2e35745e58d5503ce04dc04e40438b42010c03d85a90046002c28282eb8e42166c2d382db9a2e35741508d5a8087168402185a900f6008c00580e30c361d2c3c1807b05b60f642cd8d651a3e136c6bc42db8f7e158c16d40438b52010c2d080230b36002c0d8c50b0e422f545e182a117a5010e2d4807b0046166c0d885a10016038c3c1804307b21efc39a8d6f069e2eaa021c00b0c2e1acc28587211ada35e45d48d1f02aa0d3c23781e7008606ba0d8c59b0b42002c03d81b109620cfc25083d90fb106c6005861b0d6a038c3a587830a161c8438081b107b2272433d87bf07920bac6908d75136205dc54041b19ae635e43838d1e82d3157c6b340f581ea18ca07ec3d90e1102be2d48bc28047008c0138b8680f702bc00580fd0f0a34941af833b048211a416582e300a201d400c405186be0b8c0d8805100f605a400f40fd8e7e02be07e83cf0b52168405740fd81fa166c1e78d410966156c1b58d248ab7001409d40fd8b42156c07e80bf0eea166c2d48d411a2606f431940fd8b52166c1e78d3f09620cfc1ae8d251a2635041ec80fd0e0912c62c7843b096103f639180fd05422faa2adc7750ab61dd41e787730f091cfe0038b9c815f1cfc6894043815e010a3c2c3751a491dd60118b9c8ee7001409d84d48ab7156c69e473f8966142c3808d3b026e2d846a14655804e195239ac027094115762ae85d68b2306f42c8472b8016001c5cd470d83d6190a385c629184913fe1fe84db03ce13fc0d046a98a5e1aa220cc24708310c7e192831f1bed1c163a58e0e8ddf05c444846e987fa01ba2b6c1770ad90ece1ff83b2865b0fc432082e905ee0cfc196446f87fa11ba371ca63031d1b7620089a68db306f420546959c2a176a347c4d10e410c6617e800b06e21b9c18c818c871f00a41c745f586f60bdc1d842c3939e15aa0cac1310585061662c818518d21a3c34a819518aa17d436c856b1baa318c2708c028db3315c64c8c9b18f606f4298840b0f22302a368c7a10ad51aae1b782e88d171be42ff463d9bb615aa0c2c68b18d2061431e85a10a3e31d2354c38102d91a562cc81848d1f16940c2463d98ca1a2c0ca818518d216642fa8c75089e18f22f3c0290bcd1a3670a86048d1706142d18c6a8d1306442b5407f80fe1ee2343c07f0fb90ad603f82b48d0b01fc385468180fe) (ReplayFast.packedGroup 6 0x11bc1fe8117085504ce09583830266001c0a8413387fa2dc408bc755022d04ae0038b9e81e300b407880fd8016185a07ac37d0712107c1cc40f18086024c0c2802d001601ec0748591000e002c0d2846f07fa1efc1e583d3087e2e6c00187d50b360ada03dc3cf00d21f44074802d08de2a841e98b65184901a6132802d81d2010c016807b00d203f45e480f117922f3409b848680d301ec01680e901fa010c0498bc900d2112a078c323176901a630a806901e20ff40f3856b081a0b0a078c327064a38ba03dc02d178d01a60f384d10a661c0439081bb16c237446ff813303be09ac116852f02f21c5c397402d81d2010c0498069005a10bc09a812a805b01a407a802d01d2010c0498185038209a41fe8135022e19a403d40698086024c074802d01ea01a4078812b8b4e1aca078c1a50ba210bc32682ea80d3140c16681570382135401483830c0e19340c080e30c360bdc38083f707f21ccc35a806902ee16846ba8d6f0b3604aa034cdd100d601a40f180f107560c1a0bac17707161a220abc3fd008e045e0f386150e021c843f08b611ba22d146ff85e1026605d40dd867d045a019c08b41358052193438087210c2a079c2998b611bfe37440dd8133026e05d41168067161a045e39681fe81eb06cc07480290126193438087210fa218540f3853316c20a846ff8dd1037604cc0ba822d00ce1cb42cd8b1f03fd01ee0f38d49173e04dc20385610372353c1f887d4805b01ec0168bc501ea03f62d38bca81eb03f42d8407b866600b6021802d1a4e185c0148d2507060d12016c0f501d2010c0498185026a00b408b81bd0b4e01ea08bc029000a1d5c30a8633029a0f3c38985a713720cfc08b84a0805b00a43268721005a18540ab81b90faa0f4c2d84157800a18cc342867f035a1ccc09981e3048e055c387822c826b010c21780430126061407a80e904de04d437a8def1b9e0794613413595fa2be430a88d50f4e053409a813313720cfc12187210e920b741ec869e8487373c0d681e3083103d6021809301ea090a03bc383005216c4002860703021db4167807684872e6c5cf8705005229a4536861507822e740c08607048616c41fc82f906a6045a07ac0e90cd21c8407a855a868b11f461140f58086024c0748345004200143a5861506921c7c25085a701ea045e04a841f000a1db41c1818105f20cac25283c308fe115c58287d681eb0d2407480f5184a198c08b8628868b169c6a38d37184e07060f2844281d316a45e18043038216a407442e189ee0dbc008c011009d03a61708d15068a03a468c81371842344c1c180510b423482074c5a71a2e15043628c211a26346c19f83ff01d10d160038b98838316a40e085a71a2d07062d081c10b52346409b8d210b36347c20e8c20838316a45e181c10b5214e401482431a3507062d48539008617ac2d387731a2e16840e04251868a09420e0cbc30b36348468f87c507fa1d5c0e086a31a220c4409545eb978600a43a381de8ae30ff40e044ff8c7a1f1226ec1eb08870ffc02f402f870200ba181c4030605024e2d38092874334ec1bfc4e1184907f620181eb0d5d02be20181eb0c91024e0fe8bcb015e07f4049804308860e8c003800b00022f242288b87151202541d08bcd026e121c1bf86990aea0432243c4ff089716845ea43a18d8a2a842a0833f07a60e821d1c00b178902be0fe80ae87371bec5aa437f8d261a642b5869d07360dfc6ed848707460bcc1fb8e788743094c1d0444383fa2f1a199c04317910b6e070857083fb010c04981fd0886002c6948d4709ba06940038ba105b6112c35942db8b3615042d08d57066637bc16d44dd83fa34e2225c3831aaa04dc0288c28888707f432a42498e7a30a20fec1fd0492114426e83830c210926021809303fa092429c80930086025426a8afd00160ff423783cb078e112c22183d31542352409b831d0ac217aa29cc0430a2f16a468a4249801609241c18451109e308a26ec383109d11be3c187230ef637545b08119168907f60d985a90b4211446898d4303fa3092170c00b1a2109960058d248493002c69341b3808634da049c5a1012506a60d4850082571d0440281310436183c0d9812a812716a402180930db609920d9c5f30df906c629586368127024c0d880430b422f24015845108de2f520d8c0430126009c28b876d0eae06c42d48615012a345426a85390fc21c84380802707fa11bc225824083230e2c0bb819083630e0c3e2860708a21c9c17b832b067e06cc1e982cf05c21642049c04303621b6c2d480928363010c1248bc90b52166c2d080a7090606c226ac5a11aa10926013850b0e42166c2d485a1049109be0de869e84cb166c268872105b509266898d410542350a07ac0f50c3109060f3870716c237fc5a285e1026609ba05ac7df0761010e2d3804280ab00240ef40438086015465c40438b4e01545e58055008602d4635864706be34a402a8655001634e461481e500be100c35940b580aa169c2d48bcb1742008400380939a72141439085a1048101ee2cd8d5a80ab01ec04980550c8e0d7c65985a900f632c4059c0e5182501ee049805500f6191c1af833f0a9e0dec32785a9016a2f146118d1107fe079413284dd0166017a05ac00b016a039461682490b361f6205acbc318420ffc301805f0fb207ac2b2407b8126)) (q (ReplayFast.packedGroup 6 0x159c1308550874333042508cba831f16ac0c78ca68587100c161806c831f32c46598cc51986079c2ce8cc1031e15ac1c687551baa1f6c0988dd102e21abc65b83a1197a14ec62a892306f619621d0c2670742177465d43a1856a1a041bd83a08d5f063c3aa83830cb10bbe27f82ef199a0bf466946a98a620eca34fc26909fe32da01fc03f18551a66697852d1a691a560138c648d1f13145fa45e18eae1f8c2f046118a0218442ed468b8e8a309a135c26b1aa11a2661a8529185919fe6b785271ae919f625f80fa885f1e2c6a28d431a6e34ec6a08029074e244c27c419f9a8a2e7469e8793085d03e670880f9033d0a36146837b091d19e67178cc28ceb32cc65c860119750ace1c182b28beb0e0c2fa46599826034466143db87b6331232ac3ff1489193e5cf852f174d19361c187f68c9334b42948d348c872e942948bac821f043c19d833d0722056a2a5c37b0a9634c2132c2650f6214b45f9463f8052351a1f5c3eb1a8d18f60138c6a8c7706a468a46379b1a14c46c8440d881a3452104c20917a1008e0118bba8c6b35442cc8d4e895712ac6ac46338cea355a314c36f0ace0ba230bc63b1a2d18463aa87df0bc1181e6fb8d188c070e2c68e45f99a4614a468d45f587fe20522f5c1570ec517861fe8b710bea2aca2e0c021173d16f66be85291add16ee5d6852d174d16c60aa80888b17035c140456f88d61df210ac481042a1f522b6c2391b0915861f886410ab7005424044fd818a13f4140443b8b1e10ea2abc7d5086e062a2aac0211741154e23a854f018a1324140454b984634cc2b98d2a8a831af461744fb89f6347229ccd7d0a5a35d2252cd7b0a5a35ca210c97f094903c60788d26844b0f6411241bb87fa152c50d8420833f06ec0cf8e108a0f0dbc392410580560412116c22d1a2913ee2968d2289b709bc36944a59ad614a46bb447d87fa2922237c1110aa9090e201824281d305dc074442983d215ba08bc11719590ace33c83d305650eae27684e508ed0b262fc85ba84cf32fc16485a7059216ac6098cc519622efc1c582670b46330a02ec70700ba11ba164ccbf19720b242528c1307fe10a46098cb7194e010c662847d07fe0eaa252c2c9196632c460983ff085232dc0728ca6885310a465942c9859232fa22bc14d08ad0b2625284db196e0b240148bbe85930f9c17482c905cd136e65c84a5196e1aa460944d586ba13ea260c35d0e4912966538cbf0086121c25284c0899f079c29d44c186ea32ec65e8193177d12966538cbf0ad606445df446f871615b2196ccb5196e329c2378cb1065a167c2d584a5197232ec65984cf05fa281c1fe847c894b14a42d58cb9197a0d742d285071985028e1ab80a289431f0c60943db8a5232f204dc35d07b6026c1744487998a14b465f446f996a11bc65b447f82e21fa2237ccb108de1dd423ec5a519850a462808e1907fe0a440b6446f88de32c2056c0ad014502be07080ae88df16ac65c4457867e0222228c3751979112e1f38e1c888f1a544c4443d800e193207ec44f01f910ce1e9827280ab009402a436986d20062217c68b00ad107e32b8c28883b0bac0ef4419801216c204ec09d15c219fa206c52b1a35101e39187f487d714ac6ab42c385ee0b0a1e7c02517290f060128b9a875707ac32c43a38b7a2eb2161c5ff0d4607ac5aa858b05850a2e1a5828b06f10e8632e857e848309046a4426984d232da1ccc43b0f52154a1c4c02517590df60108b8c86a700845ca432784560c9a1a2c0090cd10cce3f18776865b010c66243278d1e37fa192c1770a5a0a1a191c63f18c50c1e013822b0c6908360f5820c85f3009c5e442ed83ce0e34570840a85d7079c3844263824e098c09442dd839e049a167c5311a690a2629785311b9909be29785311aed09ae2988d7c84cb0c5c13242698a623312132c5310f61097e1a3808883ef00940148b8681ab03540fb42478a6233da121c1e90c8509062988d68845b14c46914033801200ca10dc64107d501661ae805883ff0a9c14441fd8e5617020e0c4c1025d06ee1ae855683670d6c21e41798a6210ca016c1150059055e00486b08157086c055415181c207f209ac043196d04ce1e98490822f00b465c410588a203f634e8a2d0d2503c62978d2e81d314bc1c08688812700945c4407b867e0412034c3fd07fe3102016c04301260614074802d00d201ec1d180f101ae0b841298bcd176a04dc0f2838c81e3010c049818501d200b4034807b0746035c17086c51542094c1b483f1003211b44d2821f02fa2f4a03dc06909b600b2034c0690086024c0c280e9005a01ec07880fd022e0004217838301ae169c1708c291aaa355c2ba852b065a356a08bc0070e0903c630a80e9005a000407e80430126061403d8069026603c408b838301ae0b8409a81370d8609a209acd61185614ac0b641339a9204dc61381e507fe15d4405825f1a9d045e00380010c2a2e7c078815081fb03a4034807b005a010c04981851a6e1cfc06b82e11a7a0e84351873280d301a407e802c80d303a4034802d0016000402186151a4e1644078c38307fa1f1471787290ea61d5c2238def0fbe1a8c120407b805a03a4021809300f603c408b80070e0a10bc1c180010d8a150419f82ed0b4e355a08bc0010266045c26a83830d8a2a842a0833f07a612441768c2c822f) (ReplayFast.packedGroup 6 0x1bc403383a70002047408f85490452269c0a981fb03da078c20b82bb0b09098669d82671a91069e0f085ff0d460de41d681a71a2a138461341a78bae176c3fc85ff0e461a8c3cd844f034e26641d98c21084a098461841a79a2635041508a1f034e350a1d6cd2306fb138461a40db83c2036c6b88d571a9634f41d98c2c81b7078406d835b03c2031c1bc813706fa16941a0437d818e0d6c0f0859f0bae0de42b58ddb0f360df422782f9076617b45da42f9826e350431c82f903722d0c72a437d9a8a2f5c1c184a718690de669d8d491ad2113c2f68bcc86db18ec5e143678f7628746a9435b83c20c9e28080db0ed60a8c0b58c270d8a0cfc28f803d17ad0a8e6a2851f1a6d036e69c8d4703522f2a055cc3516aa35f201dc03b015616940e5812702620d5c1518c291aaa356c06d8d5c854702ac01d85a50396049c0988357064e1b1c120868b04d60ffc1514327815600ec2d281cb024e04c41ab812702620d0419386a9176a16346194357984a350469d8d390ede350a1a6c91305e103f607e8d228613035407e81a917ad099e6b48267179908466a28b9d1a7234dc103c02501f903ae1b382068157190409780ab09d5005e00b834d01d634f468d8d57185a10b41ff816b1ade282c2108357055503ae1a68017061234f46b88d1b1aae30b40f283ff042231bc23580eb1ad601bc5e7430989ae0b94174830900310d360f08d3d1aae05ac6164017802e169469e8d711aae352c5e7858d1add0d0661385871aa10c9e0938131059330d42c38d7c81ab07dc2e08bc8818f02cc2288cb904d20352059c0b3018e0162130c1a7186507b6610816b1a25031e29a81f1018e064c29a8bc3002f16940e58017024d076632b8c2481d703ac19e839109ad069e0ec82391c3218e4294824f0796189c0d383f50cba0b22063cbcb0a6a078406381ec82d715ac0b585da818f14d40f085a50396049c0638261064e0d0424180fc86831a3c5f343278026062a18acc270cae3452177c65717110ace62486571b1109865f684c51801080620f8d1683db2f0c0c9c657176905ae70a8ddb0e8503562b585db1bb6385465a8743182502ce05980590a6a03540c9852902d617e20c9c56b0bfe176c6ed8e15027e195c2038c3282d735f46a2842d1abd04fe68b8d210856344a06ac5350396049c0c98017818e005c0f640c7827e072c09480c702d606dc15280d48327072c09381310b3e14d40f0831503520bbc69c8d41089e0be2059c2dd00b202cc29485990b4a15ac7388dd50402098415981931ab2347414c8c2e856735041598d3e84c335941598d62840314d405982010b4a09841ab832585560b9417483ef05950aae1ad835505960aaa130c5290ad637547388d371a8e345414c8c26816708042d280671a8a2cbc6af8d23186a07940598204840309842958200862b14d40f08d511aa634dc6a38d4f07fa10b43c08d1505ee072c172845702510be61c6824f03b2165a177c52b1afa357c27f8d4485bb080c02c42b38c420c943d78131024e04940dc814d096d098629481a904c1099e01482b284c334e4014852901f9080e362808f00920c52100c1a91a890686012834c8313009c19340418a560102011c1890045063e1e78ce88313009c1be414580560be209ac14505b9045e1018200815710e4055405980b22efa008c4f706de035c00840f58ece1c72067c36d07de0ba202cccb5031e32e46538059019e166c13040cf826a063c06780f5196e045c0d082ef04ce06240fe80050bc2330a0d0c11703420bbe06989ab087e0dec33c41a1831207f466180050eae19d208bc3db0eea330a07ac59900b1033e02c8599196e033c2608058819f0f6c2628cc28133033c380405980b2063c08b8ca700b2026402c813507061684660860d198502ce1ff87550d9a3864253848506820f1c07a83ca80b3063c65c8ca705de01640d080b3196506860c78cb905de329c02c81a107b614042ff86cd0d460a6460943578ce2105214cc16d03ca146414c432d8a0a1c04196837b06f20d2c2f18171167e01e2196c61b0b1e1b9c17b8737100a05c42f1848880b301642d28cb085df32dc130c383005207cc6624059831e01641308cb919860f6c1fe8cb30bd23302130c261062e0cb402c818f1986099c65c85e10d4632cc6608ca707fa099c3f882f70e8204c45aa8c12857b0e442c780790e8210e415e83570daa1eca130c059031e09a4213826105de14043b58e190ace0eb2177c26905de32e22b3c3fd09fe272466643ad999e33440d88cd885df099c30882ee80b3063c1d68317065a32e4661826700b20f6c26244d786aa0d6c186c019061a02e21d6c18f075a109e66e8cd70bce33821d6c18f0d3e32e2130ccd519b6163466f418f996a169c2d1842709ae09840c78ca7198605941ed86650759135e130809b031d109e1338261062e063c19685a70b4616ac2ce8cc9195201642b382c3182901662c78058865700a41c183e715fe0b9c19f836706da0bdc389888f0ea205c43b3832b087e0afc39c842684c3063c2d3826909ae32da0c7c18f196904e60048138831f169c2d18cb3031e09841ed4567999614a4663426184c2330a239c92308e613c2130c18f0b56098465343a187a20c4c21a880484c3099c65882690b3a0e841308c130943079c201805e84c3163c0fe836501a6)))) (q (q (q (ReplayFast.packedGroup 6 0xc2c1734035802e2bfc00b80e1023e02a42d1833f006902a62ce83e7090208543ea80d7001a0ac4222804c806b03840f0801701da15ac6ea8ddb020e01640c280170b3a0fd41f382e7006a0bdc22a82f30151041e02c8a7b15fe0afc187833f020e10fc2d18467030a15ac0a28ddb1baa1a4c01a411f8b4603bc57f811d8d36173c1bb40ef95fe2ca415f40e1802e05942ce80ed00b20f9c2d180fd07ea112c0fa86eb01c215ac2ed8ddb1bde03bc0328137033d03be1fa83e7074a0bca070c0ef0bf207c429f868901c2079414f89390dfe08ac13040fd87ce03f453d82bf061e0d8207ec30b06aa0b8a076c3cd002d03ae18b80170b3a14c405480eb187618dc6c783031b2503ae29880170b3a03ac0f380ed06562ee45fd830317fd03b62978531062e088435d83031b9503ae29880171802314c14481e50655027e163809f01d615246df8bf11b8201746de40eb802e0f9c17382f70b3a027c13286bb01d614b439e8dc681d736f46e185cd1b89027e163801707ce0b9c17b80bd057e119c25f809f030a2fdc6e380ed189d02f61fa847f0e71027e05e8467097a15fc3e58184806b167405583e705d20b9c17b830b061e0bcc17883f506f6027c15f80b9097a066401a89e9058e2662055c0ab1b51036e5d78bb1176615d45c540c7977a3224603820d191902ce291821d003d02ae6d78d810aea310a054cd891b7236ec2ba8c4880cb36dc6c1826d1889015e1a584c7091100ee38a80650d2d005e00b8375002e015c01d86ad0152136c05982008153015c01d80a90dae0802054c01700ae00ec35680cf015602cc3c5868b085a0ffc0f2826b141606ac2a680a9018e354c06d85ef0ce217c44ea84770c3a274a06dc5770e2215e2063c531028604445eb867307061bbc2bc40b38156195c6138b89040e30d2055c22d01d500ee02b801706ea00ea02bc01706ea02ac02b80c7002e036c28380fd0dae02ca07ec5990e4a0cfc32082f70a0e047407e824104d604dc18e878a81fb141c28080d501fa2f1c5ce843d1a6d047668a8d23058a2e6206dc0db0156015c0638d551a2e356c2ba8c2881b702ac02b80c701b604743638241045a15d4345411d818e084406a80fd861204ac12540eb9a2a2e6401280fc81b7005c02b80c709ee1aac17b83d30022036c3c585c30d15036e05f80db0bb6140470a875506ce052c17840db9a82025c0be40bf86da344a055c01706ea02aa059cba11a8e001c012824b1a7102ae00b80570156136c19340ab81d6033c186849b0b1e18a42d684b500ff148459b839880af005c1ba80570b3e031c2d2807f0d8e1b5c120826b026e1dbc345407f8b4a015c06380ab1abe35546a38d5d026e01fc3518b55185102ae00b80c70b3e015c2d280b301aa02fc09b85d70de21e6405580db13a2053408e833f074e0d0208ec3c905c9036e5cf8bab170e13fc21740ab8bfe1a8c09b80aa817f35246b38bcd09fe34ea059c4f70d560dbc17b83d30a4a160405981370da21442059cd69088e352202bc01706ea005c059805709b502ce00b859f016602fc02b80db1a8e35645d08381004a15ac3488ddb0699036e00b80bf00ae167c059815301b60e042b585b51bb61d9c17882f705ce0b941e9833f04520e2451b40db83522f4202bc31100ad02fe1518d388167005c27b86ab0c520bdc1e980b3017e351c6ac83810ec102fe35583d309ee0bdc31485c3185e170c2b58ddb05e20e0461340b39a8a34e42238d3680af169410d401780ae0454059801680af031c06d80571aae34f405f8d61023a346c14a8c2c823b031c02b80bf1ac204dc69e8d571ae22c4c03380db023a047c5d28007179e008461685c710361794221860b0d0a09c40b9844908820bfc18081dd0dbd047e1af834306760dec21f884f0d1104762cf8d6d026e2c4c03385d70ad6176c2a482870de21e643ed8e1504e204745d2800713a2047c126814f037e1a842d282271ade11642fd8ddd05fe11f42c4411d889a10fc3f28c2c817f015c69e8d5701b6031c05f8d1b06222a8432083d3185a08fc24e40bf86d62e9400385a51ade30b426e8bce80af02fc08e80c7034e099c02b85290bf2190c6b4800702aa09d40f2868880af175c2ff86f10d460a8402b816b09c23552150cd190ac62e62130cd2306fa35a20d3cd451a2634ec29485ff0d460dfa05fc11d018e036c05f892f034e116c68b8ba10c66175c00386f102420c440de86411ab5069e18886c51542190419f83d3034e05ac50485290bf21e0c3528d7a834f069c61a40bf893602fa08ec11d018e099c130845b1aaa2e8431985d7026e1d3a130c0db018e04741308267054214a41f1816b0de2015e5c48057026e30aa150cd69175a04dc02b86f30b4a3754055426786d6036a130c59f1a8a34e469d852907c604dc378879b00ae2e741af82f9087e0cea08ec59f018e036c05f811d1abe356c497863309ea022208ec59f06d61b14550833f07a60474294816b034f30c42d88b88823b2f5c5d68c350042001c3468a08817f036c6a28d410a5218e449780bf0d8a0cfc2a340db86b6078406380db0bfe1a8c08e8d611a361384616411d86b6078406d85ff0d46031c08e8d551a2e1384614411d83c20d6c06d85ff0d46031c0d385af0c821c9417b833f04c20eb408e8d3702a705ac613411d826e176c70a85d70f32) (ReplayFast.packedGroup 6 0xd24012803880c3079404c812c807300240ab8618806b0bf4295847b0d6e00040304017806a34e400b85a10b3600d401c8d4281570f6420c4035802e168401a407d87b20bf414640358b36005403e8d551a5200d46ae407d8b36005403e80ab05fa02dc0dc80650b2616cc6bc40659866019461840b785fa049c09884a3063a30ca055cd6500ca359a03ecd331a5634c40f383fd080e0cca030c06107861c0a023cd5d1aaa00d66ad87c31851007600e8d3880472e24615850d1859006e004802309a1005e2cd801b1a72005c00d8015003b34940728c24802f005c09a801d00fa00d427485f30b42011a00ec01b0b420072023c60f028e01e201ac111028205ea00dc017006a006c5e585a11aba011c0f38135035602dc05581711ba21bfc6f78a5d15a902de2aa863d022608d409e40ab83ce06ac09a809d1742043c089866f0afe0dec0a383131852148c20189fa808f005c01a801b0b4235740f38047179501f62c7848900ae0d2c3378395075e11ba023c63f1a8e0e0c0b78d570356058c04e8ba08037011c2d0807d003635e204ec0090139011e0238d4f17a60e0c014816f1ada16846bc84070bc1011e033850307b219dc02385a11aa22f5403b852b001235bc3c68baa808f0f6430a85e90b6a175c2d083f907ee1d9c3cd8d5117aa06c4128803c806b00546948015006a168400d8d32806b00545e28d311a4e0e0c30685908037101c2af4017802a005c2d0801b006a2f1c69f8d251a86079c0d5816302722e7201ac5a1002a00d45e98bcb178a01945ea4035802a00d4023807d1ab209246ae407d81ca0f6433b8c32808f35e46ad8d7303ce1ba200dc0471a7a12a400d4047808e08241768bd4808f005401a807d008e35cc0328d7480fb357425582ec808f05dc1c580e500fa30ca01acd2f0716011a00bc0150156005c69f852f0b42006a00bc015002e02ac0338035016e2f4c5e58329178a0e145ea40b78706011c05b852f0e6235cc2b88d74816f00a41c1856b0cae1a446ed871305a2102461440479a5234cc0e2807c806b14d430a85d1008e03c4207873100ee002401a40478a0615ac2da85d70a021d9c3cd804717a62f2c5e28bd107b217a41fc83f704e6094451b40ab9a6e16846a88d4f1a8e349c032c3d90ced00d63c6864e802f076c00a8017006a2f1c69f8d3d071e349201ac0351ae603a45e940358ad616d42808767006a011c5e28bd1179e0f641398478808f376c01481910e2600f428282d11a5d00d66948bcb0362355a00bcd3703b62f240ba8d4c802b00542d38015005a016401a80150b52005c6894035806a080c00a859b002e350c69c803983ce350469d84070fc61ddc2008c24803b006c69e852b1a6d006e1768d42802f005400d85a9002e00443cb801d01d60db200ec01b002e004400a802d00b21e5c00e8253032500762d08038802f00542cd80170b522f0c00a802d00b2166c00b85a9003a0dd407084d903da345a00ec0150b36005c01a85a9003a011c1c18d191a2e348468f83fd0bf624840f58c20808f00542cd8517002f00540168059006a019400b8375006a007400a802d00b2031c0558383019e00540168059085a13cc6194017806a005401680590b5200e402380e1002d011e00a802d00b200d406e4039817e02f200dc015005a016401c85a90036039c01a80eb0a0202dc5ee804717c103ae1b5840c816f0dac05b40e78072005401680590b42006c06e836b017d02de68a8d1718c61934690403981ce005405b801d005a01642d480e102fe168401c80170ad6176c6ed8e15027d039e00a80b7005a016401a801d01c216a40bf8039002e037201cc32508d2050c2d4835d01f20cd4329862d0c5613240fa828f08de00e404840e1864a11a427284e709c60e44336810b06ba065a06ec2ed0cae30ca06dc35d0215031e6b3842d02d102de00e8015005a01642d480b70b42070468c8d1f18c634845e180af184102de00a802d00b2031c01a80650706005401680590382007405b8d55019f35746ad8573185102de2168c73016e30ca063c015005a016401a80aa817f02ac29583eb085a35ba05ec1a90157351c2168d5080cb2f2c2168bd4806b168400a401d802a00b416e4017895619fc21684d8802b005c01a8aff002a0d7c35683e705ce0cfc2d585a3017e02ac05e80650372007205fc3e70ab5019600b80350b462bfc00a835f0d5a07841f382e705ee0cfc2d580bd0906019205ecc691a2a354c6a884cf1a9502ae57f8129093e37d2054c22d04d6164c3a2401d98ce00746a240658ad61a4c6ed843f050900760bc801d0ed615b200ec1790fe6039a00ac017006a0f9c17382f715fe0edc2d585a3003a019406782cb002a119c1e883f5015215ac6ed82f303b202fa054c22d04d61e2c26d81e70179019608e8064803b005c01a85a304060f9c17382f715fe16ac0d9809b02ca0aac07e83bd01ba16541fa801d0842049c0dc856b0bb6376c6f782f30566031c0738d12806b005c2d58034813f00ac65b406594f62bfc1db80ee806b005c1f3803505ce0bdc57f835d0d56033c02c859d15420b2c00a846707a20fd404f856b0bb6376c6f782f30156036c03281f7000e04dc3858d12813f005c01a85a303ea0f9c17380cf05962a8457f835d00b208b4075809f0f1500561f3801501b900d600b83e7006a)) (q (ReplayFast.packedGroup 6 0x5c01c805d00ca01a4102806f17522eac3e18ba280df002433487d3179901a65da8c35171230ac6198009031211cc6014065828e01e202ec01700b6195c1028393068a16ea02dcbb5186a30bc02e8c328073168c0094023802600e40a1801700b601942d1802303e2190c34485bd00121282011c5010cae1d240114065828e023c56a85a310b61a9c04680b30bb2125a02dc017084215ac28086570e922ed461781910045011e23880ec807f0b3c693403983aa098c043403580121342009c039002a34a401c8013006a00542d280f71a4a167c0348d311a66308c69581eb0eee0a4c3f040398072004c2cf80f7007e011c69c403f8b4a004a01cc0130b3e072c01a803901ee00fc2d2812702620d5a01fc59f0396005c08a805b0a6a1dc42d28127026201941ec806f07fa00fc1cd85c880df1e7c6b38c3300120892032cbd31af230c45d481eb0012110a02dc68900b616cc17e80419ac214a46b440398b3e03dc2808e190072350461283d916ca395201cc59f0a0238642b58ddb0b4a00e42e48c330c0230aa01ccd790c023592009c015002634a40098d17002634e40098041025e04c40a38d5518520bf412a80388083004c5e58035002e010422d877118522e842aa806183ca0272020c013002e357c01a80150bfe1c8c02087711aae30a40f28dcf0a7606e40708c6a808314041a28ba0807316646ae4013807204bc09881d5002a01046888c230026349404283d300c1010601c812f1c9200d400b804100ca17e40b18b991a2600240a38d190cce3082032ce49006a005c072868902c62e2405b85990012106c6194041807204bc09880411842161c2b24041806a03942ff84070b3230ca01cc035002e005401c8d110c2e347c02087791c2a37942ed85f909f61dc45cc8d130012160c33d8d1905ee051c3a040419a2628246104039806a005c00a803900ca01043b8864880cb00e401a801701ca01943b88c2d184a30d46188c2b0d1208e417e82b507b208f43a4833705ad019601a80e50072005c3b88ad5185a30d461886890372088c2ed405b9af614a46b64039806a005401c8d2504ee308a020c0150bb617fc36586a318462f1414c8d24807300e401a80e5008200245c44041806a039400a80cf003900e601a80390082005409a8147011e2f14692811118460ffc0f2806f1a5e0af42744041806a005c0728c35006a00e4020852d01ca30945c48c2f016e0194004832c8083005c0728c35008206e456a4039806a005c01c80e515aa06e461a8689008303942ed8def0f5e06b4618861f047900e600a80170c9202aa01ac0410b3e025400b80411c9200e40b181e103aa005428080351a2234546918d1b089e188c381805b18c500d600b80411c9200e40b181e101de195c18a80e9185a30ac01a8c248073005c01c86d701e20104724814d03aa00545d080dd1a5100e607880411c9205340ea80150072113c29880fd1a2203e45cc40fd81e2010401c8531089e39240a681d501fa0bbc07cc02501f103f6078804101de00e400a8d2b1a4a10942cc8d3281f30ea41a485ea807339240a681d5002e005469a8039175903c66a38041002e0c5407782411a2a005469385af0c6a1ffc69b40ef8f7a0102070c7d5031610dc1f98493093203b40af89b880b710cc3ea404181c2016c02081cb0b4a049c0948a4d0262053407780f11a8e356c12f8d5681e3016c0e58a4d002e078407c844f047a03c207cc05b0396293400b81e1068103be02d80410396293400b81e1024e04c42d282c88083010404acd17002e1b5c20f40418082038402d80ef012a113c29880f9047a347a07cc44f0a62060c11e8c30812b113c298809501f2185c34e40f98a62140470c85b50ece0f8c6f285ff089e1a7432b823d134e0f5c58f8d6d068e1c0c18d800105b2101c1ce40ef81c2010402d80eb1a9e3454077805b0306309a077cd1507b2005c0f08d4b0a2a1a74634843f01d9010602d80eb01c2005c6af8d531af601046b880171a46060c61a40418082175421f8c7501db035c12b89a481d7074c0af812881d3005469480171a6a0b3c07481cb0b4a049c699813101d6308a074c0151a2202ae32b8c2280b703a405581cb0252053400b805b0dae2e846a380dd8692009406e405b81d202ac0e581270262169400b80ed00b62eb45d580eb1711016e0048349004a03bc298844f00b603c66bc80eb186103be6bd8c350e7635f2076c0e90156072c09381310b4a353c6a883d9184e09e45aa40eb87361b72074c0ab0b4a00546938d25002a34cc69480171a6a0b3c30440ab8156038468f80171a4634543648d1681570384074801701d6005c05586d7174201546a340ab802e0f6469b80ab04522eb2074c0e1002e03a4075c6c71af6356c6a78ba906920094227883c81d3005c06a80e90dae2e845e58d4707061d72074c0d5002e03a45c38bad0bce2e7a074c3d9002e0024125848d0d15038607080e7802a3492070c017002a349c6948d350bce2f1201fc03f1711021e1f48086802f169c00b403b9a4e0e0469740178b5200ec00b8d1681bb055c2eb403b8b5200ea067cc2b00fa30c205fcbc30362346a03cc7410bb201e201dc0bf002e2f0c68985a11a42166c30b8c2100761242063c0151a2102fe00b80150a6d02f65da8027180502de1fd8bb481332e6c0108bc48073) (ReplayFast.packedGroup 6 0xfc00280070dae34e437080131972116c6148bcb002e35742cc8d5b003a35542ba85a51a2d00762cc8d5b002632e400585a51a2e09b40f281bd13b21c842a2814d0e92065200bc0131972002c2e884b3080607ac63587cd1aaa005c02881310579001e002801300b2001c01f8005003a017a030c7930105017e005805f00c101e6201870d1785017e07280790b32167c6908d13080607ac02f8bc280f303946a08d1f0ffa2f4c2d2865b1af1018661885990b3e309461a8c211866157c0f383fd05261c8c0d787e108090076003803f000a0074030800b00fa0f64005813b0386123c37c83fd07fe1a246198c2b057a169409882ad1841018600581c307fe150200ec00b059a2f1c09d8c25003a196c72a8d12800f00fc03380050f1601e4030800707fe1a2a003c01304d2002c0038241026e0bf413d87cd14221fc41ea874d0eae1b1c2cf86f10f321a8c116845f12e6144c70481e3030e045a003c26b002609a40f084db0b1e18d41ec80070b4a08b2030c0791aa6004c13483fd00c21b1c2cf822d03ce1f3412082fb0e361dec6ff86250795018626d81e107b20284030824080f3004c134808f045a002c2cf85d30d8d00fe002803f00f2001400a86491a4a34a461183ff0ffa0a6c0098cb30e56021203cc005007e001400980150c9232cc03c85ab0b4611c42ce8d111a66034c69881bd0e560264299407998ca004c6598bc50d2a01e43958c231a4a181436584b10b4634ca03ccbc51a4a26ac2d1837b1846054469940578b1e119402b80d300fd01de6b1852d1ad1001e29e807b09bd001604a80771782001c672808719d60014677852919ee01e462c856f08ea022c2c58b9480f333bc2948cf7010e33ac00380a700f216a4671408b99de14a467b809d01fd00160438ceb19ce2f040038ce5011a30643fe8005052e0d4a043c08719ce2f040038ce501160cfc2788c59011a30642d185ab19ea090c671408d8016002402c87711729022e6738bc1000e339460c808b0ee226ac1b280d300b20dec278843f001612bc62c80bb19da032c15e800f009d022e6738bc1000e33945ca835300121afc282818d19da1c8417b87410b3a168c2d5814719e633d46718a4700b101de04a800719ca33a4123808d19d6027403b818f0a3a2e5203bcce719d214ac6778095000e33940468ceb011633b45e0807700161e3402c408b848e001c672809d05fa02a2003c00719d6022c046cce90b4e091a045c00719d6026c043ccef0a52169c67b400799ce001c67b82470a5233a41ba8cee800f166c0038ce90a5633bc2d085a919ea338c1fe808719da2f040c0808b00b2130c046408795420c4440284350291001e5e080ab06a6001c2d080868157043c1af8343061e0b8c1bd81331831001e0038b95021e0d7c2664007800e0164101832509c61394336846901b6105204accf10dca14bc2938ce919de025467284d506ba0b946738ceb05d20bdc1e980a98b86306204ac6e5012a169c675409599e21b9404e809519cd02761ec859b19e502565e083511831023e0478093805a01a2047c31703c214c40478317002609a40058d4501261b5c1908c34812709bc29880931ad2023c18b801304d2002c6a281a50b4616746be848b03ce06f42a281310e820bdc0544093811e0c5c0098269001614c46a2831f0631023e18b803f802a00fa046c0071729022e1fe87c50ea61f7c0e08cf30eee07a460c4087837633d2042c09901c5020e0098cb5005a351203ccc59183202c4672406f8676280c19c406980260162032c0d708e213f2030c3fd0f7e022c5c0877b05ee0dec3ed83b080bb0d7c056405188062d5412a80510dfe0bdc1bd80b480b739fc0db404b9d1611da023c6390a5214242eb40458122044c2fe40398126309a00dc3c11a4d005e19e846b0515004e00985ab0036039c00a801b1a22005400b801b007200fc32b80228073006c01c8015178a005c009859d002a192434c85a3028601940228d311a6634ac63280af1845011600a854b124500e632b801b00470054611401b8046344c0118017003600e4116856b1bb6011c02281471a2a2f0c4008712808f008c00b8039045a14043b5805c8073008c6898023002e004c00d87710bf2308401c804706f6016c14e833d067211941b083e1014a020c025808f0af5016e3018bc28037008c689802300b6006c009859d0286005c27d85f90b46019468c8c211a3e1f0c690401b8a02006c5cc405b8046344c02d80231a2a005c1168bc30a021dac50b803c80bb02fc68a405b8046344c009859d0286008c00b805b09f617e45cc89230b4613c4032800906f60cfc303405b8026008c49185a306f63084023c56b1bb6034469040238046011c00b878b03b10156500818b01be15a2023c0470046004c00b81430b3a01540f084db0d8e011452681630b46019409887ab04d609042c08b610f6e377202ac0170286004c01185010cae0c543b58bb5021a06c415a8c2d0b4630ac032805a808f008c00b80470f162e7402a8d36808f005c01180d5008e0e8c34580090a0a0812023c0230a020c5432b876b176a134c5c44023802e008c023877105820762023c023178e2e7401080611849008e0118017002603ac02387710b46017432b820503e216f429f86cd096101766168c351806133c61940238026167401181430026))) (q (q (ReplayFast.packedGroup 6 0x1254140404b867e012c0ac816301ae1f240098cf31782306402280290182073c089810903fe2694500813d087e1b0406f80cd06e633a400b83b9012a15f43b2876900fa1ad470a806b19ce07142e48cea80bf012c0ac816301ae004c5e08049001a191c03f8ce90212269421f806e80971d64007c00f0249011602580eb0286011411a89a508c611b416582e706d20b92025c0eb00a603b4025846b0649012e02980eb01da00a406b81050756012c11d84b9097a0a9c13e82030f92184c2fb85ac80b7138c2498280803f012400f403f99f6221c67c402980ca01841f083e500a6035c2d3803f0052013c0068075031602e412e846701d900a6030803f07c200a42d3805b0b4e014c02f825b05a5017e06b89a50102119c15282a902c2059a02dc3e100a6035c50080c508ce0584041403f8b4e01841f083e500a603c4039818b0172119c017c9a504b203b2014c013178233a401480eb0b4e01841f083e500a6035c01f805b087e119c05c8075009e1b041dc802f14020f7402f402f850609fc017408384b6192c11d40738eb20eec4dc406189020184078406f99de17b467340618b4e014c3ea825d01da1174233843f0902035c00680a5009e02e436081610772016c15481ff02ce004c674801700be2804141802e80bf005c066802f8afa00bc673405b84760202029c5ab021a014c02d80d900be06e4086805300b6020c06b89ab06ca0dec02789b9076a0534007800d00b201bc15e848107a601846758ce709223062030c0850df2235408d8d2a80bf014c06b818b00be0d9407c405f821a042c674405b802a0dd4674405380be014c15282af039208bc02d405f81b2167c03081b90112020c02c805f1402169406f80850d9e1be40398d291a662904611407391aa05344dc80f1067e12041e980a880bf07240e381b90b52017c06b821f04660244083833f022234c404286f900e61e2446a4111822e0474088824f1a6904761278d5e822f34b46ab81118016270a044c08902222802060c7d516b6062a044c0890b3e0182044c5a9010606e40e68cf3011212041e980c113720cfc02c80570f3602a412285be8183022424081c90106059c08b8107033a066c25f801f8826007a044c0830392035c0788167022e0aa4060808080bf10fc4d2822f00a6044402f404799ee011c677405f80be1d644dc83bb087e269411780530466035c062837309c603ea02fc43f134a08bc02980d9087e2694117808302ce041c029836300be1f540c584370b3e0fca02fc43f134a08bc029808302ce041c19f814d046e06e40e6805900be23546988d2d011234d208bc9a5045e014c088c59f036a0182029c10d0106035c00a8ce906be014a086c5ab062e16a40868bc1002e043e6758cf719ce17d460c40a38afa01f4051405380a6041c0b3410d862e00542d580d8820f035c083410b802a0362083c04f033a26e206cc5a90b3e04140da82330faa062c21b83f309c613bc24980fb01b1041606b89a5140212fc23b80ff8926125407ec48101f3003402740f781b63062079c0850d9e30645e0842919ea168c2d0859919d633dc28a8cf281e300343ac40ef842a035c3ea82a504b20202074c0d704fa07bc107820b0315039e0708bc0800b001408240e5800a0b0a070c0050351037600286e280db001403640db800a0a42068c005072d033e00282ea80670014019403d800a00f2065c0050b7103260028794818700140b640bf800a1d7a05dc00509f100de0028036816b00142f440b3800a197a057c005049502b60028542815700142a340a9800a03ca053c0050815028e0028690814300142ed409d800a16d204ac005065d023e0028330811b0014208408b800a05aa043c0050db1021600285fe8107035c0e58127031604a410c8113046609f40db4081819219f4061407f839e0202017c02f19e101f603e8d01070e341a03ec38b0706343203dc005083901e6002838c80ef00141b84071800a0b52033c0050ad5018606b87d5031610dc1f984e308c20a0202fc6f100af00142eb4051800a1402021c0050ab901060028718807f03ac0764031800a077a013c08319cd007663a802717ad005e3418ce8800f004c0214005800a024c002803f000e005c3c5801d048200c42d1826a80630bf40098269026e0954345401d8f16004c134859d0b4616ac363826b045a00c43454017800e0014009801700b200743c385a30a7216ac2ce84fb094a1504018c1e7080609b417d871a803b00fc0028013000e005c02c800b0b3a007402b85a30b560a2c1bd8031008201445ea8d7d060e30ca028c051010606245e3405180a22f5c5da822b0a3501460c482db186901066898d2100f23082018c017003a001400980070b3a015c2d185ab007e0164005803118ce31cc5dd8c030942318a018c47101461ae41d0401d800e00fc002801300b2002c03081f10b56168c2fc85bd09421a2200bc0070b46001c01f80050026005c243878700ee14e417e81370b3a12941ef81bd0b5613ea00bc03f000a004c00b83db00c201042de82fd026e09543444017800e00fc03380050026005c02c800b003a34646158d3b1ace12845e6401d8a6a00746128d130aea16746a0401d8ab20bf409b800b00e2114c37c86a30f6a117c4b98e09025a143c28881fb006209340c38271073e12b200bc5ab000f) (ReplayFast.packedGroup 6 0x2600482c5003e35ea006c0011a52351c002800100062e8405f8d3907062f2a002c00d002e001400a8ce8800b0014000801519d5005e62c801303090036000800d19d633a462c807119c90036009800d012601640058d271a6a2f1469280011a521634007c5a51a6500360098185001a32d469b80d11a4900360428001002606142d280e3013e00ac01f802d1a8e032c6a940018b56003c000800d0032031a006c029004602140008017001a007402e8d11001600dc191400d803a008c006809d0ece000468a81b101c23442012c003004900762d580011785003600e859d001a35b200ec00d003a003c0068029037a009c2d18d6e80530164009800f8b56003a012c0150e5500660068b990032346a00bc5ab001e008c00080171a3a005468880250016000c6318bc3060a3082012c001001a346c68880191731008e00085ab1a2500762d58d1a803300742d5803300b2000400c401d8b3a16ac0008d1e8033004c671400d8b5600340008d12801b0004006801719c50036000800d001e34442ce85a31a3e348400c8d19026e0bf405d40198002003c2d18d2101ca3082007c00119c50036008801501360032003c66118c50006011800f03ca0004003859d010e3502003c01319690006011800f0002004c00c80588003003c00a800f004600040f2801300b2021c2ce8d30800300940038001006d001e0078025000e008c0f2801300b20074043803d0b3a31c200cc043015d003e0118019194e16742d18cf3001e33d200cc02f172a00a46728009003100a66738029004500be6738025005e01643b8800318b203cc677402f800600bc0058c5903f20102017c44b19c900960128ce71a6e004c65a802f0f8201ec2d18d42805f024c01181a50166000c04b4025804a008c6748bc10b4633d420180dc804b008c2ce81e500d2021c6a780931af6004c01e8015011a028402880a7030a34c410f86cb004a06e402a8ba88053004c1f385a305ce33d417b806c804730940118c270052304c0178c23001601dc01b80bc804700a460c8023062e016403b8039005600d2021c1e5014e046403c403780ce376c49184f108e20dec19f82f5006e0fd4080403580060612019c00b00ae1bc40aa834f006604842db80aa804b009401a403f9aa200ac639403d845602ca017c015183100a60098c18804f079c053401f87b200da00ccbc106a600c200bc0131961004600a8ce6801f07a4043400d81ce33a2001c003004e000c078801100a6005c0018073001a26e424a80b9097e2804007810304b2075c2e28480801b004400189b9005213b42728557002e0eac1af800d1402006424083ed008a03ea00cc00301e1003600880030aae1d640078053020609640eb83ed001a120200bc01100a600ba008c00300e60044236800f00a6005c00c856101dd005e00189b9067e00a4007801108ea024c674843f002e02543b18de500b201cc24a846d0172155c0dc805301ae166c077804507a6383c01f821f0101004606b80c5007a269411a82310006024c00f8047001e2f0400189b906be005c008803d067e01cc029801907e20b7c26584c9056e075c0bd8213042e010c2918b388087028c674403d8006009e078818a803f000c02389a5046a08c406b80c5000601cc4dc8759001e014c24c801f0122075c0d183ed0ca202e41b984c90a9d007e00189b9093200a40e883f309ca03ea001c05300060a9400f89a5046a03b200fc027001e000c15282a902ce035c0a6802900a610fc00f84bf1402087c025833f06de016402681b90092010c6928bc51a2234a407a803c809b00a40078027003e12fc500804b067e000c13f84bb097a0a9415481670a9a15f41b7846d0faa0f4c02c804d015234a46118d351a4a1dfc697404d815236946ca8da7187e0d445f2404b8006007c25f8a01043e12e423684bd087e009c00782a50552059c06b827d054e00a4029804f00960134006818a809b0f4c0dc8e630a0e172c2fb8059009a016c5e08683021d016e02d8d110bbe345a02dc8871852357433580cf0cc501366748d151a8e34dc2118d508097035c07e401f81ae03fc00f4049837232dc69380631a29007e013800f00060a941548167003e00442cd8045854e0a94007802900a6075c0604027801e000c15282a902ce0a9c02980d701a60d944d5846108d6013c1da800d017212040c583ed1cc5000e02980d70102096c11d85530052014c06b808104b608ec049861500063064675808b004d000e06b80530052020410f825b0476024c025833f19d2005c022843f05021394271804906e605742cd83f30005012e014800f00a6035c040825b0476024c5e0821f01d201640a6804f020e191c0b38091001a33a400b82e10902062c1e9805b0372085c0e883f309ca10c4140843f0c6200fc2fb88d505721bdc3b58e19011e0f141c18d02809300a4007805301ae020412d823b0126087c2738281087e18bc23a8ce9002e011419f804f020e0efc2a88166808b02543b38ce30e3a33aa00fc02900a611dc076400f8052014c06b80450096003c026804f02c6057c076849500920dcc23587c902b603040528123003e1202024c49509ce0d6423b404781e21202007c0470092003a023c04b1372058c00980d70f920034240818b07a606e40238cf28097035c025805f009d012e06b804b09c6)) (q (ReplayFast.packedGroup 4 0x306406483ff19da02d400b40018002001a002c001000a001e0018cb9002633aa002c005000632cc0098ce4800b0034002801301163062002c003002a329a001c003000a035400280070012000c00e8098800f00040018bcb0aaa00160088003001e00c2001c011002a007c00c81150022007c00580050006006c0c280ad17690016010801f000e006c0024007822a01dc001801b030a02c400340218032007e0008d290002002c04280030d0d006e00880030035002600a8010800b00240058051000a000c5cf8669179100261668008803b003403b80db016d006e0058051005a00743f6801b17ad007600680db1805006e00580a11c2a0144285800d0caa02f200cc0a11c2a00440168d350032319400686551845006600c800301310066008802500610046000800d19d603dc0068ce91832000467580c307062f02006cce70002004c0088d39178e349432280510fda00340184017828e04bc679400f802600540fe400d8042319c0018b9c8013167c00b800d000a004c00181fd001e0024659801b173600b469a844f058a07cc0d0833f06f634b4692803b08760d2a007c013000607f400780030013004c2e98cc1175200b41a48008801f34c40078013196634ac09b876f1845005e672800d000a000c2d4801706922e5200bc59f172a) (ReplayFast.packedGroup 0 0x300b2004c0068001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28676 : (runProg 6 (evenMask 217) (s28676,get4 s28676 0) p28676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h68 h74 h85 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have good : Claims4 f s28676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1425 32),Z5757,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2205,(R Z7172 u71 71),Z2205,Z2205⟩,Z3066⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4805,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1601 96),(R Z6116 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z7443,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5143,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1826,(R (R Z6465 u21 21) u85 85),Z1826,Z1826⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7597 u83 83) u99 99),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3505⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5381,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1989,Z6704,Z1989,Z1989⟩,⟨Z2840,(R Z7697 u99 99),Z2840,Z2840⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4211,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1472,Z5816,Z1472,Z1472⟩,⟨(R u48 Z2254 48),(R (R (R Z7332 u21 21) u75 75) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3120⟩,⟨⟨(R Z590 u4 4),Z4916,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1640 32),(R Z6236 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2390 112),Z7484,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3327⟩,⟨⟨(R Z908 u50 50),Z5186,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1885,(R (R Z6484 u21 21) u85 85),Z1885,Z1885⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7641 u21 21) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3560⟩,⟨⟨(R u96 Z1245 96),Z5540,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R Z7739 u99 99),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3764⟩⟩,⟨⟨⟨Z267,Z4661,Z267,Z267⟩,⟨(R Z1517 u85 85),Z5862,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2301,(R Z7360 u75 75),Z2301,Z2301⟩,Z3167⟩,⟨⟨Z660,Z5062,Z660,Z660⟩,⟨(R u96 Z1657 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3395⟩,⟨⟨Z1028,Z5258,Z1028,Z1028⟩,⟨Z1925,Z6540,Z1925,Z1925⟩,⟨Z2750,(R (R (R Z7657 u21 21) u85 85) u99 99),Z2750,Z2750⟩,Z3632⟩,⟨⟨(R Z1328 u10 10),Z5624,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2083,(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),Z2083,Z2083⟩,⟨(R u121 Z2978 121),Z7807,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3821⟩⟩,⟨⟨⟨Z315,Z4734,Z315,Z315⟩,⟨(R u96 Z1558 96),Z5951,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,(R Z7422 u83 83),Z2330,Z2330⟩,Z3228⟩,⟨⟨Z735,Z5097,Z735,Z735⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6432 u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),Z7566,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3451⟩,⟨⟨Z1139,Z5293,Z1139,Z1139⟩,⟨Z1958,Z6616,Z1958,Z1958⟩,⟨Z2797,(R (R Z7673 u21 21) u85 85),Z2797,Z2797⟩,Z3660⟩,⟨⟨Z1370,Z5712,Z1370,Z1370⟩,⟨(R u74 Z2166 74),(R Z7126 u71 71),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3025 u51 51) u57 57),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1432 32),Z5764,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,(R Z7300 u75 75),Z2214,Z2214⟩,Z3078⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4854,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1606 96),(R (R (R Z6123 u21 21) u71 71) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R Z7457 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5147,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1856,(R (R Z6469 u21 21) u85 85),Z1856,Z1856⟩,⟨Z2647,(R (R Z7602 u83 83) u99 99),Z2647,Z2647⟩,Z3512⟩,⟨⟨(R u32 Z1206 32),Z5414,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1995,(R (R (R Z6920 u21 21) u75 75) u85 85),Z1995,Z1995⟩,⟨Z2864,(R Z7704 u99 99),Z2864,Z2864⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4457,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1482,Z5832,Z1482,Z1482⟩,⟨(R u48 Z2261 48),(R (R (R Z7336 u21 21) u75 75) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3130 u57 57)⟩,⟨⟨Z620,Z4957,Z620,Z620⟩,⟨(R u96 Z1645 96),(R (R Z6258 u75 75) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R Z7490 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3335⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5211,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1892,(R (R Z6488 u21 21) u85 85),Z1892,Z1892⟩,⟨(R u49 Z2686 49),(R (R Z7645 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3569⟩,⟨⟨(R Z1275 u9 9),Z5548,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2047 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 (R u113 Z2937 113) 121),(R Z7770 u99 99),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z3771⟩⟩,⟨⟨⟨Z289,Z4693,Z289,Z289⟩,⟨(R u32 Z1522 32),Z5866,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2307,(R (R Z7369 u75 75) u99 99),Z2307,Z2307⟩,Z3180⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5066,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6340,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2436 112),Z7520,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3425⟩,⟨⟨(R u68 Z1035 68),Z5262,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1931,Z6564,Z1931,Z1931⟩,⟨Z2774,(R (R Z7661 u21 21) u85 85),Z2774,Z2774⟩,Z3639⟩,⟨⟨(R u74 Z1339 74),Z5662,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R (R Z7110 u21 21) u71 71) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,Z7839,Z2985,Z2985⟩,Z3828⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4745,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1573 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2335,(R (R Z7426 u21 21) u85 85),Z2335,Z2335⟩,Z3236⟩,⟨⟨Z739,Z5110,Z739,Z739⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6450 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3456⟩,⟨⟨(R Z1144 u85 85),Z5305,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1963,Z6644,Z1963,Z1963⟩,⟨Z2807,(R (R Z7677 u21 21) u85 85),Z2807,Z2807⟩,Z3666⟩,⟨⟨Z1376,Z5728,Z1376,Z1376⟩,⟨(R u74 Z2172 74),(R (R Z7139 u71 71) u99 99),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3031,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z3884,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u96 Z1446 96),Z5788,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z7306 u75 75),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3103⟩,⟨⟨Z531,Z4900,Z531,Z531⟩,⟨(R u32 Z1627 32),(R Z6140 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),Z7467,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5161,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u68 Z1860 68),(R (R Z6474 u21 21) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7633 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3533⟩,⟨⟨(R u32 Z1218 32),Z5464,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2017,Z6943,Z2017,Z2017⟩,⟨Z2873,Z7731,Z2873,Z2873⟩,Z3735⟩⟩,⟨⟨⟨Z257,Z4503,Z257,Z257⟩,⟨Z1502,Z5837,Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3147⟩,⟨⟨Z632,Z5028,Z632,Z632⟩,⟨(R u96 Z1649 96),(R Z6274 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R (R Z7501 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3372⟩,⟨⟨Z989,Z5224,Z989,Z989⟩,⟨Z1897,(R (R Z6492 u21 21) u85 85),Z1897,Z1897⟩,⟨(R u49 Z2698 49),(R (R Z7649 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3613⟩,⟨⟨Z1281,Z5563,Z1281,Z1281⟩,⟨(R u112 Z2061 112),(R Z7003 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,(R Z7774 u99 99),Z2958,Z2958⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4715,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),Z5871,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,(R Z7394 u75 75),Z2313,Z2313⟩,Z3189⟩,⟨⟨(R Z694 u10 10),Z5070,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1725,(R (R Z6354 u21 21) u85 85),Z1725,Z1725⟩,⟨(R u48 Z2458 48),Z7539,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3432⟩,⟨⟨Z1112,Z5266,Z1112,Z1112⟩,⟨Z1948,(R Z6582 u99 99),Z1948,Z1948⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7665 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3645⟩,⟨⟨(R u74 Z1349 74),Z5692,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7114 u21 21) u71 71) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2999,Z3832⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4762,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1577 32),(R Z6066 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,(R (R Z7431 u21 21) u85 85),Z2339,Z2339⟩,Z3254⟩,⟨⟨Z747,Z5132,Z747,Z747⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6456 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),(R (R (R Z7574 u21 21) u83 83) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3488⟩,⟨⟨Z1148,Z5330,Z1148,Z1148⟩,⟨Z1970,Z6656,Z1970,Z1970⟩,⟨Z2822,(R (R Z7681 u21 21) u85 85),Z2822,Z2822⟩,Z3675⟩,⟨⟨(R Z1408 u83 83),Z5742,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u74 Z2182 74),(R Z7146 u71 71),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u121 Z3038 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4119,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1456 96),Z5811,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3108⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4909,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1632 32),(R Z6158 u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z7476,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3323⟩,⟨⟨Z897,Z5178,Z897,Z897⟩,⟨Z1874,(R (R Z6480 u21 21) u85 85),Z1874,Z1874⟩,⟨Z2673,(R (R Z7637 u21 21) u85 85),Z2673,Z2673⟩,Z3553⟩,⟨⟨(R u96 Z1236 96),Z5501,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2028 u71 71) u99 99),(R (R Z6971 u21 21) u85 85),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨(R u121 (R u113 Z2921 113) 121),(R Z7735 u99 99),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3760⟩⟩,⟨⟨⟨Z261,Z4535,Z261,Z261⟩,⟨(R Z1513 u85 85),Z5856,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2285 112),(R Z7346 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3163⟩,⟨⟨(R Z639 u9 9),Z5058,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1653 96),(R Z6284 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3386⟩,⟨⟨Z996,Z5247,Z996,Z996⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6516,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2743,(R (R (R Z7653 u21 21) u85 85) u99 99),Z2743,Z2743⟩,Z3617⟩,⟨⟨Z1307,Z5586,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R (R Z7067 u71 71) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7786 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3806⟩⟩,⟨⟨⟨Z308,Z4723,Z308,Z308⟩,⟨(R u96 Z1546 96),(R (R Z5906 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2319,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2319,Z2319⟩,Z3208⟩,⟨⟨Z706,Z5083,Z706,Z706⟩,⟨(R Z1735 u50 50),(R (R (R Z6402 u21 21) u83 83) u85 85),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2466 48),Z7547,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3437⟩,⟨⟨Z1133,Z5280,Z1133,Z1133⟩,⟨Z1954,(R Z6594 u99 99),Z1954,Z1954⟩,⟨Z2787,(R (R Z7669 u21 21) u85 85),Z2787,Z2787⟩,Z3653⟩,⟨⟨Z1360,Z5701,Z1360,Z1360⟩,⟨Z2144,(R (R Z7119 u71 71) u99 99),Z2144,Z2144⟩,Z3018,Z3850⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4775,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1581 32),Z6090,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,Z7437,Z2343,Z2343⟩,Z3262⟩,⟨⟨(R Z774 u71 71),Z5139,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1819,(R (R Z6461 u21 21) u85 85),Z1819,Z1819⟩,⟨(R u112 Z2483 112),(R Z7578 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3496⟩,⟨⟨(R Z1172 u21 21),Z5362,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1976,Z6680,Z1976,Z1976⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7685 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3697⟩,⟨⟨(R (R Z1412 u75 75) u83 83),Z5746,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨Z2200,(R Z7159 u71 71),Z2200,Z2200⟩,Z3052,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1426 32),Z5758,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,(R (R (R Z7295 u21 21) u75 75) u85 85),Z2209,Z2209⟩,Z3067⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4807,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1602 96),(R (R Z6118 u71 71) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),(R Z7444 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5144,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1839,(R (R Z6466 u21 21) u85 85),Z1839,Z1839⟩,⟨Z2628,(R (R Z7598 u83 83) u99 99),Z2628,Z2628⟩,Z3506⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5389,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1990,Z6708,Z1990,Z1990⟩,⟨Z2841,(R Z7699 u99 99),Z2841,Z2841⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4243,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1476,Z5819,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3121⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4926,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1642 32),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z7485,Z2401,Z2401⟩,Z3328⟩,⟨⟨Z920,Z5189,Z920,Z920⟩,⟨Z1886,(R (R Z6485 u21 21) u85 85),Z1886,Z1886⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7642 u21 21) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3561⟩,⟨⟨(R u96 Z1247 96),Z5541,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u113 Z2933 113) 121),(R Z7740 u99 99),(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z3765⟩⟩,⟨⟨⟨Z272,Z4681,Z272,Z272⟩,⟨(R Z1518 u85 85),Z5863,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2302,(R (R Z7362 u75 75) u99 99),Z2302,Z2302⟩,Z3175⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5063,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3397⟩,⟨⟨(R u68 Z1029 68),Z5259,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1927,Z6548,Z1927,Z1927⟩,⟨Z2754,(R (R (R Z7658 u21 21) u85 85) u99 99),Z2754,Z2754⟩,Z3633⟩,⟨⟨(R Z1330 u10 10),Z5628,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2084,(R (R (R Z7107 u21 21) u71 71) u85 85),Z2084,Z2084⟩,⟨(R u121 Z2979 121),Z7812,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3823⟩⟩,⟨⟨⟨Z316,Z4736,Z316,Z316⟩,⟨(R u96 Z1559 96),(R Z6032 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2331,(R (R Z7423 u21 21) u85 85),Z2331,Z2331⟩,Z3233⟩,⟨⟨Z736,Z5100,Z736,Z736⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6442 u83 83),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R (R (R Z7567 u21 21) u83 83) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3452⟩,⟨⟨Z1140,Z5298,Z1140,Z1140⟩,⟨Z1959,Z6620,Z1959,Z1959⟩,⟨Z2801,(R (R Z7674 u21 21) u85 85),Z2801,Z2801⟩,Z3661⟩,⟨⟨Z1371,Z5720,Z1371,Z1371⟩,⟨Z2167,(R (R Z7128 u71 71) u99 99),Z2167,Z2167⟩,(R u121 Z3026 121),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1440 96),Z5765,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,(R Z7301 u75 75),Z2218,Z2218⟩,Z3080⟩,⟨⟨Z518,Z4868,Z518,Z518⟩,⟨(R u96 Z1607 96),(R (R (R Z6124 u21 21) u71 71) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R Z7458 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5152,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1857 68),(R (R Z6470 u21 21) u85 85),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,(R (R Z7603 u83 83) u99 99),Z2648,Z2648⟩,Z3514⟩,⟨⟨(R u32 Z1209 32),Z5417,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,(R (R Z6923 u75 75) u99 99),Z1996,Z1996⟩,⟨Z2865,Z7708,Z2865,Z2865⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4467,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1485,Z5833,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u121 Z3132 121)⟩,⟨⟨Z621,Z5001,Z621,Z621⟩,⟨(R u96 Z1646 96),(R Z6264 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R (R Z7492 u83 83) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3337⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5213,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1893,(R (R Z6489 u21 21) u85 85),Z1893,Z1893⟩,⟨(R u49 Z2687 49),(R (R Z7646 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3572⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5550,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2048 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u121 (R u113 Z2939 113) 121),(R Z7771 u99 99),(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩,Z3773⟩⟩,⟨⟨⟨Z293,Z4697,Z293,Z293⟩,⟨(R u32 Z1523 32),Z5867,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,(R Z7373 u75 75),Z2308,Z2308⟩,Z3181⟩,⟨⟨Z671,Z5067,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6345,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2437 112),Z7521,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3427⟩,⟨⟨(R Z1037 u83 83),Z5263,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1932,(R Z6572 u99 99),Z1932,Z1932⟩,⟨Z2775,(R (R Z7662 u21 21) u85 85),Z2775,Z2775⟩,Z3641⟩,⟨⟨(R u74 Z1341 74),Z5671,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z7111 u21 21) u71 71) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z7850,Z2988,Z2988⟩,Z3829⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4751,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1574 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R (R Z7427 u21 21) u85 85),Z2336,Z2336⟩,Z3248⟩,⟨⟨Z740,Z5116,Z740,Z740⟩,⟨Z1770,(R (R Z6452 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3460⟩,⟨⟨(R Z1145 u85 85),Z5306,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1966,Z6646,Z1966,Z1966⟩,⟨(R Z2810 u51 51),(R (R Z7678 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3668⟩,⟨⟨Z1380,Z5733,Z1380,Z1380⟩,⟨(R u74 Z2177 74),(R (R Z7143 u71 71) u99 99),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3032,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z3885,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u96 Z1450 96),Z5792,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),(R (R (R Z7308 u21 21) u75 75) u85 85),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3104⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4903,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6142 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z7468,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5164,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u68 Z1864 68),(R (R Z6475 u21 21) u85 85),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7634 u21 21) u85 85) u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3534⟩,⟨⟨(R u32 Z1219 32),Z5473,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2024 u99 99),(R (R Z6947 u21 21) u85 85),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2890,Z7732,Z2890,Z2890⟩,Z3756⟩⟩,⟨⟨⟨Z258,Z4507,Z258,Z258⟩,⟨Z1504,Z5849,Z1504,Z1504⟩,⟨(R u112 Z2279 112),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u121 Z3150 121)⟩,⟨⟨Z633,Z5053,Z633,Z633⟩,⟨(R u96 Z1650 96),(R Z6276 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3375⟩,⟨⟨Z990,Z5230,Z990,Z990⟩,⟨Z1899,(R Z6498 u99 99),Z1899,Z1899⟩,⟨(R Z2705 u21 21),(R (R Z7650 u21 21) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3614⟩,⟨⟨(R u121 Z1284 121),Z5581,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨(R u112 Z2064 112),(R Z7006 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,(R Z7775 u99 99),Z2959,Z2959⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4717,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1533 32),Z5872,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,(R Z7397 u75 75),Z2314,Z2314⟩,Z3193⟩,⟨⟨Z695,Z5071,Z695,Z695⟩,⟨Z1727,(R (R Z6355 u21 21) u85 85),Z1727,Z1727⟩,⟨(R u48 Z2461 48),Z7540,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3433⟩,⟨⟨Z1113,Z5267,Z1113,Z1113⟩,⟨Z1950,(R Z6584 u99 99),Z1950,Z1950⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7666 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3647⟩,⟨⟨(R u74 Z1350 74),Z5693,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,(R (R (R Z7115 u21 21) u71 71) u85 85),Z2136,Z2136⟩,Z3005,Z3842⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4763,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1578 32),Z6074,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R (R Z7432 u21 21) u85 85),Z2340,Z2340⟩,Z3255⟩,⟨⟨Z749,Z5133,Z749,Z749⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z6457 u21 21) u85 85) u99 99),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3489⟩,⟨⟨Z1154,Z5332,Z1154,Z1154⟩,⟨Z1971,Z6664,Z1971,Z1971⟩,⟨Z2823,(R (R Z7682 u21 21) u85 85),Z2823,Z2823⟩,Z3677⟩,⟨⟨(R Z1409 u75 75),Z5743,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2183,(R Z7148 u71 71),Z2183,Z2183⟩,(R u121 Z3041 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4123,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1457 96),Z5813,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3109⟩,⟨⟨Z565,Z4910,Z565,Z565⟩,⟨(R u32 Z1633 32),(R Z6160 u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z7478,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3324⟩,⟨⟨(R Z905 u50 50),Z5183,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1879,(R (R Z6481 u21 21) u85 85),Z1879,Z1879⟩,⟨Z2674,(R (R Z7638 u21 21) u85 85),Z2674,Z2674⟩,Z3555⟩,⟨⟨(R u96 Z1238 96),Z5505,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 (R u113 Z2924 113) 121),(R Z7736 u99 99),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3761⟩⟩,⟨⟨⟨Z262,Z4605,Z262,Z262⟩,⟨(R Z1514 u85 85),Z5858,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2286 112),(R Z7352 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3164⟩,⟨⟨(R Z640 u9 9),Z5059,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1654 96),(R Z6286 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3392⟩,⟨⟨Z998,Z5252,Z998,Z998⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6524,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2744,(R (R (R Z7654 u21 21) u85 85) u99 99),Z2744,Z2744⟩,Z3618⟩,⟨⟨Z1312,Z5597,Z1312,Z1312⟩,⟨(R u112 Z2071 112),(R (R (R Z7070 u21 21) u71 71) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7795 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3810⟩⟩,⟨⟨⟨Z309,Z4725,Z309,Z309⟩,⟨(R u96 Z1547 96),Z5930,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2326,(R (R Z7414 u83 83) u99 99),Z2326,Z2326⟩,Z3210⟩,⟨⟨(R u74 Z715 74),Z5091,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1736 u50 50),(R (R (R Z6404 u21 21) u83 83) u85 85),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2467 48),Z7549,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3439⟩,⟨⟨Z1134,Z5281,Z1134,Z1134⟩,⟨Z1955,Z6604,Z1955,Z1955⟩,⟨Z2789,(R (R Z7670 u21 21) u85 85),Z2789,Z2789⟩,Z3654⟩,⟨⟨Z1363,Z5704,Z1363,Z1363⟩,⟨(R Z2159 u10 10),(R Z7120 u71 71),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3020 u51 51) u57 57),Z3852⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4776,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1582 32),Z6092,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z7438,Z2344,Z2344⟩,Z3264⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5140,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1820,(R (R Z6462 u21 21) u85 85),Z1820,Z1820⟩,⟨(R u112 Z2484 112),(R Z7590 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3500⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5368,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z1977,Z6682,Z1977,Z1977⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7686 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3699⟩,⟨⟨(R u32 Z1414 32),Z5748,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2201,(R Z7162 u71 71),Z2201,Z2201⟩,Z3054,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3878,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5759,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,(R Z7296 u75 75),Z2211,Z2211⟩,Z3075⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4843,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1604 96),(R (R (R Z6121 u21 21) u71 71) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z7455 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5145,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1843 u4 4),(R (R Z6467 u21 21) u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2645,(R (R Z7600 u83 83) u99 99),Z2645,Z2645⟩,Z3509⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5393,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z1992,Z6710,Z1992,Z1992⟩,⟨Z2853,(R Z7700 u99 99),Z2853,Z2853⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4251,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1478,Z5824,Z1478,Z1478⟩,⟨(R u48 Z2259 48),(R (R (R (R Z7334 u21 21) u75 75) u85 85) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3125⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4931,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u96 Z1643 96),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z7487,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3331⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5197,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1887,(R (R Z6486 u21 21) u85 85),Z1887,Z1887⟩,⟨(R Z2680 u114 114),(R (R (R Z7643 u21 21) u85 85) u99 99),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3564⟩,⟨⟨Z1254,Z5543,Z1254,Z1254⟩,⟨(R u48 Z2044 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7741,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z3767⟩⟩,⟨⟨⟨Z287,Z4687,Z287,Z287⟩,⟨(R u32 Z1520 32),Z5864,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,(R (R Z7364 u75 75) u99 99),Z2305,Z2305⟩,Z3176⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5064,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6318,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2434 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3399⟩,⟨⟨Z1030,Z5260,Z1030,Z1030⟩,⟨Z1929,Z6552,Z1929,Z1929⟩,⟨(R Z2755 u50 50),(R (R (R Z7659 u21 21) u85 85) u99 99),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3635⟩,⟨⟨(R Z1333 u10 10),Z5649,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2105 u9 9),(R (R (R Z7108 u21 21) u71 71) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u121 Z2982 121),Z7813,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3826⟩⟩,⟨⟨⟨Z320,Z4739,Z320,Z320⟩,⟨(R u96 Z1560 96),Z6046,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R (R Z7424 u21 21) u85 85),Z2332,Z2332⟩,Z3234⟩,⟨⟨Z737,Z5103,Z737,Z737⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6444 u83 83),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R (R (R Z7568 u21 21) u83 83) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3454⟩,⟨⟨(R Z1142 u85 85),Z5303,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1960,Z6624,Z1960,Z1960⟩,⟨Z2802,(R (R Z7675 u21 21) u85 85),Z2802,Z2802⟩,Z3663⟩,⟨⟨Z1374,Z5721,Z1374,Z1374⟩,⟨(R u74 Z2169 74),(R Z7129 u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u121 Z3028 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z3882,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R u96 Z1444 96),Z5767,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R Z7303 u75 75),Z2227,Z2227⟩,Z3099⟩,⟨⟨Z519,Z4870,Z519,Z519⟩,⟨(R u96 Z1608 96),(R Z6128 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R Z7459 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3317⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5157,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,(R (R Z6471 u21 21) u85 85),Z1858,Z1858⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7608 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3515⟩,⟨⟨(R u32 Z1215 32),Z5453,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1999,(R (R Z6934 u21 21) u85 85),Z1999,Z1999⟩,⟨Z2866,Z7709,Z2866,Z2866⟩,Z3724⟩⟩,⟨⟨⟨Z247,Z4487,Z247,Z247⟩,⟨(R Z1490 u21 21),Z5834,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),(R (R (R Z7338 u21 21) u75 75) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u121 Z3138 121)⟩,⟨⟨Z622,Z5007,Z622,Z622⟩,⟨(R u96 Z1647 96),(R Z6270 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),(R Z7494 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3339⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5216,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1894,(R (R Z6490 u21 21) u85 85),Z1894,Z1894⟩,⟨(R u49 Z2692 49),(R (R Z7647 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3589⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5560,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2050 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2942 121),(R Z7772 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4707,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1530 32),Z5869,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,(R Z7375 u75 75),Z2311,Z2311⟩,Z3182⟩,⟨⟨Z679,Z5068,Z679,Z679⟩,⟨Z1712,Z6347,Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z7523,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3428⟩,⟨⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z1934,(R Z6574 u99 99),Z1934,Z1934⟩,⟨Z2776,(R (R Z7663 u21 21) u85 85),Z2776,Z2776⟩,Z3642⟩,⟨⟨(R u74 Z1343 74),Z5679,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2110,(R (R (R Z7112 u21 21) u71 71) u85 85),Z2110,Z2110⟩,⟨Z2991,Z7851,Z2991,Z2991⟩,Z3830⟩⟩,⟨⟨⟨Z377,Z4757,Z377,Z377⟩,⟨(R u32 Z1575 32),(R (R Z6055 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2337,(R (R Z7428 u21 21) u85 85),Z2337,Z2337⟩,Z3251⟩,⟨⟨Z741,Z5122,Z741,Z741⟩,⟨(R Z1786 u51 51),(R (R Z6453 u21 21) u85 85),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2477 112),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3463⟩,⟨⟨(R Z1146 u85 85),Z5309,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1967,Z6648,Z1967,Z1967⟩,⟨(R Z2813 u51 51),(R (R Z7679 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3670⟩,⟨⟨Z1383,Z5738,Z1383,Z1383⟩,⟨(R u74 Z2178 74),(R (R Z7144 u71 71) u99 99),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3035,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z3886,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u96 Z1451 96),Z5801,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z7309 u75 75),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3105⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4904,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6148 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),Z7471,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3321⟩,⟨⟨Z883,Z5167,Z883,Z883⟩,⟨(R Z1865 u99 99),(R (R Z6476 u21 21) u85 85),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2671,(R (R Z7635 u21 21) u85 85),Z2671,Z2671⟩,Z3536⟩,⟨⟨(R u32 Z1221 32),Z5480,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2025 u71 71) u99 99),(R (R (R Z6959 u21 21) u83 83) u85 85),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2891,(R Z7733 u99 99),Z2891,Z2891⟩,Z3758⟩⟩,⟨⟨⟨Z259,Z4509,Z259,Z259⟩,⟨Z1508,Z5853,Z1508,Z1508⟩,⟨(R u112 Z2280 112),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z634,Z5056,Z634,Z634⟩,⟨(R u96 Z1651 96),(R Z6278 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7503 u21 21) u85 85) u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3384⟩,⟨⟨Z991,Z5236,Z991,Z991⟩,⟨(R (R Z1918 u97 97) u117 117),Z6506,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2734,(R (R Z7651 u21 21) u85 85),Z2734,Z2734⟩,Z3615⟩,⟨⟨(R u121 Z1287 121),Z5583,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨(R u112 Z2065 112),(R (R (R (R Z7056 u21 21) u71 71) u75 75) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,(R Z7783 u99 99),Z2962,Z2962⟩,Z3799⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4719,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1534 32),Z5879,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,(R (R Z7399 u21 21) u85 85),Z2315,Z2315⟩,Z3205⟩,⟨⟨(R Z697 u10 10),Z5072,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1730,Z6392,Z1730,Z1730⟩,⟨(R u48 Z2462 48),Z7543,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3434⟩,⟨⟨Z1114,Z5272,Z1114,Z1114⟩,⟨Z1951,(R Z6588 u99 99),Z1951,Z1951⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7667 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3649⟩,⟨⟨(R u74 Z1353 74),Z5696,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2138,(R (R (R Z7116 u21 21) u71 71) u85 85),Z2138,Z2138⟩,Z3006,Z3847⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4769,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1579 32),Z6076,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,(R (R Z7433 u21 21) u85 85),Z2341,Z2341⟩,Z3260⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5137,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z6458 u21 21) u85 85) u99 99),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3493⟩,⟨⟨Z1165,Z5336,Z1165,Z1165⟩,⟨Z1972,Z6670,Z1972,Z1972⟩,⟨Z2833,(R (R Z7683 u21 21) u85 85),Z2833,Z2833⟩,Z3679⟩,⟨⟨(R (R Z1410 u75 75) u83 83),Z5744,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2189,(R Z7150 u71 71),Z2189,Z2189⟩,Z3044,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4147,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1458 96),Z5814,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R Z7325 u75 75) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3113⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4912,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u32 Z1636 32),(R Z6162 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z7480,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3325⟩,⟨⟨(R Z906 u50 50),Z5184,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1880,(R (R Z6482 u21 21) u85 85),Z1880,Z1880⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7639 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3557⟩,⟨⟨(R u96 Z1241 96),Z5508,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),(R (R (R Z6973 u21 21) u85 85) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 (R u113 Z2927 113) 121),(R Z7737 u99 99),(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z3762⟩⟩,⟨⟨⟨Z263,Z4607,Z263,Z263⟩,⟨Z1515,Z5859,Z1515,Z1515⟩,⟨(R u112 Z2287 112),(R (R Z7353 u75 75) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3165⟩,⟨⟨(R Z644 u9 9),Z5060,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1655 96),(R Z6288 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),(R (R Z7507 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3393⟩,⟨⟨(R Z1015 u4 4),Z5253,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6526,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2748,(R (R (R Z7655 u21 21) u85 85) u99 99),Z2748,Z2748⟩,Z3619⟩,⟨⟨Z1316,Z5603,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R (R Z7073 u71 71) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7804,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3813⟩⟩,⟨⟨⟨Z310,Z4731,Z310,Z310⟩,⟨(R u96 Z1556 96),Z5934,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,(R Z7417 u83 83),Z2328,Z2328⟩,Z3211⟩,⟨⟨Z721,Z5093,Z721,Z721⟩,⟨(R Z1737 u50 50),(R (R Z6414 u83 83) u99 99),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2468 48),Z7550,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3445⟩,⟨⟨Z1137,Z5284,Z1137,Z1137⟩,⟨Z1956,Z6608,Z1956,Z1956⟩,⟨Z2795,(R (R Z7671 u21 21) u85 85),Z2795,Z2795⟩,Z3656⟩,⟨⟨Z1368,Z5706,Z1368,Z1368⟩,⟨(R Z2162 u10 10),(R Z7121 u71 71),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3021 u51 51) u57 57),Z3854⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4778,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1599 96),Z6094,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z7439,Z2345,Z2345⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z777,Z5141,Z777,Z777⟩,⟨Z1821,(R (R Z6463 u21 21) u85 85),Z1821,Z1821⟩,⟨(R u112 Z2485 112),(R Z7592 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3501⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5373,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1984,Z6684,Z1984,Z1984⟩,⟨(R Z2838 u115 115),(R (R Z7687 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3701⟩,⟨⟨(R u32 Z1419 32),Z5749,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,(R Z7169 u71 71),Z2203,Z2203⟩,Z3055,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1431 32),Z5760,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,(R (R Z7298 u75 75) u99 99),Z2212,Z2212⟩,Z3077⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4848,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1605 96),(R (R (R Z6122 u21 21) u71 71) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R Z7456 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5146,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1844 u4 4),(R (R Z6468 u21 21) u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2646,(R (R Z7601 u83 83) u99 99),Z2646,Z2646⟩,Z3510⟩,⟨⟨(R u32 Z1203 32),Z5394,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,(R (R (R Z6889 u21 21) u71 71) u85 85),Z1993,Z1993⟩,⟨Z2862,(R Z7701 u99 99),Z2862,Z2862⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4327,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1479,Z5827,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3126 u57 57)⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R u96 Z1644 96),(R (R (R Z6248 u21 21) u75 75) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7489 u21 21) u83 83) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3333⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5203,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1891,(R (R Z6487 u21 21) u85 85),Z1891,Z1891⟩,⟨(R u49 Z2682 49),(R (R Z7644 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3566⟩,⟨⟨Z1255,Z5547,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7744,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z3769⟩⟩,⟨⟨⟨Z288,Z4691,Z288,Z288⟩,⟨(R u32 Z1521 32),Z5865,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,(R (R Z7365 u75 75) u99 99),Z2306,Z2306⟩,Z3179⟩,⟨⟨(R Z668 u69 69),Z5065,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6328,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2435 112),Z7517,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3424⟩,⟨⟨(R u68 Z1031 68),Z5261,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1930,Z6560,Z1930,Z1930⟩,⟨(R Z2759 u50 50),(R (R Z7660 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3637⟩,⟨⟨(R u74 Z1336 74),Z5658,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R (R Z7109 u21 21) u71 71) u85 85) u99 99),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,Z7817,Z2984,Z2984⟩,Z3827⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4742,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1561 96),(R Z6050 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R (R (R Z7425 u21 21) u85 85) u99 99),Z2334,Z2334⟩,Z3235⟩,⟨⟨Z738,Z5104,Z738,Z738⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6449 u21 21) u85 85),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3455⟩,⟨⟨(R Z1143 u85 85),Z5304,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1962,Z6636,Z1962,Z1962⟩,⟨Z2803,(R (R Z7676 u21 21) u85 85),Z2803,Z2803⟩,Z3665⟩,⟨⟨Z1375,Z5727,Z1375,Z1375⟩,⟨(R u74 Z2171 74),(R (R Z7137 u71 71) u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u121 Z3029 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z3883,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u96 Z1445 96),Z5785,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2236 u99 99),(R Z7304 u75 75),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3101⟩,⟨⟨Z522,Z4875,Z522,Z522⟩,⟨Z1624,(R (R Z6134 u71 71) u99 99),Z1624,Z1624⟩,⟨(R u48 Z2363 48),(R Z7460 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5160,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u68 Z1859 68),(R (R Z6472 u21 21) u85 85),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7616 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3531⟩,⟨⟨(R u32 Z1216 32),Z5459,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,Z6935,Z2006,Z2006⟩,⟨Z2867,Z7722,Z2867,Z2867⟩,Z3733⟩⟩,⟨⟨⟨Z249,Z4501,Z249,Z249⟩,⟨Z1498,Z5836,Z1498,Z1498⟩,⟨(R u112 Z2274 112),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3141⟩,⟨⟨Z628,Z5023,Z628,Z628⟩,⟨(R u96 Z1648 96),(R Z6272 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z7499 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3341⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5217,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1896,(R (R Z6491 u21 21) u85 85),Z1896,Z1896⟩,⟨(R u49 Z2693 49),(R (R Z7648 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3594⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5562,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6983 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R Z7773 u99 99),Z2946,Z2946⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4713,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1531 32),Z5870,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R Z7376 u75 75),Z2312,Z2312⟩,Z3184⟩,⟨⟨Z680,Z5069,Z680,Z680⟩,⟨Z1723,(R (R Z6353 u21 21) u85 85),Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z7524,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3430⟩,⟨⟨Z1107,Z5265,Z1107,Z1107⟩,⟨Z1943,(R Z6580 u99 99),Z1943,Z1943⟩,⟨Z2780,(R (R Z7664 u21 21) u85 85),Z2780,Z2780⟩,Z3644⟩,⟨⟨(R u74 Z1347 74),Z5686,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u121 Z2121 121),(R (R (R Z7113 u21 21) u71 71) u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2998 u114 114),Z3831⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4760,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1576 32),Z6058,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,(R (R Z7429 u21 21) u85 85),Z2338,Z2338⟩,Z3252⟩,⟨⟨Z743,Z5127,Z743,Z743⟩,⟨(R Z1787 u3 3),(R (R Z6454 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2478 112),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3465⟩,⟨⟨Z1147,Z5312,Z1147,Z1147⟩,⟨Z1969,Z6650,Z1969,Z1969⟩,⟨Z2821,(R (R Z7680 u21 21) u85 85),Z2821,Z2821⟩,Z3672⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z5741,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u74 Z2180 74),(R Z7145 u71 71),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u121 Z3037 121),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z4109,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u96 Z1452 96),Z5807,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R (R Z7311 u75 75) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3107⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4906,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1631 32),(R Z6150 u71 71),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2377 112),Z7473,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3322⟩,⟨⟨Z894,Z5173,Z894,Z894⟩,⟨Z1871,(R (R Z6478 u21 21) u85 85),Z1871,Z1871⟩,⟨Z2672,(R (R Z7636 u21 21) u85 85),Z2672,Z2672⟩,Z3540⟩,⟨⟨(R u96 Z1229 96),Z5484,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u71 71),(R (R Z6962 u83 83) u99 99),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2892,(R Z7734 u99 99),Z2892,Z2892⟩,Z3759⟩⟩,⟨⟨⟨Z260,Z4511,Z260,Z260⟩,⟨Z1511,Z5855,Z1511,Z1511⟩,⟨(R u112 Z2281 112),(R (R Z7344 u75 75) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3158⟩,⟨⟨Z638,Z5057,Z638,Z638⟩,⟨(R u96 Z1652 96),(R Z6282 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3385⟩,⟨⟨Z993,Z5242,Z993,Z993⟩,⟨(R (R Z1919 u69 69) u97 97),Z6508,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2742,(R (R (R Z7652 u21 21) u85 85) u99 99),Z2742,Z2742⟩,Z3616⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5585,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R (R (R Z7059 u71 71) u75 75) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R Z7784 u99 99),Z2965,Z2965⟩,Z3800⟩⟩,⟨⟨⟨Z303,Z4721,Z303,Z303⟩,⟨(R u32 Z1535 32),(R Z5883 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2318,Z7405,Z2318,Z2318⟩,Z3207⟩,⟨⟨(R u74 Z702 74),Z5077,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1733 u50 50),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2465 48),Z7544,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3436⟩,⟨⟨(R Z1119 u21 21),Z5279,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1953,(R Z6592 u99 99),Z1953,Z1953⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z7668 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3651⟩,⟨⟨Z1355,Z5697,Z1355,Z1355⟩,⟨Z2141,(R (R (R Z7117 u21 21) u71 71) u85 85),Z2141,Z2141⟩,Z3009,Z3848⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4773,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1580 32),Z6084,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,(R Z7435 u99 99),Z2342,Z2342⟩,Z3261⟩,⟨⟨(R Z773 u75 75),Z5138,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1818,(R (R (R Z6460 u21 21) u85 85) u99 99),Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3495⟩,⟨⟨Z1167,Z5337,Z1167,Z1167⟩,⟨Z1974,Z6676,Z1974,Z1974⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7684 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3680⟩,⟨⟨(R (R Z1411 u75 75) u83 83),Z5745,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2191,(R Z7151 u71 71),Z2191,Z2191⟩,(R Z3050 u115 115),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4187,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1466,Z5815,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R (R Z7330 u75 75) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3115⟩,⟨⟨(R Z588 u10 10),Z4915,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1638 32),(R Z6166 u71 71),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z7482,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3326⟩,⟨⟨(R Z907 u50 50),Z5185,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1881,(R (R Z6483 u21 21) u85 85),Z1881,Z1881⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7640 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3559⟩,⟨⟨(R u96 Z1242 96),Z5537,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u113 Z2928 113) 121),(R Z7738 u99 99),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z3763⟩⟩,⟨⟨⟨Z265,Z4633,Z265,Z265⟩,⟨(R Z1516 u85 85),Z5860,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2295,(R Z7354 u75 75),Z2295,Z2295⟩,Z3166⟩,⟨⟨Z654,Z5061,Z654,Z654⟩,⟨(R u96 Z1656 96),(R Z6290 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩,⟨⟨(R u68 Z1027 68),Z5257,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1924,Z6528,Z1924,Z1924⟩,⟨Z2749,(R (R (R Z7656 u21 21) u85 85) u99 99),Z2749,Z2749⟩,Z3620⟩,⟨⟨Z1322,Z5608,Z1322,Z1322⟩,⟨(R u112 Z2076 112),(R (R (R Z7083 u21 21) u71 71) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7806,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3820⟩⟩,⟨⟨⟨Z314,Z4733,Z314,Z314⟩,⟨(R u96 Z1557 96),Z5943,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,(R Z7419 u83 83),Z2329,Z2329⟩,Z3222⟩,⟨⟨Z724,Z5094,Z724,Z724⟩,⟨Z1749,(R Z6422 u83 83),Z1749,Z1749⟩,⟨(R u48 Z2469 48),Z7565,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3446⟩,⟨⟨Z1138,Z5287,Z1138,Z1138⟩,⟨Z1957,Z6610,Z1957,Z1957⟩,⟨Z2796,(R (R Z7672 u21 21) u85 85),Z2796,Z2796⟩,Z3658⟩,⟨⟨Z1369,Z5707,Z1369,Z1369⟩,⟨Z2164,(R Z7124 u71 71),Z2164,Z2164⟩,(R (R Z3023 u51 51) u57 57),Z3855⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4779,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1600 96),(R (R Z6108 u71 71) u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z7440,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5142,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1824,(R (R Z6464 u21 21) u85 85),Z1824,Z1824⟩,⟨(R u112 Z2487 112),(R Z7596 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3503⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5374,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z1988,Z6686,Z1988,Z1988⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7688 u99 99),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3703⟩,⟨⟨(R u32 Z1424 32),Z5751,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2204,(R Z7171 u71 71),Z2204,Z2204⟩,Z3056,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28676 ok28676)
