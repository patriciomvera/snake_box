import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28261 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 3219847) (lf 1126029657402867762) (lf 22541666230281)) (node (lf 67623924949019) (lf 7600959373956556062766) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 3355787272) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672215) (lf 945840589646413850) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10330573028833030774792) (lf 6641539521041959993372) (lf 9076743951245441122378) (lf 10330573028833030774792)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 693631313126834188) (lf 8523604047) (lf 8523604047)) (node (lf 114852675792889672121417788) (lf 945846087204519972) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125356406538405) (lf 6862963501421172195358) (lf 125356406538405) (lf 125356406538405)) (node (lf 59928551710789) (lf 84671052955674) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621361844068098088) (lf 9224317869750525509644) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391773) (lf 137447141097510) (lf 3391773) (lf 3391773))) (node (node (lf 3288703017) (lf 9150503887250951602216) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 1098993766457311314) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132188794928) (lf 1098986069003108366) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3244363) (lf 573482) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 8707773037675025088580) (lf 112711552966797)) (node (lf 4094074909) (lf 9372080992216517935150) (lf 4094074909) (lf 4094074909)) (node (lf 67626072629275) (lf 129749620244488) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528306077785) (lf 1125984577425653786) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120409073885339) (lf 9371702679952213475356) (lf 127557442535506) (lf 120409073885339)) (node (lf 125907840344261) (lf 9298239993616737894484) (lf 125907840344261) (lf 125907840344261)) (node (lf 778273) (lf 1125976880844161036) (lf 778273) (lf 778273)) (node (lf 140204578889951) (lf 11006263332) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128105521160357) (lf 8043681222930297585694) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629963) (lf 1157540563961659428) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855486620552901755048) (lf 84667093172238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326245) (lf 115454224416806) (lf 3326245) (lf 3326245))) (node (node (lf 3959873587) (lf 9150566937645734903848) (lf 3959873587) (lf 3959873587)) (node (lf 133055269994707) (lf 76968364179464) (lf 133055269994707) (lf 133055269994707)) (node (lf 8255332435) (lf 1062964968028782606) (lf 8255332435) (lf 8255332435)) (node (lf 3424599) (lf 1062977062656868394) (lf 3424599) (lf 3424599)))) (node (node (node (lf 82209907429036952849072140) (lf 8043555114444149587984) (lf 137452107808836) (lf 82209907429036952849072140)) (node (lf 4228341815) (lf 9298239977124063477814) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 945866977925742600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827377979499) (lf 1107970178647900186) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1302559) (lf 9297996768450533867548) (lf 9224480052113669275756) (lf 1302559)) (node (lf 57729796874311) (lf 88521021014024) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105561) (lf 1044912086343630860) (lf 2105561) (lf 2105561)) (node (lf 3187075) (lf 1125990074983956516) (lf 3187075) (lf 3187075))) (node (node (lf 59927477723179) (lf 9150566932148176764958) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 107762944606258) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 3355754510) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 1098993765584617510) (lf 3277107) (lf 3277107))) (node (node (lf 1098981675520925860) (lf 8043591158634331406380) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416787) (lf 114696) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250681428) (lf 16778215438) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3309923) (lf 1044942872669356082) (lf 3309923) (lf 3309923)))) (node (node (node (lf 14228553880) (lf 9298122862643030704144) (lf 1126015363751493702) (lf 14228553880)) (node (lf 17114325167) (lf 9298239979323086733370) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1126029657402867720) (lf 14832853205) (lf 14832853205)) (node (lf 139105067163867) (lf 9076843004048964386842) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1319071) (lf 8855419025868775440412) (lf 1319071) (lf 1319071)) (node (lf 58829979639883) (lf 2550407182) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241477) (lf 9395814412) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 9224416962136467374116) (lf 3293453) (lf 3293453))) (node (node (lf 1062946280693858444) (lf 9371729708147047514152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465169) (lf 115454224416801) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091621) (lf 344078) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 134148203626538) (lf 3547567) (lf 3547567))) (node (node (lf 8120639529) (lf 9150485875051465343020) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 1107970178647539720) (lf 14564384979) (lf 14564384979)) (node (lf 9150688575524852891828) (lf 9224110711864247484442) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3178869) (lf 13556596786) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1188989886728896521) (lf 3391869) (lf 1108019656671526962) (lf 1188989886728896521)) (node (lf 138001528610971) (lf 7822347324439237607470) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 115454224187400) (lf 14564384921) (lf 14564384921)) (node (lf 136905775308983) (lf 1098962979258712090) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269787) (lf 7822131141761518780444) (lf 9076843030437243453514) (lf 1269787)) (node (lf 2105529) (lf 8855419052257054507084) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 7453223273088327909388) (lf 14967070927) (lf 14967070927)) (node (lf 139105067180221) (lf 882795691481841700) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 161631296618535) (lf 6862999530218191224862) (lf 161631296618535) (lf 161631296618535)) (node (lf 59928551710733) (lf 1062934181702803482) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915977) (lf 9076842996352382992396) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522845) (lf 115454224252966) (lf 3522845) (lf 3522845))) (node (node (lf 7583703057) (lf 8855364989270316662824) (lf 7583703057) (lf 7583703057)) (node (lf 63227757764691) (lf 17248911468) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507057856689) (lf 127550328717326) (lf 132507057856689) (lf 132507057856689)) (node (lf 3490125) (lf 945866977925742634) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112161730035853) (lf 8855139796094808195088) (lf 9224281871739832057924) (lf 112161730035853)) (node (lf 8389107741) (lf 8855355988668131672116) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 909834881834975240) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 8560172040397571784730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983952629915) (lf 7822203199355556839452) (lf 9003074072938827055186) (lf 981886983952629915)) (node (lf 125358554284229) (lf 9371927891819419615318) (lf 125358554284229) (lf 125358554284229)) (node (lf 663585) (lf 909804095509184524) (lf 663585) (lf 663585)) (node (lf 9445881521099733975230) (lf 8560172045895129923620) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127555698237604) (lf 7896134291938117009438) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912724033677) (lf 2105382) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 90163309215758) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 134148203790374) (lf 3260711) (lf 3260711))) (node (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 945832893064773640) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 1126015363751493646) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 15838576682) (lf 3318163) (lf 3318163)))) (node (node (node (lf 114359947894924) (lf 7600842263873569800208) (lf 945866977925742662) (lf 114359947894924)) (node (lf 4228309039) (lf 9298059835337991585850) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1098989367538040840) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727732002875) (lf 111061009776666) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10551960982613844549658) (lf 9371846795140289593372) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 99135754527527676485877768) (lf 127554154201096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445732885817342951584) (lf 1125976880844259340) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 111061680865316) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 9372026940224896368670) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 141303082745906) (lf 43435743043599) (lf 43435743043599)) (node (lf 59930564993069) (lf 115454224154638) (lf 59930564993069) (lf 59930564993069)) (node (lf 3359031) (lf 15838576678) (lf 3359031) (lf 3359031))) (node (node (lf 34638307680295) (lf 7527091331768779194412) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443482325) (lf 738675003700232200) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028083) (lf 738675003834531866) (lf 139104933028083) (lf 139104933028083)) (node (lf 3309929) (lf 1126007667169984562) (lf 3309929) (lf 3309929)))) (node (node (node (lf 14429708441) (lf 8043483061248158040088) (lf 1099008059235991622) (lf 14429708441)) (node (lf 1056829) (lf 9150503904843137646664) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 76969169502220) (lf 14832804045) (lf 14832804045)) (node (lf 9372081034555501134010) (lf 9076861018447473901594) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1351717) (lf 9298239962830412316700) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8657387534) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676901) (lf 7748542315054057996300) (lf 15906676901) (lf 15906676901)) (node (lf 3293455) (lf 134151425392676) (lf 3293455) (lf 3293455))) (node (node (lf 26941189349415) (lf 9297978760649094119464) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 1318982) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590605) (lf 4698030094) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260741) (lf 909834881834975274) (lf 3260741) (lf 3260741))) (node (node (lf 16711622839) (lf 9298077842039919706156) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 909817289648668680) (lf 16577716439) (lf 16577716439)) (node (lf 69827109511283) (lf 84667093270554) (lf 69827109511283) (lf 69827109511283)) (node (lf 3342709) (lf 1044950569250865202) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 42333143965709) (lf 3506557) (lf 945863679390826564) (lf 42333143965709)) (node (lf 137451571470490) (lf 9371873826633658515502) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885001) (lf 134148203560968) (lf 16711885001) (lf 16711885001)) (node (lf 9372063017957968363734) (lf 84667093368858) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3959660571) (lf 9297870667660967264284) (lf 9076861044835752968266) (lf 3959660571)) (node (lf 9445588753034933305504) (lf 8855392031758801862734) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 76969169698828) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345000124) (lf 1062939679261016100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31338833174565) (lf 7822239229252087496734) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 10335821850) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 134149814779916) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 909834881834975270) (lf 3473695) (lf 3473695))) (node (node (lf 11879686289) (lf 7896161319033439420456) (lf 11879686289) (lf 11879686289)) (node (lf 63228026216531) (lf 17248993398) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 137447141326862) (lf 1990771) (lf 1990771)) (node (lf 3293523) (lf 1098989367538040874) (lf 3293523) (lf 3293523)))) (node (node (node (lf 43433863553039) (lf 8043492064049366286352) (lf 9002956971651933814852) (lf 43433863553039)) (node (lf 16980091067) (lf 9297996782744185028662) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 1098986069003108360) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456473) (lf 9076680874462378754074) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025421) (lf 8043591149838238384156) (lf 9224471030620763357266) (lf 33537051025421)) (node (lf 179225630408775) (lf 9298276025712291807322) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 9395585036) (lf 1827025) (lf 1827025)) (node (lf 1056895) (lf 9224254832549881741348) (lf 1056895) (lf 1056895))) (node (node (lf 10994736881380318609451) (lf 8043735266125826129950) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 130305886822541) (lf 17247551530) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255266891) (lf 945846087204503566) (lf 8255266891) (lf 8255266891)) (node (lf 3522857) (lf 1062960569982205990) (lf 3522857) (lf 3522857))) (node (node (lf 64324987412517) (lf 6641611587432091074604) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230546) (lf 2818686984) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16846315731) (lf 1108013059601661966) (lf 16846315731) (lf 16846315731)) (node (lf 3473761) (lf 16509747242) (lf 3473761) (lf 3473761)))) (node (node (node (lf 679963) (lf 7600959357463881646096) (lf 1098989367538040902) (lf 679963)) (node (lf 8523341871) (lf 8043735281518988918842) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 14093533192) (lf 6241869901) (lf 6241869901)) (node (lf 114248139091603013227069530) (lf 8707809043382299934746) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 14966579355) (lf 8855364982673246896156) (lf 14966579355) (lf 14966579355)) (node (lf 118761216090308) (lf 88520081391628) (lf 118761216090308) (lf 118761216090308)) (node (lf 1925349) (lf 8560172032700990390284) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8560235096289913225252) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577765) (lf 6715398561528040243240) (lf 130304007577765) (lf 130304007577765)) (node (lf 122059751022794) (lf 141304022384690) (lf 122059751022794) (lf 122059751022794)) (node (lf 68726792233005) (lf 134148203528206) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391803) (lf 1108019656671526950) (lf 3391803) (lf 3391803))) (node (node (lf 16577454263) (lf 8043618180232095678508) (lf 16577454263) (lf 16577454263)) (node (lf 48934106587207) (lf 882790193923571720) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205941) (lf 738675005982015514) (lf 136905641205941) (lf 136905641205941)) (node (lf 3285391) (lf 129749620408370) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1499295) (lf 9297915701458217795608) (lf 16778215494) (lf 1499295)) (node (lf 96718788214909369626001440) (lf 9298086864632337252424) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 1044912086343335948) (lf 1826911) (lf 1826911)) (node (lf 9372076526007534436538) (lf 137449289236506) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 160532187676709) (lf 7379454321087469649950) (lf 160532187676709) (lf 160532187676709)) (node (lf 119860593524939) (lf 129753177489422) (lf 119860593524939) (lf 119860593524939)) (node (lf 9003074085041038983332) (lf 9002920912068589207564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522833) (lf 3355787302) (lf 3522833) (lf 3522833))) (node (node (lf 12752126127) (lf 9371783751342576058408) (lf 12752126127) (lf 12752126127)) (node (lf 14027448521) (lf 13557309514) (lf 14027448521) (lf 14027448521)) (node (lf 8855504637150434525356) (lf 129749620244494) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211591) (lf 13153894442) (lf 3211591) (lf 3211591))) (node (node (lf 12416524441) (lf 7600878309163263246382) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 11006148616) (lf 5973401673) (lf 5973401673)) (node (lf 69826975260759) (lf 10335076378) (lf 69826975260759) (lf 69826975260759)) (node (lf 3277175) (lf 1108000964973576242) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1207006483456327693) (lf 3408255) (lf 1107993268392083524) (lf 1207006483456327693)) (node (lf 4094124077) (lf 9371909855430677545006) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 4698030088) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372063017957162926262) (lf 1062934181702942746) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6107160603) (lf 7822176177757792567324) (lf 137452510462026) (lf 6107160603)) (node (lf 178125984563269) (lf 9298239990318203011150) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 945832893064986636) (lf 17114587295) (lf 17114587295)) (node (lf 14093889002893577470046) (lf 90164651507748) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 57727112224777) (lf 9297996769550045495326) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 1157562553523453978) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 738675003700232206) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195173) (lf 13153894438) (lf 3195173) (lf 3195173))) (node (node (lf 32439284441139) (lf 8043744278822639026216) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668972429395) (lf 1126035157578367094) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679219) (lf 13556596750) (lf 7852679219) (lf 7852679219)) (node (lf 3473749) (lf 14093533226) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1216014783430656015) (lf 6641602564839673528336) (lf 9076843027138708570180) (lf 1216014783430656015)) (node (lf 12684992669) (lf 9371873831031705026614) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 127550328717320) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302006923448) (lf 1044919782925189146) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164998020239958028) (lf 8855256896282189807644) (lf 9224480049914646020200) (lf 10478164998020239958028)) (node (lf 44535120453701) (lf 88520082333708) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 882782497342373900) (lf 1810641) (lf 1810641)) (node (lf 2105599) (lf 1062939679261245476) (lf 2105599) (lf 2105599))) (node (node (lf 1417261) (lf 8855401012569777553438) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1318954) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 1098968476816801806) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 1126010965704917030) (lf 3309867) (lf 3309867))) (node (node (lf 12416622757) (lf 7527082324569524437036) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785989) (lf 111055640576008) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 1108015258624950286) (lf 68727597867093) (lf 68727597867093)) (node (lf 3162467) (lf 1126035154961088554) (lf 3162467) (lf 3162467)))) (node (node (node (lf 14295670941) (lf 9298059812248247402512) (lf 1062964968028782662) (lf 14295670941)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 15570108424) (lf 6241820701) (lf 6241820701)) (node (lf 140204713140467) (lf 9224317877447106904090) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270367) (lf 9371900838335818137628) (lf 270367) (lf 270367)) (node (lf 1044953874766045380) (lf 10805673996) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990891) (lf 909804095509413900) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 9224317882944665042980) (lf 3326217) (lf 3326217))) (node (node (lf 130303739076749) (lf 7895990182247599030312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1044942872669356065) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845393964) (lf 111055640805390) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3440961) (lf 115454224252970) (lf 3440961) (lf 3440961))) (node (node (lf 8120639543) (lf 7527172396562072010796) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 1044919782924828680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 8707601877799440515098) (lf 134705544077493) (lf 134705544077493)) (node (lf 3457393) (lf 137447141326898) (lf 3457393) (lf 3457393)))) (node (node (node (lf 117659959279768) (lf 7600959361861928157208) (lf 8560235117180634153034) (lf 117659959279768)) (node (lf 1564833) (lf 9298122893429356281928) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 1125976880843964428) (lf 6376087583) (lf 6376087583)) (node (lf 68727329366109) (lf 90163309232164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125906229469349) (lf 8043537107742221467678) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 141297579278362) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 8707809035685718540300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473689) (lf 115454224187430) (lf 3473689) (lf 3473689))) (node (node (lf 1556655) (lf 8855337967672552390696) (lf 1556655) (lf 1556655)) (node (lf 16174948557) (lf 1157554860700041298) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 107756837699598) (lf 1974385) (lf 1974385)) (node (lf 3490121) (lf 111055641034794) (lf 3490121) (lf 3490121))) (node (node (lf 67624193450035) (lf 8043618181331607306286) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 4697931784) (lf 8120901717) (lf 8120901717)) (node (lf 13798732086116386258998) (lf 84665751126042) (lf 13798732086116386258998) (lf 13798732086116386258998)) (node (lf 3424633) (lf 1099005860212703282) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 40133852274697) (lf 3244411) (lf 16375513138) (lf 40133852274697)) (node (lf 67623924883483) (lf 8855337970971087274030) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 107756703268872) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672183) (lf 1044919782924959770) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10330573028833030774792) (lf 6715326497336932417564) (lf 9224317903835385970762) (lf 10330573028833030774792)) (node (lf 2105533) (lf 9298276015816687157320) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 738667307521572876) (lf 6375989279) (lf 6375989279)) (node (lf 114852675792886373586534460) (lf 11006165028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125356406571173) (lf 8043555122140730982430) (lf 125356406571173) (lf 125356406571173)) (node (lf 42336231399437) (lf 909811795781828634) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621357445551554600) (lf 8707908114877520871436) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3440925) (lf 107756703334438) (lf 3440925) (lf 3440925))) (node (node (lf 3288702993) (lf 9298077839840896450600) (lf 3288702993) (lf 3288702993)) (node (lf 8855378520966094717072) (lf 1108000965712068690) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577380161131920359472) (lf 1126007667169984526) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3293515) (lf 134148203790378) (lf 3293515) (lf 3293515)))) (node (node (node (lf 94568470151309) (lf 7379400270195359711248) (lf 111063828348996) (lf 94568470151309)) (node (lf 8389107765) (lf 8043618184630142189620) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357961242) (lf 409608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 882790194058133530) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120409073901723) (lf 6641602571436743295004) (lf 9003056058540317540434) (lf 120409073901723)) (node (lf 125908377247941) (lf 9372026969911710318676) (lf 125908377247941) (lf 125908377247941)) (node (lf 761945) (lf 76969169731596) (lf 761945) (lf 761945)) (node (lf 140204578889919) (lf 882795691616272420) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 101166882300068) (lf 8855337962174994251806) (lf 101166882300068) (lf 101166882300068)) (node (lf 121509793849485) (lf 17248321572) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 945840589646282766) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162407) (lf 127550328717350) (lf 3162407) (lf 3162407))) (node (node (lf 7717969971) (lf 9298140890235679752232) (lf 7717969971) (lf 7717969971)) (node (lf 133055538430163) (lf 76968632614920) (lf 133055538430163) (lf 133055538430163)) (node (lf 8255332403) (lf 14093533198) (lf 8255332403) (lf 8255332403)) (node (lf 3473751) (lf 15570108458) (lf 3473751) (lf 3473751)))) (node (node (node (lf 82209907429036952849072136) (lf 8855211853688846254096) (lf 9076897070334237114436) (lf 82209907429036952849072136)) (node (lf 4228341807) (lf 9372026953419035902006) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 1044946171204288520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827377979483) (lf 1125984577425817626) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 9371783744745506291740) (lf 135256305746036) (lf 34636696870927)) (node (lf 57730333745223) (lf 107762944606216) (lf 57730333745223) (lf 57730333745223)) (node (lf 1777825) (lf 1062926485121548300) (lf 1777825) (lf 1777825)) (node (lf 3219847) (lf 7748542328248197529636) (lf 3219847) (lf 3219847))) (node (node (lf 59926403964941) (lf 9298140884738121613342) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 141301337702450) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722712141) (lf 107756703236110) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309875) (lf 1108000964973576230) (lf 3309875) (lf 3309875))) (node (node (lf 1499191) (lf 8855247897879028072492) (lf 1499191) (lf 1499191)) (node (lf 14564368581) (lf 134148203331592) (lf 14564368581) (lf 14564368581)) (node (lf 13724936103172250681396) (lf 1108019656671526926) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3342691) (lf 1062957271447273522) (lf 3342691) (lf 3342691)))) (node (node (node (lf 14228553884) (lf 9298239956233342550032) (lf 1062977062656868422) (lf 14228553884)) (node (lf 17114325151) (lf 9298276008120105762874) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 16509747208) (lf 14832853197) (lf 14832853197)) (node (lf 140204578791643) (lf 9224416956638909235226) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319069) (lf 9150566931048665137180) (lf 1319069) (lf 1319069)) (node (lf 1486246156383649867) (lf 10804838414) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15638241445) (lf 1098955282677547020) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 129753378816036) (lf 3326221) (lf 3326221))) (node (node (lf 1062952877965025420) (lf 7379517376979811090472) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436448841) (lf 115457378631750) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091597) (lf 134148203560974) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178821) (lf 135247849472042) (lf 3178821) (lf 3178821))) (node (node (lf 8120639513) (lf 9298059827641410191404) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 1125984577425457160) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298262528114529304756) (lf 84665214222362) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3195253) (lf 1098989367538040882) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1188989886728962057) (lf 3416479) (lf 1126034055449444402) (lf 1188989886728962057)) (node (lf 104466222637210) (lf 8855364992568851546158) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 127550328487944) (lf 14564368585) (lf 14564368585)) (node (lf 140204310323415) (lf 1107970178647670810) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080612379) (lf 7895918118056491204636) (lf 9224416983027188301898) (lf 2080612379)) (node (lf 1450145) (lf 9150666036628746534988) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 7748371178268217606156) (lf 17114587355) (lf 17114587355)) (node (lf 139105067049149) (lf 90164651442212) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 161631833489447) (lf 8043591150937750011934) (lf 161631833489447) (lf 161631833489447)) (node (lf 59929625468997) (lf 1062934183112704026) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835915945) (lf 9003074034455920082956) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 127550328553510) (lf 3359007) (lf 3359007))) (node (node (lf 11879702701) (lf 9150512894450206359592) (lf 11879702701) (lf 11879702701)) (node (lf 63228026200147) (lf 1157560360003092588) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011597390000) (lf 129749620408334) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3359055) (lf 1044946171204288554) (lf 3359055) (lf 3359055)))) (node (node (node (lf 918828892453732493) (lf 9297861653864642740240) (lf 8560235113882099269700) (lf 918828892453732493)) (node (lf 12685107381) (lf 9150503893848021368884) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 945863679390810120) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955257345633878072) (lf 8707745992987516633114) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119859250954395) (lf 7895990175650529263644) (lf 9224435001823744327762) (lf 119859250954395)) (node (lf 125358554316997) (lf 9298239994716249522262) (lf 125358554316997) (lf 125358554316997)) (node (lf 106390194915959185433296928) (lf 945832893065019404) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1153061709118423230) (lf 8707745998485074772004) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 127555698294953) (lf 9298086841542593069086) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306155323533) (lf 134151224066086) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255283307) (lf 882795691481792526) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 135247849635878) (lf 3309863) (lf 3309863))) (node (node (lf 64325255864371) (lf 9298275998224501112872) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 1062926485121237000) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 1062977062656868366) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 1099008059235991594) (lf 3375457) (lf 3375457)))) (node (node (node (lf 936845490254913676) (lf 9297942718657935556624) (lf 1044946171204288582) (lf 936845490254913676)) (node (lf 4228309023) (lf 8043699252721969889338) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 1126010965704917000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727731871803) (lf 9002920919765170602010) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798350) (lf 8043699236229295472668) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128107132035269) (lf 1318920) (lf 128107132035269) (lf 128107132035269)) (node (lf 942187) (lf 882782497476739084) (lf 942187) (lf 942187)) (node (lf 3449251) (lf 9002920925262728740900) (lf 3449251) (lf 3449251))) (node (node (lf 90673421238059478307651596) (lf 9372080983420424912926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322848423588720623630) (lf 1318962) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727060930637) (lf 127550328455182) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 1099008059235991590) (lf 3424567) (lf 3424567))) (node (node (lf 65424633258023) (lf 7379535393577343860780) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 84664945688584) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 738675004102967322) (lf 139104664576213) (lf 139104664576213)) (node (lf 3342697) (lf 111055641034802) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1499289) (lf 8043492068447412797464) (lf 1108015258624950342) (lf 1499289)) (node (lf 1056825) (lf 9298077857433082495048) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 882782497342078988) (lf 16980353237) (lf 16980353237)) (node (lf 9372081034555501002938) (lf 9224434971037418749978) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 29140078370853) (lf 9372026939125384740892) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 17247322126) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443547845) (lf 8560199054298754662412) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 135250937036836) (lf 3440913) (lf 3440913))) (node (node (lf 34637770743847) (lf 9371765736944066543656) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436416017) (lf 2105414) (lf 5436416017) (lf 5436416017)) (node (lf 139104127393965) (lf 111055640870926) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293509) (lf 945863679390810154) (lf 3293509) (lf 3293509))) (node (node (lf 12416622761) (lf 8855419034664868462636) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 945846087204503560) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511255) (lf 945840589646381082) (lf 69827109511255) (lf 69827109511255)) (node (lf 3162487) (lf 1062964968028782642) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 42334217707533) (lf 3539325) (lf 1044942872669372484) (lf 42334217707533)) (node (lf 137451705688218) (lf 9298113871936450363438) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564270233) (lf 135247849406472) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957968363702) (lf 909811792090644506) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6107144219) (lf 9371657643955939688476) (lf 9224434997425697816650) (lf 6107144219)) (node (lf 1613893) (lf 9298122896727891165262) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 882782497342275596) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513899808129212) (lf 11006197796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 22542605918217) (lf 8043600158137004769310) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 17248239642) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108474212521) (lf 135249326424076) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490079) (lf 945863679390810150) (lf 3490079) (lf 3490079))) (node (node (lf 16174686381) (lf 8855392010868080934952) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 17249026170) (lf 6107619411) (lf 6107619411)) (node (lf 7986913395) (lf 945866977925742606) (lf 7986913395) (lf 7986913395)) (node (lf 3375445) (lf 1126010965704917034) (lf 3375445) (lf 3375445)))) (node (node (node (lf 43433863667727) (lf 7379454313390888255504) (lf 9224317900536851087428) (lf 43433863667727)) (node (lf 12685058221) (lf 9298059833138968330294) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356811) (lf 1107993268392067080) (lf 138003676356811) (lf 138003676356811)) (node (lf 136905641238745) (lf 9224254827052323602458) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478020867438799962124) (lf 7379517370382741323804) (lf 9224480037820018114642) (lf 10478020867438799962124)) (node (lf 179226167279687) (lf 9372063002007264231514) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 1098955282677317644) (lf 2105567) (lf 2105567)) (node (lf 1056893) (lf 909817289648947236) (lf 1056893) (lf 1056893))) (node (node (lf 1342130966160048171) (lf 8855392005370522796062) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 130306960629901) (lf 141301337702442) (lf 130306960629901) (lf 130306960629901)) (node (lf 8255266859) (lf 1044925280483049486) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 13556596774) (lf 3162411) (lf 3162411))) (node (node (lf 64325255864357) (lf 6715425585324827770924) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230532) (lf 3355557896) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2007157) (lf 1126027458379579406) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 16778215466) (lf 3490145) (lf 3490145)))) (node (node (node (lf 679987) (lf 8043681215233716191248) (lf 1107996566926999622) (lf 679987)) (node (lf 8523341855) (lf 8043744288718243676218) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 1098993765584617480) (lf 6241869853) (lf 6241869853)) (node (lf 114248139091603013227069498) (lf 115459056353306) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 14966841503) (lf 9298086840443081441308) (lf 14966841503) (lf 14966841503)) (node (lf 127557309112516) (lf 882782501436162060) (lf 127557309112516) (lf 127557309112516)) (node (lf 1990885) (lf 8707745985290935238668) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 8707809048879858073636) (lf 3178761) (lf 3178761))) (node (node (lf 130304007577741) (lf 7379481348182792060968) (lf 130304007577741) (lf 130304007577741)) (node (lf 13960339658) (lf 107762944622660) (lf 13960339658) (lf 13960339658)) (node (lf 13429788193594314408012) (lf 137447141064718) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3350935) (lf 107756703334442) (lf 3350935) (lf 3350935))) (node (node (lf 135252682408119) (lf 8855274919476792344620) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254355) (lf 84667093172232) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641074869) (lf 7453223280784909303834) (lf 136905641074869) (lf 136905641074869)) (node (lf 3375473) (lf 573490) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1761439) (lf 6641602569237720039448) (lf 1108019656671526982) (lf 1761439)) (node (lf 1564861) (lf 9298113886230101524552) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1062926485121253388) (lf 6376087639) (lf 6376087639)) (node (lf 2072701) (lf 9076897047244492931098) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681447624741) (lf 7600815249972386922526) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128656686547147) (lf 1318926) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577798375) (lf 9076707888363561631756) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 107756703268902) (lf 3375385) (lf 3375385))) (node (node (lf 1441967) (lf 7527172394363048755240) (lf 1441967) (lf 1441967)) (node (lf 16174948559) (lf 17248632906) (lf 16174948559) (lf 16174948559)) (node (lf 9298240007368015970476) (lf 409614) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227975) (lf 1098986069003108394) (lf 3227975) (lf 3227975))) (node (node (lf 16711622825) (lf 7822239238048180518958) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 2818883592) (lf 8120901719) (lf 8120901719)) (node (lf 69826975031351) (lf 1098962979258679322) (lf 69826975031351) (lf 69826975031351)) (node (lf 3309943) (lf 1126015363751493682) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1207006484530069517) (lf 3441023) (lf 1126007667170000964) (lf 1207006484530069517)) (node (lf 4094124061) (lf 9150666020136072118318) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 111055640870920) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372058511608756486326) (lf 10335174682) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738740763) (lf 7895963154052764991516) (lf 9224471026222716846154) (lf 50031738740763)) (node (lf 178126521434181) (lf 9372026966613175435342) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 1062926485121449996) (lf 778333) (lf 778333)) (node (lf 115457138711704186634616894) (lf 945846087204618276) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678582280) (lf 9371783745845017919518) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121509793849541) (lf 90163309215777) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 84664945688590) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 1098986069003108390) (lf 3227941) (lf 3227941))) (node (node (lf 3691421747) (lf 8855401018067335692328) (lf 3691421747) (lf 3691421747)) (node (lf 120410953392339) (lf 1157562559697469558) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255365235) (lf 1098989367538040846) (lf 8255365235) (lf 8255365235)) (node (lf 3490133) (lf 1098993765584617514) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1216014783430770703) (lf 6862963493724590800912) (lf 129755526299716) (lf 1216014783430770703)) (node (lf 16980091053) (lf 8855392018564662329398) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 129749620408328) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854496202495295672) (lf 1062934181703106586) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361549) (lf 9297978754052024352796) (lf 134156257230956) (lf 10537361549)) (node (lf 48933166964805) (lf 2105377) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 76970511974412) (lf 2105565) (lf 2105565)) (node (lf 2105597) (lf 11006427172) (lf 2105597) (lf 2105597))) (node (node (lf 59926672416811) (lf 9298122870339612098590) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 2105386) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250187) (lf 1107975676205760526) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 1044950569250865190) (lf 3326251) (lf 3326251))) (node (node (lf 16443187381) (lf 7600869300864496861228) (lf 16443187381) (lf 16443187381)) (node (lf 14832804051) (lf 115454223958024) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867061) (lf 1126029657402867726) (lf 68727597867061) (lf 68727597867061)) (node (lf 3195235) (lf 107756837699634) (lf 3195235) (lf 3195235)))) (node (node (node (lf 12080873624) (lf 9298086833846011674640) (lf 14093533254) (lf 12080873624)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1099005860212703240) (lf 8389369933) (lf 8389369933)) (node (lf 140204713140459) (lf 8707908122574102265882) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 270365) (lf 8855401011470265925660) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 17248124940) (lf 1663051) (lf 1663051)) (node (lf 133056612319460) (lf 945832893065248780) (lf 133056612319460) (lf 133056612319460)) (node (lf 3178765) (lf 8707908128071660404772) (lf 3178765) (lf 3178765))) (node (node (lf 130304812884109) (lf 8855220874082240544808) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465229) (lf 1044942876494856260) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091627) (lf 115454224187406) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 127550328553514) (lf 3473729) (lf 3473729))) (node (node (lf 3825639465) (lf 7896107278036934131756) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822162) (lf 1062934181702746120) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040563618513108) (lf 90170288537626) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3482023) (lf 945866977925742642) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253401) (lf 9298059816646293913624) (lf 8707809069770579001418) (lf 1253401)) (node (lf 2105535) (lf 9371909869724328706120) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 6051225687487578062860) (lf 6376054863) (lf 6376054863)) (node (lf 68727329366077) (lf 882795691481808932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 125906229502117) (lf 8855193846986918133790) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921925) (lf 141297579343898) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 115458116829196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490073) (lf 127550328487974) (lf 3490073) (lf 3490073))) (node (node (lf 1450033) (lf 9150485872852442087464) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 14094180434) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695761) (lf 945863679390810126) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539273) (lf 115454224416810) (lf 3539273) (lf 3539273))) (node (node (lf 67624193450011) (lf 9150422825756193669166) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 111055640772616) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672243) (lf 882790193923702810) (lf 140204444672243) (lf 140204444672243)) (node (lf 3449251) (lf 1126027458379579442) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 40134926016521) (lf 3277179) (lf 16509747250) (lf 40134926016521)) (node (lf 94905178124558541550665754) (lf 9150485876150976970798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 4697964552) (lf 14564384969) (lf 14564384969)) (node (lf 136905775440087) (lf 1062934181702877210) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1515673) (lf 6862900449926877265948) (lf 8707908148962381332554) (lf 1515673)) (node (lf 1515697) (lf 9372062992111659581512) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 738667308058443788) (lf 8523603999) (lf 8523603999)) (node (lf 139105067245805) (lf 1098968476816818212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30239724216359) (lf 7379481342685233922078) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625469003) (lf 945840589646340122) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621361843598065704) (lf 127552744914956) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473693) (lf 4698030118) (lf 3473693) (lf 3473693))) (node (node (lf 3288670225) (lf 7822347321140702724136) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 17248878696) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 111055641034766) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342667) (lf 135247849635882) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112160656195725) (lf 7600761199080276983824) (lf 9002920942854914785348) (lf 112160656195725)) (node (lf 4094009373) (lf 9297996781644673400884) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 134148203626504) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 7453367395972985421850) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 102265185861787) (lf 7379472334386467536924) (lf 9224416987425234813010) (lf 102265185861787)) (node (lf 116561924391109) (lf 9372081013107238862932) (lf 116561924391109) (lf 116561924391109)) (node (lf 761937) (lf 882782497342308364) (lf 761937) (lf 761937)) (node (lf 140204578693311) (lf 7453367401470543560740) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1044936280432255140) (lf 9298059819944828796958) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 130305886871693) (lf 111061479538726) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 10334978062) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211559) (lf 129749620408358) (lf 3211559) (lf 3211559))) (node (node (lf 7718002739) (lf 9371927866530652176424) (lf 7718002739) (lf 7718002739)) (node (lf 133055538446547) (lf 76970511663112) (lf 133055538446547) (lf 133055538446547)) (node (lf 7718199347) (lf 1098993765584617486) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 1099005860212703274) (lf 3359067) (lf 3359067)))) (node (node (node (lf 82209907429036952849055752) (lf 9150359758868735950864) (lf 9224471022924181962820) (lf 82209907429036952849055752)) (node (lf 4228341791) (lf 9372080996614564446262) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 1062960569982205960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827377979451) (lf 7748542322750639390746) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 7896107269240841109532) (lf 137455463252086) (lf 52231030431771)) (node (lf 57729259986953) (lf 10805100552) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 9395650572) (lf 2105553) (lf 2105553)) (node (lf 3252619) (lf 8560199067492894195748) (lf 3252619) (lf 3252619))) (node (node (lf 59926672416805) (lf 9371927861033094037534) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523106831) (lf 127550328553505) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 4697931790) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 1126015363751493670) (lf 3326259) (lf 3326259))) (node (node (lf 31339772796967) (lf 9150395803058917769260) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 135247849177096) (lf 16443449557) (lf 16443449557)) (node (lf 13724918087124272185396) (lf 1126034055449444366) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3178857) (lf 13153894450) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1302681) (lf 9372026932528314974224) (lf 1099005860212703302) (lf 1302681)) (node (lf 9371806279240076607646) (lf 9372062984415078187066) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 16778215432) (lf 16980353243) (lf 16980353243)) (node (lf 140204578660539) (lf 129752707727386) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319065) (lf 9298140883638609985564) (lf 1319065) (lf 1319065)) (node (lf 1486246157188956235) (lf 8657354766) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16443613413) (lf 1107962482066505740) (lf 16443613413) (lf 16443613413)) (node (lf 3211535) (lf 9003074047650059616292) (lf 3211535) (lf 3211535))) (node (node (lf 1062952877763625100) (lf 7822239234749645635624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965261) (lf 127554154201158) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091565) (lf 137447141097486) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195205) (lf 137447141163050) (lf 3195205) (lf 3195205))) (node (node (lf 12416639157) (lf 9371846803936382615596) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 90163309215752) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 84665751093274) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3277173) (lf 1107996566926999602) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1155085) (lf 3441021) (lf 1126035154961088562) (lf 1155085)) (node (lf 137451705696443) (lf 9150512897748741242926) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 129749620178952) (lf 16711885013) (lf 16711885013)) (node (lf 140204310192311) (lf 1125984577425588250) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 8043492070646436053020) (lf 129755928952906) (lf 32437673631771)) (node (lf 2105521) (lf 9298239989218691383372) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 90169349013516) (lf 14967070879) (lf 14967070879)) (node (lf 139104127525053) (lf 945846087204552740) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 161631833538599) (lf 7379517371482252951582) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551661581) (lf 10335035418) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 9076861010750892507148) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408159) (lf 409638) (lf 3408159) (lf 3408159))) (node (node (lf 11879702697) (lf 9298086847040151207976) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 1157562559026380908) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011328954544) (lf 573454) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3457359) (lf 1062960569982205994) (lf 3457359) (lf 3457359)))) (node (node (node (lf 25840603766799) (lf 6198817656675055681552) (lf 8707809066472044118084) (lf 25840603766799)) (node (lf 12685107373) (lf 7379535399074901999670) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 1044942872669356040) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 107762474844186) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119859250970779) (lf 9297942725255005323292) (lf 134154512400466) (lf 119859250970779)) (node (lf 47834058006599) (lf 9372081014206750490710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827037) (lf 1044912086343565324) (lf 1827037) (lf 1827037)) (node (lf 1153061708849987774) (lf 107763145932836) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1044936280432255140) (lf 9371873817837565493278) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 130306960629957) (lf 17247387690) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 90164651393038) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 945866977925742630) (lf 3326247) (lf 3326247))) (node (node (lf 33538661834789) (lf 9372062974519473537064) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 9395339272) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846348531) (lf 15570108430) (lf 16846348531) (lf 16846348531)) (node (lf 3408225) (lf 1126029657402867754) (lf 3408225) (lf 3408225)))) (node (node (node (lf 114361021759633) (lf 9297978747454954586128) (lf 1062960569982206022) (lf 114361021759633)) (node (lf 8523341879) (lf 8855355991966666555450) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1044950569250865160) (lf 1810525) (lf 1810525)) (node (lf 69827243696219) (lf 9076707896060143026202) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 10551960982613844549646) (lf 7822347314543632957468) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128107668906181) (lf 2105352) (lf 128107668906181) (lf 128107668906181)) (node (lf 23757471850) (lf 7453367388276404027404) (lf 23757471850) (lf 23757471850)) (node (lf 3482023) (lf 9076707901557701165092) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307602444) (lf 6641602578033813061672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322848423588720590862) (lf 2105394) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 129749620146190) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 16375513126) (lf 3522871) (lf 3522871))) (node (node (lf 65425170161703) (lf 7527109346167288709164) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406084) (lf 84665214124040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 738675004639838234) (lf 139104933028053) (lf 139104933028053)) (node (lf 3178861) (lf 115454224416818) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1761433) (lf 7379454317788934766616) (lf 1126029657402867782) (lf 1761433)) (node (lf 401441) (lf 8855365006862502707272) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 909804095508955148) (lf 16980353229) (lf 16980353229)) (node (lf 9372081034554964132026) (lf 134150754304026) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 160531650773029) (lf 9372080982320913285148) (lf 160531650773029) (lf 160531650773029)) (node (lf 129207314800843) (lf 115459526115342) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547813) (lf 8707773006888699510796) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 137449960325156) (lf 3457297) (lf 3457297))) (node (node (lf 25841409253391) (lf 8043618178033072422952) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 141303753916486) (lf 7583965201) (lf 7583965201)) (node (lf 9298240007368016167116) (lf 115454224252942) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342661) (lf 1044942872669356074) (lf 3342661) (lf 3342661))) (node (node (lf 12416622745) (lf 9150666019036560490540) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1044925280483049480) (lf 1777753) (lf 1777753)) (node (lf 69827109511223) (lf 1044919782924927002) (lf 69827109511223) (lf 69827109511223)) (node (lf 3211639) (lf 14093533234) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 42334217805837) (lf 3359103) (lf 1062957271447289924) (lf 42334217805837)) (node (lf 1548349) (lf 9371900848231422787630) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 137447141097480) (lf 16711884953) (lf 16711884953)) (node (lf 9372063017957968232630) (lf 945840589646479386) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738724379) (lf 6715371533333206204444) (lf 134153975529546) (lf 50031738724379)) (node (lf 46734412161093) (lf 9371909873022863589454) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 76970511876108) (lf 17114587343) (lf 17114587343)) (node (lf 9445872510601273245884) (lf 1125990074983727140) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 57727112241189) (lf 9297978755151535980574) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1098966830100152346) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 9076897039547911536652) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522847) (lf 1044942872669356070) (lf 3522847) (lf 3522847))) (node (node (lf 16174686377) (lf 9298113868637915480104) (lf 16174686377) (lf 16174686377)) (node (lf 7718232147) (lf 1108019659557224564) (lf 7718232147) (lf 7718232147)) (node (lf 8255348851) (lf 1044946171204288526) (lf 8255348851) (lf 8255348851)) (node (lf 3391829) (lf 1044950569250865194) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1215997190170869775) (lf 7600815242275805528080) (lf 8707908145663846449220) (lf 1215997190170869775)) (node (lf 12685058205) (lf 7822347328837284118582) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 111055641034760) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302812360920) (lf 909811792090808346) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164998020239958042) (lf 7822239228152575868956) (lf 9003074085033454960744) (lf 10478164998020239958042)) (node (lf 179226167328839) (lf 9298276037806919712880) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1107962482066276364) (lf 1826977) (lf 1826977)) (node (lf 1056889) (lf 945846087204782116) (lf 1056889) (lf 1056889))) (node (node (lf 1342130966965354539) (lf 9298113863140357341214) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8707854109071898132676) (lf 141303082745898) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 1062939679260966926) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 1098989367538040870) (lf 3195179) (lf 3195179))) (node (node (lf 64325524299813) (lf 6862999537914772619308) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307530437) (lf 107756703039496) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306159669) (lf 15838576654) (lf 66528306159669) (lf 66528306159669)) (node (lf 3514795) (lf 1108019656671526954) (lf 3514795) (lf 3514795)))) (node (node (node (lf 12147990681) (lf 8855337954478412857360) (lf 1126010965704917062) (lf 12147990681)) (node (lf 12819325111) (lf 9298122885732774887482) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1126015363751493640) (lf 6241820749) (lf 6241820749)) (node (lf 114248065300118170422165562) (lf 9002956948562189631514) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 999903581619609754) (lf 7896161312436369653788) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127557845983428) (lf 909804095509110796) (lf 127557845983428) (lf 127557845983428)) (node (lf 1925351) (lf 9002893890470824935436) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 115459727441956) (lf 3211529) (lf 3211529))) (node (node (lf 103915460010125) (lf 7600842277067709333544) (lf 103915460010125) (lf 103915460010125)) (node (lf 14899871951) (lf 141300398080068) (lf 14899871951) (lf 14899871951)) (node (lf 13429788193594314407980) (lf 3355787278) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375425) (lf 4698030122) (lf 3375425) (lf 3375425))) (node (node (lf 3825655849) (lf 9297996777246626889772) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 909811792090447880) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 7748371185964799000602) (lf 139104664461525) (lf 139104664461525)) (node (lf 3408241) (lf 134148203790386) (lf 3408241) (lf 3408241)))) (node (node (node (lf 14429905055) (lf 7527046284777389129752) (lf 1126034055449444422) (lf 14429905055)) (node (lf 1564857) (lf 8043744296414825070664) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 9395355660) (lf 6376087631) (lf 6376087631)) (node (lf 68727732084845) (lf 9224470999834437779482) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99517413531813) (lf 7822176178857304195102) (lf 99517413531813) (lf 99517413531813)) (node (lf 128657491853515) (lf 2105358) (lf 128657491853515) (lf 128657491853515)) (node (lf 16510681319) (lf 9224281840953506480140) (lf 16510681319) (lf 16510681319)) (node (lf 3408153) (lf 4697964582) (lf 3408153) (lf 3408153))) (node (node (lf 12752126127) (lf 7600959370658021179432) (lf 12752126127) (lf 12752126127)) (node (lf 14027448465) (lf 1062964968028782625) (lf 14027448465) (lf 14027448465)) (node (lf 9298226494919463764140) (lf 134148203626510) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293511) (lf 1107993268392067114) (lf 3293511) (lf 3293511))) (node (node (lf 16711622809) (lf 9297978763947629002798) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 3355754504) (lf 5973401625) (lf 5973401625)) (node (lf 13798732086666477846614) (lf 1107970178647638042) (lf 13798732086666477846614) (lf 13798732086666477846614)) (node (lf 3375481) (lf 1062977062656868402) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1207006484530167821) (lf 3473791) (lf 7748542345840383574084) (lf 1207006484530167821)) (node (lf 8389107771) (lf 9298239972726016966702) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 115454224252936) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 1098962979258777626) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 8043537106642709839900) (lf 9224480033421971603530) (lf 6107389979)) (node (lf 178126521466949) (lf 9372081009808703979598) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 9395552268) (lf 778329) (lf 778329)) (node (lf 14093889002893577273406) (lf 1044925280483164196) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 89464347826477860678565896) (lf 7600959365160463040542) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130305886871749) (lf 90168610930724) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 84665214124046) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260709) (lf 1126007667169984550) (lf 3260709) (lf 3260709))) (node (node (lf 3959857203) (lf 9298122875837170237480) (lf 3959857203) (lf 3959857203)) (node (lf 133605361361107) (lf 76966753566728) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 1126010965704917006) (lf 7986896979) (lf 7986896979)) (node (lf 3539285) (lf 1108000964973576234) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1187857) (lf 7379472327789397770256) (lf 9224434994127162933316) (lf 1187857)) (node (lf 16980091037) (lf 9298113876334496874550) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 134148203790344) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 10335338522) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 9371765730346996776988) (lf 137454792163436) (lf 14832345229)) (node (lf 57729259987013) (lf 2214707208) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 909804095509250060) (lf 1810593) (lf 1810593)) (node (lf 2105593) (lf 1098968476817080356) (lf 2105593) (lf 2105593))) (node (node (lf 24741897609229) (lf 9371909846634584522782) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 141303753916458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 137454793089226) (lf 1125990074983677966) (lf 137454793089226) (lf 137454793089226)) (node (lf 3391789) (lf 1062964968028782630) (lf 3391789) (lf 3391789))) (node (node (lf 12685058213) (lf 7822230229749414133804) (lf 12685058213) (lf 12685058213)) (node (lf 134704470319301) (lf 127550328258568) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 16375513102) (lf 66528305913909) (lf 66528305913909)) (node (lf 3228003) (lf 909834881834975282) (lf 3228003) (lf 3228003)))) (node (node (node (lf 14228357272) (lf 8855391997673941401616) (lf 1098993765584617542) (lf 14228357272)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 15838576648) (lf 6241755165) (lf 6241755165)) (node (lf 140204713140443) (lf 127553684439066) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270361) (lf 9298122869240100470812) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 1098955282677243916) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906709733) (lf 1044912086343794700) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149))) (node (node (lf 846773498580074636) (lf 9150368779262130241576) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 1157554859760517188) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873069) (lf 127550328487950) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506497) (lf 129749620244522) (lf 3506497) (lf 3506497))) (node (node (lf 3825639449) (lf 8043681230626878980140) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822150) (lf 10334978056) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9298276040563618513076) (lf 9002749782979330211866) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3506545) (lf 1044946171204288562) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1261056276323049480) (lf 9298239960631389061144) (lf 115462277578826) (lf 1261056276323049480)) (node (lf 1548473) (lf 9150666034429723279432) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 693631310979350540) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792889672658419804) (lf 90164651409444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 98967590600869) (lf 9297915704756752678942) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928820162635) (lf 882794047985975322) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 9002956940865608237068) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522841) (lf 129749620178982) (lf 3522841) (lf 3522841))) (node (node (lf 3288719401) (lf 9298059825442386935848) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 17248698450) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695729) (lf 1044942872669356046) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162443) (lf 127550328717354) (lf 3162443) (lf 3162443))) (node (node (lf 32439015923739) (lf 9297996778346138517550) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 115454224154632) (lf 8120901705) (lf 8120901705)) (node (lf 136905775538391) (lf 84667093303322) (lf 136905775538391) (lf 136905775538391)) (node (lf 3506553) (lf 15838576690) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 40134926082057) (lf 3375485) (lf 16778215474) (lf 40134926082057)) (node (lf 138001394393243) (lf 9298059828740921819182) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 111055640805384) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440055) (lf 10335109146) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1777817) (lf 7600770212876601507868) (lf 9003056054142271029322) (lf 1777817)) (node (lf 1515681) (lf 8855392030659290234956) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 738667309400621068) (lf 14967070935) (lf 14967070935)) (node (lf 139105067245757) (lf 90163309264932) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1324087980348211239) (lf 8043564129339985739806) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 51132458688525) (lf 945840592800858138) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803303) (lf 9003056020057410568204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 111055640870950) (lf 3490077) (lf 3490077))) (node (node (lf 7583703081) (lf 7896134297435675148328) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 1099005863232700520) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057856721) (lf 115454224416782) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457357) (lf 137447141326890) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112161729937549) (lf 7895909104260166680592) (lf 9076707919149887209540) (lf 112161729937549)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 137447141163016) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950812216) (lf 7748515301152875118618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119857371906203) (lf 7600842270470639566876) (lf 129756465823826) (lf 119857371906203)) (node (lf 125358017413317) (lf 9298140915524447191126) (lf 125358017413317) (lf 125358017413317)) (node (lf 1056857) (lf 76970511908876) (lf 1056857) (lf 1056857)) (node (lf 1153061709118619870) (lf 7748515306650433257508) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 127555161366692) (lf 8043699237328807100446) (lf 127555161366692) (lf 127555161366692)) (node (lf 130306155323589) (lf 1318950) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 1125984577425457166) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227943) (lf 573478) (lf 3227943) (lf 3227943))) (node (node (lf 11289920815357227335731) (lf 9298239969427482083368) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1744981) (lf 909804095508938760) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1108000964973576206) (lf 16577896691) (lf 16577896691)) (node (lf 3539291) (lf 1126027458379579434) (lf 3539291) (lf 3539291)))) (node (node (node (lf 96767761850508) (lf 7379481334988652527632) (lf 9224480030123436720196) (lf 96767761850508)) (node (lf 8523341883) (lf 8043681238323460374586) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 13556596744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732068443) (lf 8560199061995336056858) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 10551960966121102983182) (lf 9150485866255372320796) (lf 9224480056511715786868) (lf 10551960966121102983182)) (node (lf 57729259970569) (lf 111061479538696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 1098955282677383180) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 8707773020082839044132) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723173) (lf 9298239963929923944478) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232104534087) (lf 127552006717490) (lf 52232104534087) (lf 52232104534087)) (node (lf 68726792478765) (lf 111055640772622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473717) (lf 1126027458379579430) (lf 3473717) (lf 3473717))) (node (node (lf 65424767508519) (lf 9371756731943835041836) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804037) (lf 137447140868104) (lf 14832804037) (lf 14832804037)) (node (lf 13724936101522781667380) (lf 1126035154961088526) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3211625) (lf 1098986069003108402) (lf 3211625) (lf 3211625)))) (node (node (node (lf 12282224793) (lf 9372080975723843518480) (lf 1108013059601662022) (lf 12282224793)) (node (lf 516129) (lf 8855355999663247949896) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 1126034055449444360) (lf 14832853149) (lf 14832853149)) (node (lf 9372081034555501134042) (lf 9003074042152501477402) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319057) (lf 9371927859933582409756) (lf 1319057) (lf 1319057)) (node (lf 1486246157188972619) (lf 2818842638) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15906676933) (lf 1125976880844423180) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 9224434976534976888868) (lf 3244303) (lf 3244303))) (node (node (lf 8707709976289488437388) (lf 8855256902879259574312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 141303082745926) (lf 5436448785) (lf 5436448785)) (node (lf 132507057627309) (lf 107756703334414) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227973) (lf 107756837699626) (lf 3227973) (lf 3227973))) (node (node (lf 12416639145) (lf 9150503889449974857772) (lf 12416639145) (lf 12416639145)) (node (lf 16577650899) (lf 882795691481792520) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 882790193923670042) (lf 2023543) (lf 2023543)) (node (lf 3309941) (lf 1126010965704917042) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 24740957921293) (lf 3473789) (lf 909834881834991684) (lf 24740957921293)) (node (lf 1126004373065261210) (lf 9298086850338686091310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 344072) (lf 14564368537) (lf 14564368537)) (node (lf 135805189939383) (lf 882790193923768346) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 50029859676187) (lf 8855148809891132719132) (lf 9003074068540780544074) (lf 50029859676187)) (node (lf 2105505) (lf 9298276018015710412876) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 76968632827916) (lf 14967038159) (lf 14967038159)) (node (lf 9445872513900345131228) (lf 1044925280483098660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1384489) (lf 7600878300367170224158) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 10805788698) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 9224434963340837355532) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440927) (lf 107756837699622) (lf 3440927) (lf 3440927))) (node (node (lf 11879686313) (lf 9371873823335123632168) (lf 11879686313) (lf 11879686313)) (node (lf 7718215763) (lf 17248977012) (lf 7718215763) (lf 7718215763)) (node (lf 9445818463007429755056) (lf 134148203790350) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3277139) (lf 13556596778) (lf 3277139) (lf 3277139)))) (node (node (node (lf 43432789811215) (lf 7379409277394614468624) (lf 115461874925636) (lf 43432789811215)) (node (lf 12685107357) (lf 8043618185729653817398) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 1062957271447273480) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905775554777) (lf 9002893898167406329882) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 137453047332946) (lf 1286173)) (node (lf 1468220762757857351) (lf 9298239996915272777818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 1062926485121482764) (lf 1827033) (lf 1827033)) (node (lf 2105473) (lf 9002893903664964468772) (lf 2105473) (lf 2105473))) (node (node (lf 32438747504683) (lf 7896161313535881281566) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 141300398063658) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 909817289648668686) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 1044946171204288550) (lf 3424553) (lf 3424553))) (node (node (lf 64325524299827) (lf 9372080988917983051816) (lf 64325524299827) (lf 64325524299827)) (node (lf 12544200349672429731908) (lf 2550251528) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577880275) (lf 1099005860212703246) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 16375513130) (lf 3440993) (lf 3440993)))) (node (node (node (lf 417819) (lf 8043618164838932889616) (lf 13556596806) (lf 417819)) (node (lf 4228243487) (lf 9298077849736501100602) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1062964968028782600) (lf 6241869909) (lf 6241869909)) (node (lf 69827243499579) (lf 8560235090792355086362) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12819095707) (lf 7896134290838605381660) (lf 12819095707) (lf 12819095707)) (node (lf 1044953874766045380) (lf 134151224066056) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1892581) (lf 7748515293456293724172) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 9224281854147646013476) (lf 3514795) (lf 3514795))) (node (node (lf 97318390243469) (lf 7379472340983537303592) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059751022794) (lf 141303753916466) (lf 122059751022794) (lf 122059751022794)) (node (lf 62129722466349) (lf 311310) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359035) (lf 16778215462) (lf 3359035) (lf 3359035))) (node (node (lf 11437512784544570728486) (lf 7600896322462261133356) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1761367) (lf 84665750994952) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 7231862351899992031258) (lf 139104933028021) (lf 139104933028021)) (node (lf 3244397) (lf 127550328717362) (lf 3244397) (lf 3244397)))) (node (node (node (lf 14429905049) (lf 8855193843688383250456) (lf 16509747270) (lf 14429905049)) (node (lf 1056817) (lf 9150512912042392404040) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 945832893064790028) (lf 14832738461) (lf 14832738461)) (node (lf 9298289549712696230074) (lf 135250265948186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 160532187643941) (lf 6420223629252828135454) (lf 160532187643941) (lf 160532187643941)) (node (lf 1053962173398221003) (lf 127554154201102) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15369543845) (lf 111060070252556) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 9076897052742051069988) (lf 3490065) (lf 3490065))) (node (node (lf 12752126127) (lf 9297996775047603634216) (lf 12752126127) (lf 12752126127)) (node (lf 14027448525) (lf 1044946175029739594) (lf 14027448525) (lf 14027448525)) (node (lf 9298240007368016167084) (lf 127550328553486) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162439) (lf 1062957271447273514) (lf 3162439) (lf 3162439))) (node (node (lf 16711622837) (lf 9298276000423524368428) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 1062939679260966920) (lf 5973401685) (lf 5973401685)) (node (lf 66528440148023) (lf 1062934181702844442) (lf 66528440148023) (lf 66528440148023)) (node (lf 3252619) (lf 1098993765584617522) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1206988891270283277) (lf 3383707) (lf 1098986069003124804) (lf 1206988891270283277)) (node (lf 4094124085) (lf 9298122879135705120814) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 107756703334408) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1044919782925025306) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959676955) (lf 7600815248872875294748) (lf 135253487173706) (lf 3959676955)) (node (lf 1459212463857270853) (lf 9150666037728258162766) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 909804095509151756) (lf 14966972575) (lf 14966972575)) (node (lf 2089087) (lf 882795691481907236) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 8043618172535514284062) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 1107974029354909722) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 9224470992137856385036) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 1062957271447273510) (lf 3178789) (lf 3178789))) (node (node (lf 16174686353) (lf 9371900844932887904296) (lf 16174686353) (lf 16174686353)) (node (lf 7718264915) (lf 1126034058066739316) (lf 7718264915) (lf 7718264915)) (node (lf 7852679251) (lf 1062960569982205966) (lf 7852679251) (lf 7852679251)) (node (lf 3424597) (lf 1062964968028782634) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1216014782356914191) (lf 8855193839290336739344) (lf 127556503011396) (lf 1216014782356914191)) (node (lf 16980091061) (lf 9298086854736732602422) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 115454224416776) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445854497302812229816) (lf 945840589646643226) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 7896026204447548293148) (lf 9224435013918372233320) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 9372081028500401651824) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 1125976880844193804) (lf 1810649) (lf 1810649)) (node (lf 1056881) (lf 1044925280483328036) (lf 1056881) (lf 1056881))) (node (node (lf 1342130966965370923) (lf 8043744273325080887326) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8117504253868195217548) (lf 344097) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 11006148622) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 1107996566926999590) (lf 3244331) (lf 3244331))) (node (node (lf 11363716799950966136882) (lf 7379508371979579588652) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564368595) (lf 4697735176) (lf 14564368595) (lf 14564368595)) (node (lf 64329148440629) (lf 1099008059235991566) (lf 64329148440629) (lf 64329148440629)) (node (lf 3539297) (lf 1126034055449444394) (lf 3539297) (lf 3539297)))) (node (node (node (lf 14295474329) (lf 9150485859658302554128) (lf 1044950569250865222) (lf 14295474329)) (node (lf 12819325103) (lf 9371909862027747311674) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1062977062656868360) (lf 8389369941) (lf 8389369941)) (node (lf 114248139087094465260372026) (lf 9076743924857162055706) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1318945) (lf 8855392004271011168284) (lf 1318945) (lf 1318945)) (node (lf 127557846040777) (lf 909804099200434188) (lf 127557846040777) (lf 127557846040777)) (node (lf 1990887) (lf 9224254819355742208012) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 9002956954059747770404) (lf 3293449) (lf 3293449))) (node (node (lf 130304812884133) (lf 7822203205952626606120) (lf 130304812884133) (lf 130304812884133)) (node (lf 14899863754) (lf 945863684692525124) (lf 14899863754) (lf 14899863754)) (node (lf 13429734148749316948012) (lf 4697964558) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3408193) (lf 111055640870954) (lf 3408193) (lf 3408193))) (node (node (lf 3825655833) (lf 9371783753541599313964) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907527) (lf 945840589646282760) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664330421) (lf 8560027925209495666714) (lf 139104664330421) (lf 139104664330421)) (node (lf 3441009) (lf 135247849635890) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1761463) (lf 8043618169236979400728) (lf 1126035154961088582) (lf 1761463)) (node (lf 1564849) (lf 9150548940839411433544) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 1107962482066046988) (lf 8523604059) (lf 8523604059)) (node (lf 68727731888189) (lf 9224480007033692536858) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 125905692598437) (lf 7895963155152276619294) (lf 125905692598437) (lf 125905692598437)) (node (lf 128657491869899) (lf 134151224066062) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908841) (lf 8560235083095773691916) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 111055640805414) (lf 3424537) (lf 3424537))) (node (node (lf 12752126127) (lf 7896107275837910876200) (lf 12752126127) (lf 12752126127)) (node (lf 14027432137) (lf 1062964969438281810) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007367613317292) (lf 137447141163022) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342663) (lf 1126007667169984554) (lf 3342663) (lf 3342663))) (node (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 107756703236104) (lf 5973385289) (lf 5973385289)) (node (lf 13798705064518622036022) (lf 1125984577425555482) (lf 13798705064518622036022) (lf 13798705064518622036022)) (node (lf 3408249) (lf 15570108466) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 112711552868493) (lf 3506559) (lf 8560199085085080240196) (lf 112711552868493)) (node (lf 4094074925) (lf 9372026949020989390894) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 127550328553480) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528440393833) (lf 1107970178647736346) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120407194837147) (lf 9297915703657241051164) (lf 8707908153360427843666) (lf 120407194837147)) (node (lf 117111747322053) (lf 9298122900026426048596) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056863) (lf 1098955282677284876) (lf 1056863) (lf 1056863)) (node (lf 14093889002893308837950) (lf 1062939679261081636) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 128104984289445) (lf 7896107270340352737310) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713566560397) (lf 141298250432548) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 882790193923571726) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309861) (lf 111055641034790) (lf 3309861) (lf 3309861))) (node (node (lf 7717953587) (lf 9371909852132142661672) (lf 7717953587) (lf 7717953587)) (node (lf 119861130461395) (lf 693631310173929480) (lf 119861130461395) (lf 119861130461395)) (node (lf 7986896947) (lf 1044950569250865166) (lf 7986896947) (lf 7986896947)) (node (lf 3359063) (lf 1126015363751493674) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9346855575561) (lf 7895981161854204739600) (lf 134153572876356) (lf 9346855575561)) (node (lf 1564735) (lf 9371900852629469298742) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 135247849635848) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827377979507) (lf 1098962979258941466) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 8117414157133615939724) (lf 8043618171436002656284) (lf 9224471044914414518380) (lf 8117414157133615939724)) (node (lf 40136939708425) (lf 10804641800) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 945832893065084940) (lf 1777873) (lf 1777873)) (node (lf 2105585) (lf 1107975676206039076) (lf 2105585) (lf 2105585))) (node (node (lf 59926403964965) (lf 8855419026968287068190) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 141304022384682) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 2818883598) (lf 1941613) (lf 1941613)) (node (lf 3506477) (lf 14093533222) (lf 3506477) (lf 3506477))) (node (node (lf 16443154597) (lf 7896017206044386557996) (lf 16443154597) (lf 16443154597)) (node (lf 14295916741) (lf 129749619949576) (lf 14295916741) (lf 14295916741)) (node (lf 68727329169461) (lf 16509747214) (lf 68727329169461) (lf 68727329169461)) (node (lf 3260771) (lf 945863679390810162) (lf 3260771) (lf 3260771)))) (node (node (node (lf 116560313417880) (lf 9298113855443775946768) (lf 1108000964973576262) (lf 116560313417880)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1099008059235991560) (lf 8389369885) (lf 8389369885)) (node (lf 139105067229403) (lf 9003056027753991962650) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 270353) (lf 9371909845535072895004) (lf 270353) (lf 270353)) (node (lf 58829174317131) (lf 88521021014030) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443580645) (lf 1062926485121712140) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301))) (node (node (lf 1062952877965025444) (lf 9297942731852075089960) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965263) (lf 17248583748) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639757) (lf 129749620178958) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 409642) (lf 3522881) (lf 3522881))) (node (node (lf 3825541145) (lf 8855337969871575646252) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 1098962979258581000) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040563618382004) (lf 9076536759274302636058) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3539313) (lf 1062960569982206002) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1261056277933719577) (lf 6346391615862070296604) (lf 9002956974950468698186) (lf 1261056277933719577)) (node (lf 1548465) (lf 9298239987019668127816) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 693631311784656908) (lf 6376054815) (lf 6376054815)) (node (lf 114852675792889672658288700) (lf 909817289648685092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125355869667493) (lf 6641602572536254922782) (lf 125355869667493) (lf 125355869667493)) (node (lf 51132458688581) (lf 88521021374490) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500509225) (lf 9076743917160580661260) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 344102) (lf 3375389) (lf 3375389))) (node (node (lf 7583703087) (lf 9371846801737359360040) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 1098993765584617505) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132188991568) (lf 13153894414) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3195211) (lf 129749620408362) (lf 3195211) (lf 3195211))) (node (node (lf 67623924949035) (lf 9371783754641110941742) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 311304) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672231) (lf 909811792090578970) (lf 140204444672231) (lf 140204444672231)) (node (lf 3187075) (lf 1099008059235991602) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p28261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13222c1c6b70b05478e0bf85808baf175c2358690a3c31aec0f785cf0c6d477e11486808de71c2c37951dd89ba126413186ad0d5616b42799152a3b7139c15351d9880a123c1b884c886270a541b18312a38f12ac8e380cc8f4f036c10d809501691c5606484230f4e1c528ebc3f500fd02e606f801108ba02e28eac5ab07820e8a8d7c1e308021bb625586ed00fd219e0b591448e5b1cb4085428f8dea0a6a0bac28d04f61ae435d84c5051e013443384b306aa05d48d751cd863e0092378c6f10ef71d843bd51bd88b246f28d7c6bb0d722a748d78a20a2f31f74377c7b50ddd020606e8080a287169c26f8b5189e6136a540c4d90bb9239e22f8a8111ce1a0a58cc4eb22f12bee1d385da8c5703740f1840100fe47343154a5f88be08a434180b511cf2044383c7b50e0d230e52f88e71186026c4494a5fa3aa246c0478a5e95f32be457d820104062cb257dcb3f03fa2d42368c6d10e292be657c8b1903fe2bea532c4fb03c2450c2c2497190ca1af435c8a6509f625c28eac095011a25128e9c1bf02b9474606d80830bca02d23b1c7630539473e27782a8a37b03748de46198d7a1ae430c51798d7a1aec1de85ab0bb545d613880810eb21bde3fd86f695371d641384a1fa2f209c2432c865098a0a3c146804c90cb13148ba86b90d7e219454d9133143e46be0188af48d97037436546cf81ba1ff436791ae8f371b3c3cd474d8da21d323a4c8170e9147363fe86fb8f6a1bea8e5c17f0b0947265b582bd170946ce1628acc950308a405c497f8d7e1ae44bf84f9236525fe35f86b912fe2a028e3c70b0f55471626291748ddb1bdc3fd87ae8d9b1b3437647a78da21e9a8e1c7d30e17205c38551c185a214728dfc4e7055546f604185e501711fb640087eca377149c8dcc6bd0d7606fc8dbc4ed0bb92e2e5b38b7907aa2e2a8dad18f053546ce27f89a8a36313b4080497f89f625fa8d1c3cb234546be37d807ea35b469c14c51ab80a62de28d4c29d234f463c07751a58da21bc289ad0e10999437e26681f721bd434627691348fb3133486882e28e030a6437ad18f01d91796380880b0de915de36687d88ae715dc26885728a4f0a34141815e8a4b149c26785248bbf179426985de8e631b4439851a389d60aaa365c0450dd61b2c37b8080a3430acc8cfc29b233b43a43b7519b83120db42c24809901620228ccd0d50269465e8ca829c8d831b0438b80f0a32b1db48c9c72101e143f62d590fca3231cec085518f8e3e1dae3d4876aa31b0a34144812aa3171b4437e51898796176a8c3c299230b13343b191838ffe1ee28c0c0090e461b4e3ff86d2a23f1aec35c8667087a440a396c72d223e0aca8bfc6b9092a13228bec5170c7545ee229847322ed45e63fc8758a2ef254405c517589660d528b9c4e105551cfe39f84aaa2e31ac4227864f22db12ac8b6869aa2df12ac8a4916d902a1eaa48ec91d088545ae271810094030dc4244916914021324174840b0555163e35f858ea2d3118423182aa8eaf1d5c13850d3899a434c0994a0186e20d4248ec39f074216c42234905923a00c40178904923b24740168a00a2cf03d409646198b4e184a30ac61509ae18624b5c6d10f6d1fe636587f892a312ac380880b0f591ece4b5825112a11e26227878881674544059473d90161cf23c4c4730f111e56071846f004202fa3c4c3ef070e12ac1d7873f8f5a116e4058794844f1b3c3d984aa829b089c22d8551029a0c4c39f87b50f11205640b8814a2cb08047a9516389c20aa28b0c5370ae9457e28d863aa2bb14dc2b8515b8b5a136a8acc2330381455e26e84daa2ab13a42778334a2a714dc26d51518e0e09c4367875ca1eb43d409a46e58dca20043bf510d899a4434084514f8dce1dca8a6c03b22971c9c373c7ef0dcd1d3e40b874e8d3f1ac4240869ea2931ac434f514790161c028a2c6b70b06450e13887d90fb61d6a8a0c3bf074544fe3f78802a27b12ac3d288170f551e7e40b879ea2771f4c3c5c8170f1544e639987cd8ffe1f3289bd0f505c944d60df8102a2670a3413d8170a1cb16bc8725119a2320ac23bac7a90ee9437e3de86c58d8a437a898c16d026d44be27f82b2a25b0424895c0ef0e77441439146c98d921cea894c73b05321b243b651278a6a0b9c87a8136a24b43c415851238d921cb2890c72d056a447e3648776a23b200437251178692445a88dc6bf0d7a147428f82b7021e0ac408491198eea1ea439551178a5a43e687c84cc8f031fbc3c047218d921c82885c6bf0d76442a88ac31f0555444e0789111a20a1cca3c8c7a90f211e3e3e8878e820f041c887c4cd221b1c9440087baa2170c742b65109822a03ba872c6bd0d724392883c30921fd44163ff8716a2072c4c0278b4c8db71ffc36d5101877e018a87fc52d0d8f1b1c17250d1a1a21e0287ec6bd0d760f042ed47418fa21d0287dc4f3172143e63e090f78f060b9a87ac7390f071ea43c146c78f06133436387c0a1e70ad4878c7710efd43be18090ed85ca0a74875c77d21d31ffc3b150e79722072c5a650e587ce1842361c7350d861c9408450e386020a72870c7bb0ee320043b850df8e6e04d286ec4cd21a604da86dc7ef0e6d436636290d78f7a133286ac4cd21a71cdc868c7ef0f79433e08690cd8e6a432e4008724a1930da40c384fd0b05049614682890249) (ReplayFast.packedGroup 6 0x46be19782aaa33700fc00d517d827e45da8bdc2bf05653a660298e98a2ef0464076517186020a741c382e4a2bf043c076511b82fe2a6a888c6e10e71442e88880eca1e3089c40f50c989de0aaa5a3c143061215625a2c349056643c41714b1d85c60adc58dc2f9054d299605d80aa94bf0c24171496b80a63c32473c3490569205e05d806290171604400c5770f5917561ff85d48e2b036438a47ff830e29923fdc0db22ed02ce06d80b28fdf036c8bd47e5848e45c23f0c0dd235d1f6e06d88e68fa30fec8de47cf8d7247723e3c0db14bd1f16107911a81070fec04147c18d6e478a315c6b50c551ef606e91d68627115418947b58d66477a3d4c6b723951de635e917c8ec31af48af46298d6a18a2312c6b50c4902de06d80b6816b036c05a469b8d621a6a34ec6b10d391a6635886988c4f1ad4313404581be0112020c0df008115fe35b857e8b0b1adc2c2407d81ba01f203fc0dd00fd19fe359867e8d071acc341467d8d6619f2340c6b30d01160635b85808e131d8438447538f6a1de2389c7b50e251d163a987448dc71d4c37146d98ea61b62370c7a90dc11b5e3d486d68f1b1f6c3c647878fb61e1a3d0c7fb0f411e5e3fd87968e971fec3a5475190161d423d2c8170f491eee3e887e48f731fbc3e746df8fde1b7a3dbc8010f8d1b5640086d48f631ffc3f047af8ffe1f12266c7c1099912ae3db84aa8f5b1ec425547ab8f5e12aa3d3c7ad09551d763d584aa84e31d74138475b8eb609c2063c0d9018d032606c80c881970364065404381be010a066c0d901991e561b491ec8ebf1ae48f445d78d76175a3acc0e723d51cde22987a68e5f1adc8cd404981ce0122023c0e7008d0136073804c8097039c02540bf81c602fa2c6c6bf0b19162e35f858a8e4b14d417247178d6e4322356c53922151a5635d86948c771af431d46ab8d721ab231cc6bd0c7118de35e86368c6b1af431a40d581c20352354c6b90d551a9e35c86a88d271ae435346918d761a4a347c6bb0d21186635d868e85ab039c16a4357841e186210bc2390f29073608d82710eb2071e3fd872e828319cc337413b84e212ac4b5875e820f041c7fe813b1fd23a6c08a813f229904ee10b813b027e434a09dcb1b163a13343de87ef0e6e04cc09b813b028247dc0e681c706ad085e750813f099a1eec3de87b910021fbc3ff87250e6e1c5c09a82170eab04140764217827e05ac0b490b302162d145a3811101e2085c1abc051025f09c4102874f0ea9041e0e5920d241e014c84f8357020e04bc0ce8a7a820f0454083521184e21d843af520f80a63b4a906c1cb241a13343dd88010e4a014c086816d1a61483609f84cd0f7a1ee43f787ff0e6e1c5c09a819d01e142ce08a810a9fe314c4299852b1f190d5e26687bb0f7a20043f787250e6e042c89881151a610d4e1a98357201a169485943578b42168c7f843538b3a167c2cd8ff282f30d5c258835282e705cc13b8178a4170c0414c50e7a1ce2ca28fdc2b1233f1dc438c514d94ea03b288fc7b9099943ee20b90f8a1cb46741594b9ba1e20b9a5a1c5a10b462d0a3b1c76f0ffe1d8a589c2bd15f3467c1584ab5a33a0a6254bc6750aa529be10790e493ff0af44fdc3a9053527de15e829693e3453408646e98f521ba2107c9f1041e13dc8c68a6f041e27c655a84d709aa447a107caf5240a12cc2628355051a09ec0b78ab509aa1aec35c8289050608341079207140a284450789f7170a191427989f11735083e141827b041a2bd4902828d02de1af435c8af913f627fc5c2820f0bda43ea107caf5240a2ca4086872510021cd45c98b3b050609ec1078b13240a0a3413d816f0d761ae44fe89ff0c8204dc59d4a6f851a09ec57a816f240a256c27b91fa94db187c2fb47a38f1a1f6c3d1498b8d7e262c53784ff09f629b2537c6bf0d7a2a5c27e8a6ea413045c08549f183a627c2903c43b05ed27c64f886bd0d7228442f68a0ca4071aec35c84390ccd1fc63e887f0900b1f444024ab395662e424adc6bd12b5262e35f86bd13152cf69018b3c955f043c8864a05955e2daa4aed0d52261256e4ad8a0512ba13e44a95205965205b459d520396660f545985201856a1dc439a51ff827e04d28fec30121fd460e39288010e3203c2559cb6b07aa2df2557c34916e529ee0788a75899a460c38b49a58d7a1ae44328ab309f6269252bc6bf0d762194557864514b1295635d86b914f629d43218a7894a71aec35c8a5323e6295c3218a54a1b3432c3b24aa7a30a0a72529c6bb0d722a9c52946578cae200e86c880292b71afc35e895a81e704540794ab596fa2a160298b4c94371afc35e86bb156926b63ba82b492ff1af435c886512fe26b427e8a84940b13ec27e8a0492b7286c4ad84ff14051efe3df84cca3f7131426082d6a3f3443c085498b9312262c27c8974935b1af435c897f13592aa6890810c954f2a9c3228aa8a3ef443c08647c38f8613328fac7bb09992ad655a89a709fe29fa5a7c59b0b462d3a8f9c64f0c9605d28f8c2f90d8d47be15e8298a26f44dc09a4b139626080c5c950e1899a4384158477b94d627642a68a668dfb2414428408381b6077c04145d581060b243bd86fc8b97172c2ea84daa3db1adc0c384fd0b0947ae0c8804aa3d3122c35651e789220faa16ac381032e0132169c2d3097e0b528f2c37708c6)) (q (ReplayFast.packedGroup 6 0x268c322896c95631af435d8ab10c8a296a323d1330c8d438615e90e08beb187c2fa52038b62480a8cad195053129b62c98a6ca523130425d839b07994a3e2cb83a9073147062cc911ea31b13a426d510ba21604d2892c8090f4d43de8c2829a95f743dc39c467782fe1f043e987dd0fbe205490882270cee1a7256dc5350fb11ab68c880ec8c8f1ab432384dd16d62ca457a8a81940a2a02566d12505c52a0690287c4931715dc40e46478c8e131425986ad069e2bd45028af5170a2dac26284c1051a0b5c566804d23b60b141988851007e2b6a375c04303c6100437586f70101193617c87d88c8f1ab459d8b5f16e62dac5c282bd13162c8c54082990a6a1aec35c87670ed61e0426687250b22105c3238b930a6e199a323c6470c9a05d2540c6bf0d760be4181857302b22b6a4c5cb5f16d60af459d86ad16e614d435e86bb131647045c7918d15021c7c882876b223e0a6c2c88afa95031afc35e86bb01da03bc09c81a9150215ba8e0d1c10ed61334946c5991699470635f86bb05320a6c17c83a7075215cc2b68b7d027213648e0498b8a6a1afc35d84d109a613945c786df05f215cc09c898b05360e9c1d48b7d23830e841e7866d0e3e13342db80f093171aec35c87670ed6436c26681350b2a07dc3348b928dbf14d435d86b905321d9c3b58781099a1c942ca84170cce2e4a356c6bf0d760a3414186ad2382471436f84e90f1a05742b982f9170a2c8c4c5918d822a2ca24c5cb3b16be2dac5c28b2315b604f44adc2bd0e011e3629c832505e51b7e8e091c50d5a14e416d820f0d7e1aec2b7856d02720be419284db0b22463426084c5059e2cec5af8b6b170a2b6c15e829912b625fc4c587670ed6120412886df099a006c299836100621a741a5878d10394706356820f0d7e1af426284c109ba4702945c13d2299489e91381088d5b139c3564ab5857a2ad2944d19d05612ad655a82b0a50f14e41795285817e08d4030528388c2111a11cc23902c52ebe2d88bae8a03187c28046c58d8a1dca869c16d21a54a060188042a4ff146c2f0527d8286466293dc3bf219149e60e5810aa4ef013c7165275879e49ce1d383a0a4e305b478c526f879e49b621e8b1aa4d701340135235860248d2934c23303160a42933c61f0a092abe09c8aaf01fd49961d485c6a4c7187c2e150d3955e03fc09c90d2a4c30c241808cb8a4bf435c26687810eea050292ec05124b7014c70d52599ca6495e0278feca4ab013c6b6525386920b8a928c2bf17b1493e0298d6ea49b0f54159520b858e482a925c78105c9492608592478396386a922c1b90201490e0a1801a8bf317e43c25241874e0e8a91fc66f0cd2097c3af520d8ce2199c118869483d307a431b41418692050258ec6c50e35050658e82b0820f041c266877502823aec9068d36a47b105c17c8724820f0504083523b860248e686b84cd0f021dac91ac2e51a87105c6a1522d877e458a6a1c3a3176b0e9c14e471588f21c52083c1071da92ebe21e83a28e2f0eec1d141418c7a04fc0a0830121ae133488f87810f721dac88282e50ab2155c14c829d01e203b422782230b7e1c5a0a0c13f0bce48e45d78d4321ae436c3c087b9026605b40a0911f220a2ed26a1d239175e48d478784cd0eea48346a14bafa45a2eba5dad22f176948b686b90db223e44148fa90cb027e04cc0b6922f177a42cc0e58bb2975f447c88284cd0eea48b45d7920d8692445c90682b4a47304fc08390d721b604cc79f923782da368a906c3cf241914862d883a2828304fc2d884e1246e0be417285570282105c2bc84d507460a7c1da83bd0a4214740f98636a46f13841df82aaa46b16c427083bf21ae1e041d184170e4a0be415552338f9a447a918c5b12281483620b8b1aa2e344149174d79877a0e8258dc5b1074925ae86b84cd0f021dac906438d871a0a723aac4cd069226b23a7c0531a5119b63ba82b28cd716a426f84da82d7014c708410792d6041c0b58ead0602133486b878321b60b9420b841d1bb619ac0998137028607dc5328c8c8cd705b469b416b92d604fc8fa84cd21ae447c3f6878321b61ee48828133026a07dc33582e50ab2105c339816b0d2e1d544b584cd0f06435c09f90db026605b43b5810722e235e2335c13f12d6435c86d813302da041c1808d7e820f041c4b545f98d9204ca10ec1e3027505ae33684d90cd5041e0838ebb07aa47d43b882b5069234da083c3850c7a04fc8fa90d70ee21fb486d87b9026604d40b6816b02d248c4083805109ee363415982b5056e0d741a38b1b0aae15642c1821d0fa620543a7869d040a072c2fc4b1b89c22c6a918c13f21ae436c099816d07aa3632917c11301d9041e29f863d020d48b6791917d17f1050609f8140975f352c8be8bae9af30f546bc522b882e0b9a914c2b7074e458a913d0cd026548960b6810c8eab1d542fc5223a26a0aca910c3a70555487e18087d8a43b461490547178e2e19fc40487d4a437014c7815219836203c290bc4e109b5485608b910ca427435c0b690db0265483e15e82b2a41b0a741c682e4828305048f6c41705c947ae0b68132a1e317dc2fa86b1049a43c434e51e9858a0aca0a0c1350ab207dc0a051e3858e2f4a8efc61f0b8943ce1a490f305c54776180841d0d8d46f610391bca3af13bc08151cb86f601328dec2090521) (ReplayFast.packedGroup 6 0x7fc86e42d98b361332150c1ff0b462572092ca5d011a239207cc1250542130407c8513098a13bc16c412581f20a842898124897704fc180870081f317c45b982a1021e17c432384c5097603e427084df09c60cd494c8283051a191c0af86bd0d762e3c5918b5f16760c0409f89e913ce16ec2dc91a881f3191c5c480f909d62d7c07c84ed0d7a1aec2bd85df03521b7c150810f13b22c8c37aca7501dd15ee15080f909da043c1d38b23167604fc37a90e281f32e14150898301f213142f884bb22aa03dc2778647171e2e245af8301134626ac27c857a93571af435d8a8f0a9a279a4d1c6bf0d7a1aec5468a8b0b7628a24c1c9d91646191c4c18b3b027e2e224c1c6df223e44148af82a08dbf191c2968b888a4f1fe43d544fb8ed60a6a150c5f109a61344323820f0d7a1aec35c84c509762dcc5c4852d0dbe2e141508b910c22149c27784ed22aa2d7c5c7830109f619d45c986670cd2105c94881f713062cec2a6913693071afc35e8a8b0b722a1a27dc6bf0d7a1aec546898309f62a3a4c0c0bb0051149e3238b8916462cec09f86df1646149c5c989d9170a191c5c485f116e614b459d90df12de105c5b5911715e9149e35c84d313b2191c5c485f116e614b426886bb0cd207dc59d813f23310a8636f8b850c8e2e2435f86bd051a0a0c4c084ef09d62e3c30f82a10a4e15442a5815f13d9149e4c086470be22dcc36f89d9171214b45c284ef1646447c3d884eb171e187c35e86bb1356498c075852713dd0a8636f8b850be22dcc3238b890a5a27644c090d70f0213ac5c7861f0d7a1aec4d182a113ca2e4c33a8a1b150527963238b890be22dcc29684d309a21aec35c91ed0ccd268e36f8b85130213ac5c7861f09de191c5c486bf0d7a1aec1468283151e268c54549818dbe2e144ec8647171217c45b9852d0d7e1af435d84c509762d7c19a830113ca13b45c7861f151e2604545911f0a9a13f487489e7052e03ec2df8a2a93cb17c45b9864717122d7c18084c509760cd436f89d9170a14b435f86bd0d762c8c278911f220a43a48718299074e286c2ef81a914f603bc2a684ff151527663238b890be22dcc26284bb251a2e3c27584ed16be0cd41808b5f0c8e2e2426284c1051a0a0c16791c902be15ee2bd89d88dbf17c45b986471712134c26886bf0d7a138426f852516be2e3c15b83010dbe2cea4f1c30105321dac29684cc934715340af89e692ff48cc2ac497389fa03b22f8ca850be22df248dc4170ca9231e3b182b490af044c396469988760bd231fc643123517c626891c5240e440a2f4c31f05e50d5e1e083a0855f0d24566402180420d5c5b9929923662dac27b84c509820b5c29682a705f20abc1a48af4855f083c35e86b90fb20b8c2c885930efe2e443b88611079e0aba010c021171d0d5e5b99299004246cc5c784c50976191c19a84c109ee0b3c94e86470d7e1af435d828d0506299c5358a690af616ec27d89d90be2289a010c64700420d5c5a48647163246aa1abcb730c8e008459a8535236613dc26284c1059e43f43238b5d0d7a1aec5bc83570bb60e9c5a485a521ed0d5e32384c1097612cc2d385a907d62e2c5c6844114a900865b991b309ee191c35f86bd0d76131426084bb051a0a0c01083570c7e0cd459782cf0602299c53489d909f6057c4b980f50bba16ac2f4463f8d7a1aec58c85e923110d5e01084f7098a13041ab82cf1632268a2f4c4c1097612cc141827b0b4e16a41f58b3d167e11041068a5286af00845b991b323e6191c26284bb066a2cbc180857a804346cc27b86470d7e1aec26284c1097600841ab8b19066a0b3c2bd854f0aa229fa2bdc6bf0d76299c2a68a6a86af00841ab813f0af6014c8dc8b1e8af746e45904357850609ec2d385a90b56083425d84b3088212cc26083eb06ad008626084bb09660a0c13d80210b4e16a42d583eb088208341abcab314a62e4a010c0210d7a1aec2ed83a716e614b48d984cd0ed60d5c5af8301052d0d5e35e86bb2311008635e86bb0bb613dc26284c100420f2c1674021a3661afc35e86bb00420d5c541863f14fd0d5e10786b90d7a46cc35d85dd12fe17a45b6861116e60d5c31f854b0af629a21abc6470d7e131425d8357066a2d541808a66804346cc35e86bb0bba25fc2f485b316e6008431f86bf0af64a5c533463fa3661af435d85dd0c8e0a3414184fb0c7e278c949897c8c7f1af435d85dd0c8e0a34141854b0af627642f8d29312e515ee35e86bb0bb6191c26284bb07960cd21abcb19098212cc1f5807706ad008629686470d7e1af435d828d050629f44f08a830af615f40b1863f0a9600345348021003e231c42b845f045219fc403880f102a1b3434c804108fa2d122f4c6470d7e1af435d84c5098212ec25985e70be217a453b8a7d15060fac2a58b19066a29a24bfc6470d720a34141897f252627928d9d1b316d548169028af4a53b0c045af529b8dfe1c2c06452998c8e2e2294bc301054e2d7a94ac7b1223d4a4e07a815ea3e70f2c1544b3383962aa2596c1ff026d2ac608a810894370adc35e86bb143613f427c89aa934b164c26649a39666014c59645f98a6a17e239dc11501da1cec08447cba2461f2a4b8c4e509b517e62fc82e292df25bc4b891f3134925be35f86bd0d76268c8f9864314c2298c27d896e93471aec52b8ab109f6))) (q (q (ReplayFast.packedGroup 6 0x12f459a808303be075c0ee896d145e288c48c860314b2230c1b68485038e1a5431b8681024a179c523845f07fe17c20e3c0e510ee038c45f80e1122e035c2d985d30b9e2944092845907f627920b3c091098e0a2c35b811d8b162962041c091168a2cd459e80e510ee038c45f80e7109e038448b820f09860a1c06b8281097a0a2c138875715361bbc37d8b211012071c5238b4312da00040418a51167e1a5431d812509ee145422f87b5023a2964074836d0a9a01144e8800d02cd2d0e0488b45166a2cf41078b42968b038448b80e304a6092c4618603145d2cd60718091117e038448b8281097a08841148a23166a04925a1c0e510ee038c45f80e7109e038448b84c301ae09c43ab86fb10122c845238681167e29441fd807e96431bec1ff8b20967f16cc2e6812508be19fa59ec0e7109e06140c4896d12322962597c4c301c2077c0ee88f91216174c340481389860a1c070882110261a6c2f386370b6617345974b3b896a09e430086aa9653077c5944b358b9e1a520f4c0e1011a039c418821b09860a1c8f0863903d221ac4a184f70b6619fc4078b318aee2952301c4b504f2180c3554b2f8cfe250a590c003010102460488b20965300040c29174964712d413c865b22861aaa590c0e101c6223604b888c92831eac3d083da841f18f425a82790d52083a471c8e3011a2502435c08d08be250a434c0e101c60394435808d10d1149e35a81e30802149c3144919898e0a2c28b858e841f038407188c3097a0a0431e86910c86083c070891701c6022c45f464381c2038c32786450519083e07080e30c86083c48c4b1f8b3e16647774467857a488a05fc0db01be005a04fc09f08ce02fa58ec3f108f612aa58dc40f07992c6618e82f495ff14bc8ff41af899606ba2a3c5470b8d25c62d389708ce316b429b867095eb0bd41b782f695db14dc2d486850cdd2bae231833a95bf0b1c08c91770a062b363db8718958b0dcc2c64ac1874e018a4fec463239e0ddc4fe4abba40e10ec559c4d9074921fe29d920c8c8f0dbc2d886470b622c6c43f83a2951f0a6416f82b0951b0ed48b14a8b876e0f841cf4a878ad6122417a4a8589e6485a540c14901d929f607380e3004929de576843b15bd29be089870094d72bfc15f8ac094d319d42ca897e94cf1c9429a90f494c74a6c05a4a6180fe1bdc54d4a5d827203c252bc2c7057a2b120b2c159020505860b0827f02c929560c4836d0b05294e016824f019906360f3818d0255293e12c80d507ca12341d24a4d88ce11120abc15702a20842525c14f02aa08422ebc2370bad28c634286689457101c31a4a298da60022513c37509120d52512c32502b2009a50dc46d0d21282e6b98a059fc20d247e94a018916199435349fd890e084c2028403239d25be243896e93df0c0c14c49e98cea171a4f2d1250cfd2766163829893af00fc00449d586fa163219ecfcf057e3f0219cc33d09720ce24e6c6d90ed926ae15f829893472294282498388722c6a4b7c4050991240e0c7822d042123968b88722919715bc2b8823708da1a3a460c2bd0a060ac4452c7750f9115d626a84cf0aea15bc1bc858c90ff100c432c48f04251b7600d80090daa1b72411c43905e91f2e8658771056617bc08547c58c1207a23b0c4070c711cf61f385af07411a060f987608297117c40491470e7a1a0405b820302951836248825f0c1a1a9a35fc52f026515ae18e9286802b08ec2b586908027004c00880151079004e452801310451af60cb804a8d77045c28287cb021517962f2807e8d73050c92191110265148621c85208d5f0cc4153464788c611a41d1457d805200940c8804c8a9714dc8ab4021804249a228fc0212379132601091e4852300848ec428980422802109c02109910846010829081f30844139821280432a1401080f90a76480c5be40f9950a03e2141c2f904f70d0417940f981f2191c5be85ab171e2e2459d8b93169a07fc33a828304f603e45be820d0b5e1aec14481d321ce28c2146c1251285083e04788c081f3191c07c8b88835f2c7407841ab8ed61f9a0bac5c723261fa2098c7910fcd03e607c820f09b62e4c141827b041a219432386bf051a2d3459d81ff026219d45c781ab02ea274a0d5c021172604c433a8b8f16762d340ff828304f6083443286b90a9606ac4eb89cd0c860bac4e841ab8c8e46ea0bad1b902bd04c659d8b93169a07fc141827b041a219429587c50c8e1aec14689d502be04c4401865482631aec5c981ff13aa1af453186bf14c205d455d852b0f8a03e4357841708ee21fc527845106ca147c4b7857d0f8603d436485dd144a04c45c781ab035e0944310813a8a3f1aec35f8a6102ea2aec07c820f0d7a2e1428f80f522662ca42ee8a2513fa05a45c781ab035e09448a2487f972614ac3e282f912fd219643f8b4d167607fc43286bb226648144fe486580421afc2a6855110ca293432182eb14ad21fe07c820f09b51f165c98b4f14de2d0a36fd1a7053517c6242825322d916ee4658927011a292a2dcc43d014d15ee43f8903012a2402289c41b0d8d131608b81088967080c09b402196522dcc07c84c509660d4401085b90a2615ec5984513851a09ec0b780f90c8e1afc35d92050f8a282c5078b670a9a144a2dcca0515e915ee5408aea8a2717e42a58a0a804303e40108b848983) (ReplayFast.packedGroup 6 0xbdc57a8864967f013c6924b3d89a60e8a59dc4d307412cd62958916965f0eec05e806296530394071805a9647119430c4b2187ce185a58ec15b02a6084258cc13f1aad1ffe3ff83a7102e3494587c04f1ae52a6e69c83a91a61296652c8d4691c314d46b047ff8ffe238469b49f9879e43ec1d248e191c2353a3ffc9f9161e1ffc6c68dc10a5614cc54d8db48fff134c26887ff08720bdc57a849506a92c3e6c684cd0ed60a6c15f8bc0951b0afc14d49f993f22a344708d3695ff014c6b948e19b3236f46c688e11b6a13746d68853036235ca55cc71f01dd2a365468da2953713743c6834115f20af46ae4a8d852613440288d25102e02ec53083cd081e016a543c74f1a6129a630e85c494c3118423482f494b714d41734a5991c23532528c29b21d60b9a523c5351abd28be6cb852f1ab128060e58a6c93f320446a449e59b6213746dc49cb8a6a358a4b6c4390745256e3b782b2928b0a6c8ce924c92870afc8d0493f9a32013c69446038872180c32382f68fc336146ab8d890a6a04543e18aa70e420be4076813913021f8249bc76b0a621332498cd9b11c236da493c0531ae1248607785bd0a09246e08a81b101dd246641188e0901735b440592188a8f06c40bac91702ea151614e876d0ed21c843dd854701e105d62a4854502e9245e3df87c3154e1eec39085c70aa203c2489c1c3034d241e69f8d471a9614d445848f98a6214d46b248e38a92151407887570f761c72470c52d06022a9a461c1b110a522fe17c898091630af487b489d913a14c42958d96913b36742968dba911b106c29890ee910b492c3b3487783fe213a435cd910a56362a434c1ff0269214e08a82bd0dbd202e4058d5a909f04fc8898afe906336a42958da090470e9c39e4813857e044c36f481180a63502191c3230425202e09f8da0900335946b18d5b1abe0e8c33a891a8fff10e4301820f064621fa3f5c3410f191f9617c82f48fc3014469047db8a6a434a10ec0dd04391bbe35b86ee8443037c11047c781be2ca22f8c0d90be11f16296921e8bab03742ea47b58d6a1ffa3bcc4770fc9149e06e85268eb70d7458e47578b2e4992383c59324c51bae2c991de820f14b408346cb8a5a2d1a35ec6b50fc11abe11487da8d2b16ac6bc428d83120a32322c31d150d190e35987c6830707cc0c140838802020a112c36d044918a629c8b18825313ac8f9412782520a140934609859a2a32301c53b1045173e0a186be8b7714d4171458188be1ed20a5c4e90295059627481648acf101c3e2456587021af22aec4e70d5d145612d8a00802b11b400a444b89de0a9a224c7cb0a090fd620b83cf07490d9e163829a86231154188428d86da01048bc822484e3112c256844884370ff427c862883d3062c0b74183881a1de20a5c15901fd035e0bf85828163122c35440938d2a152c347408383c618a2007c0b1001e027400780b1012602c4041800e8187193c365408381c2038c04c8884801f038c00788bf01620384446400f81621fac04680c30106003c0708243120e0a2c13c81708107039c07080b10fd60234418808301c61adc35986eb1286158c2b289270056004455c40c381ce038405887eb011a20c404184b501c609e40c181890af61bac2ae856501861aa435585ad0cdd030e07380e101621fac046883103121bac04180e3030615ec2b389270aca21ac146821b0a7e030c3da88110e0e02e2007c0e101621fac046821b10d2035c0718281097a003c24e84a307ea0fec20083ff126e24c4322892116762cbc4619211102618f432185cd0d1d003e07080b10fd6023443480830a7e038c00781d703c6077448986451216180c461814b051a21ac32187b51022201c40a827108fa24dc304851503d21baa138c0e701c202c43f5808d1062035c113836d0d361bac2f385148297020c2618281097a47842e786710d1d003e07380e101621fac0468831043621a406b875b0eae09c42bb8b21001e2ca405887eb011a038447c8921010614fc263828b0b021bac28c858c801f039c07080b10fd60234418821b010614fc071836706da16ec37585630ace0a342bd800f02951a0e22f86828fd702c4070808b122d1bbe1b688010e5d1bae07080e311c2023449f45158162130c143863910d2039c28b85150dd62b2c000800710a51bae07080e3113a023447c46458162191452d428d81620384071828c8d97091c34d4681811a22c2322c0e101c6238a31fc7b10fd5174e38980c88a9b432c0d0810c84a716bc1f383a4844b06242c0422183120db4405421d88020872107c539064a0bd20e3c3bd0b560e8a0c6c59f21ad059e00189ca824b1c2405a411d822a256a062c52b14d1030e061864b0c8a2512061c63f122d02c607080e301522c3a048d1470169020e07080e301522c3c048809d0105024604180e101c60244049888481230264041c091098e0a2c08e80e5012221dc0418a5b0802078c0b380e3117e039c42780e1122e035c14084bd051606241b680c5024a1a4434a80c3038e088411280b1144627443658001252625b2061c0e510ee039c42780e1122e038c12980c3049e092c46186eb13f228bc5918001031a25b20e3c18914c103160c4840103c608a40e380c514c1071e22f836d0fc1020e0b3809101ca21dc07188bf01ce213c0708917041e130c14380d70502)) (q (ReplayFast.packedGroup 6 0x35d27d2c6671e13096c3554eef88da0cfa772c5e30bb61d860f787609dc714ec2d884da9dbf387c76dc59b1c413b5e802859b200d3b1e7bf84dd1ef93aae82684dd20953a7682b84dd20b139e675a84e320ad370629690ee9b6316942cc8eb509da41726d7cddf09c6398248bc30d0292245a199d1390aad0cae19583329b3b04fc0994d2f9a5e139426e8fa49ab314b46ac4d9b8e121e726c8cd9109ca13748324d91a0c6137c8344d8f887e083a6c4c27702bd35e60b68ab09acb14d47d44d63887e0bd26acc52f1f1d355e8a880b89aa308047c34d4d8c3a1a5c3084d459a8a13ac2738e6697370d245cd88e695372a6c7534d4b879e239a6a4cd4909de139c7634d49a04213a475247ad8f0e1eb26a2ce2f09ca38aa6a0cd41210e13848124d4189be13ac80f4d359a6a13a4276908e9a6b3b1c2728eca9a5334a427484e509ba3b7a696cd3509c634b269acd351bad316662c84e309da421a69ac4df1bb934b62768e5e9a5334b46944d2f9f42137c7d54d2d89c613b485a4d299dca137c76d4d1b9a5213a468d4d29a10a138c7634d258f2e0ec268ecf8d09ba3e2a68dc4dd1d89346668c84dd09be423a68cd08509ca421a39fc3b117022dfc39f4cd38dc21c7a62ccecb09be3b125b6cc5909d22db262ec4ed09d6373a62ccdcf09ce37625dbcbb709ca139c7574bb79d5613ac7724b9382862d725c8cb911dae13a48544b9189da13947694b8f971e3b5c2779030971f13b42758ea6971b2e3476b84e321452e3627684df1da12e2e67e84ed19152e2627584e519a52e165c284e509ce40c25c2d02d09d642a25beccf709c2333a5bcc4391ce92dce67e84df19ed2db62778e2a969f3a7c2778fc294d337742778e2e90072d3c88f47df900607ea398c7b114d1046e08d87310fbd2dae18691ee96cf3bf40a48c8e96bf463c4d54b5d8a5e04d25aac12b01f92d3e87491ee969b16642d190b0969316647844b47887e0bda572c2bf15c92d16706852b1c0909ee17c827b05612cd67bb8e3303fa3f2258cc6750ead2bde0d480ee95d3072c3964ae79ffa14bc7af4ae5a51226aa570ce9d022e39e254dc4e71da5248608c8920950f3ab42738ee294b30afc1584a4798b2137462e4a2f858e04643804917899a435c88f876b0f72441448b82989447150c28149cb8b4216946bb4973857e2be249fc11502322ff2498c52b214d245e4b9855692170adc1524909857a441487487af01da47bc2a78502920f0e9c36f43338666084a47cc28d0a05238e05d805c915f14ac88f486b897211a42be48118046472c01448018466057a11ac1c1046a01723ffd18506cd1f8647c8d9d0a663562340c1190dbd151611a82330d0209fc11a8233009a008a0f0c0f10a9226aa0c0c0531b4504463ff81a90a8a1f841d3811103c234b46a28d850302362c26e8d89022a03bc882911f0a6a355a0f0c11103c213744708800901707040f6805c9003134c1d383a3082e0e841e78467099a36543ba82b3052a1b1a0f0c1e1145e14b452341e1874e078426983a3082e0e841e781a9223e133488287750f0603c41598295100204fc3928d9690031b1c6ac471b80460dec19a41fb8cea19520f0c4d3074e0e8c20b83a1079e07845d7893e83c334bc69e853108ce34cc26e8b44839b14c4233418189a60e8c0a3c41723f9051607885590f721c6a088c4d3074e0e8c0d484391a6e04446a28d91028a13746c4811501de441488f85331aad05166c5886b223e441458c80f08223134c1d383a1079e34dc0d4811109ba1e341a08d4f056a1dbc88280ef027704546d6411189a60e9c1d1843903520a4c27881111aa236dc6e2852b223e44140778113178504461d383ab075a044409d852b1b6904ee26983a308723702088c1a909a60e841d18417087610e427b8145079e0e1488f87bf099a4414402877501e203bc15a82b30302044c08882b9177e051c09f8ae915ce200468e8d6503f619d409d84810ca105161e78ae115ca353468d8d530a5619d488f87bf099a44143d888050eea03c407785c30caa0acc0a3814503c207ec15f81cc8fc336343ff81a90fc234dc40584dd115e241a405c1a91262202c52c47e18ffe15140d48d370fc213743c68341102222be4298813177920465898d4a8fc31ffc0d48d3709a21f844088af71b6e180c6e2852b223e4414078813f1ac520463ff81a91017204c0ba8bbe8fc313445718d511a9a180c59a8d528a8b1ffc0d48545153624243f084dd10160d043c68811075235246cf8d93022a0af407787190e3e44143b8876b151e447a408cd511b3636bc4e581150de9202e40883a91a92202c6cf48119aa236bc405c115057a47ec07747e192162a6c3f08da5101614bc6ad480ba23e441440547e180a622ba2a2c7ff0a8a137447188111a5a35143f08d86902313740d48a87102235244298d9e902313740d4881110a6493a471c4dd0f1a0d0447181a9122e35146c481150dbe0b1c5db491795f20af415f8bbc91c71e341a084dd1a5a2c4c69945458ffe2a1c6d181a900a635d46b8891711c61512485cda1075236da484cd8f0752361a457cd6d075235d2440c3350af91a06014837b00450c8e12a821081370c64191408f811e026c44080951215026e04d8680811f22bc511808f12112d1669a91fd1a5d2d0e29682bf243923864708d9890cb) (ReplayFast.packedGroup 6 0x1c9200bc08b002d038e8c0810a81c3044c077400f801e2d2a063c95f131a00cc47e4013869e44c2007cb6915e2038407180e5001e004c5644093873601e2009c013098e130c5ab8af1059e211c04984b506a2013c143828b025609e40e181d30bce1cf41d383c1159e031c5ad8b6f01ce2bba063c0c715862b1c55f80e786922be2063c0e701c203940b1816f022e1aec419886d11e21cb431187bd005e11fc37980c682df2b8c592416381ce03944288879000225d2049c28b04f22bc40b7800f0026131c2618b57059e10e4423816308760e1425a81770dfa0ba40494177809e29da0b1c2ed02ed024e26384b5162d004e0078af101c2038c0728ac901262bc45ab800f15a20a1c13c81c303a61cf427985af098e130c168828701ce038c14084bd051609e41e08b290d1e06a40e084e309b607a421d82eb0a7246e4176816f004a058c00941e98a5212f425a80e101c6111c05281f7034e1d043df409395e2131c5ab84c305a2003c25a828701ce03840718281097a0a2c13c80e50b6210e421e8b6500ba0f04594839b038201e40f48afb01260cd401181d302de0d4457980138026013c5358afc96cb2bc4007828701c2038c13c80e509e6074c564cac900f1003e1408279001e082c07080e3014d2d5e57880e301ca0efc02e4b53877e1cf2595c31d23b52c9e01c914b02112bce27985ad098e0a2c2a5858a959f2cac26182870516039431d8b87159e04ac162811710da25ec20086cf83c61b3c3134177851609e40bb8af2962f0d541794b1583a601e24b8c53712e12bc60298b7a95a316642cf8ad115e22e541e0859f0b462e645d7804f162d2bc62cc85a315a20f9c39e83c1172e49b40278b1495a316945bd477b8612050c06240138dfa039c0718ad115e2004c3bd4af38dfa2bca423cb27108e2d4a5a0c53502652b8e1a48ae29673187c35d4b27908e2d6c1628ac295b347ac1a7d0cd244907a659c81e916ae056425a84c7069e0a2c13c81710272039c0718b7116822da45938af315b20d240b688a7002221225abc28b0272039c071828102c6009417c8b3916e22d069498b6895f714dc8c64acb95f604ca53ec16d0e7507a60f4828b050229f40ae4ac9873601720f4c1e905160a040ae815f06622d0414380e3050203940298b57165201741e081c094af06a4482c3a723511bf607380e10df920be0b6810883d309e40f4882e908f295c56482bf16c920be26384b506aa0a4c26182d101ce03845b48acb15e60afc37ec9050dfa211c019882e8dfb039c07086fca5272bcc1a485f902da2c9a948c087078a0172946c3c3078e084a0d5c36703561baa944c1f322d3063c09545e3857a468207bc30321d903d607a80f70bc512a61b88291059e13ac8b444a1880611ac10942c9855a0b22136c2ad0699099e254826d04ce12844c5c58313161a72943c4cf09aa15b21c3c38708451d1e27780fe8a9f1aa43084239831e08e210fc3e724d906de08a82bd156a23042a782b115f20d943b78777220a1ebc89180ef0a0a042c084821f03b216f40cd81b70e8e15dc3e0454f956a153c460432383ca0c8a199c333026549a636b876b00160a6c03d912d874e0182574c3d515d1107e089912c883b49a4943841d083e40a2943d03308424072934ce331c4e106c712523394c248ca174c46305d2111a932c3810b191d363a68820a4c716ac1d084eb2405493e2d485e30bb610440f78638a49700941ba857ca48715c42b6823b08d61a3a91ac4d709aa0bd41d183a508d248ce2018864a44f118420184870425480e90182a8a4470c0c363521f86060b9290ec0bb0049485e1be856ca4232bd48bf82f6a41b083412c80a6a40b02ec053496f92de0c6c14882f6a4070aac4b783a2a3ff3be40298ef0a3e70c7c15351ed829203c28d8c16d1ebd437e0df91b09daf02ec4084857857e215a222c37108891bbe06f86ee84431adc11046b98a5e1ae22f8c6b10be135966b2908c98bb437c76b4a6998ba29a2301c53b0c0527f64fe90c88beb164c2fa46af8d661aba8dec4df237945462979150a17b14bc85e4d658a5a35925a6c5a5169912ce29984b281af0d7c06b46458a72191233bc6b30ced47962969234a3c302ec05241ed83da07028efc22d041547763428666a3b30b1c08c89d6a397045435651c9835201ec0304ee789c6137477351618d0a45828e2c1cb2449413e29a904e9ac714ec6b14b478a762d1a8adc4f322b53d2e15e81150e593a1664f8e8502ca3d2a291c523032a162a8dec5a70c5a176a0fdc52b03f546ee299852b1efd46e629c858aa36746cc82a85351f0d46ce29985311ef146ae83885331f01469e2988e70a32714c4803457589ae1a1457686690aea09dc3af518f8a6a3d7a8c4c5351e59461629a8f98a2eb098c3554fa58d0a3e9457651718d0a178a8b6cf9922bf14cc8575157a2ae3e242988f9ea2af14cc29a9082a17b14cc85e5155a11a14c485e51518a6614d4849513984023eb289bc303027a299a7a1c59f0b4a3d0a50fca1f0c4d44ce395810aa22714b48ee5111836221da2aac7cd0aa9111625c84b106ee111417850fd8b4e43f2368d149019a1b4441051038a76456a87ec62d0bc143ee0df90d1020204e40879226a1eb18b430850eb88420b92873cf9f0b463d6286fc59f0b46431285acf630b363d92832cd770b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x136a1f4c27f0b19049628685610b1d032e139808f84261a2c354404b847608dc1e989b7047a228c11889b5042a09fc25684af1082012c4dc80cb011e1adc35889c3138e1264174848b1376270405482dd160646e417740cb895e08ec11b827d07ee0ff41f889bd138a26fc1f48b28811f210423880db1639012e11b823b046226d411e88a3108211c41e989b701b6085413f808f1072032c47f82450096208409285d309560da42f2c5631385174e11b823b046226d411e88a3108212bc25689b70d62271c174848b092226ec05489bf055a2c02092c4af08e208ec1188237136a09f41fb83fd07e226f44e289bf1652121c24885e71382271c327869a8097085413f8709016e003402540cb9082036c24c84970926271c4dd89bf0d6204943ad408f846e08ec11889b5047a228c42083d3136e085405a836b136a228c2578471095a036c37f8709011e205406588ff005e26ec174848f138e26fc35883f109550f4e11e823b046e228c11889b5042a174c2f28213108202d44da88a30426210423886ff102a1c2c065869f11fd032e238848d093227044e382470d39023e37f87a50e16205438489b51146210423880db011e26fc06588ff091a126424b89c1138e26ec35882470c9e1a6c1b0842307a612aa2f2c237047608f44518231136a085413983ed0822104c4e2887303c603542f280b481ab022406a4841811a025447f848d13811a7e12280c8811f11c44da8493090e23fc04780cb848a032a2e9c23d046e2102251c23b046e1c442e989bb046226d4122823d1146023413f844d0946116422989bd13821224109840f081621cc4db81e301921c3c37b808100061a7a388c23b046208dc4da8245047a228c04684b1097e298c22e845313722704175837b06f20dbc4db8839138626ec27c802f01962cc43884b258cba1aa2531c359047608c411b89b5047a228c04686b501b62c94385875d07fa26dc1bb8a631371174e11d8231046e26d4122823d1146023413f85d316561bfc38580cb005e1a7e02688388d3b193c34e45d3846e08ec34f89bf047a228c22c85d3080626f2595c237047608c44da823d1146023410a80b48ac7158c2c5469f847608c411b89b5048a08f4451808d0d6a036c10a827f07e60324386870b228e1a7c05b875d001a0d8458b469f846e08ec11e88a3046226d4046824501921c3c3d083f304e6116422989bd1382174c257840b136e0ab41ee85e70bd6271c32e86a68ba708ec11b823d1146114c4e0844d042608ec1188237136a091411e88a3011a121c24589bf138e17ac34f85d3103d2ca62e6863694c708ec1188237136a091411e88a3042a117453140d5811a025447f89c1091a0352592c9b5048a02340644b1d86c61e9c8a380b7001a004458bc04b10712bf624191c695f710540fa863695e717cc34d426d88f609b2578c0dd0802089a577c6b72235180623f8a628bab180424886aa86db0db42ea4ae395de2b8c7bf8149194d2bbe75c8c8702863a2a571c13f027a337a33fc67f1a4a20321f1c5af07c60e92570c63b024e04ac0c790d095a308ac12b82108a27168428948798b4221e2567c05300a2384a564c05300a23872563c0ef053606a489646298ad6139c314828916552b0e0a186cb0c9604d255fc59d226a493253bc10d219a2d02360c3bd0d8127b61b8821293d7470c06649e195c2044c08c8f0a93bf04545fb82bd17f10cf619e82c5058e3eea2fcc13f0bf12776077819f23e9276e043821293a7014c7b149d1a36a03c21e3c3c7055521161808597154d210e7ae81b11f5521062358062907f04f464d483d88d2018a3f7c1350df71ccc88292188af7044c0298c2087af014c746426b80a63a1a0eecf9700a63d720b3c4bf07ae077441f83ed097e0374239826b0fde12ac006870900961cdc0b3883a84d701ec35b89ed081a017a0eec3ed01ba15ec23981dd09561adc13589d3012a47420eec70923161cdc04081dd136915ee1f684af13a227040ee91d10112023406a857a8bab062402143d787da037435a81e3107a020437d86f70ffa1eac23989dd13d613e410d83d70ba920f635a861d079e0fb425f883d001a1fbc41fc04d108120f6025883f107a210422984730d7a27840018844908327740018840907b210c4ef836d1079210e0018369108520fe4ed8003107d003e1df800e94a30afc1a48a5094d704f490c4951875611d44a84a4b827a03c24fec3a7079e178a117c0a7045e08324b7cc5b17da06c460f49038b62152a43cc41b21f121b68a88ff122aa14b47c9486580a63d5a428c0531bf1211e72c81ff1c291ef61a488e721f20f3c20b839e801f003c1d0475984560842007c00f24051cb6007928c8943003c25046fd801e48ca379c00f24211b1600788648d83003c93144a9801e12a2323c00f2469180e00792268647003c191451f801e25ba195c00f0655132600786028137003c04d44c7801e2c72261c00f1495055e0078156897b003c4fe44b5801e191a1a8c00f120500860078020869f003c28f42eb801e1322148c00f05210a26007828885d3003c8bf4213801e084a108c00f04210a2e267852b0cea16543df87bb100a17046a68650803f007c3ac428799a6466a140c52b099909e627382a883d335646b241778b2a07ea0b7c4e522c1058e09c86c481cb1b043be408b8606) (ReplayFast.packedGroup 6 0xd6435b804b13821c4447f845301b61cdc8a387a707e61004033405f847608dc02f89c7046226d411e88a30096270422986b7000e12fc1ac84b901b609f413985cd1652175431d85fb137e1cdc8a387a707e226dc16583a50799017e11d8231046e26d411e88a30096270400384bf04fa091c327847700be271459485e70d3620648a3873680bf11dc11d8231046e26d43278247047a228c22986b7000e0d6406d871111fe017c40f822715e20fcc033c87300d226fa02fc69b0bd617b404789be80971adc1d38007097e12e411e823b046e228c11889b50ce6105c02589c500be18f4343865d138e091c03389b908ba01f44df839b079a020c24089bb06ea0dc441c802b136e0a9c00884f909c2341c67b85970b8e04c41cc4083847608c411b89b5048e001c11e88a3042a1c4447f80830d3617b4047c0751365020e22e835901b6206440f9147044e02e41fe883906fe26da033c35906f60ddc1b78839136e26ec0c484f90902262a02fc23b046e012c4e2800700be0ddc4db84f906f620e40c4836f137612c41ac823d1146036c11889b5042a09cc35489c7048e1204388914511fe07640f180671365017e11d82370096271400384b1097208f445182731372117402f80830736110435489c7011e1274200871110e6024603488fe811f0e6c00384bf09620fac11d8231046e26d4123823d114626e422e86b7000e0d6406d85e7011e0bb44dd848122dd023e11d8237046226d4123804b138a001c25f8359047a228c06d821504fe09cc2e5914305e6183c2548171136626dc4d881d909f205fc8a24083847608dc4e28007096209cc4df807d0d52271a033c06710e501f61f986b7000e0d6411e823b046e228c06d8231136a091c041405f847a08ec11b88a31372117402589c50d6e15e400384b106b212e406d8231136a09f410a827f04e6186429f805f0d4e271c12387b5129a01f42b8853908820e6c4df83f3010717ac23e916e80fb1374274812c80bf15e425f84b10972017c92184cf09a6139c1e6839b0a9d017e25884b909aa136429c86a908820e6c308404b8d6e15e400384bf096212e411b823b047a228c11889b504fa085413985cd165218ec2f384f30096186426e805f0ae214e43548441088e271c1cd8089048e26fc23e914913721174048881880bf12c425c83170abe11041ce84da809709f400384bf1652179c2e6863b06b212e411e823b046e228c06d8231136a18f432e86610cbe456c4e38a850a1e091c1e689b7070a0e6c4df83f108fa1a6c40d881f0f42089c1ec845d055a26e41b789ba800f08dc11d823d114608c44da827d04fe001c24d84a508b2117422989bd1372270402589c7048e017c4e2840d0b9a2ca431d85e709ee158c4e19149103a15dc2bf85830a7e061c591894d0cc214448ad405f847608c411b804b138e08f4451800708a6270422c89bd0c0611744dc849b089a09fc25188ff091a084c205840f10e617940f189b7137e17ac4da824704361fd440a9148809708ec11b823d1146001c22989c104e6122c5924007847608dc139804b00fa271c047823b046e020c4de83ed00fa271c1e989b7000e270c1b4804b07d208f445180db04e6059c3ae87a500be26fc354823d047608dc4518231136a18f432e89c1012a0e1a02fc23d046e017a0b3c23b046e020c03e89c7009608f4203823b046e09cc2398125964a2702041c23b046e01f44e3804b04e62c94092407d847608dc00389c300960f4c4db821d042601f420689c509f2059a03ec04b043a084c1f6823b046e0f4c4db800713860da41f4823d1146085413f807d138a13e4041836308fa101e02f89be86c714fc06d82270fba15fa03ec3ed01b6101c20a89bf10e611f43d587fb0dee003403e8003162d087602583e9047608dc1e989b7047a228c11889b5042a09fc236846b08ca26e44de89c107ee1432041c23b046e0f4c4db83fd00960fa411e88a3046226d410a827f0106084c2368465137214344e04083847608dc11889b5048e0f4c4db83fd000e270c1b4804b07d208f445180db042a09fc13984b706c626fc2048873043a121447f8075136617b404187f7228e126606a80b4843b08743fd8189001a2c5a1b1c47d0bd6089c40f87fd0d36189431e85b30c31059e11d823707a626dc00389c306d2012c23584a1042626fc207847d0bd6149c4394125847608dc1e989b7000e270c1b4804b047a228c118821504fe09cc25089bf081e059c4394007809608ec11b8007024a271a0efc7090e6d049613f82730d521a242c54007847608dc13f80070ac626e2003c04b0932084c11d8237047a077c11e823b046e228c06d804b07d20f4c4db8007138a0ff41b1875d102a12641098231136a091c8a485eb0249143606d809508ee2c7224cc27f0d1a162a0efc47d024b26fc250805f8812017a003c27f0b1a09fc0928507000e136c2ad858a819718cc1094007847608dc02580cb138e145c4a683e907a626dc11e88a301b608c44da85c9000e179c31885fd042626fc236846b08ca0fc44dc89bd13820d8c3bc4007847608c411b89b5048e08f4451827d042a18dc57d83ed081a21cc4de800703be1f1c3e88839001a1592065c50704fe0494139849901950fa611b823b04fe09cc35b86b10d6a270c4e389c5019604941f48507093318c435386590cb6)) (q (ReplayFast.packedGroup 6 0x2edc6ec8eb902622ebc0ca8d34839b13940278e65008e13ac272811b079e0f045d78131039a40f481090150b4614c461784cd058a19b20e6c04709ca046c1e08baf0262134c1d18417039a41b482685a30a6204949118cde839b011c5d7811b02620f3c27282bd05661dbc3698195024a33b462291d91b2d065615e811b079e0acc3b790e923de0c0c0ca84e5024a343a0cac5a3039904c626984d108761bf41d14047808e139402990a6823b0af48728b6a808f013c029811b008e047409883cf09da06546ea8bd7030638da0cac11b008e04940298cfa83070b1c08c890912b504762758e27024a333a023c13109be13b42758053001a047475381491af630ac80882d3024e00fc08c82c51066253c0c88046823b0c3408e8beb058e08f208ec30d029228bc61b811d17f904c626f80532141049605d806d0249046e26f84eb0b66134402980670236060c0ca81cf03be40ac626813104360be418682f303b22dca10dc4df09da3b44275902b14de3cea098c2bf0261077e08d81cf00a6019c0c184ed0b66077c5c7821b043a08f614c876521961b545f58d311d6a3a0455a811704770424118c0310011087626882f9061a0bcc0ec8c8a83bf046c0e7819500a6019c0c184eb03be30ac8bb871f220a1b8410e9033087e358c17c8d7b2336333c05d9291014e034404d421d8b4622ba10dc2bd0261077e02980670236060c0ca81cf09be13b427582d3024e077c61b8bfd057a04540b38701042b14ac17c8d6318a9077e2d98119058e45dc517828f12ee1c6438f830b07de1b5493483b1001617443ce897b2316078c03f41d98176492a0e7c195009e014c033818309be13b42758e271c9e3754027805317ae37ac163816714de150c56f4195809e014c033818309da06546ea813f1c010656029806709da3b5409c805300ce060c0a4811b00a6019c67d80bb13024a4404d843501a2029a0c1c4e5214d046e03384e500a6046c85341718b4642aa08dc06709be13b4275805302e2046c753902b030604fc7b5418380a63c4c0b3c1152396059c07641718a5a41f208dc06709be13b4029804f02360be4180830d1c8a41e47618ce91302310409c8f2d22ee472c0b3d1050346447a08dc06700a6046c09882990eda1c8426f84ed1d6a415c61b917d1ef504c626f9057025b0b1c61b412580ba176402d411b80ce137c029811b057e0af4626411b80ce137c27682990ece1e04092811b05c5049602990791d86200c0d2819f109e3e2208dc06709be014c1a48d9f00ce13b40298803033e34c414c876d0e4203bc08c8bba81bb11f457940d786fe013206ac1d5020a073a061c35d04d902e606e84590dd902de3ca800509fa046a059c48500661b4204ac0d70066093c4f5409186be035c89d834c8103092c24180cc8007000c0eb83ff0101023e6a983491e7102361dc82ab07722cf2041c7910f060e6426582e480fb29548bc836c80eb132c87940678b560d5a02fc2290d05012e06d845f224a1602022c1950a322752015c2cd22c500462e6863a800f08ec11b8007002220e402289bd0702270c35b8273042a09f411889b5047a228c025845906b2036c033823b046e001c008883906ea26ec258827300bd00460228007046e08ec11e88a3046226d413e821504e600ac24f8075136e0ddc1b8837d137226ec4e18011090211ec23a8189138e26fc4e0865d0baa18344e289b303b2035412080b280eb09cc10a827d047a08dc11d8231136a001c022802b1146012c4de845906b2035405a87030e0a1fe43cb878700fa270c03a89bb06de26e4008829506260ebc1d9830f0a86165c20c90f880eb001c2588237047609cc240847b08ea120c4e389bf138223fc32e85d500ea1a9c4e289b30bce076410d407d842a08f411d8237114601144de84590462001c13989b501aa02d438287870e061e5c13e802b00960dcc1bc89bb1372120423a8011052a271c4e083130766197429f85b3164500ae451804b137a11641ac80db0056270c35b806789561c2424c402b807a228c4de845906b20df41bc89b7137200ac14a80110ff60a94569404b937a116425f849d07ee0fe41fd83ef136e271443989bf06fe0df42ea88391386271c123804b016a0234048404b8dfe1c1440a8577229229542f384f70c710116003823d047608dc45180db046226d410a804b13860df41c08379136e20e44dc8045094e0ff41f889c5137e17342b3818313662534120818503aa355a022c23d047608dc45180070096270c1bc89b908ba0dcc4dd8381107212c41ac80db042a09cc05c87050e121b3402284ab00bf120423a8125138d011611e823b046e228c003804b13860de44dc8381107200441be89b706b21ad413789c5008a17340c180051299012e003823d047608dc45180db046226d435b804b1382114c02f837706de26dc4dd8067137e077c3ad4067847608dc02589c1046226d411e88a30e6e08ec11b804b1382001c02f836f137611d41bb89b7047a228c22986b7097e0d6406d8231136a09f413986ff228e20543d383fd138a2ca42ea85e70186271a02fc23b046208dc4da823d1146012c4e0809508a6001c1ac82151372017c239847508f226fc4dd88ff06ea0dc441c89b70022062405b87050d9a01a4022800310e5017e11d823700be271411b823b046226d411e88a3000e) (ReplayFast.packedGroup 6 0xbf629a8f6683f3014c81741cd828e014c273905909ce13bc270804709a641a48318eb90b3206c48a0843d20da14c488f910501de046461d414785fa07e40a381cd0e3e1e0c882852d069a011c02991c120b90d36296804709a645041df8417086210a41d082e507c20be41848213054a0dfc8e0921d19c50bf60fc8147039a4414296804700a60bf41a691c11b490d3688f85a30b3e134c8a083bf087a1cf46e342fd828e073438f87830e321dc429684d306920b9c20b834d028e073438f87830a5a0d2417182fd060a0b9c38c8771220a011c029804f223e239c15885a30b3211cc1f8842317022dfc89e41f9828e0734882852d03f10d366a583a483f3011c0fc911f0517167c2cc8375043e410a0fcc04700a647048184147808e014c1a6835709c6051c818902b0b3235ec808852d069213343ba82b1058a30aa0a3c35709c60d34296804709a6051c0fc83e70e7a49b41d283a7082e0dd488b8d810516360a1bac5a30b3241120fcc52d069a0d5c2718147008e134c0fc90430b3e13346c08775222e0fd447341f98a5a0d341ab84e3028e134c2cc911f099a47d43d887750fda07e41d3828b06ea0f3c93683a5082e445c6c1437591ce0acc1ba82c518660e06536819b0dd50dd62718d7c851714b42cc90d7227e13343ba911f0f621f3426986750b82171c0ce81fb082e0e941e782b505660b742a984f9206d07e6296834d06ae138c2cc90d7227e47d43f684cd0eea447c3d8814709a6014c1d18baf07421ef420b83cf0d8e43e4159830505fa0d1c6c1867503f606742e383f7075e1e4c22d88150b3219d40fd8651034207e4358914914da2d643d34147808e134c80990170b32447c8fa90d70f621fb489f828b20320dd41d383a3175e0e8420b901b079e051a1bec1a114d90dd630f85990dd617040cd867514da49bc80d428b89a60f9c39e926d074a0e9c80d841705150d5e1a6804709a6014c7538ea31d5e1664296911f099a435c3d88775227e0d5c1d38375074a0f3c4738d2a86eb16640298ea7082e10f4758836d8cea07ec1b4c19d0b8d0d5e29684cd0eea1ef4695434d8a5a011c26984e109de0d341ab9141077e0c4c21e873d03523adc75e8ec1163e3afc1b1c675252a1c1a1abc34d09de014c75a434d89de13842968053069a2e3c7688d310b320d24266877505620b145f5434d89de1384296804709a645041df8313082e10f41d0873d03520f3c58f8357222e0d3469c4357973634ca1a6c52d222e447c69d8d3d0f620b3633a8706839b011c02981cd035206c41668313066b011c02990ac8627134c1df83a105db01b403042cd85b640c41668c31245e3c6a166c53f0272052466a80bb13022cbc38d41cd8a7e0b6c02380f101de04e40a4813f039a0a8e27080e9054602ec4c0802310220dec13f8285066a070441e42a389c232920e6c0e90a7e011c269805309e2077c6559141077e073439e859f0b3234520e6c0e90a7e13c429681cd0232105c0ef8ba5222e2e720e6c41701d2077c67b8431085207320efc0bb13022044151827f050a070403141cd89a60efc1d083cf07c2084c0e68cdd173631c20e6c3291301065694a85c4828f29b40d081fa824b1334363877505f2242c159411b877e2eba023c195039a14b41668147008e046c27583e705da40648ea81250b3e105c0ef8cca85db011c08d83e7039a0b340a38195079e13ac8ea8125082e10f417685a30b3e411a176c52d17361b1c1848c6a839b046c02382cd0262051c0e68195079e13b42758ea523aa04941f3843d199a403c81390290292167c2958a7b223e13348fa819b220a1dd43f685f7225e03b2166c147039a0654023811b079e13ac02783e723aa388c71884170b3e060c71284391c6614ac266877504db0acc1628bd08307445c68f4147839a0654023811b079e013c1368183060209bc1f38e4123aa167c0a34183859a011c08d83e704da073426f84ed09d6013c0c18dd11c8201dc1698bd3024e37a408c82c70396258a0c1c11b008e09b40e68195079e13b4269804f057a0c3c159876f21d20a6c1d3896d1bc2060c5f142cd808e046c1f3826d039a06541e7804f1c6a39342cf84670a5e37fa136c1cd032a011c08d83cf026209b416682bd023a0acc3b790e905360e9c5d782ed061f168c295846685db049467a42cd84da046c0238131039a065427682950b3e3acc8ea8125087a336482a852b122d0a561f3905284db07340ca804702360f3c18082410b46167c13783e704d909be15e90e523dd09b683b824787822eba120c52d09a648ea11ec4cd21d2086e3c191e4839b0654023811b09be13ac02781cd1c520f9c09291d5026240e46688417203e167c88341df86121b1a0e6c195008e046c1e784df09a6013c0e68e3923aa0f041f384171cc2167c8fe8e4712da398c29584cd0eea45ec5ec41cfa50a01720e6c195008e046c1e784df09ca13ac2d98131039e412c62c91d507c20f94092843d0852084c67583392116073418681490a56447c26686db21d21f343ba801b0532155c15a803d056e15e41a08382839f011c1e08195008e046c26f84d307462ebc20b91fd039b168c2cf83e721710656023811b09be139427585b3009e065481a8e5b23aa0f040988baf024a105c68c90b71a06168c2989222832b011c08d84ed09ca16cc02783c1039a))) (q (q (ReplayFast.packedGroup 6 0x11c0298ae5028e2fac4278c0885c3014c2688af5087e038c0b382e105e60d040238b4d09ba0c4c8fa877114b23142189c931215d0b860238b4d09c6137402982f906320b848558ed91a0242c40a481b1232a0afc62a42e189ba014c498911f099a441411282bf09c613740238053028e2fac5d491ed189d0b3662688131e750a8e074829301760a0c1d38a61079a12fc043857d00b60be40d48545053a07043b682850e42297440841fb81de044c79f416780c6038c02380531cf203a40fd905d1d3a16640ba83a702ce0a0e40b81e381761514405416799b605240789105223e14bc7bd407f82924652031c0e30526011c02984f700c6059c278853f03c60a0c61b905d025a046407786df0e320eac36a87b70012002c28285030c4601fa145c2c7023246b2141c16704f5078e0718293008e13dc0b384f10a7e018c02982bd044a1c7c1518b4d03c60a0c1458e8d0a663b62151cb471ac60d0417c8ab4851707345fe4283a21209ee0298ed4844b134410ac7750ed60ac4141829882cf134c26884cf231a038c02983350b3204b40b38f211e7a078c2978ef8825b0af4096416789a61344267918d02ce30dc82c8d87022e0a2c084816d1ef5059e26984d1099e46340f18167189e0854112416789a61344267918d022e059c6d08221021205b47cb42218e561c8c3ba86d70ed61ebc15882b30012002c14c829b0a0a140c23d840108aa08820b3c1e309a20a2c0b3810883c713448fa88030ee209ea0b3c52b0546059c55a876506822d1c0f142a385f2150c179834111810a2e395872321961dac3d791f514460a62118ceb5036241720fdd0ad00a606c476a41df858e049690486bb0e5616f427d4063833e066c0ce81a901c6011c029812509d2051c0318765219648247a081b11d01018e268816700c61f920a3cbeb0362314a031c29309ee0b4c1638367074e018c03080a100d628b2092c29309ee0b4c0d484d109e203a40a3823105f20bd46b182f31646076409281df03f60b1c1b383a70b7e018c0508a4883f730dc6278b6b1751077e3b290cb03f6077c2958c4e8463059c3b28225219607ea112cc37189e2ad42958341168e31520fdc7650ee21dac9048f211e7a0a0452c8f4506822d1a0b3d1ef02cd051e88f87c321ae43a4891913f028e0be44018167825a0a620a3c4d105ea358c179841703b2059c0ef81470ca9077e7a2920918a9059e14984f709e203a48548b8b16d641720a3c1fb0b7e0d9c6274125a1520c345c540e3824a014c07180e909c613bc5c7902b0b3230ac8088f131af6045c0a384d309a2133c8c684ef02ce40b2071c12500a6038c5c28a9b036240bc27084e7213e313c0e6905881c7049402980e31da9051e8fa81472219038e092804700a6038c8188599036230ac789811301de441488f81678a5e3daa071c4e1024a011c0298167033606c48518da520ba314c7a0893f058a038c8e5803f0272077c67e4167824a011c02981670272052409f81df1955059e270812500a6059c6cf8c4d1e76107c0b68f9482cf04940298f3f02ce14bc7cc41e398aa20c483081478daa1dc416282310561049609284e7028e04c41c34125828e04c40928047204a403c0c6853f09ba352480f81b11852073608c82c501de1c643b886d50f6e0acc00580090a0614141f981e300ff01fc11285770df10636810852f1ed1051e0988125031a051c27384dd203d051e0928131031a35042cc8047028e073480f84e31d4a06c453a80f10272052409f82a2839b04c426984e109de3b148a081b1087a422c43b8f8a831b04c4092818d201e139c2778131008e134c82690511d6616640d89141077e10f41d0905506c60a520c6c131024a011c0c68d49028e139c812828b0362447c882834c831b04c4092804709a606348a083a3074a409414583a7079e0f9c88f91f5204e1ec43f68380831b04c4092804709a6105c21e818d07420e9c1df9025051640a488f90d70cea1ec489f83690ca9063621e84170262049402383cf031a4094145902907ce47d486b8675204e1fb489f837d0ca9063609284ef07360f3c21e8429086204c4023831307c20f9c0d48213039a167c0c6911f099a1ee43d8877505660adc15282f906520b8476582cd1d9d0b8688f910514f603bc0a484fd19e22a5c67a41cd89de011c84e8ecd0b4629ec09c814903be33ca0a3c131024a4232098c4d3087604c41d24125828e07341708357008e0ebc27384d322820efc20b83a1079e2e6c6db859902490ebe16d84e7070f134c8a0843d10d90d5e17084e709de13840e68147008e014c8548b7716ea427c54d8599036236841ab85351f2d0d5e1a4911f099a43e488287b10eea03bc15888e7058213fc3c485c485c3014c81783570a6214d40a38f6f05c210f47bb42e189ba13a41ab85310a6a073402384d309a20e8c1d283a7079e0f9c82083871d123dcc7b68f750ad215840d886eb0fc61fa43b8872105660ad407784fd05be0b8454443878cce1a5c7448f731eda3dd40d886eb0c7e17d21abc14706ae40ea1c1c4cd0eea134c87c83f505690d5e1ab84dd206d0d5e023828b028e447c3e1912306ae13a45434357a20a011c1a6819b036242cc78d434d81de045408c8bf685fb04f477941cd828e011c0e69015202e13a426e85991d46404c0d882fd223e441407781151e1d) (ReplayFast.packedGroup 6 0x38c02384d30352066c0cf806f05ca039c09281df1d7606c405d881700b60e9c794806d24da0e9483a84170a6243b487782f91b22260409c91ca83bf321c0d88ce2824b138c26984d1099e463412090691e4a418c0ef8c3a81cf0b94037819f0336006c071804709a6134426780e7231a138c09282bd057e090462b433586020e9c1d28319882e43b2092c4e309a61344267918d035209041ab872b099a14d418c8efd181a04947d0431989a61344267918d01d234a4742920918bd039e172806f033e06a400d80e3008e0c640d8833501ce344219ac2bf057a316c26e824118bd0c66172806f033e06a400d80e3008e0c6415e82bf17da13741208bee8633039c1ab84cd0a6a320a073c817074e039c08842e580de067c0cd81a9003604c4071804705ca0c6419a81b1191202ec5f4805b057e39fc0368357024a49b42668d1b0a563b3a19ac1311d96312415f8f3506ae044c8994319826203a4271833506ae0c642668d350a5e3e4219ac2bd057e310a18cc357099a1cac27184d309a2133c8c68131066a0c64622852f180d0cd6798852f1ded0c66092810d1b2a05b47c542e58336006c09880e3008e414418c84e3069901be00d813100de0b9419a8f78869b412c61a81df1e3d0cd6172806f033e006c09880e3008e0cd40d89094866b04c426984d1099e0cd48c6834d057a0b841ab886d09990d8669a852b21350d5e26987750ed60d0c159434d89c604c47c5433582623b22172c06f033e067400d813101c6011c1728319066a04c4269828f1a360af41708ecf0a661334233876b06870f3c939829a866b011c00d813100de0b9418c819f033a038c0d8813d051e466468c853305c2426a18cd05103623aca172c4d309a2133c8c6806f033e067400d8131051e4232170d26d13fa2eba147c52f24f901be0cf801b01c60c0c037828f059b14d40fd428f851e0b3474588031d1e13741208e90859b134c26884cf231a138c151880304823e82151c4d309a2133c8c682411efd0a3e26984d1099e14b4298828f231a138c7d68f7f1f4249b41e7826e851f3a2c74a8e9124da13741e7826f1d1d01be07183030336067400d81310526011c26981b1051e0f3c03782cd027a0a8a166cf8304de34ba151c30309a614d489b8135082e1ce41d1876b176901be074800d0a7e05240b0833909e2272427b856700de279c3158874851f0c0c93683a50742105c1d3913721da14c47db422589a613442678ee7051e46346dd906d044a42da147cec11dc234f4112c349156907ee2699238825b105c3634063827a4662014c27f050a070200dc02900c6038c0238053003641fc82481b1025a41e426e907b18820afc03f8ce901560be40a28f2c825b03a414984f709e214fc0e68c40803700a407480e3008e014c00d81fb046204b461b828b05f20c0c0558cda83f7038c014805303f62ad41a4822505162eea112c0470052014c0d890ac83f7038c15e8029008e014c17c830303f606a40d88cfd102e26041d38c530272046414741fb81c60c0c17c82bd008e00a402981fb0b3202ac67e41fb857a0c0c17c80ab18de32ac1a482b10a6a44d2055c0e9130204e414183a713a1006e01480e901c6011c029801b06020c0c74e80ab09ba428c67b81b105060e9c16640ab8052038c0238053215233e40d880aa803700a40238053003606940cf859921461374854884f1f35006e029801b0a7e137474e8d9f1f2a0d2456d4145857e044c8d6401b80a6006c85340ab81d2313c1418f3d074e204a00dc0e300a614b4055801b223e43a44d58c50803714b401480e901c6011c029804f16c62d84118905d003603a461b8113120a0a0a055c05301563c8200dccdb029203c40a2871f0cf619e4370876b0f06007400d90e314be0b9405a836112a102ae296802901c6011c02991fd0f8a447c5538475068643a4227829905761cfc0d88bfd16be07ea014c06301c6014c0148b8d0b3202ac73c82251da2137476987c5069234c2112c4d309a2133c8c684e3213e367c1a487c481573b0c27190788053038c014806300a604b4055416780a641f2014c06301c6134c26884cf00a60af40b382251d86463483d82a3223e200c87482f9061a0a6c67483a70176205c07d80288547134c26884cf231a41ec2978f88844b134c26884cf043a089429a8e8d231a3e5a112c21d057a47d43b882b1069236842748d30843b14b4180880282cf018c071804700a6132c2cc907f17220c041578da4828f0c0415740ab89a613442678053209236c475a918d13c6416203fc30d00fd018e03180e3008e134402981670156428c2cc8c4d057e089438f8147213e13a476881b1054603c467b813d1f29051e266852f1f2902ae0a380ab05c2138c26e80e30526011c2688053043a314c5f582a3067e2ea46b1830d0292031462a421d828e02ac17084e309ba059c03180e30526011c2688053057e089410e82f9067e2b941518341171a2d1c2cc82811db108760718167057e089438f814709c6011c26880531ac60bcc5a68341099a2b94295821d0a924864858414781560b8427184dd02ce038c149804709a2014c8548ed30b320a8c627833f057e358c11290ab12621332055c4dd02ce038c268805308560bd417b82f9068202ac5728c4e815710ac26882f508de02ac0fb82f706820be4271816701c6)) (q (ReplayFast.packedGroup 6 0x134c273811d161238ec07783bf0e321c7488283a10e7a1dc43f687bb223e0f3c73482b3056a17d437587070c3e0b0c160848108ae190487840e381d2013c0298047003613dc269853f09e2038c72a9141077e0e8439e8e3f079e39cc2cf8145099a1dd415982c517bd0516296852b16f2392a071c4f7008e03a429f84f1009e014c00d84d30b3206c4729811d01de038c882911f0a5a14ac5a98e4d1cee049621c9140823b046408a8bca822308d403040e381de1c6438e91050f6e1eec88f85010a821c1a055c115011f072c0ef407f89a6134438b86c480eb134c1d283a1082e0e9c6e0406f827a21a200dc07500de006c09880e302220f3c092807f01562fa408e808f188a0d5c26e871f188603bc08a8bfa823b011c03a801b026231242cc806f01c605d41d38baf189621dc60340ab89a61344267918d09c63114621811d061e2e9c1a68c4a80ff049400d811107ce0f3c03a806f0262038c02382bf00fe0acc1ab876f0fce1fcc874829b074e2ebc07384cd06c202ac29f886c8157346c15187070bea190484984e91d9d01fe0718125057e04441e7807500de006c098807f05660d5c3b7871f21d203bc14d83a7175e046468c8599099a02ac84585331a3902ae26e915480ff038c09282bf003604441f383cf00ea01bc098804700fe078467980ab05f2051479b41e18036038c2cf81ab857e45ec1ab876f0e3e133487481e0824b006c08883e707c201d4037813101c6011c8288125186a0a541129055175e0d341d38cd903f606ac186904b053a138c3b68eb30e420b32112c131186a414414984d309a2133c31e8225074e0e8c16f8eb3231a138c8268b2320960b4c31a8675058e187c54142df85be3aac30f836285bf14ac53a82cd81de044c78f422583f606ac33a904b0b8e138c3f387e91d661dac39080f1053a04e40a482f913023362088c07500de006c09880e3008e134c93683a1074e039c0889051186a41540fd86750b8e1eec38e8769053a0d9c17c830d20963364271898114ba3aca0fdd04d1d5613a416386811d650446023801b026201d493680e709a60e841d3806f01c604446238047003604c403a926d01ce134c1d083a700de038c15f829b06ae1d9439587430fce1dc415981fb059a089484d8f390b8a204c30e8ecf06d2138c0e1920921150896023801b026201d493680e709a60e841d3806f0a5608942e285c70c3a19244898368859b427479b852b10260a8e84884e91d9907ee023801b026201d493680e709a60e841d3806f01c607ec84d8f390dd6204c84584e31d9d07ee29581fb044b34d40e68d1883f717142e385ef0c92069a088c4cd0f7e0d5c3dd82bf011e31244f48c4a81cf168c2cc909a811f0af415f8c4309ba311203ac06f0036038c26980e700ea04440fd83e70e7a49b41d283a7082e023c11285a3099a0e0c1ab8349057a0afc5de84dd177d089600d80e3008e089415f8a5106ae37142cc84cc844b011c6338bc70b320d241c1408f826214d4298808f15f20afc60a408f8a620d2416f808f178e051411241118b3e01d4073806f003604c4071804705460d3416684cd07060d5c1a482bf177e13a408842cd8a6a14c48aa8c151f6e3c0426e82bf066a3e9a151c2a3070614d429882cd15f20ac41d3876f175e43a414c8303196d0b3629a82bd057e0b3426e8c0a859b14d460642a38262134c1a482a306ae1f9c266853105be0a643b2877105660f3c93683a1074e22746e284dd0dd636ca151c2bd057e291a0fdc0e70036038c02381fb05160a8c266838306ae0d2415f8bc483f7038c0fd830300ea039c00d804724da2ebc1e783a7069a343426e8d151a121664166434da4da02ec172c0730b710b3615e846705be2be20fdc07501ce006c071804705ca0a2c166853103f50b969368baf079e0e9c137829d0eca1dc447389e4859b371c860834909ba2ad485c42a38a624312145c5a30b32431a03ac0e70036038c023824106020a0c2d1859f0b32431c93683cf00ea370a073c06f0036038c023812501ce0a2c15182cd190e090466f84dd19ba04540779105223e14d465342cd86060b3412081fb0a6a3b1a166c13103f614d474591b3022a24145d742a389a61344267918d04820a8a145c0e7008e006c092806f01c6134c26884cf05ca0d34145918d0547337c18182cd05450d8e163811901de2b34282428b992a3c8c73e830305162fe21a6c4dd1e490b96023801b024a0904071421b8ed6086a073c0470036049407184d309a2133c073918d05ca090479242e5808e038c00d812501ce134c26884cf231a0b9427182411876418c163833520d60f9c39e926d074e41b449b829a866b072c59c42e5848241a2092c5a30b3e166483a821f20e5039e03780e3008e039c2cc804701c6006c03780e705ca0d8c1208124850714b426983e7066a1cf2092c06f01c6011c1a681c300de006c071804703960494077871f0e3a1dac3dd837d074e0a0a1bec5c50c3a0da48358c3f09ba0d9c833436989a6133c590436385ca06840e1801b09a6133c73e81cb1d7e0f9c30d926d074a1a5c76084170a62195a172cebb01c6006c120806f01c6011c172834d9e4a2fe426e8f2305060b1c08c890685cb04940efd19101dd049608a81131872137461d40e79d7a30f4794828302260e9c8d486df06020b1c6c8406f8036) (ReplayFast.packedGroup 6 0x1e20bac5f302e91306487890d122a11ec1ae86b3009512ae2ff84da8953116422b88dc894f14dc28a85748417163413b820a894b115c33f44a388b630b408a8bf685b319b416c44a188520eec1cf449f8a7610e41774371863a15ac3228370893316bc1d2437185560a9c1b8872c892705b436191ea890b02ec011407b8da64414874800b00f62b1a23bc6db21d2007414e80af158111d609f8b4088e70dac3d3446b916a23542f988d8832f065c932442b8d4210ac31c445d8232277a000c17d00024a0222dcbe71d52045c73d445388f611f44c741f5882a07d431c444d8f660934124896084a309440594435822604546054175849a45240ba83da88570a142c6442388da157c3484419993e3264650824718f9102e18a8212880f16a4272917087ff04540ef43fd8b42447a1fcc5a90a6e47721f6c05700f10fa60df90d121be4a242f043d989c2003a02dc0bb00b50f4e26784d70bc10ece2698343857a0d0c90743af8b62003a1d5c4eb077a0aa21c3c3cf074e0e7a1c0cb3b05510bce0ec82f286fb14c443c42818b2a0a021b6c487088d097612a825d01490da65dd80531765051e296814686c3047c07f435180a237f2191c3490c9a0aaa102c75104090c3e1158322861712241b7821285bf1a4c2458491073d079e12a81030202079c1a842d389e643d2166c34905610b0e29585950fbd0a7e1df914109b2134c17a829f05510b06249849715750a7e14f83a3073e136428f42a3861a26aa141c13d168107c60e59208825707c4095426d858a47ec8bb423584422ac40cf912a844b068c0cf81de844304540d5d1f5223e432c88281ab021507860b681170d8644c20bac7a11035047601f83090d71038e03081e5022101fe15e872b0e461dd436b876b0f5e0ac4159800b23de14141ad847b04420c2c35e40758e322772023c5a30981006e027801b00a6394c08e807509c6006c023804f1cbe166471c80e300fe05d41ab84cd0a5e380a08ec01b009e0784724817501c6006c023804f0506047412041e1809e011c00d80e300ea138c03f81e10ed60d5c14d8e3f17a60e9c39e8e41066a37a20f0c22503c21332112c01b008e013c2d18599023a39d40fdc3e713050786027801b02ea14ac29784c91c19060e0278df082eb013c00d84d309a2133c03a918d1cc904762cf85991ce501fe03f82bd24a101fe8f18e3880ef014c0278e5280eb006c029804f00ea38dc07180530036011c02780751caa37546f58077075a0eac0d88b07160a01fc08e811317ad0476071805301de1c6438f877121961dac08581cb05660ac414c847b06b6250203fc2bf17ad01de029801b008e013c72a81b10b32038c03f86df1c6e0af403b407f822a01de72784dd02ea394203ac0e30036013c03a807f1b92374415e83570e561f9c08e83a700ee48245e44077809e006c0238ddd0b32070c0cd81cb0b8a01dc6ef411d81c6013c00d8dd1008e0af41ab87f31bba134c1d0873d079e28046ef407f808e038c149807509ee13c429f804f0036134c03f82bd06ae1c7c3e4811d07420f3c159876f21d20a6c0c181151e9606ae0cd80ee830737cc4908bca823b038c03f804f008e006c15e83570e560e9c08e8df3036207345e5411d90a6066c859407f809e011c00d8e3f1bd216640d88115015603bc72087190e3a1cf486587bb074e042c2e281c300ef18741b440758036013c71e807700ea0f9c1f083e5079e047426e80e30036011c26984d1009e060c0d5822500fe2f7c2cc81b1048207845ea83a7013625b41798be3068226b4140407f81c60afc089885706ae066c55c407780ea0f9c1f083e5079e047426e80e30036011c268804f1a5a37646e48dd11b5e2c7c0e582411ba607ec04d84c900fe0bcc5e480771bc22c8c2128291057e19d451941fb9bb231ec1868bc922f646744d541ab8036013c0c181ab1c762f4c6408e41022605240e586ac8357038c00d8047009e06ac5ef81fb1ce506ae027801b01c6089402384d30b3206c40f081ab248108965ed8e6903f7072c42b41ab882e47f40d58b9f17aa0c340a48439018a2f8a0c1c0e30036011c0278df31bde2f2c6f48599036206aa0a2c30d154d01d608e84dd01c6006c0278145179234b46ec8dd1057e166403a83571ba60a044c18de0828b134c1d083a701c6006c023804f028a37cc6f785990a8d051626983a501c6006c023804f030606a40cf81b11cce38fc0a28bdf099a0afc08992688307134c1d083a701c6006c023804f03c238fc0c18e3a83c3204c5ed8bdf030716640ba411d81c6006c02384d3009e397c6eb8ded1c7206c408e83a1074e204c5ec411d809e006c71c80e3079e0f9c73081cb10ae2f62071c01b008e014c02780e3023a13842778e5f1bae393c0d883bf0e7a39845ec8ded011f044c047411d81c6006c023804f1c5e38a42cc84dd09c638ac6e781fb036229d4078813f1bf5038e00d8053009e038c5b68a690b3204740f08e2303f613343ba8183079e09b20c1c04f00a6006c0718a690b322db408e81e103f61efc3dd90d7227e388c26983a50742105c1d382251c66260c0c18e24844b16641b641fb8a5e37ea0f0c04f003613bc1df8dd10e7a377c5e482c5066a372208ece2709de3752071c04f00a6006c0718d450b3206c408e8e2709ce394208ecd45023a388c0e68bd0823b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26544d7897d12d2227c43886b107ee075c4c684810171017e28c805f1131000e406880f0dee15dc2c2897910de20dc001896681b313dc29f863d0f9e098424891e704262ebc1ac837b042e031e063849b01b21f54404867d131a120c47e40d981b2120c41a872f1311036647d87a911dd031e063889712ea20d44c48985131a117c1fb86ee818f036406389a712be025447e40d991ea037c4ab40c781b2146427d880707ee1c2c478895314a620ca048c0330b52139434285db0a6e024428484da812316a427286850bb600cc31991bd0a6e15b40e98091062e084c21982f6812316a434284070a6e13942ed81ef006613dc2b6820b0a7e16cc31e818b04520d641bd81f504c20364048898711ee25dc4c8899d0906095a048c09108f611fc4794091844e03744c689a712fa257c06382ad0121089e47a8957130a037e04a899281b3036406f882c83eb08a41ac81f5006613940c585a90d0a101c29b85db03de46f406a84f70ada082c29f85b30c7a19a401080a3089a099c22982cf044e1acc17585f3112a258c134896485d70bac4cb4267930e267c4bb8991133a266c133848104af0fdc27d4229806613940c5812903ea1a1429b856d237a074c2d484070bb607bc06a863309ee082c29f85b30c7a084c238848b086e19a410b8021089a0b3c19b800d0452261c47b8959012a266a114c2270d5e22842f98894844f26bc2f9896883eb00cc27286850a6e15b48de81d30b52101c2ed81ef04160fe45768fa504b612c42638129066d074e29b85a9094d062e01986850a6e13942b685a90f9e0e8421540d5a47e09540e9402184ae0082059c00d066d00ce34284e5080e16a42ed81ef006618e40fa8761095e02cc8ba86ab04be01e2066c8b30be62322059c5a9080e139434285db03de082c29b856d00661d8431c8669249e02cc0fa82330a1e13e2059c3f90d0a14dc2d48669080e082c27285db03de10fc1a7812902a61432051c0a1042d00ce342853709ca15b4203820b046616a42ed81ef0c5e062c05182110d4619a41fc820908c600cc39e84428067101c2d484e50d0a176c0f7820b0a6e15b4317818b0146459c11982110d4619a4104821707f2118c185825915a20c3c11f85e70a7e16cc31e8471090e0b3c114818900960fbc05980db08b20354066894b14422adc01986b706be2bf2066c6b10d36206c40f87a10e26089c1ee834506be03344a340d5946e2a74507869b0e9a0352025c3ef0a32201c40a870b0e921e7c34d836b0096036406684fb07ba03541a28a1080971acc4498949009624b21b5c6b3147222f40258a42831308cc0f78211047e16cc0c48519100e2054385869b152a24f450c80330199062650b893b155a094454940b7831202da020c5190d5e203c46788ab104e222c46286cd006605f41b58040845308cc0f78211047e075621681d509521a6c46c8a15154a2a8c11480d50e96036c57744a99032206c404874b01aa22a42c08a12885b28fc48889f304a228d2167c2cf05d61a6c40c881f10121c4c28c896911fa031c040898c85d7267c4d7898f135222841f786b300970d7c02542cf932e23d44ab82511309062e18b8321042610cc35083f88147082c13b85a909ca1a142ed862f0a6e15b4051832d064e084c350866907f210dc8ef402d910e209401688a6814716a427286850bb614dc05184ab0cd103761f784fa814716a4272853709b6028c06e820b031e062c0a985a909ca1a142ed862f0bce14dc2b6853f0b6618f42ff86070c0a0fe41678511085a02841858089066e0d641758a9f14f22ab425483f70be10bae06c86431136231446788b711aa236c45588df03aa0fdc241824b0ced028e06e820b02a616a427286850bb618bc29b856d0a7e18f412685ff0c0a0fe41678511085a028c050830b066e24e4494888b127a247c49d892f06b21adc240826987ee012a126c5a909ca454a06ec5a909ca1a142ed85370a2212ac10585a909ca1a142ed8baf0112063c0c5862f0a6e179c2b6853f0b6618f41fc842b085a10dc050821306160bac1ac80dd0c0e136a06ec51507de037412680d908fe13ec51b89f504a22912126c4c1110503761348517049a037423e83ef1032206c40487a107ba146449282ad1255146622b867c8a2f252c321889284d30fbc06c847f049613ec06480b30e16116430082690eb9145628a847f0a2e092c064870f0e261d2c40f80dd132e035450a4517916a190c51e45159112190c49a44fb8d66115c27d45118416143e13b91de8a1b12dc25f8336859f0b3c1bb92168a0309648ef44fb8f4e202433e447381be0fc423944a7895a118c7d2426184c2008205bc1d5020a02da065c5370d0a16a40c9834f042219bc33486a50d4610b406584bf0b0e18e2065c0cb0b1910ae29b86850b5219a41fc8463091a028c221441588c6121c10942cf88220b3a1bcc3f915da1a943ac420b8a6e1394342856f0b52176c10585070a9502ce46988ed112222b445d824d0165082e0b7842b07f2118c20386850a6e16a4334822b09ca15bc1bc85db082a082a215c16f0a6e1394342856f06f216a42ed84070856118c24582130c6618bc25384da885705bc29b84e50d0a15bc1bc81ef0b522bb4115825b0422162421584ab1f4910ae257842a882b10dc0508213082a0172105c379041513e6108830f04b2) (ReplayFast.packedGroup 6 0xadc68682a507be0be420a831519da1c94657428d84860ba416790b30e461ebc882872b0ed6448c08a828d057a3d2c077829b0a06141435b85bd15ba33f416483890f850ba6121801b1922006c167828d038604546638cbb057a0ba438c876501de27fc14d8cbf0b7a268c1d942eb8b2a14cc88f42e98f6e1dc426984cf057a483c28283cf0c3a1f2c30b8d1285a7139c65c42cf859e006c65c42cf8036139c66142c98eda1ddc15e82b1056647bc547829b08f60d6c188845507de1eb214fc3a723410a36272801b19850a2e5c48d0b09ce3352134c52f23e9099e299895c84c314cc0e581ff0025097e1df832284b31a540e383cf082e2e6a12bc59f223d094609f852f2299090e00d8242849f0afc4fd4243998613746604017827a00fc917816d0e321c7c88e86e1002e00d211fc409082908a66af81ff1ae1089e6dd906d0692424a10bd10f2449082e16389d683eb0f2c03041db95ea0bd4190821283af165c2d0900a83ab0cbc15241d3863e358a0c9c5990b3e41ca0c5c5330a6a40a20c4cd7f24e23dc20c3c425042502c631680d50c2e097c0584185836205720bec2c5022e1edc224417b98de04f46984175857a27dc93a82b282bb0464077412f8a5e0cca082c47d02e9011e299804681bf07cc57040dd8a62144a05bc537016d012e258804a81b714bc6ce40a389de028a06cc43b053d03562d382d2819b167c1454011881a0042065c4df21f9031e27690fa816f16a47d240b38c5a169c26f85db046e43f2051c55d066205640a58165008a45743a391bf0896175c0228572812b04fc38f873901da03c409a86bf03b605f40d881b5048604ba040c149245d01f6291851c80bf014c7cc404b897e07441f540438a6a2b2a020c04f176500860108bc08067467c076403186ee04a419c402d9eb201446fc40218226353a00fd2771f89001688790b2800316a434284e50a6e176c10580010326001426d850715890016105800109ca101c11985a90d0a176c0f781930422032c29b84db0a0e163425c84b1097e18e4351860507f208cc0df83a102ba1e3422140018b521a14203853709ca176c01991bd0ada18cc00080d90cde19a43af8277041608cc19591d28007124478440018b5200cc34291bd0a6e001400083f909223e92000c0050b52139434285db080e07bc10585370ada00cc31991bd03a6017c010801f09b6035428480b9000613dc29f85b30c7a1054243866501460d641f58385175e010401680b300961164018806900fa0ec43ce8799234a15dc0218863143a000443e407d87f60fdc43d404b94e62a8451e885f016e284a018c0db0b6611640258187018e1f743cd83b107ee281c01888588097251c53f8863143a2adc127802f07ee1ac457e402d8a7e117c2c08807101a203c38587970aee1404021802d076212741fb88551406294c491402d952224cc51d802d10b9010652785b30082012c059882b11d200c4456404b8cfa146424d88d7119a22a404a88888083201c407870b0aee0104021c1870b09010646888b9111e20a4016c02f010100162d484e50d0a176c20381ef041614dc2b68033237a074c010801f01aa13dc29f85b30c7a010c002835909620c5c7d28665014600b4020846b0a32203c2bb891d069e05ec2c288eb117217cc46d40418d0a14dc272856d0b5200cc8de81d30416007c002831709623e94021853f0b660102016c6850a6e13942b685a90bb600cc31991bd03a6017c105801f03163e9429f85b3005a01063218089123900b683790971b7e0d24016400584161a1429b84e50ada03740518033237a074c2d485db0c66084c219848b00fa11c420381ef00be008400f80430d66136c06a85090172000c29f85b30c7a04a419b800d098e054c357823f000a318c235851908ae01044078809019a15dc3ca8473105100162d9800503aa012c0c440058d5e11ac28c8041101e03342bb8795000a20a206ec6850a6e13942b685a90bb600cc31991bd03a6101c0f7820b0426136c284837902a603748b1833681bb0fe4342853709ca15b42d485db006618cc8de81d30de501f63e7848d07f1007e1bd801e8087101c2d484e50d0a176c0f7820b004214dc01991bd09b60354284856d0c66074c02f80b9000614fc059807d042611c4021407d8a7e1a1429b84e50ada16a42ed80330c6646f40e9805f080e082c05c800309b614240f780d5004202cc27b835909620c5c7d2818b0cca01f45558a1d1482251c55b85f304a101f60c380df0b0a1f743a980dd006300c403e8d4f037e044c69b40b394e228dc507885b016e2a62021c0330b52139434285db0a6e136c284856d0c6646f40e9805f0172000c27b80b314fe218c5558aa1143a0fdc1ae8005030a00c416486f1008502ce2d48685080e14dc27285db03de00cc8de84db01aa14242b6863303a6017c05c800309ee14fc06f81290165037e42c8861109a212c15681051e4d02ce0c380c70fba1d4c3e9878b06be02cc06eca13142e281c1f78005059102ce1af803106960a3416d80b281b319bc2458668818f0d7c2c240b98a6e13942d480918a16136a02fc36f06160ba41fc40038b52139434285db006618cc8de84f70a6e15b4203820b046607bc29f85b30c7a024426d850901aa074c06c866907f20084051841506b20dec063806904b208440bd800300be)) (q (ReplayFast.packedGroup 6 0x16748fa90cb08361fb409341c79c92469c2a0859d0a46106c3df878f23ea432c0899279038e38421b6ce490a4613ac1e582450555093615b8128824f049c5e98bdf0a322f641ea81150a8617d20e3c59d07aa0b64914839881d7376c08380ab049a071c72491a703be14448fa90cb06da03ac00287c30e8a385c72f81b1034e07fc701436d83962f3a0efc51103be0db429881cb23ea385c0be8e1086db14440ef85310951071e05581071bb60934724850f038e39647278e150a62045425541c7820e02ac6ed81c7049b3924287836d049a39245ee8113245a0efc15b81df05a61b64390800b239203ba0efc1131c4239d40e581b103bd0db62878e4902d6093672c8e150a6213045eb41c7877a1a540e3842b06d905ae2d583d8820f39bc724810709aa392405583890a9e041c126859d0a1a05ac08a8ac900a612546fc82b70a6a4a2c2ae8c7e849b167412684e4820f153c1c480ab1c92149c280854909f20ecc08382210975149e05586c11ca5131e26391f52196149a2a7c0ab24b6120472945078362023a240c4e1075d0e260558e490902377c2d883890a92141c6ec454989ce454a2a3c41b23f9150e2f685f3134228ac4cc454180a62f3a293c1132491148e0298e20815702ac737451f8602494a28ec5310a5a39aa28cd0b317b1145e0d4926881d742cc73140ab815603ac6f84515879e0adc16c45118b26166c73a40eb81d63922085d1fd0a2225fa075cddb248e469c2878e071ce203ac0ff8e1a81d71f0c3a286c923ea432c09a8e1b034e03ac08545118c96466222bc457034d143e2cf8eda8a130c0c91c45018b62086e03b8e14812b086c04a43639206142a1abc01b1c3102ae0558e6e847b0d5c0d8871f221102ae72480ab1b92379c11e8de91bce37b46f2859f043a37bc1268df30c3e06c41b18bca847b08f412bc5011bd508f62d889031bde14b46f2859f047a095a083ce03020e396a055d25b015512ee70c81071bf10ece29685351c0902ae724850f015638a46e78e27022a0ecc715852d0a12383a1d9c5b10a6e13ec26d40ab9c92143c6ed80ab076612ea284c1cb0b3e47e21d9c5090b3e385c70883b31c3112ee6fc8e051c0637f42cf821c8767045415e84ba815714dc12680ab09f214d48fa87c3223e1dc439090e90a220ecc72782211c290ece2d884db0766144e00d8e168a2338e471f891b1c2102ae0558e088a1f39242878e07098e041c732450f9206394a286c0531c2d142e6f78de50b3e041c6f145098a6a041c72d82211c31141e0838dca815737e40558e02812b14b404a450180a6379227dc01b1c1d13e62cf85931c3913c60d880e089cb39940838e0689ab1674428810700a63862263c59f1c35130608984ab839647e2254c11323f1129e27781571196475a251c2c5157d1276062867505f248842e3449b89de169c0df83cb01960fa224ac495249912661ea82c523d212564529266891729d4040428b857e0a2a197c32f0916198c941449189c62d42243d19f01c102ae0d880aa89070d9c86c84c489030d746ea43918a5a1efa1c5c52f24250e262cf8dcc852f132c1c582b307120e44442829687171dbc3b990e90f020a5c1c5872488fb0bd457a8eee800f001c50d447983fe4662239c0531e7d0fc60298d8681870fc40614471975630bc1818c44845f08bc056446b84ee09fc10643dd84560832133c1ff04cd030e23d82ad01861e8c1ee44658d6a06c40d68a1e84cf168c133445fa242042a22dc0531cad116609f813d1985115e07591f888ab178c7ad44218836108470a4453858a446426241fd88a607f489c8e0483fb07fc0fe8e6a88a73d7480082031c3102de1fc8495016d06561d48194889b2ff4626811517d510be2178698884b2acc34c429187720efc14882a487730efc59d82aa811b109404642ef8772061c10982ef0749112626882a687a73f9c33a8fde87030efc1c0423789ae0f4c22485da802b0054348823723ad10b62168cfa840308047aa8d511bf90806226820104063f62226ce1103fe390a224c2370d21110e1df839e840308040fe8f86885f13641d1442d9b4600fc628442b89d616ac7728465038d0756109842b03aa138416b41d587720752215c3b9235d102e09f849286330c641dc849f13da0a9a18cc31b08150bbe243848f05dd091617c80dc8433139c1d742058e7a0f9c1d383190931032629a816d14ee489400989f104321cac122878314b616ec23c845101921c543868053040910562d7800e87f710ec32343eb8946116c1f581191e29075e2d281d686430c341fd4187885e061a18bc321062e084a206cb35081a080c0ff8e0e881b45946fd4409809e3d62203c04f19710fee89485ce87d7044c22d43df9ea6359c0b68f0286f3045c281436b98022ecc0b68bf486c30d84108435d80a63732016c33900590d667a9834580a63daa19cc053009e380219bc0531ea50cce0b684c4865f135429486110e62447a188c5a90d0e1772185c3d511cd090e00d824319850ba633987568487006c12184cf09a613448c68c8485a7166c29887c2859f01ec391428d822a05b4886428b87522512121c24300363242121c01b1976090c17490b30e561dd43b5828d07660a3412182e921661ca43f8872b0f061dd4074801b05160b4c2d984f709a613c48a083bf082e0e841e782b314da) (ReplayFast.packedGroup 6 0x2e0c4a043858a5e0d7656c81a324250cde2648231802e09ac729408f84d60cdc21f8b471ac612d46d1826b066e0e141ae843f168e358c25a829319b60ef482b836f016e417c118808f186d0e1621f8b471ac612d47cc435d887e2d1c6b184b51fd90cde00b8e3c84db260c24f83e107ca0c5a135c0531d4209ac25d826d1ac60c7c6c7835d066e014c6b38c171f86044c153435d9ac60be45a3834115ca303c5a383411ac60be40298ae517663084297813f24260e541c788c684db09ac25d8d63063e0be421f8d8f04da0d7408980531ad20a9c7e8435d80a63062136cf67180a044c05d80a700ca016c52b88e284d70e1464683850e9e0d741368d63063a0be4135838500a605b474f86b9007e2f921aec26d1ac60be45a3834106ba0e140298e9715ca2f921aec3851d3109ae1c2826a84db09b41c2835c89ab14bc3e140b78a7602dc33544c7827a044c472882e86df358c5a3836f0a76456c26e833f095a0d5225dc26d24b51256514876e88130204609438580a609b41c28e1b1ac60be46b98cc5027a308c143922e870b09b470d8b47068230046aa8ca3022600fc8d88b2684db0e141364379858a0de2136c04f002e09b21eac2bf04290ba6297814324250b3e174856e84db014474d4017809e005c204805107aa0b3c264853b092a12ec6bd8d9f0bd218a45dd83411b4204fc13644bb82da12ec2f486290682131c0898453054e427a263cc4d0816313a25dc16d205629f409f8c2b205a1fac229449589923d62204c051002e14ec14484bb059f01441ea84c91eb235b40b68c1d02260afc1678108880f165c7e342f79562036c7fa41258a0a0614367404199ee16c409240178082005c203840900a20bda203c0170082014420382f7809e0bdc21c9230880f125420383bd009e3f02092c12519ed005e02080170812138402883af24a910260278d66802f102426384e100a2005c02783af197d005e2708017009e0ebc60e44c78082014402784bb89923efa204c041092a014420484e1001e3e62204c5b1081112560278f5288cb0f9418c438b827e0e2a020c3d500a2125402083d500a2125402784651ad9125623e804f08ca32fc00b8f5888fb013c6114465930614841e783a71285116e028925687ab01441ea442b82da036a205c115054f14bc2054289863e17a417a84e105120a9a17bcfe9197e35b41de8f58816f14ec57a82f709ae13cc05b847d067e19bc33384ad1e11109e0278fd288473fac60e811308150f56264804f1f990ef609e8a7c86db0f2c00042d986da09be13782d304de392404a91a70846135c26782d91bd20f541de42d99c92108c6ed826f234e0b62200cedf0a1e168c73b426f9be2086e72480951bb6108c21384010436386c2cc8e3d1cda0e640338e65079e0c04137421b9c7a087473283991046086a213c095075613d2211c3ab1cb9100626b84cf001e38b21f7c19f03460ffa004c535099a1dd488f87af220a1b4c08c82c522fa002494582cd11f10f5626b84cd11621dd41d383a1079e47a45ee43bd801e379a1d5ce49012a0eac6ed43b38b3e085e0e582168757071c2798df117ba131c737424b84961c521ccc3c100010e26270825e86db01dc70d412d825a110a1b1c3a30f0248aa1abc77114b10d1e2138716865f0d2452c40959be2496c04a42fb866246fa04ac0951ca50ab608a82c502ba002c1bc8505080205fc23240ab94ea061204ac09516a602aa0b5c6c916b902ce8a1816b079602cc21191bc812b496c04a4257883602c211ec3a91119049e2cb80b1899a1dac3c889fb21f20ab494740959c5a025472482570162049c7278e51047a087471b41278162392404a82570156049c724851d0bce396c5858b09065e0bec71d40b19c92025412b851d016239441808e37047a13343b589ab17ad02c612b809501560d1c05882ff86ae0bfc73a43578b2a166471040b18b5e0f9c05883a4868f392448c8e64865f39ac2d18e1885ff168c70e4257812a376c12b832e85f7200c458846721c20bec17f83ef068e2502197ce49234e397416982d98442386a12bc0ab012a376c26e8e5305a616bc12b84db1cda386c39e83e703620e9c19783a485a739c42d18e1a84e338342d18df884af0f0439e423d9cb2168c70a421b9cda386c4618e3c838f14d47034095a4b60252075c52d0752211204ac21b012a02ac2d68e491bb603ac27d8e49015616b404a8ddb01d6071c0938356838f39242d680eb12e2144c7368e3d1c360af411e40eb89b614dc7168e650602397408a8e07027e1c0415e8e3c812b394c07580ab0b5a392404a8dda824f0c042968204820f05b489340958c7a041c7168e071cda2c345888094820f240c73240eb9ca602ac26f915b0782475433091bc815703ac12b80eb020e37240558e49038e37a40938bca83bf0f941cf41279bea077c0938df283bf39246fa8ded1bee0b4c39081851bc9071e6fa85b10a92142a083c0eb04ae03ac0558df51c92041c6fb8de90b3614c4270922d077e0aac15b82f905b21b1c1e784170885049e7248df70a620eac28a8694820f03ac6fa83631c9103ae0558e49020e03ac73b8ddf0a62387c2d1812704423982093ce1f024e116a0b5c3cb22e5049e73b85a31c9214c40b58e7303622f8408986f481d7041c0558e491bb603ac1c2827106da469c0e3852303be))) (q (q (ReplayFast.packedGroup 6 0x6c06481a30336006c05f8115044203bc2968719039a1dc447383cf24da3022064c017016a0d2405f811521660ffc22f872b03620f3c3ba926d059a09347cd40bf875e3e5205ac11b1f11020e00e801100a6020a04cc5991f35020e2408f9880770074008801700660b6401d80830132014c00d80b50b5a003c04040b5875e417a04cc16d0b3e471439390db00a6006c04c853505060a3466e834d20ad02661d790488107005c0298083013216b4279854b016e0f6482c40998902417a041c0830a6a0eca041c481209100ee00e801700660b6403d811b1ef5007601d8d7f0106005c008803b1b3200cc00b82d9003a014c00b803305b20d346d1401d80a600742cf809918de087c63b4099827a06940cf81ae803b014c63a85350f86133437187210ed61e0c00e40838076358203dc053002101d60298d92807700ec03a801700660b64008807b002200cc31e808f0022005c01982d9069a0206029905a80f7014c1a6907c80eb005c01982d9002200ec03d80bb00a601d47b5407b8076004400b803305b201ec02980810692020c0d480bb102e0e9c57c82bf0131000e21e926d07ce000a041c0bb0106026603a8c088107121c52c4081817601d47bd407b802e00cc16c803b0022014c1a68f8880eb0b94936403b8022005c01982d900f600ec03a80810a6a05b46828115046902060b683bd0506014c39a87390e66432c370876b0f0644148e2801d2072087c815407582da02046668ad715aa33ac08a840b1562432c891807505923362040c3bd027a014c83c926d048e0f9c8438081211100ee03d8011002e00cc31e803b19de020c047c349019214d40b681a303424372041c017002201ec01d8cef00a614d4008801700660b6466d926d048e0f9c6718ce50b32085a01dc07b02da004400b803305b218f409e8053010614d45a087350e721ccc88e90cb0dc21dac3c19105238a0074047834924a6043452d803b060e072438a408fa02249b41f390188107004400d813d002e00cc16c835d0a52059c123915b212a425c040c1b12306471203dccb10022005c0298f8f1ee2005c01982d906063e041a4807b24da2ebc1e783a70ec6239a03dc30315ca302200ec13d0606022c078801d053a0a6422781b1035a02d41fb8d9b0761010e1988980802335cc0218011002e00cc16c80810106023c7af840b00f63f42047c1151ebe05b429a8a7d011e443409c84590f060e5c45f872481073f7c2058f568103010c0088f5b1fea10ac09f8733220a48bc60f40119ae60204021801700660b640418ff7022a14dc0b9918f23622ac439d910d0e561c8c39381390b221e0c88290db01de3d7c09b81f70132400c2db85b5017e19bc505817912aa282450681f3002102fe21e8fec81332bb491e816e8107020404c8115231e46c48868ab10e76165c3958139071e0e541cb808305f205bc801409980863fda040c043002e00cc16c8d6b1fba045405f8f570e561c8c53e83bd0ed6441409c8cbd01de06a44c0881705f20cc41d3829d1f7901ee1a4863d1fd63d74936816d0a6a0f3c4738b9b21e62aa43b984510dce06da021c0810132005c0198fd3141635cc31e91b100f63d7c7fe842b027e17e439a8a7700860c1488e81b7849600ea03dcf5f00f63ff206dc5972005020604c801700660b646b98fd30102036c27989031fd9036e7f69005087a49b41e78003231e239c80187751349020626e853722b63d7c29a80812009000e576800307f10206185859d226901ee0b6838b01b60e549004033961e116c2d8804f084e11f40db807b06920204089804f1eb60b1401982cd1ea61dbc1df800f09d61ebc39e8f610a0a187c7b1407b8b620d241ec8fc502260afc52c807b0edd06de00b809c8133005c7f04033822a0d2415e81b700660b3204bc5b1068d02060b68081223a00ec04b8099224d020629a87350efe0204898417b8a5a147a05fcfdd1af23d5a04ec04f1fc1023e0b6872b0e720bda040c09d14b50106089844c802f13241358ed5099209ac6d1826b002e01047298b471ac6363c21f8341063e02048168f6b027e05b435f8735223a00ec0609204810309ac00b80411ca6363c040853b1f3202fc04780b7189d02fe82c80b7827e0e12047c2bf02260854395882e810335b47ac8081011e358c18f8fbe811f14ec7138629051239442058e4e81033d640b6863d1c2a358c6c782f91fd614bc09f80db0e721ccc3b591050f9a0a7414c80f10ab20fdc11185bf09490106135808f017e2d1c6b1843f096a08c404080411af60c746d0852f18de05ec5dd811309160694885404184d6023c05f8081046210fc5a38d63096a14ec0b680b7199e0c7467c80db0e6a432c55891c500822df48ad8cfe816f09ac04780bf010205b4118843f168e358c25a813d077a02dc18e84c7070a313a05bd02b016e40c461581b1083d020621f8b471ac612d417c8d5b19563dac18e8f97181205241438080846310fc5a38d63096a3d647df8d6d063a3fac2978422817f08c41358017011e02fc2d8843900360e941d1840308ca38b205fc4c91c29023e135808f066e2d1c6b1843f06820be425a8ab515ca302460e8c4d177605b45a383411ac60be4572843f096a0a4c1b780b7175204f462981b1232a03c48cb82bb05721c6438f83ad0ee2447486586e1056a00ec8e280bf08fe) (ReplayFast.packedGroup 6 0x439a164c2c920c907d60df81f4824b04841a341198232049224ec5950939095e2d08256878f0ea46e041cd895a0732196c4e706590c1e2ae8331017600941838980865b0cb41e3454f82da09322a6c34921f10a0e52c803f05050c6e18a831b00571cb40158212866b0b1419a4343a2460d0a2a5c535188d15268c2907c8a87165492f44b5896a3e622a0ce070a6639c2296c3190a9207a215cc52d0a620ae2296cc4b0a66301a293c48d08810c867c38ca71efe46ec190452380a20eaa1a1c76d0eee0d0a28fccef0a6a32c20d5c1ab0a6614bc81e41ab9ede14ac7bb40b1816206aa1c2c5a50b3240c2186c30d018906361c2818c81b7036c7f6425f8692097a1f7c3ef1fc114765a2852f0a6639aa252c04f094914662d190828a2b14bc29990be8857169421543639eb20ea47b04357857e296457c83890ee60e9c2c8836285330a641ab920685170a2c802451389023fb2288cfdb0b423f9a19fcfe30b2a3f9a0ebc1d7067d13f627e8f650a563d72287cc1d0b42309a213c341168e281216dc2db071e3d94651841b007e109c173450d869227e43aa450b8a663192217c0531f12461492f435786820d5a14cc2bf08762a3414c83a705f210ba1abc3570ec914065e18bbf22222f1a27ec5330a5e40021c1c31d08a1097e1c1825e89f714a426c846480df14cc03744f989a2136400740af8b4a166485640a9815e02a20f6c8e303da205a27ac3bf2282134c15541e381761b040f14489a496122452641f38a6607ca031c5330b46018a272c41305ad0e361d383a90719137e40b840f00b5136e18e8d628133169404c44d7809e381a14fc2bf24da0a7c5d741d58c12075210bc2170b3e3ee2267c1071d75131e0298fe087d30fa483e41ab83563da21c6c0011fa90b768c78fe0816314d4811408f934a02c43b5808f05ba0e3225dc13d1a0512d629790a6894b39942978e0688b30cc422c416b827e05ac26a449980a239c21f0cc0513b23df21c7d19307c23d5a18cc319071d0576622815d2109121e0298f64812b014404a44818b4a1684803447f8b4a16847b2447da00e14cc7af444da17a11347d4445fa08214cc7b8444da17a14ac7d9433f969a3fcc2ca8fee85e3482c18087670f021c9213dc5791195078e1df81e3220109be21d92070d322bd41aa84ad0582036410fc0a701760cfa0a2c3a90289041e75081071d2609ec10f8eeb1a6e09bc76483491d0605b402782f1166509be00b8e82843f11fc027821f04dd096615e845e820f3bb422682591d2609ec7508d3708fa3b241a481ff09023bac1298417020e3a0a240c2611d0511fe0278ddb0876094a23ecead17e20afc2d18465099a136410a4465857e117e8fa8771056649d487b42f1a4de09ba168c29d056a0be4178429f879e0a7a125c43b01762a2c05382c100e6026c125407d85a201f21ebcb471ac60d0417c8ae4871344d452c42599d422fc413d8e9307ae3b2429a8e831a6e0d2412c816d1dd2114c2cc83891db90a0e8a7803884d70c7427385390b62148413584b10505116e17586750aa90f5e1eb8e831d42005c22680171dda07fc2d187c30d9244c469b4459879646fa0c3d22d0c120b2c0468213030e0f942214451877e46fa1ebce8707ae03640278dca88930c7c05d81d9239a15f42f4837f0891113e08b8498889b3bb42998e9284770b1408b823b056105d626687750ed605d2178c34105e100d606080348857168c62a44278dca00e2190ca75150104be186816d02860c8409784fd09251096181896a802706940d180128847168c110441f86120372205c30301b9100e0298f1287ff04f409a43f782da12ca1f7c52d1ff90fa629690a684f709ec75043e78606461a111c2231e650f8629a85331fcd0ef602c8238876b06e410843b1809e39221c7c38f213102ae2cc80aa875b16bc26d4397879e0e7a1cac04f1ce10e4e0278e32871f14cc7c743858a5a14d47b7436f8b560f04112435d820245a40814239820208e40814347837245aa19bc5350a623dda18cc5350a623eca183c15301ad0c16296853121810bde8018595200d0bbe7fd85951ff10b967b085951ec90b262d185991b890aee296853120010a4e066829280c707fc03142b98a6a3052149c2930b2a164c8064293a012166c8054289a00216547ff42878b3e16647a84283876a0c62135c3b505dd01060748040832b165c0ca4237899e08da10bc63d042d0056236801483b714e40ed424d8a662cb2125c43b0849023618d808c846b14c4875401181d20042118c5311585089627683e8844714c47a742178b4642d20f9c1ff027a1fba0e6c4b1110106de0088ed4835f05f460d41ad822a4a2a0d5c5351ee1068609e8303232d067e11281aa8337014c7bd416f9f32059e0298f5e819340740298fbc816f47d42a690dc811f47d487c877107260ad2041cf5700f7014c7c4403b809e3d5a019c5350a11007602882d88023004400b803305b2007401d808300a6023c03d8535003602d41f78220816b0ebc6cf408f8236356a041c01d0076004402984811b4501ee08d8d92808704ec9458b9c80770074008801700660b6431e803b00f6023c0298083003602dc1d7907920f629f41de8139008633a2041c053016e120483d8c41098e33a4198855d01760b2c2be407b80760074008801700660b64041807b016a)) (q (ReplayFast.packedGroup 6 0x2c029802d1ae50076183801c812b014c7ee81ad1979002e29a925f00a635bc0d68c688013133c0038319012a139c00487c30d92002c670907100de3f4a020c041035a31b406e8c788083365406e8db2805b0a34909813d19b90056856907d215e150c6d1400b8016044c623925f1781002e3e19123251620bc63a4009860e148a003c00701d2041400a4007801207740058009068e133c003802d008208ec59b87c32246447c3d791050da610d425d910d23f22a041248ca3174649e40e282ac8083001c0058040805b3e1c7bd8f7d0a560ff408a91051502329c18f91a304c1002e0048347099e001c005802d01660c4c655848b181102ce077812901660adc079852b09fa30540bf8fb881e7447c55f9105081232d2077c44b0157447c88280ab0292122c0788c0103623042055cca3196613c45d1402d889200b2020c31f078613442f482f505e61222005c009099e001c7c38f7b0a560ff488281b308920d42004c009001615ac0b88fea8017133c005800902ba001c02084eb0796445422680aa808315a408a8927105e0a3439185150a6613f4882818518c100260058041099d001626a86c90e420e2c297813f001206b400280f302d60664634400980120ffc638404181de01041288119a15e168c7f640ef890204fc1c584d50e420da2005c00b012a133c853844b124e1f0c891857b105d002e267800b012b075c0598352801714bc09f838b09aa1c84917800b01660502005c5011765001e00381dd01de001c43683470f86448c88f87af220a1b4c59b84cf00163dec7ca8f592166045493c8ab1039207141568c08801703bc0038347099e002c436812923460be41bb83cb00620b5c20988e30add002e436911f220a09842b6809500163d5c60381851f21002e2b684350836445c5d891f50ee2447c3d791050da6128c16291e900160f4408c8f5e812b3d947db8185182900266d981ff1add001e07784cf012a010400484eb079604a48d1837705ae1044003815da13e3fac21190aa800f04fc12885910bb617840d480068013075c0ae909f189e4164004907a82bb075c0208250812b03bc0ae83cb0252468c1bb82d7096e1044209833b046e238c04a415d81de21b426781d7223e441422d82b106ca05747ef81b1211d116e436911f220a04fc1c58369a45e159a1b2c56506ca0df41a48bbf001236aa1b2d0b700123182158d063051a362a077c0ef068e138443684cf05623dec2b18f88856321b48fa877109c20ac409480b3056e0d9492689d286cb30147aa84c11f090ac6436911f220a098402982a79aaa497c7ab42619f0630142788f5482ff044c57440ef899e21b407780b302520adc8d182f902fd06d67e88d8b20da0984835417f86a61f0c8fa86c90ee205040da82b1044e05fc6d0854f1fd505fe8fa877102fe4934848414186a6447c882813f071648bc1b440ef90da133c0eb84e101de03140da851b099a1e0c8fa87710282249a0dacfd11b16099c83641b395c648bc602417f899a1e0c24d82270fb103be27080c520f6368492f9058818b1f0c364911f0f62441427084f7027e0e2c9178bc3178e2af45dc845b018a127423a836502fe06d40d988668157010c2d2850f0ad6272c4f082a6806310d488f84bb220a1ebc05583cb0252468c01882b706761414236861d15ee177a055c0ab1502210c07740ab9746328c0558cb28adf126406e8ace8adb014c7ad456b8b42169480045699fea36ac13390b68acf2ef45e38423176512ee6058fa1091632b2021c043097604ec9458c728977484c14684ba8087447c882813f071648bc02145658b2e168485f4563a4be356a2aad25f1aa912f68698d6a86e3434c6b442db86e2080c0518f9900a635547ab8a0b180246c416d42cb864e0b2c8ed437184060dc41c7805322ad0dc6101837120fa15546d143718406014c6b985551fc1080e2778370802b077400a81d709de080c6d0831321a5080e101844b80a613f218dc31b08964324165872c814b0294056805900aa12f403c451b80a63f7a24dc41b0e49108692e92588723099c6d142eba1a635ca134c05300a23862101c4ef00a6434c6b841058936133c29f8015020a075c1018aff1ab635b40ff804f051e348c2248c6e840711146d4412b83fe2e4a00ac015025505de7ed8177100a0e42082c20305d636a40eb853f10da356c6c38da51b3e35b4134867521ae07fc3b890cb0f6e44fc3298bbb23d2482408b82c5020a188428242eb840614fc43684ef03ae36a46ad8d931b4a35b433a82eb03fe435c02787cd21b6348c365813518de04e42ac4203888a36640298a0b06f905de7ac8fef1fb63854101842102ed11160298d76835f3f2c7f281af1fb90f0e8f98449222a11141e182d68477146c27e41f5a3ea1dc436a90cb0ac607c40cd81f500a605f460441f58476304a0f8cf591ec630047b0844f1ea9063e84e908b1fce07c4625412ba1a2437c0fa818f0255158e2af8f5a8ac3014c83c455f80a63e522aec0531fcd126e267849b02dd146e0298312802b0f2c09490df234606fc28d80150bbd126e24d83530a5e13bc869449b89de126c0eb855b82da14bc55792128ab303fc08f8ed68aab05b427780c70aa9155e27787da8aab075c3ed45538272043c24942578a62095a23fc5970289108e29984228437005c10d434788fe) (ReplayFast.packedGroup 6 0x12ac6df406983d212ac7d8404b8b5213cc065862d078a0c4410886a301aa184c025807c80c300141a24007800e020402e8053009e394c6b18b4705f20d045728c5080bb00140fc402b8a7610fc6b18b4715ea0d5424b84ad043d001e271802b000e066c3ed83f0800f0014003802b09c6017c02e87db1afe368c29a8dbd011e36fa02ec53709c6456a015c4e300f600ac01cd0d31b31001e0f484e3000a001c01c84e300ba1f6c0c0405da1ae1e040298f6b1ab605ec7cb4049824a138c2618558808b3dac7cb8b431811001e27181e91f1e434c03a4005800a004400383af09de133a01dc011099d001e01d80071fa5010e0228d6a8083014c7bd852f20b100ee003808080733e04017c7db1b19001e0028011099e00ec00380af01b500b67f185971fb5001e0028011099e10842778007060e074c0168ae7054e01ac6b9402d8842001c18380050022133c0e98181005e155c016402f89de01ec869852f0a360fa2003c0050022133c01d80071ae6001400884cf0076001c21084ef008600e43148b47005e0d04020855b02da3fd42298c20807310840028011099e00ec0038043007201242ab8040809300e421080050022133c01d800700863f747f28fe31fb6113c60d4039800a0044267803b000e108402180490692155c7ac8ca318023d8c01f830b0ee61b9c8d880388093001400884cf09de306c65e8f57007e05b402282cb009205cc2138179109101161f780448087001400884cf00760174314804280bb001400884cf09de0b7402a85570aa9015625e8f56808b434c7ab403b8b5201840434007800a01540348007008a014c01d400780d201540028011099e001c314805d0aae1584029908120fe0cd4620405d80d201540028011099e01740298f9d1f360cd46044007811a001400884cf09de001c869408d800e01540fa8069830202340348629000a004426784ef00a61524869408d80d218a404a4069800a108402180690301010e6b1831500860d545a34069800a004426784ef03d201a202ac0050022133c210808d005e02640c0402f824a13bc21f8d6306360c745a3848f092e02b405382090472015458a402d805a00ba04cc0050022133c0b9809501320b2c024805302da05e483e8349085a212204cc4ef03d2434a04ac0050022133c277842e811b06040028011099e13bc27991030b5a14b486984f30a5a00ba043c3cb04490186277806080d7001400884cf09de028c57390d280d3434c0f4925f1f1d01861e5812921be06fc93f405d89de014c05f403b977600ec6d340458022133c27780530169010e2d684ad08661a8443f4009858a0022020c1f11eb500ee19a8da4805f01ec277925e805b014c1f4400f8132003a015c0530a91003e7ac85971ec1002e0ab8360800f12d40298ae6800b001c002927b00160c7c27780a310da003c2c883bf239e0ddc17c86c1008200b401d802b005e0dc402790d31a4100b61df802d11c500ae003800509de49ec005831f014621b40078591077e473c15b82f9005600ea020c007000a0efc8e7927b06ee002c0ea80a307ca110c2188417063e13bc436800f0b220be4363803b90da392401d804f097900be6fe80431f0d00ae8fa86c70ee2105c1cb82b2801700142778007077e473c93d837700160b5c20a802d00c2101422184b7039e017405081bd013e0294020800f0632070c20b81a90b220be4363831923ea1efc86581af0e82063c0d381ff1f1d002e0028007077e49ec8e783770082002c19d846f005e01b402e400b824a0efc8e7927b06ee13bc20a86c109f20cb401582df02e6011400580f9039e01ac0698264808b13bc2538157008a03fa021c235009e1e0c7e882811fa901061df808d01b2073c0c3802c80630b942d185991f6d00be1c083b906ee00ba002c0070d820efc002845105f60c9c13c8031005a0b5c08880e300ba2a2c202827d013e01e2018c007000a114418e832d064e00ac1f2844308620eac18c80410139002e21881de800b133c003800b000a010c25c84b10062078c194844709e9010e00280070016133c1df802d00ba00c40f180bd010e134c1d0914107ca111a018c007077e21b4360873d0526010c018402f87722bac2214005800e1b0400584cf09f20efc04680d901f22d4c1498095062a0a941dc8291056e0dfc1e785e902c2073c03480ab04022b8c00289011076273c017813a81570acc3b891f509fa013c28e409581b2023436083bf005a044403081cf050a200418f926a805b0efc272838105520a94269802c800b0c8400281b4805b08fc8a0400b899e001c1df86c107b216442708415030e00b407780c50156025400540ef800e061c4364087877e0aac154837705ae12dc2578a8b010e101419d88e3123902ce073833e812b013c0f183aa80830efc8b982f907b21644096402d899e00b402080951fa2097c6b84095899e02541918c3b098241aa04ac4cf1b7236dc2838bbe808314c415d830518c2141c85f402d9fbe423c62285072121007628885a50a3100560428060801300fc24a82cc800f001c16d800880170a9c7aa400982de00243148006801300248ab800709ce41f4005812923460adc17c905b055e368a005c01520b5002600484cf000e139c00591a308b20be418c8481012a010492f802c80170024267800709ce075c18c801d012a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c6b3402f80a63f22015c00506b1009e00280c8801f001c002802709d221b4007805f005e00ac030824319f603740758d1680c3138c2748007084a018486b84cd0d8e436c3dc876b046227bc84f82bd20b1018685590a5025e36a2017c4e3005e33a46788ceb07521ffc5d3402f89d2001c017908320fe41ec0a1830c805f001c274806101d2435c26690db0ed600bc69a812b1fc500be27480e908fe27ec68d82bd005d018684d847f2125017e0028007004e003c27480e900be01848198b8f199e1dec8164061800e00140308cd50486335c20d82c321fe07fc9304061800e001482084e901d203741848053169d017e00380e9000a33348148d49051e07fc7de400f89d2138c007805f1f123e5c7ca821d1ef5017e274886d00d200ac02f8243196608f465b405f89d203747db847f1f59003e7b78f691ed6003c652405d860601ea013c05f00ba009c7e68fcb1976001c1c7842480bf001c02e838f004e017c7f78fe3084a331a02fc007071e017c8698fed071e35ac12b84251991017e7b28f5704ae3d6202ec05f00a6001c8ab805d21aa48dc126405da1a636a2013c05d00ed003e20f8f76800f003c264800680273d547e78cbb1ad204bc7e84007802613b4003801b01b5003e00780271fa500b61a184c4801f001c013800f0146009c03b400f805a01840138007002613a4271809f002613b40078006805b001c00984ed0059018600984ed000e001404a40278036004e0038591000a026404b8061004e10e429083b7002601f47ea859304a63f5a03ec013099602ac4c183cf0a420e9c29d915b00fa11547a9401383f616642cf84cb0025009e00385910132018401380a51fa502ae80285932005029600380990b22018401380051f8a028e6118fe10996282c1ab4027800e167c2cc90c3000e02640028599207e028c84a80a505f20c0485d853702b2456c8ae8197004d02962658204814716642cf84cb0146004e7da80131b85028e84a80a31a2101861e080610449028e18182048133001c04c80db037e132c7af80a180ea35ca016c02d0b4a166483f409f9fda3ff47fb8301057a0a5a04cc099037e001c26585a5013e01d46d1409f8b4a3e6204cc00701b602bc0034095870a101c7df4091812a3f4a03ecee313060f3c21c853b0b620f8c305821310fe19c418b81f7093e0d041b982b502c615c2003c0070992026403e84e9000e00140488fbb1f9609047e8409d9efe0c041f04099813201f427184e9000e16c404e809107de14346b78175060235c204ec09900fa138c27480070b6202441f782591fb902660028fc50123006c03e408b800a006c7de40818606350c045407f822e01fc199407d80fa02040484095809e38f2048d04f21a63632047c3b105b9020603e8007000a020429a80b105ba013c7248baf24da0e9c1e791a1057e152a040c07d000a020400385b108ca434c5e0408da1a62cfa043c0050103434c6bf407d9f02001c0028f7100fa0b74040926d079e2ebc1d3834d11c2147c7c788e706061d8a040c3b1009e071a03ec005000e16c47b88465181d01862d883c123aa434486f81bf01ea17843308090808b01147bd400780c2001c7f6407b88ee447a034cf8d1f220514654406180fa01ec00380691ebe01841c68d691f9e05b42418c1880c301846b98ff720060af41d4805115f2109c70d406980fa01ec0038fd300d213a429b915b20060a2c61140698b52437c0df806880fb01ec003807d09da138c7af80810a5e3fd46b88fff02da0ea42418c208103447c87480811ade35a44ff8d7481031f0c8918ff70666308a03ec0071ebe2b9c175407b800e01de0028fc480eb04042a9810280d70f7c60b92151f8101067c490d31b2500ae18083030485001e040805d008200ac003805f00a6428415e85370a9248dc035811718a101ae08482150e55012e3c68a25144e083a020c02b09d2001c025804123ea434c02990a11b4e05f45dd40618b52437c0df8685000246dc1e280de809700ac2748537000e16b4020804b00c206a40df81b9223e434c3d88075021e03fc0a8815700d61a8c334867300ee119c08b83cf00a607440d486150c3a170c629407780a6367a03ad11f0f6247d43db85e709d214dc29f91f9221a070c0e28dad21c20af4233847b0a0a140c1e7861d07e615e41af87c10c2a1f4c3eb86a30f3e1fe40ab83db059e189a030c00709d2040408781030272124c0b2853f23ea447c266910d0f6e43a46d690e1057a119c23d850324d20d7c3e087d30f160d2c4f78bac8097010401584e9000a434c0298d7a808300ac0038061008206fc2af8faf1f32303c1d487fe808301842748101021e3e8c26682bd24d2303a017d051209a11fc66c402b809601040178005005500be0258f810036434c0178d848097006c002804b005700ac03b406b869e01da025c007009601ac0f487c30d92043c07f813903d206048f58f8f0abe0d24870406b800a07a4886818102da01d2025c005031a1f0c364804b021e03fc09c8005031206340998f70809706248864007800e437c0df85a9009601a634280b9236d012e0038005009601a401590df021e434409c8339094a01aa025d0df023e06fc09284e3009501d6029804480d3001c86f811f021e434409c81bf024a138c002804b00d101160228f8880d307a4034806b8926) (ReplayFast.packedGroup 6 0x14401c8375010e010601c8040805f012c0174041800a3dc2016c59105de00b40344039807235cc01c800708fa01040b68039000e031c17b90d280833d7c01cc00d00a200e400380410092013c17f4049800e02342998394808713ec1ea404189ae00e6006804306de00e40038041001e017c21d838f00aa0124030829305921cf40b683a700ba30642418fce80bb0d241ab8b13183d0126021800d06de001c020800f00be10ec01c8055071e105c01880491ea900e6006800700860104007805f08760dbc01c805d00fa01842cc85a320e90186003806080fb010c020800d000e003c02f843b0072017429a836f00fa0b242cc85a306920d5c633407d800e010c020800f00c3017c20b91fd0a6a0034003805f0876105c869809f0f8643e409c81590d92089c114813480bb010c020800d000e003c02f843b0072105c1b7803106321334024876b013a056404f4049801a0dbc00391f50a9a01f43db8bb11aba05640b2837909f609ea01cc00d06de001c073805d1f1e00e43f082b90a6601fc8454043801a001c02880410ab20124015805f0272056420b843b10da033c8f081f700c201ec0218a67060204d414490d48087001c059804280f721b47ab803100fa3d52030c00710da14f4030807b011646647c0408b80fa299c18092131b6901f62a68bb11686357a03dc00710da46647c740758b2a434a034cc250b2a309a02ac007071e02cc02a405d9ef241541338d848083001c006802f00a201045058f5f1fa6308c6b98cc502da0a0a020c007001a010402e90711f02099c6c6405d8632017415f835706920b241f38c7480c3164424880cc80bb303c5e082a118c901461e081bf05da019a020c0071f1e42641338d98805f10ec545804103b600ba022c4a108de01cc053404188760f94160839f045e02b4053825507d900be21d826f09b2009e1d283a300e60ef4053401583720052006c007001a075c0df84cb068e13b403a89cb023100360068fed004e0034003802f072236a2017c00d000e457c0b680b6804f3e64006c167001a014c003847d037e13b4050400d800e0014013800d008214cc0174041800a003402980271ace434c00284e300d50036003800d00a611f2006c027001a014c00380050082012c3df87c3099a1eec891876b008a05b48699213221a138c09c810f01fa06a4028805d184e2c64610405d867a27ea028cc2506663fe2022cbb31aea093c6b440418f7e13343dd876b05d613a42718041075227ec14e804502da484c8868139021e03f40d481950eae13fc2a88ff4808b35bc3ff8bb280833ffc66382e91ae9009e00280531ea60d8c0028f53000e11f460090f7057e3d52007c27f04fa06f40aa8b54801b01140138007001a4344007815910da04e400280411fb63efc7f98feb0602042a020c045004e001c00690d1001e056443684ed005604e40df804f0f861b2409a81f70082211a022c027000a0034868800f02b20112013c007001a4344007815910da13b40158139037e001401380530f86435c36487811fc204d40fb8041081a07f4180911309363882020c81700be47841e48526804f001c00690d1001e056400280531ea63d5c7b285471eb9003e0138fed001a001c013915721a204e400784790081003e003802722ae003c00690d1027206fc0028cab00ba3daa020c007004e455c007800d21a204e40df8005206601746804027801e009c29a800d21be043c8688139092601040288061081631a2030c00d21a204e40078027008201dc028c53508f1010600780270a6a001c0028053199210947e44027801a003c8688139000a018420d853100a63d4c6518c010606487c3be86db23363552007c00d21a204e40038083001e455c7ed84792105003e041800d21be043c8688139012e14cc24980531ad50036003800f004e138c274886d001a010400284cd00d21dac028801b02ee3faa028d033215642949058c548083006c7ed400d800e009c274886d001e014400684e9000e00140348499083647f4134400d80820144003802709d221b4007800d01d200143df87c321ae2014364878100d21074206813514b61b1c09b835b02d2053432a849880d301a40de80fb013d0146013805100363f8a028c007004e13a443687bf0f76003c04580050752014472480690352171c02983d280d3205c02d840f079a1184234805f02aa2602020c02709d20014022804109d2138c432800710da13343b580691f6e106c03d406980fa106c7d68fa724163052020c00500363d4a013c041004e3fb2020c0690082009c04c800f03fe14cc0158007009e1f0c36481350272394c04fc05f1302105c8f84041804e01a404c85330081009e01380690132131c007809f0146056456482451301028e20d805323fa3ffa04fc09f02ca052c0d4810f083614cc1fe837d0fb613340ca90e90f2227ec94791f90bde030a04fc05308360f1c3ed8d70813301a400380992106001c3ed8da8813301a404b80070fb6111204bc0070ab901f61e381271efd01a6007800700d2455c7c48f5900fa056486b8781009e38044c082f91ef6494c6ad407d80d20014022406980d2009c432841b0a62014c7b081271ea901ee0298f5d078e3d82034c0071f3e0186003848680bf02ec9068a64805706f40aa8102804f0014817802700560014003833721a6)) (q (ReplayFast.packedGroup 6 0x1e605d857c80e70284041407180b200bc00f827304ee057c03982090a6e4784131830700e216a4518407184ea09cc017800f0382032a02cc02f003e09cc13b815f064a07643c6401f80e2007c2a2805a803f00bc2678139001e02ec03c81a9003e0a1404281bb02be238c18383a710d60f3425f857d05f2465c04a806a803f00bc03c81a900e204e405d81c104224a4400f80d10136003c02c821308c6017c018807c80b30be401784cf097201cc0188f331a9e0164072808a80e7003c039407980e2016e032805a80e7110402f4071801e04e405d91e1014e07dc116820d082e10fc0188f3300e647fa036c00700f900be003802580fa003e125834d00da0edc1dd83bf017600940e68213019a04e403880071e66053c0aa8d4f001e105c017807923c207dc039407980ca033c1da805a805f3bcc77e8bf3005e3bd2039c07f1a9d01c603683bf017600940e683c1004a0edc1dd8213019a0d34038805b22b207bc05d81e500f201cc13a81a9099e04e407887210d52023c30a829280f3024c053407180ca47841168d89041900961a683c1076e0eec1df83a70176034c09c815902b6054c267805f0d1e10c41ce839b0656009416a80d7250e01c413a80cf04ba048c8f0807904b6186c1498afb0a4a023c02187210ed603c406a80ed053611744b78113151a3c8a06ac4cf07d603b2038c159099e054c0ad8139041a08448f0808500e2016c0d481ef0c2e0a4c03540d3869a260476b832b04ee10c4068822e819b12141bd898080db238c05d806d090a2604032837b014e10c421489da80db2ebc40b823300be105c09c88e300ca01b48f083a100ce07dc2c881ed000e3ccc0ac8d4f019a01fe03f87390f06016404340cd9dfa445c77a40cb902e2c6c02d401f817600940c88980801f007c02f84e3001d031e2cc85a31e9a091c78040c38692030a011c0c51a9d00260048022801b002400640c58012097a061c00906ad02fe004925e817b00243aa40b98012143205bc00907fd02d600480f68167002405b40b180120eca057c0090a1102ae004819e814b002425440a38012494a050c0092331027e0048220813b002486e409980122e6a04bc009100502460048aa6811f00243e1408d8012435a045c00905c5021e00482e680ff002409a407b801204da03bc009071101d65b3813f107d01ae0048a7a80bb002423240599e4e0d247994055801247da021c009099900ee0049186805700248fa401f8056017a00bc0311a9d00560218ef480130054004801f002e071a00fc009002a023a00bc04f05b9005600a800900ba150200ac075002a09b41a08521074e09ac0048055003e25cc04840158012496492e8009802a016403580090076005a02cc01700963bfa00bc319002b016400b845f000a005202cc01700b201dc029916c80ef015429482992355016616e847d002f005c02c406b8a6a3cca004c009000e005402cc4c900f900560438efe8013001c111800900ea01640a88157069e033c056806b0029016600380590446002403a84e9020603fc08f834f037a005400580cf015a01ae21e806a80b3001c111800900ea13a41ae807724da2ebc03980590b7101de03b8053002901ae0298076802b3c1c29a8ef08013001c03a805500fe043c0f5812102ca01ac03d80150a6a323c77d80091de9005603a8165000e015464b8f2f1e0e022c78882c704161b543b2829b074e0052045c05500ea05940038c97007e475c09c8f1f058a1b7402982f924f601da035c08b00ea080c264800700aa02341eb806a811b01d490d8050811701d4101807f03d60594090810f000e00541d3808b1de614cc78e408b80aa02342998ca11e8e022c6a9408d991e3bec69f808b841627341b340878a663d3a03fc07509d2491203ec4731e1901ee69f85351a8d01de8c48ef880eb01d429781e9217a005c7a44075889a07a477f8017800e005a035cf0500d3014c790405597fe0154018c0110061018627983ac80bb013c23e40558a16303a028c4c909b63c4a025c011000e041c31e8042806b004401a4049800e3a8c008901a807b14cc01e87c3039607fc364874508ae21a2021c0071d1600447c3403d8a66008a018c007099d008e7e98077006a004401180350022144c01a803100220f0439e8c5c806301dc01a8011007a008e26690d7223e436c882804300622ecc011836b184e12cc5e74043998a04f49098d72807b00d400882f6806b001c08340238176435c86d84cd0dd205b49099131027207dc01191e1007a00d2020c3cf074e0b42018c113057e145c070402f857e051a016c5370b624632009cc010b463052006c0430999001e01784e309d213b4269800d000e001402484fd005a010400980311eaa3f3c10081e1183100c601884d30f8611943648c01179e0fdc6134041976635a41648464805b3f247e3859500d5004e017800d0262001c27484fd09c613b426980050026003c02f841700f605b40168fcf18323f441788fca805b00b428684651835004e27e8013008200c6018816d0059012600d802e808313343b580410692306c7ef82a31979010602087d907121f1423840419f7a3f2c1c48c1a80730f940688078805f00e40038005005e3d4c7e48d6707be14cc06380751f8d00be01c800d000e00140208049031606ac299802f072501260028007001a) (ReplayFast.packedGroup 5 0x947994065803a133a02dc04700b5017e73e800f192a29ac7a686c10b564754787808108763cca02dc05b00f61cd48658f4f021a068c04e405b83fe3d3c0d2800a80b30014751402b80561dc4903869908760d0417c82b5070e0242028c3490eee1e1404788e7010e16441fa404d861e079a01fc00f193900f60078ba08077003c64940378006353a01acde907aa2f2a019c59b007900b6215850e805302c4004401f800e086a00cc0071e65002e059800880070efc06285910742007c1d140018002014c00c40018062000c26e85370016006400084c9168e01448ad8f43068201dc5fe401980623c32005c0310031000e0148003099200c400c80011e060b8478540038016006400380111d32000a00cc02d1e09002e01a8f0d00a600d40008d6305f22d1c1a08051156a3cea001c007036d000600780031e66353c00080c1005a0d24014801908060c0c051877f223a00dc029803280033ccc6a78003000200ec016801900a6002a00cc02d24da091c1e78f4d0b3202f2005c34909d200a4789830301462ad43be8f3b0db6049400c800b015100ee7998d4f005a0d2420b80870efe1dc421e802900a63c4c1978bfc80330064019c03f17f9000e799800300590006799802d0002000e31e808900a6326420c85b10b3202e46a740019e66006c02984cf00023cfc01485370b6201840018287015e3c62000c02900663d3400082471e2500ce01680290b3206c40198303012e3cec2d880ae800300041d38303053a02d43b3841721b62bb40fb80b71dfd00ce17e806a805f0c0c01d402d80d2013473e80291e1e16c42648baf087a49b40168f33074e3bd40178c95060600cc7a683f90c163cac2cf809080671664019404d80523c3c0298f2109922ebc79983a71dea01340d0800f192901360d883991e9900a610c8029000a01a40028f0c80530014014836d1e9900a627384db1e66086401480bf1a9d00a62cb8b488017081c104800a804b353c2d883bf22820e8400fc3cf082e026200ec1130155003e0078485019a007400f805b23c211ac026401f804a007400780cd1302121400f8463042612348f083dd04ee0132012c00f005e137c01288e3078a00a476b4025804a01948f04025803a003c26f83dd04ee3b5a00fc01d14ca08ac02f401d80620092007c01f04e6003c532820900bd003e02c802f0272003c20b8071091a10dc8f081f700f20be4267807d03520074533834700d5007600e807280fb003c017813900b2105c038848d23c207dc03c82f9003e09cc13b815f066210dc40b83a700fa007404880c880fb299c1a3809106b101e603884b100f101c603884b908c6))) (q (q (ReplayFast.packedGroup 4 0x332c80b81f32035003667080b520a207cc82a4005801e002c00080110026001464a8f0f001a046c3c2876d002d0016002804900c6332a009c0591cf90046267800f001600040098c9519ca00440198ce68027002c000800d0f0a1db400a8baf002e004c2d591d500ce020421d82950066415200bcf4f00de1ccc882805e802b0f04009c193011d002e0008e8b001e329c0058f671dea00542d180131f0a072c0528c0480271cf412983a7082e10ec05a8f788017001477a4001899e000400580ab0226004c0028c0280270004005804b002610ec1298217008600ac3ba876b09b20e9402083a28027002c05581130002012c0098c070156044c0468781002e0c0c0518020802f003c5d1400b9dfe000600d8001099e002c1fd8ee31e9e018c01f400b8002133c6a78f3300160144006c7210d92292c0ce80b68017353c01e80c3006e00ea000c00102da133c01880ab02262f1c007806317390006000800b000200340258013001e00145d18c0300aa072c60985af04a602bc21d8c068017002c0d281a3219e01ea000c00d099e2fcc0078017099200041238f3300ea3d3437d8b40802f011c7a7400d80ca005c00780c7191e003477980d900463cca006c2bf005e0034799401780ca016c012829f09923ccc0008f170076047400b40258992) (ReplayFast.packedGroup 3 0x2a2c005869915ea00343628213073e0b0405680a708d6013402b8038801b10ec022400b801e10ec26c8539004d001600080070305000602780011c7a041c02780011be2013c000801f05a60004027801f000a006c20a82d90016027c006840d1c5205ac03085391c5500360278001000a16bc02e8bdc801716bc6f18dfb003e09c402e8bcc800b013c00080051c16378c0e5859f014a2f32002c04f00020b642648001009e00147a78e770052349a002c001009e100416c81ff000a05ac6f783830a72379c01a8042800b000402780331cdd0006267801b000a1054007800b00021cf412983a70782105c21d843d001a)) (q (ReplayFast.packedGroup 2 0x1b24007806f175100360188006800b0014003400b800201b426740038012014c0014009800205ba003cf0d00a6000479f400380123c32000c003000200160048f5e80073c34000c001000e353c00280190016000c00080071a9e001400c800b1e32030c5ff400b8002001c7934005800a000400d84c90876) (ReplayFast.packedGroup 0 0x58007000a007400680050012002c0008003005a31540278bd7011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28261 : (runProg 6 (evenMask 217) (s28261,get4 s28261 0) p28261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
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
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28261 := ⟨⟨⟨⟨⟨⟨Z158,Z3868,(R Z7726 u89 89),Z158⟩,⟨Z1485,Z5543,Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3031,(R Z7427 u85 85),Z3031,Z3031⟩⟩,⟨⟨(R Z590 u11 11),Z5060,Z7801,(R Z590 u11 11)⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R Z6937 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3182,(R Z7494 u83 83),Z3182,Z3182⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5211,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1930,(R Z6315 u99 99),Z1930,Z1930⟩,⟨(R (R Z2650 u50 50) u51 51),Z7021,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3452,(R (R Z7577 u83 83) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1212 32),Z5387,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),Z6643,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2864 u55 55),(R Z7134 u71 71),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3665,(R (R (R (R Z7656 u55 55) u85 85) u99 99) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z293,Z3886,Z7743,Z293⟩,⟨(R u32 Z1531 32),Z5586,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2315,(R (R Z6834 u68 68) u89 89),Z2315,Z2315⟩,⟨Z3066,(R Z7443 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z654,Z5087,(R (R Z7819 u55 55) u119 119),Z654⟩,⟨Z1750,Z5848,Z1750,Z1750⟩,⟨(R u48 Z2460 48),(R Z6970 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3249,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3249,Z3249⟩⟩,⟨⟨Z1030,Z5272,Z1030,Z1030⟩,⟨Z1958,Z6376,Z1958,Z1958⟩,⟨Z2677,(R (R Z7073 u71 71) u99 99),Z2677,Z2677⟩,⟨Z3496,(R (R Z7598 u83 83) u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u9 Z1266 9),Z5409,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6718 u68 68) u83 83),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u49 Z2910 49),(R Z7153 u71 71),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3719,(R Z7673 u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z377,Z4808,(R (R Z7765 u55 55) u119 119),Z377⟩,⟨(R u32 Z1573 32),Z5703,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R Z6856 u68 68),Z2342,Z2342⟩,⟨Z3107,(R Z7459 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z724,Z5146,Z7848,Z724⟩,⟨Z1824,(R Z5970 u68 68),Z1824,Z1824⟩,⟨(R u112 Z2482 112),(R Z6986 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3318,(R Z7538 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z1104,Z5304,Z1104,Z1104⟩,⟨Z1977,(R Z6494 u89 89),Z1977,Z1977⟩,⟨Z2736,(R (R (R Z7096 u71 71) u83 83) u89 89),Z2736,Z2736⟩,⟨Z3559,(R Z7615 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R Z1355 u89 89),Z5438,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2172 74),(R (R (R (R Z6744 u55 55) u68 68) u71 71) u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2967 u50 50),(R (R (R Z7169 u55 55) u71 71) u119 119),(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3773,(R Z7691 u89 89),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4892,(R Z7781 u99 99),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1607 96),Z5748,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R Z6877 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3139,Z7477,Z3139,Z3139⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5183,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1885,(R (R Z6117 u71 71) u83 83),Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R (R (R Z7005 u55 55) u99 99) u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3378,Z7556,Z3378,Z3378⟩⟩,⟨⟨(R Z1144 u85 85),Z5339,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6573 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2771,(R (R (R (R Z7114 u55 55) u71 71) u85 85) u119 119),Z2771,Z2771⟩,⟨Z3620,(R (R Z7640 u85 85) u89 89),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1431 32),Z5470,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2219 75),(R Z6791 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2996,Z7410,Z2996,Z2996⟩,⟨Z3842,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3874,(R Z7730 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1508,Z5559,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R (R Z6822 u68 68) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3035,(R Z7431 u85 85),Z3035,Z3035⟩⟩,⟨⟨Z618,Z5066,Z7806,Z618⟩,⟨(R u96 Z1654 96),Z5807,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6951,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3193,(R Z7502 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5236,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1934,Z6329,Z1934,Z1934⟩,⟨Z2662,Z7025,Z2662,Z2662⟩,⟨Z3458,(R (R Z7581 u83 83) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1221 32),Z5393,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2086,(R (R Z6676 u55 55) u119 119),Z2086,Z2086⟩,⟨Z2879,(R (R Z7139 u71 71) u99 99),Z2879,Z2879⟩,⟨Z3677,(R Z7660 u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4764,Z7747,(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),Z5621,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,(R Z6840 u68 68),Z2328,Z2328⟩,⟨Z3077,Z7447,Z3077,Z3077⟩⟩,⟨⟨(R Z667 u73 73),Z5108,Z7824,(R Z667 u73 73)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5856,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2469 48),(R Z6974 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3260,Z7525,Z3260,Z3260⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5286,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨Z1963,(R (R (R Z6436 u55 55) u83 83) u119 119),Z1963,Z1963⟩,⟨Z2681,(R (R Z7084 u71 71) u89 89),Z2681,Z2681⟩,⟨Z3503,(R (R Z7602 u83 83) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z1307,Z5414,Z1307,Z1307⟩,⟨Z2144,(R Z6724 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2924 113),(R Z7157 u71 71),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3756,(R (R (R Z7678 u55 55) u85 85) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z4818,(R Z7769 u99 99),(R (R Z401 u68 68) u71 71)⟩,⟨(R u32 Z1577 32),Z5715,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,(R Z6860 u68 68),Z2346,Z2346⟩,⟨Z3114,(R (R Z7464 u55 55) u119 119),Z3114,Z3114⟩⟩,⟨⟨(R Z747 u11 11),Z5156,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1843,(R Z6006 u68 68),Z1843,Z1843⟩,⟨(R u112 Z2487 112),(R Z6991 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3328,(R (R Z7542 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z1114,Z5309,Z1114,Z1114⟩,⟨Z1990,(R Z6516 u89 89),Z1990,Z1990⟩,⟨Z2744,(R (R Z7100 u71 71) u83 83),Z2744,Z2744⟩,⟨Z3572,(R (R (R Z7623 u55 55) u83 83) u119 119),Z3572,Z3572⟩⟩,⟨⟨Z1371,Z5445,Z1371,Z1371⟩,⟨(R u74 Z2181 74),(R Z6779 u68 68),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2973,(R Z7398 u83 83),Z2973,Z2973⟩,⟨Z3799,(R Z7696 u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u75 Z545 75),Z4916,(R Z7788 u99 99),(R u75 Z545 75)⟩,⟨(R u32 Z1635 32),Z5758,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),(R (R Z6890 u71 71) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3153,Z7481,Z3153,Z3153⟩⟩,⟨⟨Z883,Z5188,Z883,Z883⟩,⟨Z1899,(R (R Z6123 u71 71) u85 85),Z1899,Z1899⟩,⟨(R u113 Z2555 113),Z7009,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3388,(R (R Z7561 u55 55) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z1149,Z5361,Z1149,Z1149⟩,⟨(R u48 Z2047 48),(R (R (R Z6586 u55 55) u99 99) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2777,(R (R (R Z7119 u71 71) u89 89) u99 99),Z2777,Z2777⟩,⟨Z3637,(R Z7644 u85 85),Z3637,Z3637⟩⟩,⟨⟨(R u96 Z1446 96),Z5479,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2234 75),(R Z6798 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3000,(R (R Z7414 u83 83) u99 99),Z3000,Z3000⟩,⟨Z3849,(R Z7712 u89 89),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z3878,(R Z7734 u99 99),Z262⟩,⟨(R (R Z1517 u85 85) u89 89),Z5565,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z6826 u68 68) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3046,(R (R Z7435 u89 89) u99 99),Z3046,Z3046⟩⟩,⟨⟨(R u9 Z624 9),Z5071,Z7810,(R u9 Z624 9)⟩,⟨(R u96 Z1658 96),Z5819,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3207,(R Z7507 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z991,Z5251,Z991,Z991⟩,⟨Z1948,(R (R Z6335 u55 55) u119 119),Z1948,Z1948⟩,⟨Z2669,(R (R Z7031 u55 55) u119 119),Z2669,Z2669⟩,⟨Z3464,(R Z7589 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u96 Z1241 96),Z5397,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2095,(R (R Z6696 u55 55) u119 119),Z2095,Z2095⟩,⟨Z2893,(R (R Z7144 u71 71) u99 99),Z2893,Z2893⟩,⟨Z3704,(R Z7664 u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z310,Z4779,Z7751,Z310⟩,⟨(R u96 Z1549 96),Z5661,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2334,(R Z6845 u68 68),Z2334,Z2334⟩,⟨Z3086,Z7451,Z3086,Z3086⟩⟩,⟨⟨Z679,Z5122,Z7831,Z679⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5866,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R (R Z6978 u55 55) u85 85) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7530,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1064 u17 17),Z5293,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1969,(R (R Z6460 u85 85) u99 99),Z1969,Z1969⟩,⟨(R u49 Z2698 49),(R Z7088 u71 71),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3515,(R Z7607 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z1316,Z5418,Z1316,Z1316⟩,⟨(R Z2159 u10 10),(R (R (R Z6736 u68 68) u71 71) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2936 113),(R Z7161 u71 71),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3761,(R (R (R Z7683 u55 55) u85 85) u119 119),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z4860,(R Z7773 u99 99),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1581 32),Z5733,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z6865 u55 55) u68 68) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3126,Z7469,Z3126,Z3126⟩⟩,⟨⟨(R u75 Z763 75),Z5168,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z6030 u71 71),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u113 Z2507 113),Z6995,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩,⟨⟨Z1134,Z5328,Z1134,Z1134⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z6532 u89 89),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2754,(R (R Z7104 u71 71) u83 83),Z2754,Z2754⟩,⟨Z3591,(R Z7630 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u75 Z1405 75),Z5459,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2191,(R Z6783 u68 68),Z2191,Z2191⟩,⟨Z2987,(R Z7402 u99 99),Z2987,Z2987⟩,⟨Z3823,(R (R Z7700 u89 89) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z555 67) 75),Z4950,(R (R (R Z7793 u55 55) u99 99) u119 119),(R u75 (R u67 Z555 67) 75)⟩,⟨(R u32 Z1642 32),Z5766,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,(R Z6895 u71 71),Z2401,Z2401⟩,⟨Z3157,(R (R Z7485 u55 55) u119 119),Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5198,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6150 u71 71),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2574,Z7013,Z2574,Z2574⟩,⟨Z3399,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5372,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z6614 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2783,(R (R Z7123 u71 71) u89 89),Z2783,Z2783⟩,⟨Z3644,(R (R (R Z7648 u55 55) u85 85) u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u96 Z1456 96),Z5524,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6802 u55 55) u68 68) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3011,(R (R (R Z7419 u55 55) u83 83) u119 119),Z3011,Z3011⟩,⟨Z3855,(R Z7716 u89 89),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3882,(R Z7739 u99 99),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1521 32),Z5576,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,(R (R (R Z6830 u68 68) u89 89) u99 99),Z2306,Z2306⟩,⟨Z3050,(R Z7439 u89 89),Z3050,Z3050⟩⟩,⟨⟨(R u9 Z631 9),Z5081,(R (R Z7814 u55 55) u119 119),(R u9 Z631 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5833,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6964 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R Z3232 u55 55),(R (R Z7513 u89 89) u99 99),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z1005,Z5266,Z1005,Z1005⟩,⟨Z1954,Z6348,Z1954,Z1954⟩,⟨Z2673,(R Z7068 u71 71),Z2673,Z2673⟩,⟨Z3489,(R (R (R Z7593 u55 55) u83 83) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z1255,Z5403,Z1255,Z1255⟩,⟨(R Z2104 u33 33),Z6710,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2902 49),(R (R (R Z7148 u55 55) u71 71) u119 119),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3712,(R (R (R Z7669 u55 55) u85 85) u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4800,Z7757,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1559 96),Z5686,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,(R (R Z6850 u68 68) u99 99),Z2338,Z2338⟩,⟨Z3103,(R Z7455 u99 99),Z3103,Z3103⟩⟩,⟨⟨(R Z697 u10 10),Z5134,Z7842,(R Z697 u10 10)⟩,⟨Z1819,Z5879,Z1819,Z1819⟩,⟨(R u112 Z2478 112),(R Z6982 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7534 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1095,Z5299,Z1095,Z1095⟩,⟨Z1973,(R (R (R Z6478 u55 55) u85 85) u119 119),Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z7092 u71 71),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3524,(R Z7611 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R u74 Z1347 74),Z5434,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2167,(R (R Z6740 u68 68) u71 71),Z2167,Z2167⟩,⟨Z2958,(R Z7165 u71 71),Z2958,Z2958⟩,⟨Z3765,(R Z7687 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4866,(R Z7777 u99 99),(R u74 Z504 74)⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3132,Z7473,Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5177,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1870 u68 68),(R (R Z6086 u55 55) u119 119),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2515 113),(R Z7001 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,Z7551,Z3359,Z3359⟩⟩,⟨⟨Z1140,Z5334,Z1140,Z1140⟩,⟨Z2030,Z6545,Z2030,Z2030⟩,⟨(R Z2759 u50 50),(R (R Z7110 u71 71) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3616,(R (R Z7636 u85 85) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1420 32),Z5464,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2210,(R Z6787 u68 68),Z2210,Z2210⟩,⟨Z2992,Z7406,Z2992,Z2992⟩,⟨Z3829,(R (R Z7704 u89 89) u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5013,Z7797,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1646 96),Z5777,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R Z6900 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3175,(R (R Z7490 u83 83) u89 89),Z3175,Z3175⟩⟩,⟨⟨Z924,Z5203,Z924,Z924⟩,⟨Z1924,(R Z6304 u85 85),Z1924,Z1924⟩,⟨Z2645,Z7017,Z2645,Z2645⟩,⟨Z3436,(R (R Z7571 u83 83) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),Z5378,(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2070 112),Z6636,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R (R Z7128 u71 71) u99 99),Z2840,Z2840⟩,⟨Z3658,(R (R Z7652 u85 85) u99 99),Z3658,Z3658⟩⟩,⟨⟨Z1479,Z5537,Z1479,Z1479⟩,⟨(R u48 Z2254 48),(R (R (R Z6809 u68 68) u83 83) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3025 u51 51),(R (R Z7423 u85 85) u89 89),(R Z3025 u51 51),(R Z3025 u51 51)⟩,⟨Z3860,(R Z7720 u89 89),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3869,(R (R (R Z7727 u55 55) u89 89) u119 119),Z159⟩,⟨Z1486,Z5547,Z1486,Z1486⟩,⟨(R u112 Z2269 112),(R (R Z6819 u68 68) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3032,(R Z7428 u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z591 u10 10),Z5061,Z7802,(R Z591 u10 10)⟩,⟨(R u96 Z1651 96),Z5786,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R Z6947 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3184,(R (R (R Z7497 u55 55) u83 83) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5217,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1931,Z6319,Z1931,Z1931⟩,⟨(R (R Z2651 u50 50) u51 51),Z7022,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3454,(R (R Z7578 u83 83) u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1215 32),Z5388,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2079,Z6647,Z2079,Z2079⟩,⟨(R Z2865 u55 55),(R Z7136 u71 71),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3668,(R (R Z7657 u85 85) u99 99),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4758,(R (R Z7744 u55 55) u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),Z5603,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2318,(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),Z2318,Z2318⟩,⟨Z3067,(R Z7444 u99 99),Z3067,Z3067⟩⟩,⟨⟨Z660,Z5089,Z7820,Z660⟩,⟨Z1755,Z5849,Z1755,Z1755⟩,⟨(R u48 Z2461 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3250,(R Z7522 u99 99),Z3250,Z3250⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5273,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1959,(R (R Z6388 u55 55) u119 119),Z1959,Z1959⟩,⟨Z2678,(R Z7075 u71 71),Z2678,Z2678⟩,⟨Z3498,(R (R Z7599 u83 83) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u9 Z1270 9),Z5410,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6719 u68 68) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u49 Z2911 49),(R (R (R Z7154 u55 55) u71 71) u119 119),(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3721,(R (R (R Z7674 u55 55) u85 85) u119 119),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z378,Z4809,Z7766,Z378⟩,⟨(R u32 Z1574 32),Z5704,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R Z6857 u68 68),Z2343,Z2343⟩,⟨Z3108,(R Z7460 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z738,Z5147,(R (R Z7849 u55 55) u119 119),Z738⟩,⟨Z1826,(R Z5990 u68 68),Z1826,Z1826⟩,⟨(R u112 Z2483 112),(R Z6987 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3320,Z7539,Z3320,Z3320⟩⟩,⟨⟨Z1105,Z5305,Z1105,Z1105⟩,⟨Z1978,(R Z6508 u89 89),Z1978,Z1978⟩,⟨Z2737,(R (R Z7097 u71 71) u83 83),Z2737,Z2737⟩,⟨Z3560,(R Z7616 u83 83),Z3560,Z3560⟩⟩,⟨⟨Z1360,Z5439,Z1360,Z1360⟩,⟨(R u74 Z2177 74),(R (R Z6745 u68 68) u71 71),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2968 u50 50),(R Z7170 u71 71),(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3774,(R Z7692 u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4899,(R Z7782 u99 99),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),Z5750,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3145,Z7478,Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5184,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6118 u71 71) u83 83),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7006 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3380,(R (R Z7557 u55 55) u119 119),Z3380,Z3380⟩⟩,⟨⟨(R Z1145 u85 85),Z5353,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2041 48),(R Z6575 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2774,(R (R Z7115 u71 71) u85 85),Z2774,Z2774⟩,⟨Z3632,(R (R Z7641 u85 85) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1432 32),Z5471,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R Z6792 u68 68),Z2227,Z2227⟩,⟨Z2997,(R (R Z7411 u83 83) u85 85),Z2997,Z2997⟩,⟨Z3843,(R Z7709 u89 89),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3875,(R Z7731 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5562,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6823 u68 68) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3042,(R Z7432 u85 85),Z3042,Z3042⟩⟩,⟨⟨(R u9 Z619 9),Z5067,Z7807,(R u9 Z619 9)⟩,⟨(R u96 Z1655 96),Z5811,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z6952,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3194,(R (R Z7503 u85 85) u99 99),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5242,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1941,Z6331,Z1941,Z1941⟩,⟨Z2663,Z7028,Z2663,Z2663⟩,⟨Z3460,(R (R Z7582 u83 83) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u96 Z1229 96),Z5394,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2089,Z6684,Z2089,Z2089⟩,⟨(R Z2890 u119 119),(R (R Z7140 u71 71) u99 99),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3680,(R Z7661 u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4766,Z7748,(R Z299 u66 66)⟩,⟨(R u96 Z1546 96),Z5622,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,(R Z6841 u68 68),Z2330,Z2330⟩,⟨Z3078,Z7448,Z3078,Z3078⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5109,Z7826,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5858,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R Z6975 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R Z3261 u119 119),Z7526,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5290,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1966,(R Z6438 u83 83),Z1966,Z1966⟩,⟨(R u49 Z2686 49),(R Z7085 u71 71),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3505,(R (R Z7603 u83 83) u99 99),Z3505,Z3505⟩⟩,⟨⟨Z1311,Z5415,Z1311,Z1311⟩,⟨Z2150,(R Z6726 u68 68),Z2150,Z2150⟩,⟨(R u113 Z2927 113),(R Z7158 u71 71),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3758,(R Z7679 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4824,(R Z7770 u99 99),(R Z403 u71 71)⟩,⟨(R u32 Z1578 32),Z5720,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,(R Z6862 u68 68),Z2347,Z2347⟩,⟨Z3115,Z7465,Z3115,Z3115⟩⟩,⟨⟨Z748,Z5160,Z748,Z748⟩,⟨Z1856,(R (R (R Z6014 u55 55) u68 68) u119 119),Z1856,Z1856⟩,⟨(R u49 Z2499 49),(R Z6992 u99 99),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3333,Z7543,Z3333,Z3333⟩⟩,⟨⟨Z1119,Z5312,Z1119,Z1119⟩,⟨(R Z2001 u55 55),(R (R (R Z6518 u55 55) u89 89) u119 119),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2748,(R (R Z7101 u71 71) u83 83),Z2748,Z2748⟩,⟨Z3575,(R Z7624 u83 83),Z3575,Z3575⟩⟩,⟨⟨Z1375,Z5454,Z1375,Z1375⟩,⟨(R u74 Z2182 74),(R (R Z6780 u68 68) u83 83),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2978,(R Z7399 u85 85),Z2978,Z2978⟩,⟨Z3800,(R (R Z7697 u89 89) u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),Z4932,(R Z7789 u99 99),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u32 Z1638 32),Z5759,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),(R Z6891 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3154,Z7482,Z3154,Z3154⟩⟩,⟨⟨Z894,Z5189,Z894,Z894⟩,⟨Z1905,(R (R Z6124 u71 71) u85 85),Z1905,Z1905⟩,⟨(R u113 Z2556 113),Z7010,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3394,(R (R Z7562 u55 55) u119 119),Z3394,Z3394⟩⟩,⟨⟨Z1159,Z5362,Z1159,Z1159⟩,⟨(R u48 Z2048 48),(R (R (R Z6588 u55 55) u99 99) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2780,(R (R Z7120 u71 71) u89 89),Z2780,Z2780⟩,⟨Z3639,(R Z7645 u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u96 Z1450 96),Z5499,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u99 99),(R Z6799 u68 68),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3005,(R Z7416 u83 83),Z3005,Z3005⟩,⟨Z3850,(R Z7713 u89 89),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z3879,(R Z7735 u99 99),Z263⟩,⟨(R (R Z1518 u85 85) u89 89),Z5570,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6827 u68 68) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3047,(R Z7436 u89 89),Z3047,Z3047⟩⟩,⟨⟨(R u9 Z625 9),Z5072,Z7811,(R u9 Z625 9)⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R Z6961 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3208,(R (R (R Z7508 u55 55) u85 85) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z992,Z5253,Z992,Z992⟩,⟨Z1950,(R (R Z6336 u55 55) u119 119),Z1950,Z1950⟩,⟨Z2670,(R (R Z7032 u55 55) u119 119),Z2670,Z2670⟩,⟨Z3465,(R Z7590 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1242 96),Z5399,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2096 9),(R (R Z6700 u55 55) u119 119),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2895 49),(R Z7145 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3707,(R Z7666 u85 85),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z320,Z4789,Z7753,Z320⟩,⟨(R u96 Z1556 96),Z5670,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2335,(R Z6846 u68 68),Z2335,Z2335⟩,⟨Z3092,Z7452,Z3092,Z3092⟩⟩,⟨⟨(R Z692 u10 10),Z5128,Z7832,(R Z692 u10 10)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5867,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6979 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7531 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5294,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1970,(R Z6468 u85 85),Z1970,Z1970⟩,⟨(R u49 Z2699 49),(R Z7089 u71 71),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3517,(R (R (R Z7608 u55 55) u83 83) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z1322,Z5431,Z1322,Z1322⟩,⟨(R Z2162 u10 10),(R (R (R Z6737 u68 68) u71 71) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2946,(R Z7162 u71 71),Z2946,Z2946⟩,⟨Z3762,(R (R (R Z7684 u55 55) u85 85) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z4863,(R Z7774 u99 99),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1582 32),Z5738,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z6866 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3127,(R (R Z7470 u55 55) u119 119),Z3127,Z3127⟩⟩,⟨⟨(R u75 Z769 75),Z5170,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z1867 u68 68) u99 99),Z6063,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u113 Z2508 113),Z6996,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7547,Z3351,Z3351⟩⟩,⟨⟨Z1137,Z5330,Z1137,Z1137⟩,⟨(R (R (R Z2026 u71 71) u99 99) u119 119),(R Z6534 u99 99),(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119)⟩,⟨(R Z2755 u50 50),(R (R Z7106 u71 71) u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3613,(R (R Z7633 u85 85) u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z5460,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2192,(R (R Z6784 u68 68) u99 99),Z2192,Z2192⟩,⟨Z2988,Z7403,Z2988,Z2988⟩,⟨Z3826,(R (R (R (R Z7701 u55 55) u89 89) u99 99) u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z556 67) 75),Z4953,(R Z7794 u99 99),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u96 Z1643 96),Z5772,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),(R Z6896 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3158,Z7486,Z3158,Z3158⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5200,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6154 u55 55) u71 71) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2603 113),Z7014,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3432,(R (R Z7568 u83 83) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),Z5373,(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2064 112),(R (R Z6616 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2784,(R (R (R (R Z7124 u55 55) u71 71) u89 89) u119 119),Z2784,Z2784⟩,⟨Z3645,(R Z7649 u85 85),Z3645,Z3645⟩⟩,⟨⟨(R u96 Z1457 96),Z5525,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6806 u68 68) u83 83) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3018,(R Z7420 u83 83),Z3018,Z3018⟩,⟨Z3856,(R Z7717 u89 89),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3883,(R Z7740 u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1522 32),Z5581,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R (R Z6831 u68 68) u89 89),Z2312,Z2312⟩,⟨Z3051,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3051,Z3051⟩⟩,⟨⟨Z634,Z5082,Z7816,Z634⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5834,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6966 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3234,(R Z7515 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z1014,Z5267,Z1014,Z1014⟩,⟨Z1955,(R Z6357 u89 89),Z1955,Z1955⟩,⟨Z2674,(R (R Z7069 u71 71) u83 83),Z2674,Z2674⟩,⟨Z3491,(R Z7594 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u9 Z1257 9),Z5404,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2110,Z6712,Z2110,Z2110⟩,⟨(R u49 Z2904 49),(R Z7149 u71 71),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3713,(R Z7670 u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4802,(R (R Z7759 u55 55) u119 119),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1560 96),Z5689,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,(R (R Z6851 u68 68) u99 99),Z2339,Z2339⟩,⟨Z3104,(R Z7456 u99 99),Z3104,Z3104⟩⟩,⟨⟨(R u74 Z702 74),Z5136,(R (R Z7843 u55 55) u119 119),(R u74 Z702 74)⟩,⟨Z1820,(R (R Z5938 u55 55) u119 119),Z1820,Z1820⟩,⟨(R u112 Z2479 112),(R (R Z6983 u89 89) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7535 u55 55) u99 99) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1099,Z5301,Z1099,Z1099⟩,⟨Z1974,(R (R (R Z6480 u55 55) u85 85) u119 119),Z1974,Z1974⟩,⟨(R u113 Z2724 113),(R Z7093 u71 71),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3525,(R Z7612 u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u74 Z1349 74),Z5435,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2169 74),(R (R Z6741 u68 68) u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2959,(R Z7166 u71 71),Z2959,Z2959⟩,⟨Z3767,(R (R Z7688 u89 89) u99 99),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4881,(R (R (R Z7778 u55 55) u99 99) u119 119),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1602 96),Z5744,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z6871 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3133,Z7474,Z3133,Z3133⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5179,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,(R (R Z6088 u55 55) u119 119),Z1871,Z1871⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7002 u99 99),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3372,Z7552,Z3372,Z3372⟩⟩,⟨⟨Z1141,Z5336,Z1141,Z1141⟩,⟨(R u48 Z2032 48),Z6546,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2762,(R (R Z7111 u71 71) u85 85),Z2762,Z2762⟩,⟨Z3617,(R (R Z7637 u85 85) u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1424 32),Z5467,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2212 u11 11),(R Z6788 u68 68),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2993,(R (R Z7407 u55 55) u119 119),Z2993,Z2993⟩,⟨Z3830,(R Z7705 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z565,Z5019,Z7798,Z565⟩,⟨(R u96 Z1647 96),Z5778,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),Z6932,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3176,(R Z7491 u83 83),Z3176,Z3176⟩⟩,⟨⟨Z927,Z5204,Z927,Z927⟩,⟨Z1925,(R Z6308 u89 89),Z1925,Z1925⟩,⟨Z2646,(R (R Z7018 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3437,(R (R Z7572 u83 83) u85 85),Z3437,Z3437⟩⟩,⟨⟨Z1201,Z5379,Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2852,(R Z7130 u71 71),Z2852,Z2852⟩,⟨Z3660,(R (R Z7653 u85 85) u99 99),Z3660,Z3660⟩⟩,⟨⟨Z1482,Z5539,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R (R Z6810 u68 68) u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3026,(R Z7424 u85 85),Z3026,Z3026⟩,⟨Z3861,(R Z7722 u89 89),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3870,(R (R (R Z7728 u55 55) u89 89) u119 119),Z160⟩,⟨Z1489,Z5548,Z1489,Z1489⟩,⟨(R u112 Z2273 112),(R (R (R Z6820 u68 68) u85 85) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3033,(R Z7429 u85 85),Z3033,Z3033⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5062,Z7803,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1652 96),Z5787,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R Z6948 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3189,(R Z7498 u83 83),Z3189,Z3189⟩⟩,⟨⟨Z941,Z5225,Z941,Z941⟩,⟨Z1932,Z6321,Z1932,Z1932⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7023 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3455,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1218 32),Z5390,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,(R (R Z6660 u55 55) u119 119),Z2083,Z2083⟩,⟨Z2866,(R (R Z7137 u71 71) u99 99),Z2866,Z2866⟩,⟨Z3670,(R (R Z7658 u85 85) u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4760,Z7745,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1533 32),Z5606,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R (R Z6836 u68 68) u89 89),Z2326,Z2326⟩,⟨Z3073,Z7445,Z3073,Z3073⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5092,Z7822,(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5852,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2462 48),(R Z6972 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3253,Z7523,Z3253,Z3253⟩⟩,⟨⟨(R Z1037 u83 83),Z5275,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1960,(R Z6418 u83 83),Z1960,Z1960⟩,⟨Z2679,(R (R (R Z7078 u55 55) u71 71) u119 119),Z2679,Z2679⟩,⟨Z3500,(R (R Z7600 u83 83) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u9 Z1273 9),Z5411,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6722 u68 68) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u49 Z2913 49),(R Z7155 u71 71),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3733,(R Z7675 u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z379,Z4810,Z7767,Z379⟩,⟨(R u32 Z1575 32),Z5707,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R Z6858 u68 68),Z2344,Z2344⟩,⟨Z3109,Z7461,Z3109,Z3109⟩⟩,⟨⟨Z740,Z5151,(R (R Z7851 u55 55) u119 119),Z740⟩,⟨Z1828,(R (R Z5994 u68 68) u99 99),Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3322,Z7540,Z3322,Z3322⟩⟩,⟨⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z1984,(R Z6509 u89 89),Z1984,Z1984⟩,⟨Z2742,(R (R (R Z7098 u71 71) u83 83) u99 99),Z2742,Z2742⟩,⟨Z3561,(R Z7617 u83 83),Z3561,Z3561⟩⟩,⟨⟨Z1362,Z5440,Z1362,Z1362⟩,⟨(R u74 Z2178 74),(R (R Z6746 u68 68) u71 71),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2970 u50 50),(R Z7171 u71 71),(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3793,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),Z4900,(R Z7784 u99 99),(R u75 (R u67 Z543 67) 75)⟩,⟨Z1624,Z5751,Z1624,Z1624⟩,⟨(R u112 Z2377 112),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3147,(R (R Z7479 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5185,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6119 u71 71) u83 83),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2553 113),(R Z7007 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3384,Z7558,Z3384,Z3384⟩⟩,⟨⟨(R Z1146 u85 85),Z5356,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6578 u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2775,(R (R Z7117 u71 71) u85 85),Z2775,Z2775⟩,⟨Z3633,(R (R Z7642 u85 85) u89 89),Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1440 96),Z5472,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2228 75),(R (R Z6795 u68 68) u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2998,(R (R Z7412 u83 83) u89 89),Z2998,Z2998⟩,⟨Z3847,(R Z7710 u89 89),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨Z247,Z3876,(R Z7732 u89 89),Z247⟩,⟨(R (R Z1514 u85 85) u89 89),Z5563,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z6824 u68 68) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3044,(R Z7433 u85 85),Z3044,Z3044⟩⟩,⟨⟨Z621,Z5068,(R (R Z7808 u55 55) u119 119),Z621⟩,⟨(R u96 Z1656 96),Z5812,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),(R (R Z6955 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3204,(R Z7505 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5248,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R (R Z6333 u55 55) u119 119),Z1943,Z1943⟩,⟨Z2665,Z7029,Z2665,Z2665⟩,⟨Z3462,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z1232 96),Z5395,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u9 Z2090 9),Z6688,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2891 u119 119),(R (R (R (R Z7141 u55 55) u71 71) u99 99) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3684,(R Z7662 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z308,Z4768,Z7749,Z308⟩,⟨(R u96 Z1547 96),Z5653,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,(R Z6842 u68 68),Z2331,Z2331⟩,⟨Z3080,(R (R Z7449 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5113,(R (R Z7827 u55 55) u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R u112 Z2472 112),(R Z6976 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R Z3262 u119 119),(R (R Z7527 u55 55) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z1041 u68 68),Z5291,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1967,(R (R Z6452 u85 85) u89 89),Z1967,Z1967⟩,⟨(R u49 Z2687 49),(R (R Z7086 u71 71) u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3506,(R Z7605 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z1312,Z5416,Z1312,Z1312⟩,⟨Z2153,(R (R (R Z6727 u55 55) u68 68) u119 119),Z2153,Z2153⟩,⟨(R u113 Z2930 113),(R (R (R Z7159 u55 55) u71 71) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3759,(R Z7681 u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z4847,(R Z7771 u99 99),(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1579 32),Z5721,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,(R Z6863 u68 68),Z2348,Z2348⟩,⟨Z3117,Z7466,Z3117,Z3117⟩⟩,⟨⟨(R Z749 u11 11),Z5165,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1858,(R (R (R Z6016 u55 55) u68 68) u119 119),Z1858,Z1858⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6993,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3335,Z7544,Z3335,Z3335⟩⟩,⟨⟨Z1121,Z5314,Z1121,Z1121⟩,⟨(R Z2002 u55 55),(R (R (R Z6520 u55 55) u89 89) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2749,(R (R Z7102 u71 71) u83 83),Z2749,Z2749⟩,⟨Z3579,(R (R (R Z7627 u55 55) u83 83) u119 119),Z3579,Z3579⟩⟩,⟨⟨Z1378,Z5455,Z1378,Z1378⟩,⟨Z2183,(R (R Z6781 u68 68) u85 85),Z2183,Z2183⟩,⟨Z2984,(R Z7400 u89 89),Z2984,Z2984⟩,⟨Z3810,(R (R Z7698 u89 89) u99 99),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),Z4942,(R Z7790 u99 99),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u32 Z1639 32),Z5764,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),(R Z6893 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3155,(R (R Z7483 u55 55) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5192,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1911,(R Z6142 u71 71),Z1911,Z1911⟩,⟨(R u113 Z2557 113),Z7011,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,(R (R Z7563 u55 55) u119 119),Z3395,Z3395⟩⟩,⟨⟨Z1160,Z5368,Z1160,Z1160⟩,⟨(R u48 Z2050 48),(R Z6596 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2781,(R (R Z7121 u71 71) u89 89),Z2781,Z2781⟩,⟨Z3641,(R Z7646 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u96 Z1451 96),Z5503,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,(R Z6800 u68 68),Z2242,Z2242⟩,⟨Z3006,(R Z7417 u83 83),Z3006,Z3006⟩,⟨Z3852,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z3880,(R Z7736 u99 99),Z267⟩,⟨Z1519,Z5571,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R (R Z6828 u68 68) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3048,(R Z7437 u89 89),Z3048,Z3048⟩⟩,⟨⟨Z628,Z5076,(R (R Z7812 u55 55) u119 119),Z628⟩,⟨Z1723,Z5827,Z1723,Z1723⟩,⟨(R u112 Z2435 112),(R (R Z6962 u83 83) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3210,(R Z7511 u85 85),Z3210,Z3210⟩⟩,⟨⟨Z993,Z5256,Z993,Z993⟩,⟨Z1951,Z6338,Z1951,Z1951⟩,⟨Z2671,Z7034,Z2671,Z2671⟩,⟨Z3467,(R Z7591 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u96 Z1245 96),Z5401,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2099 9),Z6702,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u49 Z2898 49),(R Z7146 u71 71),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3708,(R Z7667 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4791,Z7754,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1557 96),Z5680,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,(R (R Z6848 u68 68) u99 99),Z2336,Z2336⟩,⟨Z3099,(R Z7453 u99 99),Z3099,Z3099⟩⟩,⟨⟨(R Z694 u10 10),Z5131,Z7834,(R Z694 u10 10)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6980 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7532 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5296,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1971,(R Z6476 u85 85),Z1971,Z1971⟩,⟨(R u49 Z2700 49),(R Z7090 u71 71),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3519,(R Z7609 u83 83),Z3519,Z3519⟩⟩,⟨⟨Z1325,Z5432,Z1325,Z1325⟩,⟨Z2164,(R (R Z6738 u68 68) u71 71),Z2164,Z2164⟩,⟨Z2950,(R (R (R Z7163 u55 55) u71 71) u119 119),Z2950,Z2950⟩,⟨Z3763,(R Z7685 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4864,(R Z7775 u99 99),(R u74 Z497 74)⟩,⟨(R u96 Z1599 96),Z5741,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z6868 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3130,Z7471,Z3130,Z3130⟩⟩,⟨⟨(R Z774 u71 71),Z5172,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6069,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u113 Z2511 113),Z6998,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R (R Z7548 u55 55) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z1138,Z5332,Z1138,Z1138⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),(R Z6536 u99 99),(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,⟨(R Z2756 u50 50),(R (R (R Z7107 u71 71) u85 85) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3614,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u32 Z1418 32),Z5462,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R Z6785 u68 68),Z2203,Z2203⟩,⟨Z2989,Z7404,Z2989,Z2989⟩,⟨Z3827,(R (R Z7702 u89 89) u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u75 Z557 75),Z4957,(R Z7795 u99 99),(R u75 Z557 75)⟩,⟨(R u96 Z1644 96),Z5774,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6897 u55 55) u71 71) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3163,Z7487,Z3163,Z3163⟩⟩,⟨⟨Z920,Z5201,Z920,Z920⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z6156 u55 55) u71 71) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R (R Z2626 u83 83) u99 99) u119 119),Z7015,(R (R (R Z2626 u83 83) u99 99) u119 119),(R (R (R Z2626 u83 83) u99 99) u119 119)⟩,⟨Z3433,(R (R (R Z7569 u83 83) u85 85) u99 99),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z5374,(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R u112 Z2065 112),Z6633,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2785,(R (R Z7125 u71 71) u89 89),Z2785,Z2785⟩,⟨Z3649,(R Z7650 u85 85),Z3649,Z3649⟩⟩,⟨⟨(R u96 Z1458 96),Z5530,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3020 u51 51),(R Z7421 u83 83),(R Z3020 u51 51),(R Z3020 u51 51)⟩,⟨Z3858,(R Z7718 u89 89),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3884,Z7741,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1523 32),Z5582,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R (R Z6832 u68 68) u89 89),Z2313,Z2313⟩,⟨Z3052,(R Z7441 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u9 Z637 9),Z5083,Z7817,(R u9 Z637 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5837,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R (R Z6967 u55 55) u83 83) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R Z3235 u55 55),(R Z7516 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1015,Z5269,Z1015,Z1015⟩,⟨Z1956,(R Z6359 u89 89),Z1956,Z1956⟩,⟨Z2675,(R (R Z7070 u71 71) u85 85),Z2675,Z2675⟩,⟨Z3493,(R Z7596 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u9 Z1260 9),Z5406,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2115,(R (R Z6713 u68 68) u71 71),Z2115,Z2115⟩,⟨(R u49 Z2907 49),(R Z7151 u71 71),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3715,(R Z7671 u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z353,Z4803,Z7762,Z353⟩,⟨(R u96 Z1561 96),Z5691,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,(R (R Z6853 u68 68) u99 99),Z2340,Z2340⟩,⟨Z3105,(R (R (R Z7457 u55 55) u99 99) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z715 74),Z5137,(R (R Z7845 u55 55) u119 119),(R u74 Z715 74)⟩,⟨Z1821,(R (R Z5957 u68 68) u71 71),Z1821,Z1821⟩,⟨(R u112 Z2480 112),(R Z6984 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7536 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1101,Z5302,Z1101,Z1101⟩,⟨Z1975,(R Z6488 u85 85),Z1975,Z1975⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7094 u71 71),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3528,(R Z7613 u83 83),Z3528,Z3528⟩⟩,⟨⟨(R u74 Z1350 74),Z5436,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2170,(R (R Z6742 u68 68) u71 71),Z2170,Z2170⟩,⟨Z2962,(R (R (R Z7167 u55 55) u71 71) u119 119),Z2962,Z2962⟩,⟨Z3769,(R Z7689 u89 89),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4885,(R Z7779 u99 99),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6874 u55 55) u68 68) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3134,(R (R Z7475 u55 55) u119 119),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5181,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z6089,Z1873,Z1873⟩,⟨(R u113 Z2549 113),(R Z7003 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3373,(R (R Z7553 u55 55) u119 119),Z3373,Z3373⟩⟩,⟨⟨(R Z1142 u85 85),Z5337,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2035 48),Z6552,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2764,(R (R Z7112 u71 71) u85 85),Z2764,Z2764⟩,⟨Z3618,(R (R Z7638 u85 85) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1425 32),Z5468,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2214 u11 11),(R (R (R Z6789 u55 55) u68 68) u119 119),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2994,Z7408,Z2994,Z2994⟩,⟨Z3831,(R Z7706 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z587 u10 10) u11 11),Z5052,(R (R Z7799 u55 55) u119 119),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1648 96),Z5783,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z6933 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3179,(R (R Z7492 u83 83) u99 99),Z3179,Z3179⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5206,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1927,Z6310,Z1927,Z1927⟩,⟨Z2647,Z7019,Z2647,Z2647⟩,⟨Z3439,(R (R Z7573 u83 83) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R u32 Z1206 32),Z5380,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2853,(R Z7131 u71 71),Z2853,Z2853⟩,⟨Z3661,(R (R Z7654 u85 85) u99 99),Z3661,Z3661⟩⟩,⟨⟨Z1483,Z5540,Z1483,Z1483⟩,⟨(R u48 Z2259 48),(R (R Z6811 u68 68) u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3028,(R (R Z7425 u85 85) u99 99),Z3028,Z3028⟩,⟨Z3863,(R (R (R Z7723 u55 55) u89 89) u119 119),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3873,(R (R (R Z7729 u55 55) u89 89) u119 119),Z161⟩,⟨Z1502,Z5549,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R (R Z6821 u68 68) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3034,(R (R (R Z7430 u55 55) u85 85) u119 119),Z3034,Z3034⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5065,Z7805,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1653 96),Z5798,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),(R Z6950 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3191,(R (R Z7501 u85 85) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5230,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1933,Z6323,Z1933,Z1933⟩,⟨Z2659,Z7024,Z2659,Z2659⟩,⟨Z3456,(R (R Z7580 u83 83) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1219 32),Z5391,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z6662,Z2084,Z2084⟩,⟨Z2878,(R (R Z7138 u71 71) u99 99),Z2878,Z2878⟩,⟨Z3675,(R (R Z7659 u85 85) u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4762,Z7746,(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),Z5608,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R (R Z6838 u68 68) u89 89),Z2327,Z2327⟩,⟨Z3075,Z7446,Z3075,Z3075⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5107,(R (R Z7823 u55 55) u119 119),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5855,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2466 48),(R (R Z6973 u85 85) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R Z3258 u119 119),Z7524,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5280,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z1962,(R (R (R Z6434 u55 55) u83 83) u119 119),Z1962,Z1962⟩,⟨Z2680,(R Z7081 u71 71),Z2680,Z2680⟩,⟨Z3501,(R (R (R (R Z7601 u55 55) u83 83) u99 99) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R Z1276 u17 17),Z5413,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2136,(R Z6723 u68 68),Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R Z7156 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3741,(R Z7677 u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z4816,Z7768,(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1576 32),Z5712,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R (R (R Z6859 u55 55) u68 68) u119 119),Z2345,Z2345⟩,⟨Z3111,Z7462,Z3111,Z3111⟩⟩,⟨⟨(R Z746 u11 11),Z5154,Z7852,(R Z746 u11 11)⟩,⟨Z1834,(R Z5998 u68 68),Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z6989 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3326,Z7541,Z3326,Z3326⟩⟩,⟨⟨Z1113,Z5308,Z1113,Z1113⟩,⟨Z1988,(R Z6511 u89 89),Z1988,Z1988⟩,⟨Z2743,(R (R Z7099 u71 71) u83 83),Z2743,Z2743⟩,⟨Z3568,(R Z7622 u83 83),Z3568,Z3568⟩⟩,⟨⟨Z1369,Z5442,Z1369,Z1369⟩,⟨(R u74 Z2180 74),(R (R Z6747 u68 68) u71 71),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2971 u50 50),(R Z7172 u71 71),(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3794,(R Z7694 u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u75 Z544 75),Z4903,(R Z7785 u99 99),(R u75 Z544 75)⟩,⟨(R u32 Z1630 32),Z5757,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),(R Z6882 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3152,Z7480,Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5186,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6121 u71 71) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2554 113),(R Z7008 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3385,Z7560,Z3385,Z3385⟩⟩,⟨⟨Z1147,Z5359,Z1147,Z1147⟩,⟨(R u48 Z2045 48),(R Z6584 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2776,(R (R Z7118 u71 71) u89 89),Z2776,Z2776⟩,⟨Z3635,(R (R Z7643 u85 85) u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1444 96),Z5478,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2231 75),(R Z6796 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2999,(R Z7413 u83 83),Z2999,Z2999⟩,⟨Z3848,(R Z7711 u89 89),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z3877,(R Z7733 u99 99),Z261⟩,⟨(R Z1516 u85 85),Z5564,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z6825 u55 55) u68 68) u85 85) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3045,(R Z7434 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z622,Z5069,Z7809,Z622⟩,⟨(R u96 Z1657 96),Z5814,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R (R Z6959 u83 83) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3205,(R Z7506 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z989,Z5250,Z989,Z989⟩,⟨Z1946,(R (R Z6334 u55 55) u119 119),Z1946,Z1946⟩,⟨Z2668,Z7030,Z2668,Z2668⟩,⟨Z3463,(R (R Z7588 u83 83) u99 99),Z3463,Z3463⟩⟩,⟨⟨(R u96 Z1238 96),Z5396,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u9 Z2093 9),(R (R Z6692 u55 55) u119 119),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2892,(R (R Z7142 u71 71) u99 99),Z2892,Z2892⟩,⟨Z3703,(R (R (R Z7663 u55 55) u85 85) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z309,Z4774,(R (R Z7750 u55 55) u119 119),Z309⟩,⟨(R u96 Z1548 96),Z5658,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,(R Z6843 u68 68),Z2332,Z2332⟩,⟨Z3081,Z7450,Z3081,Z3081⟩⟩,⟨⟨Z671,Z5116,(R (R Z7829 u55 55) u119 119),Z671⟩,⟨(R (R Z1786 u33 33) u51 51),Z5864,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6977 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3264,Z7528,Z3264,Z3264⟩⟩,⟨⟨Z1044,Z5292,Z1044,Z1044⟩,⟨Z1968,(R Z6456 u85 85),Z1968,Z1968⟩,⟨(R u49 Z2688 49),(R Z7087 u71 71),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3510,(R Z7606 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z1314,Z5417,Z1314,Z1314⟩,⟨(R Z2158 u10 10),(R (R (R Z6735 u68 68) u71 71) u83 83),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2933 113),(R Z7160 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3760,(R (R (R Z7682 u55 55) u85 85) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z4854,(R (R (R Z7772 u55 55) u99 99) u119 119),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1580 32),Z5723,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R Z6864 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3121,Z7468,Z3121,Z3121⟩⟩,⟨⟨(R u75 Z762 75),Z5166,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1865 u99 99),(R Z6018 u68 68),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2506 113),Z6994,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7545,Z3337,Z3337⟩⟩,⟨⟨Z1133,Z5317,Z1133,Z1133⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6528 u89 89),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2750,(R (R (R (R Z7103 u55 55) u71 71) u83 83) u119 119),Z2750,Z2750⟩,⟨Z3589,(R (R (R Z7629 u55 55) u83 83) u119 119),Z3589,Z3589⟩⟩,⟨⟨(R Z1385 u11 11),Z5456,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2189,(R (R Z6782 u68 68) u89 89),Z2189,Z2189⟩,⟨Z2985,Z7401,Z2985,Z2985⟩,⟨Z3813,(R (R Z7699 u89 89) u99 99),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u75 Z548 75),Z4948,(R (R (R Z7792 u55 55) u99 99) u119 119),(R u75 Z548 75)⟩,⟨(R u32 Z1640 32),Z5765,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),(R Z6894 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3156,(R (R Z7484 u55 55) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5194,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1918 u97 97),(R Z6146 u71 71),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z7012 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3397,Z7564,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5371,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2058 112),Z6606,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2782,(R (R Z7122 u71 71) u89 89),Z2782,Z2782⟩,⟨Z3642,(R Z7647 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u96 Z1452 96),Z5506,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R Z6801 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3009,(R Z7418 u83 83),Z3009,Z3009⟩,⟨Z3854,(R Z7715 u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3881,(R Z7738 u99 99),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1520 32),Z5575,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R (R Z6829 u68 68) u89 89),Z2295,Z2295⟩,⟨Z3049,(R Z7438 u89 89),Z3049,Z3049⟩⟩,⟨⟨(R u9 Z630 9),Z5080,(R (R Z7813 u55 55) u119 119),(R u9 Z630 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5832,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6963 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3211,(R Z7512 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z999,Z5263,Z999,Z999⟩,⟨Z1953,Z6342,Z1953,Z1953⟩,⟨Z2672,Z7035,Z2672,Z2672⟩,⟨Z3488,(R Z7592 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u96 Z1247 96),Z5402,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u9 Z2102 9),Z6706,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u49 Z2901 49),(R Z7147 u71 71),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3710,(R Z7668 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4795,(R (R Z7755 u55 55) u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1558 96),Z5685,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,(R (R Z6849 u68 68) u99 99),Z2337,Z2337⟩,⟨Z3101,(R Z7454 u99 99),Z3101,Z3101⟩⟩,⟨⟨Z695,Z5132,Z7836,Z695⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R Z6981 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7533 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5298,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1972,(R (R (R Z6477 u55 55) u85 85) u119 119),Z1972,Z1972⟩,⟨(R u113 Z2712 113),(R (R (R Z7091 u55 55) u71 71) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3521,(R Z7610 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R Z1330 u10 10),Z5433,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2166 74),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2956,(R Z7164 u71 71),Z2956,Z2956⟩,⟨Z3764,(R Z7686 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4865,(R Z7776 u99 99),(R u74 Z498 74)⟩,⟨(R u96 Z1600 96),Z5742,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z6869 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3131,Z7472,Z3131,Z3131⟩⟩,⟨⟨Z777,Z5174,Z777,Z777⟩,⟨(R (R Z1869 u68 68) u99 99),Z6071,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u113 Z2512 113),Z7000,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z7549,Z3357,Z3357⟩⟩,⟨⟨Z1139,Z5333,Z1139,Z1139⟩,⟨(R (R (R Z2029 u71 71) u99 99) u119 119),Z6542,(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z2029 u71 71) u99 99) u119 119)⟩,⟨(R Z2757 u50 50),(R (R (R Z7109 u71 71) u85 85) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3615,(R (R Z7635 u85 85) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1419 32),Z5463,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2206,(R Z6786 u68 68),Z2206,Z2206⟩,⟨Z2991,Z7405,Z2991,Z2991⟩,⟨Z3828,(R (R Z7703 u89 89) u99 99),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),Z5007,(R Z7796 u99 99),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u96 Z1645 96),Z5776,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R Z6899 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3168,Z7488,Z3168,Z3168⟩⟩,⟨⟨Z922,Z5202,Z922,Z922⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6158 u71 71),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2628,Z7016,Z2628,Z2628⟩,⟨Z3434,(R (R Z7570 u83 83) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5376,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u112 Z2067 112),Z6635,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2786,(R (R Z7127 u71 71) u89 89),Z2786,Z2786⟩,⟨Z3651,(R Z7651 u85 85),Z3651,Z3651⟩⟩,⟨⟨Z1466,Z5534,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R (R Z6808 u68 68) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3023 u51 51),(R Z7422 u83 83),(R Z3023 u51 51),(R Z3023 u51 51)⟩,⟨Z3859,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z289,Z3885,Z7742,Z289⟩,⟨(R u32 Z1530 32),Z5583,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,(R (R Z6833 u68 68) u89 89),Z2314,Z2314⟩,⟨Z3054,(R Z7442 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z648,Z5086,Z7818,Z648⟩,⟨Z1749,Z5841,Z1749,Z1749⟩,⟨(R u48 Z2459 48),(R Z6968 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z3236 u55 55),(R Z7517 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1028,Z5271,Z1028,Z1028⟩,⟨Z1957,(R Z6360 u89 89),Z1957,Z1957⟩,⟨Z2676,(R Z7072 u71 71),Z2676,Z2676⟩,⟨Z3495,(R (R Z7597 u83 83) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u9 Z1264 9),Z5407,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6716 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u49 Z2908 49),(R Z7152 u71 71),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3716,(R Z7672 u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z354,Z4807,(R (R Z7763 u55 55) u119 119),Z354⟩,⟨Z1572,Z5692,Z1572,Z1572⟩,⟨Z2341,(R (R Z6854 u68 68) u99 99),Z2341,Z2341⟩,⟨Z3106,(R Z7458 u99 99),Z3106,Z3106⟩⟩,⟨⟨Z721,Z5143,Z7847,Z721⟩,⟨Z1822,(R (R Z5958 u68 68) u71 71),Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z6985 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7537 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1102,Z5303,Z1102,Z1102⟩,⟨Z1976,(R Z6492 u85 85),Z1976,Z1976⟩,⟨Z2734,(R (R (R Z7095 u71 71) u83 83) u85 85),Z2734,Z2734⟩,⟨Z3533,(R (R (R Z7614 u55 55) u83 83) u119 119),Z3533,Z3533⟩⟩,⟨⟨(R u74 Z1353 74),Z5437,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2171 74),(R (R Z6743 u68 68) u71 71),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2965,(R (R (R Z7168 u55 55) u71 71) u119 119),Z2965,Z2965⟩,⟨Z3771,(R Z7690 u89 89),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z4887,(R Z7780 u99 99),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z6875 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3137,Z7476,Z3137,Z3137⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5182,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1874,(R Z6110 u71 71),Z1874,Z1874⟩,⟨(R u113 Z2550 113),(R Z7004 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3375,Z7554,Z3375,Z3375⟩⟩,⟨⟨(R Z1143 u85 85),Z5338,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2038 48),(R (R Z6556 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2768,(R (R Z7113 u71 71) u85 85),Z2768,Z2768⟩,⟨Z3619,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1430 32),Z5469,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,(R Z6790 u68 68),Z2218,Z2218⟩,⟨Z2995,Z7409,Z2995,Z2995⟩,⟨Z3832,(R Z7707 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5058,Z7800,(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1649 96),Z5784,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R Z6935 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3181,(R Z7493 u83 83),Z3181,Z3181⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5209,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1929,(R Z6314 u99 99),Z1929,Z1929⟩,⟨Z2648,Z7020,Z2648,Z2648⟩,⟨Z3451,(R (R (R (R Z7574 u55 55) u83 83) u85 85) u119 119),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z1210 32),Z5381,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z6641,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2861 u55 55),(R (R (R Z7133 u55 55) u71 71) u119 119),(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3663,(R (R Z7655 u85 85) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z1484,Z5541,Z1484,Z1484⟩,⟨(R u48 Z2260 48),(R (R (R (R Z6814 u55 55) u68 68) u83 83) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3030,(R Z7426 u85 85),Z3030,Z3030⟩,⟨Z3866,(R Z7724 u89 89),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28261 ok28261)
