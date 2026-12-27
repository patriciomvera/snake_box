import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s37915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 909818395200405542) (lf 57349)) (node (lf 1319065) (lf 981902377450422358) (lf 1319065) (lf 1319065)) (node (lf 118210990497927) (lf 9371846809433940754486) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 7305577260705321746440) (lf 1810649) (lf 1810649))) (node (node (lf 352267) (lf 3211639) (lf 111061815083046) (lf 352267)) (node (lf 26941189349391) (lf 7822122132363240767512) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 9298276037806919712880) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 738668413609689100) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 1116982327987077144) (lf 7748542346939895201862) (lf 44531361898509)) (node (lf 11437512784544570728486) (lf 9297996768450533867548) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 9003002018649834406036) (lf 1157540562887917588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827377979483) (lf 1098989369148653580) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14429659271) (lf 927837191689322542) (lf 14429659271) (lf 14429659271)) (node (lf 16980091037) (lf 8855256902879259574312) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 1107994370789785670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 8781596013080202592270) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 108862657577010) (lf 2617319431)) (node (lf 1324087980348203014) (lf 5829855753602429288464) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1663051) (lf 8855364999165921312826) (lf 1663051) (lf 1663051)) (node (lf 133056612319394) (lf 134151425556488) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 409642) (lf 81000833945388945089052676)) (node (lf 1071953480082833550) (lf 9371657641756916432920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 88519813185544) (lf 5436465225) (lf 5436465225)) (node (lf 134706483601589) (lf 7453151215494289850380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697043081) (lf 1134996726765027356) (lf 9224317903835385970762) (lf 114908697043081)) (node (lf 3825541145) (lf 8043555122140730982430) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 141298384584742) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034554964132026) (lf 7748299121773691174926) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10330573028833030774792) (lf 1135006073083625524) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 9372062974519473537064) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 14093533217) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 945846091634065428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 13557334090) (lf 13745036271623)) (node (lf 10920724719606218145800) (lf 6420178585559972954128) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173263995018) (lf 9372062984415078187066) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7583899689) (lf 1107960283043020808) (lf 7583899689) (lf 7583899689))) (node (node (lf 918828892453732493) (lf 734173610343907344) (lf 1108000964973576234) (lf 918828892453732493)) (node (lf 11879702697) (lf 7379409283991684235292) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 1157555955514064908) (lf 16174948497) (lf 16174948497)) (node (lf 1684412239320891446) (lf 1107975677682827276) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1728659) (lf 1144003926154002462) (lf 9224480037820018114642) (lf 1728659)) (node (lf 8254890043) (lf 7527109338470707314718) (lf 8254890043) (lf 8254890043)) (node (lf 5973286937) (lf 10804936746) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634747998) (lf 1125990076326559758) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10404224882845128212490) (lf 963872585778118714) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 1564857) (lf 7600896323561772761134) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 141303754948726) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 1107966880112787476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 1126030759733182574) (lf 110511187435657)) (node (lf 1342097980676988938) (lf 7895990169053459496976) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 43435743043599) (lf 9372062994310682837068) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058063) (lf 7748542312855034740744) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 96217938927759) (lf 1144003925214478352) (lf 1071967769371164722) (lf 96217938927759)) (node (lf 1387141674337476628) (lf 7600842270470639566876) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 48933972369429) (lf 909815644944941070) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372063017957968363702) (lf 945832893065084940) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 8855419026968287068190) (lf 8389107771) (lf 8389107771)) (node (lf 6241869899) (lf 111055640870945) (lf 6241869899) (lf 6241869899)) (node (lf 9445881521099197104318) (lf 909805195020877838) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 1080976071694614604) (lf 1302559) (lf 1302559)) (node (lf 14228750536) (lf 9371909855430677545006) (lf 14228750536) (lf 14228750536)) (node (lf 778333) (lf 5460875831733246869512) (lf 778333) (lf 778333)) (node (lf 3227943) (lf 9224281845351552991252) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 134151560003622) (lf 1138823)) (node (lf 99517413531813) (lf 1144031964036055126) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035941177416278150) (lf 9371900852629469298742) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1777873) (lf 8781316786604770230280) (lf 1777873) (lf 1777873))) (node (node (lf 13624254603) (lf 3408249) (lf 8781596026274342125606) (lf 13624254603)) (node (lf 61026049810447) (lf 6198817661073102192664) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491847) (lf 88520216551438) (lf 131406606491847) (lf 131406606491847)) (node (lf 140753663541424) (lf 7453124193896525578252) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 82208726765350394861289480) (lf 774708756574732316) (lf 9224281872839343685702) (lf 82208726765350394861289480)) (node (lf 135802505322663) (lf 8043735265026314502172) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907539) (lf 141303619944468) (lf 65427317907539) (lf 65427317907539)) (node (lf 1702428837122097210) (lf 8781596011980690964492) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14429905043) (lf 1116988376039227438) (lf 14429905043) (lf 14429905043)) (node (lf 4228341807) (lf 7600896320263237877800) (lf 4228341807) (lf 4228341807)) (node (lf 1126020867820241098) (lf 945866977925742625) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326211) (lf 130851414065166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 130852890460210) (lf 4765048839)) (node (lf 100616656707719) (lf 7600743184681767469072) (lf 100616656707719) (lf 100616656707719)) (node (lf 1486237360290619402) (lf 8043735281518988918842) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577781959) (lf 747672308289945608) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3473789) (lf 13288128554) (lf 112709673787531)) (node (lf 1450033) (lf 7379517368183718068248) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 17248092168) (lf 5436448785) (lf 5436448785)) (node (lf 139104664330421) (lf 1098959682334261260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252850316) (lf 783715955963707422) (lf 137452510462026) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 7895990176750040891422) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 909818389160312865) (lf 14967038151) (lf 14967038151)) (node (lf 1711438235534573628) (lf 9076464695083194810382) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 14564139161) (lf 927841589735833654) (lf 14564139161) (lf 14564139161)) (node (lf 12819226783) (lf 8855220876281263800364) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 134154512121889) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 1107975678219698196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 1126010968523882570) (lf 22541666230281)) (node (lf 97318121824393) (lf 7526983229984559317008) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495245659191222284) (lf 8855401035659521736776) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846250187) (lf 9127215112) (lf 16846250187) (lf 16846250187))) (node (node (lf 25840603766799) (lf 810737552788455440) (lf 16509747242) (lf 25840603766799)) (node (lf 11879686289) (lf 7895918118056491204636) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046546) (lf 725160913396727822) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204444672215) (lf 91268860657676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29138736029701) (lf 819747502097350696) (lf 9224480053213180903534) (lf 29138736029701)) (node (lf 8254873651) (lf 8043618172535514284062) (lf 8254873651) (lf 8254873651)) (node (lf 16711885015) (lf 111061479538730) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711701987074490430) (lf 7748380186566983991310) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1946329101) (lf 1135009371618508858) (lf 1946329101) (lf 1946329101)) (node (lf 1548473) (lf 9297996778346138517550) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 738667313829609480) (lf 6375989279) (lf 6375989279)) (node (lf 3293467) (lf 1071938082557018132) (lf 3293467) (lf 3293467)))) (node (node (node (lf 900803498022609030) (lf 3539297) (lf 91262820892710) (lf 900803498022609030)) (node (lf 33538124898317) (lf 8043618164838932889616) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197523471) (lf 9371909873022863589454) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 9224281838754483224584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113810124955787) (lf 774708756306296856) (lf 1071972167417741362) (lf 113810124955787)) (node (lf 134702859460773) (lf 7379508363183486566428) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531274456747122708) (lf 1071945231530573838) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 9372058511608756486326) (lf 1107962482066341900) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733705035423890) (lf 927836092177694764) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094009373) (lf 9372026940224896368670) (lf 4094009373) (lf 4094009373)) (node (lf 8255168603) (lf 17248976946) (lf 8255168603) (lf 8255168603)) (node (lf 1056893) (lf 1107963581577969678) (lf 1056893) (lf 1056893))) (node (node (lf 10551960982613844549646) (lf 963883580894396494) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630279) (lf 9150666020136072118318) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 639585917232857096) (lf 778273) (lf 778273)) (node (lf 3424553) (lf 9224317874148572020756) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 108862657577002) (lf 1335435)) (node (lf 98967590576290) (lf 1144034163059310682) (lf 98967590576290) (lf 98967590576290)) (node (lf 4899528713) (lf 9372062982216054931510) (lf 4899528713) (lf 4899528713)) (node (lf 1712289) (lf 747687707224096776) (lf 1712289) (lf 1712289))) (node (node (lf 15944059559941) (lf 3506553) (lf 16375922726) (lf 15944059559941)) (node (lf 131403519221927) (lf 6862900447727854010392) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 137449759055994) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 1098956383799328780) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849055752) (lf 900809546141335580) (lf 9224317901636362715206) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 9371927859933582409756) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 108862658322502) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140411) (lf 16375709708) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 963857191877623942) (lf 837768497676632116) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 4228309023) (lf 9371783751342576058408) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1071967769371164705) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 1099009160492466190) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 909835987386449990) (lf 13355786375)) (node (lf 127005875364007) (lf 6641530507245635469328) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221707) (lf 9371909862027747311674) (lf 120410282221707) (lf 120410282221707)) (node (lf 991345) (lf 8781397851398063046664) (lf 991345) (lf 991345))) (node (node (lf 95118293082253) (lf 3383707) (lf 13556596778) (lf 95118293082253)) (node (lf 7583703087) (lf 9371864807339775852568) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1157560353292206088) (lf 14027448521) (lf 14027448521)) (node (lf 1135041812513849524) (lf 90169349062668) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 172051) (lf 918823944785068062) (lf 1108019662308687946) (lf 172051)) (node (lf 12416622745) (lf 6862999530218191224862) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1157540564095877158) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 90169483345934) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107160605) (lf 1080963977066709046) (lf 6107160605) (lf 6107160605)) (node (lf 516145) (lf 9297996777246626889772) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 17248927854) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 1108000968060878930) (lf 79790579942186610048679940)) (node (lf 6789194545579406164104) (lf 8043492064049366286352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 9372026963314640552008) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574767) (lf 1125974681821003784) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863667727) (lf 918823943845543952) (lf 135256305745962) (lf 43433863667727)) (node (lf 16174686353) (lf 9297870667660967264284) (lf 16174686353) (lf 16174686353)) (node (lf 133605361361107) (lf 88520215838734) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775308983) (lf 909804095509184524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 927833893154439208) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705696443) (lf 9371783745845017919518) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 1318954) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824383) (lf 909805195020812302) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85837127663781805736230924) (lf 981894680869027912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 8855337970971087274030) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 7305541231908302716936) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 108861583835156) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138699) (lf 3285391) (lf 1107976775717437478) (lf 1138699)) (node (lf 846773498580074636) (lf 5829873772398985314328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143362735) (lf 130851011411976) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600770206283894702214) (lf 837759151089598488) (lf 15972810802) (lf 7600770206283894702214)) (node (lf 1098981675520925844) (lf 9371765730346996776988) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14295916693) (lf 1157560353694859278) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554745) (lf 108861046964236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954862087519273109) (lf 1116987276527599660) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 7600842277067709333544) (lf 12685107373) (lf 12685107373)) (node (lf 8255135819) (lf 909835987185123398) (lf 8255135819) (lf 8255135819)) (node (lf 2105597) (lf 9224263827654508593166) (lf 2105597) (lf 2105597))) (node (node (lf 999903581619609742) (lf 1135020366734786638) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12027664488512367419398) (lf 9371864822732938641460) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 729121) (lf 78074452492296) (lf 729121) (lf 729121)) (node (lf 3260715) (lf 137448886583316) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1409359877) (lf 3473729) (lf 130852890460202) (lf 1409359877)) (node (lf 10846928735012546469894) (lf 1135043456478969976) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13490512009) (lf 9150485882748046737466) (lf 13490512009) (lf 13490512009)) (node (lf 1892515) (lf 909817293809729544) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 3244411) (lf 9224443984833743274022) (lf 42333143932933)) (node (lf 131403384938639) (lf 7895918115857467949080) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 725160912994074632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 6124985642184786214924) (lf 16846315731) (lf 16846315731))) (node (node (lf 97316511015049) (lf 963859940924637212) (lf 115462277578826) (lf 97316511015049)) (node (lf 8120639543) (lf 7895963155152276619294) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 135250937127030) (lf 16577667287) (lf 16577667287)) (node (lf 140204578660539) (lf 9224443970540092112908) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 963870386419810438) (lf 963869287243235380) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 8523341855) (lf 9371864816135868874792) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 141303620386890) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 90169885933588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3457357) (lf 134153707487302) (lf 1368199)) (node (lf 8486322024707295297670) (lf 7822122127965194256400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 9371927876426256826426) (lf 129206509461643) (lf 129206509461643)) (node (lf 991273) (lf 909801896485928968) (lf 991273) (lf 991273))) (node (node (lf 774704907479523466) (lf 3506559) (lf 1126010965704917034) (lf 774704907479523466)) (node (lf 3288670225) (lf 6346391615862070296604) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 88520081621004) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 945846091097194508) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 679955) (lf 981874339568369694) (lf 135254024044626) (lf 679955)) (node (lf 16711622809) (lf 6863008537417445982238) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1157555957258895398) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 11007016974) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107160587) (lf 900822190994817082) (lf 6107160587) (lf 6107160587)) (node (lf 1056825) (lf 6863008546213539004462) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 16778535034) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 909808493555695636) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325703) (lf 3539287) (lf 16510124150) (lf 92919001325703)) (node (lf 828759099802173576) (lf 9371720687753653223440) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 990906280989769868) (lf 9298086866831360507980) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648379043718479918) (lf 8781541966586139164680) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 87420906365067) (lf 981874338628845584) (lf 1071965570347876402) (lf 87420906365067)) (node (lf 1378133375302656018) (lf 6862963500321660567580) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1089988771796639890) (lf 891790796242821134) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310323383) (lf 134149814173708) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86321931657363) (lf 1080956280485314600) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548349) (lf 8855364983772758523934) (lf 1548349) (lf 1548349)) (node (lf 9150562459341049888920) (lf 17248976938) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140203773386943) (lf 134149948391438) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990879889489035404) (lf 1144024267454660680) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 2105521) (lf 8855364992568851546158) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 8781280757807751200776) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 7748542319452104507412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033271307) (lf 3441009) (lf 1107976775717503014) (lf 5033271307)) (node (lf 103365704188044) (lf 6862891440528599253016) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858267791) (lf 9372026971011221946454) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 9076870015751124008968) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842271574514024582) (lf 954852741401444376) (lf 134156391399474) (lf 7600842271574514024582)) (node (lf 31339772796967) (lf 7896044218846057807900) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 88520618557460) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302812229816) (lf 9224263826554996965388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671562887) (lf 819750800632234030) (lf 10671562887) (lf 10671562887)) (node (lf 12685058205) (lf 9150368779262130241576) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1071965570347876385) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 1098989369282871310) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 1080980469741125716) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 8855274924974350483510) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 738671711876186120) (lf 1827033) (lf 1827033)) (node (lf 3506477) (lf 9224480003735157653524) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 945847192219435046) (lf 90117)) (node (lf 1319057) (lf 1080981569252753494) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 9371864823832450269238) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 7453151213295266594824) (lf 1810641) (lf 1810641))) (node (node (lf 614411) (lf 3252619) (lf 8781559997477323096102) (lf 614411)) (node (lf 34637770743847) (lf 7895909108658213191704) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491851) (lf 9372063014101892137072) (lf 131406606491851) (lf 131406606491851)) (node (lf 13577380161132323012656) (lf 639588115719241740) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26939175854089) (lf 1144003925751349272) (lf 111063962566726) (lf 26939175854089)) (node (lf 12416639143) (lf 9371783744745506291740) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 10805739540) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 9076707888363561631756) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14429905049) (lf 963865988708352046) (lf 14429905049) (lf 14429905049)) (node (lf 9298010295745849426076) (lf 9150404808059149271080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 999920078253867210) (lf 1107994368642302022) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3285391) (lf 1098993767329447950) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 111061680865330) (lf 4764803079)) (node (lf 100617059377319) (lf 6346364587667236257808) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 9150512904345811009594) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577847527) (lf 1107975677414391816) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 130849266090026) (lf 81000834017453136196747268)) (node (lf 1071961176731410574) (lf 6641584554839210524696) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 891801246032773128) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 7748299120674179547148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114910844559497) (lf 1144003926019784732) (lf 130855440597066) (lf 114910844559497)) (node (lf 8120639529) (lf 7379481342685233922078) (lf 8120639529) (lf 8120639529)) (node (lf 14430134471) (lf 891803990382395425) (lf 14430134471) (lf 14430134471)) (node (lf 9298289549712696230074) (lf 81373390077966) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107194376) (lf 1144013272338382900) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 6862972516317008347180) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 14094180434) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 11007066132) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13745036271621) (lf 3195219) (lf 1071967772995338314) (lf 13745036271621)) (node (lf 97318121824421) (lf 6641539514444890226704) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173398212746) (lf 9371864833728054919240) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8120770601) (lf 1125974681820938248) (lf 8120770601) (lf 8120770601))) (node (node (lf 1171471) (lf 756694357259911184) (lf 1126015363751493674) (lf 1171471)) (node (lf 11879702673) (lf 7526983236581629083676) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 134151224262668) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684415537855774774) (lf 1125990076192342028) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1220629) (lf 774711505823563816) (lf 16376512622) (lf 1220629)) (node (lf 8254906427) (lf 7600896314765679738910) (lf 8254906427) (lf 8254906427)) (node (lf 8120901657) (lf 17247387690) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747966) (lf 747675606824828942) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404369013426366857226) (lf 981886984287633466) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 1564849) (lf 8043618181331607306286) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 141304023384186) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 909808493555761172) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3473761) (lf 135256306122870) (lf 110512261177481)) (node (lf 1342104577746755594) (lf 8855220860888101011472) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 52232104534031) (lf 9372081008709192351820) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735759) (lf 111059801817096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124972175) (lf 734172511369134104) (lf 1107996566926999602) (lf 113810124972175)) (node (lf 101716973625493) (lf 8855220867485170778140) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995624981) (lf 1157536164438687758) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372063017957968232630) (lf 9395650572) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 117108525703317) (lf 837764099630121004) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 9150566932148176764958) (lf 4094074925) (lf 4094074925)) (node (lf 8255152219) (lf 141300800766002) (lf 8255152219) (lf 8255152219)) (node (lf 9445881518900173848766) (lf 945833992576712718) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4228112399) (lf 1117004868713644108) (lf 4228112399) (lf 4228112399)) (node (lf 1671368) (lf 8855419035764380090414) (lf 1671368) (lf 1671368)) (node (lf 778329) (lf 738668413341253640) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 115458653700116) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1107976778805067814) (lf 1204359)) (node (lf 810742502202319010) (lf 1080983768276009050) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035945575462789254) (lf 9371909859828724056118) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2105561) (lf 1098959682065825800) (lf 2105561) (lf 2105561))) (node (node (lf 13624270987) (lf 3424633) (lf 1098993768940060710) (lf 13624270987)) (node (lf 61026049777679) (lf 6346391613663047041048) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 88520619204628) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 7748272099076415275020) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 82209907356971112272592904) (lf 783715955829489692) (lf 115462009143366) (lf 82209907356971112272592904)) (node (lf 16577454263) (lf 8855419025868775440412) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003847) (lf 1107974028952256532) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936633724986) (lf 9076743917160580661260) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14429905055) (lf 1135002774548742190) (lf 14429905055) (lf 14429905055)) (node (lf 4228341791) (lf 8043618178033072422952) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331868874) (lf 945866983227408458) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 16375726094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 16375906354) (lf 9597689991)) (node (lf 127005875314855) (lf 7895891089861657165840) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416455883) (lf 8043744288718243676218) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3506557) (lf 134153706717226) (lf 95118293049483)) (node (lf 3288719405) (lf 9371765728147973521432) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1071945231127920648) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863572) (lf 9076464693983683182604) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7674638256168252850312) (lf 810737553727979550) (lf 1099009164518998090) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 8043564129339985739806) (lf 12416639129) (lf 12416639129)) (node (lf 16577716439) (lf 909818394999078950) (lf 16577716439) (lf 16577716439)) (node (lf 14020102025499227422780) (lf 9224038647673139658766) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7969822190145161560200) (lf 954863187500105782) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1157560358258262098) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1125990076729212948) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 14094205010) (lf 40133852274697)) (node (lf 101716168335497) (lf 7600770206279531741200) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432139) (lf 9371909869724328706120) (lf 14027432139) (lf 14027432139)) (node (lf 137454927306954) (lf 1071931485487251464) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 43432789811215) (lf 819744752043212816) (lf 16778215466) (lf 43432789811215)) (node (lf 16174686381) (lf 8043492070646436053020) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157712302098) (lf 90170759168014) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204444672183) (lf 9076545758776975998988) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801155093) (lf 837761900606865448) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254873643) (lf 8855274911780210950174) (lf 8254873643) (lf 8254873643)) (node (lf 14564384921) (lf 141300800765994) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889967) (lf 91268994875406) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 4093878293) (lf 1144016570873266234) (lf 4093878293) (lf 4093878293)) (node (lf 1548465) (lf 9371783754641110941742) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 6124949611188743929864) (lf 8523603999) (lf 8523603999)) (node (lf 3326235) (lf 1125981278890770452) (lf 3326235) (lf 3326235)))) (node (node (node (lf 900812294115631238) (lf 3211631) (lf 909818389160345638) (lf 900812294115631238)) (node (lf 1351112876781576204) (lf 7600959357463881646096) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 100948774286038799349235726) (lf 9371927887421373104206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407411798191) (lf 115457848393736) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 113811198697611) (lf 783715955561054232) (lf 134154512121906) (lf 113811198697611)) (node (lf 134702322458773) (lf 7822230220953321111580) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368595) (lf 1157555955648282638) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 1125976880844259340) (lf 2039929) (lf 2039929))) (node (node (lf 954848893111279762) (lf 963864889196724268) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8389107757) (lf 6715398561528040243240) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 141303753916466) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056889) (lf 7748524301755060109326) (lf 1056889) (lf 1056889))) (node (node (lf 12819095695) (lf 981897979403911246) (lf 12819095695) (lf 12819095695)) (node (lf 47834058006599) (lf 9372026949020989390894) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 7305550239107557474312) (lf 761945) (lf 761945)) (node (lf 3457321) (lf 130851816718356) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 111061680865322) (lf 1335443)) (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095304) (lf 9372080996614564446262) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9445732885817342951584) (lf 90169080627208) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 24740957921293) (lf 3539321) (lf 135251071254566) (lf 24740957921293)) (node (lf 131403519221903) (lf 7526983234382605828120) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 725156514947497992) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 9076437672385918910476) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 918823944650850332) (lf 130855172161606) (lf 79724190736521)) (node (lf 3825655861) (lf 9372026939125384740892) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 111061681578058) (lf 14564384979) (lf 14564384979)) (node (lf 139105067032763) (lf 135249326424076) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 963870386419859602) (lf 900818892459933748) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 8523341879) (lf 7600959370658021179432) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 1071967772794011722) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 9224443971639603740686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3293515) (lf 945864784405479494) (lf 1171591)) (node (lf 6715398561535624495238) (lf 6862891436130552741904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129206375243915) (lf 8855419042361449857082) (lf 129206375243915) (lf 129206375243915)) (node (lf 925769) (lf 9076545756577952743432) (lf 925769) (lf 925769))) (node (node (lf 112710479126669) (lf 3408255) (lf 1071967769371164714) (lf 112710479126669)) (node (lf 3288703017) (lf 7896134288639582126104) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 725160913262510092) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982617780) (lf 90169349128204) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 3422724115) (lf 927831144039825438) (lf 9224480033421971603530) (lf 3422724115)) (node (lf 16711622837) (lf 7600869293167915466782) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 11141390374) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 891802895702867982) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660563) (lf 1116992774085738550) (lf 3959660563) (lf 3959660563)) (node (lf 516129) (lf 9371864818334892130348) (lf 516129) (lf 516129)) (node (lf 14832738461) (lf 1999009) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 91269397528596) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 1126015366570393682) (lf 79791760605864921497911300)) (node (lf 828759099802173604) (lf 8855148803294062952464) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 121509793849485) (lf 9372062992111659581512) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856700463) (lf 7453376393276635529224) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81605370651179753903570950) (lf 927831143100301328) (lf 1126035154961088554) (lf 81605370651179753903570950)) (node (lf 32439284441139) (lf 9371657643955939688476) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 141296773971982) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421719) (lf 945832893065019404) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801122309) (lf 954855490918711336) (lf 46732801122309) (lf 46732801122309)) (node (lf 137451705696443) (lf 7600959365160463040542) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885001) (lf 2105386) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388959) (lf 945833992576647182) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914386137229) (lf 1080973872671359048) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515681) (lf 9150485876150976970798) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 7453115184498247565320) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 8781541973183208931348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006739467) (lf 3342703) (lf 945847186716246054) (lf 1006739467)) (node (lf 103365905588388) (lf 6346382606463792283672) (lf 103365905588388) (lf 103365905588388)) (node (lf 131405666967755) (lf 9372026969911710318676) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 16375676936) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600842263877932630150) (lf 900809545872900120) (lf 1998898) (lf 7600842263877932630150)) (node (lf 1098979476296204436) (lf 7379535384781250838556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470319253) (lf 1157562552718147598) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775325369) (lf 8781541968785162420236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10671562899) (lf 1135001675037114412) (lf 10671562899) (lf 10671562899)) (node (lf 12685107357) (lf 7895990182247599030312) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 1157536168196784198) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 7748542316153569624078) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 1144027565989544014) (lf 1318945) (lf 1318945)) (node (lf 1468216364308684806) (lf 9372026952319524274228) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 663585) (lf 8781289765007005958152) (lf 663585) (lf 663585)) (node (lf 3309867) (lf 1099009160895119380) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1409392645) (lf 3506497) (lf 16375906346) (lf 1409392645)) (node (lf 1324087980348211239) (lf 1144050655733727352) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399305) (lf 8043699252721969889338) (lf 14027399305) (lf 14027399305)) (node (lf 1990891) (lf 945846090828759048) (lf 1990891) (lf 1990891))) (node (node (lf 42334217674757) (lf 3277179) (lf 108856349179946) (lf 42334217674757)) (node (lf 131404458745999) (lf 8043492068447412797464) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 90169080553480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163149394130) (lf 666609713483513868) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 114908697059465) (lf 981874339434151964) (lf 8781596046065551425610) (lf 114908697059465)) (node (lf 3825639465) (lf 8043537107742221467678) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 137449960644730) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501134042) (lf 9224479999337111142412) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1253401) (lf 981883685752750132) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 7896134297435675148328) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 1157560357721391178) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 90169885999124) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3490125) (lf 1107994370991112262) (lf 1630343)) (node (lf 1384489) (lf 8043483056850111528976) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 9150666026733141884986) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 598057) (lf 945830694041763848) (lf 598057) (lf 598057))) (node (node (lf 918820095555379338) (lf 3539327) (lf 14093533226) (lf 918820095555379338)) (node (lf 7583703081) (lf 6420178592157042720796) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 891801246301208588) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 11007000588) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5570453523) (lf 1080953531370700830) (lf 1099009165055869010) (lf 5570453523)) (node (lf 9150418326558640242840) (lf 8043600158137004769310) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901717) (lf 1157560355305472038) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 1071946880798015502) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107389983) (lf 918836589504331834) (lf 6107389983) (lf 6107389983)) (node (lf 401441) (lf 7896026214343152943150) (lf 401441) (lf 401441)) (node (lf 6376087631) (lf 17249026170) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 945837291111530516) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 16778559610) (lf 110511187370119)) (node (lf 828759099802157192) (lf 6862972500923845558288) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 1648386740299874350) (lf 1098987169856929800) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 96216999387275) (lf 1080953530431176720) (lf 1126008766681628722) (lf 96216999387275)) (node (lf 1378133375436873746) (lf 9297933718055750565916) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1089990970819895442) (lf 891801246435426318) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204310192311) (lf 1107962482066276364) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108257235091) (lf 1116985077504344104) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124085) (lf 9371873817837565493278) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 141303753916458) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 1107963581577904142) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282853224596) (lf 927853684363739212) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 2105505) (lf 9298086850338686091310) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1098955284019249160) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 111060607123476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122891) (lf 3457393) (lf 1125991174495420454) (lf 122891)) (node (lf 846773498580074636) (lf 7379400274593406222360) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 9298239996915272777818) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762365821102) (lf 9224443968341068857352) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1187857) (lf 963859940656201752) (lf 1108016358136594482) (lf 1187857)) (node (lf 34638307680295) (lf 8043618171436002656284) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443482325) (lf 891801246838079508) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315055288) (lf 7748542315054057996300) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282224793) (lf 837765199141748782) (lf 12282224793) (lf 12282224793)) (node (lf 16980091061) (lf 7822230227550390878248) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1071965573770756166) (lf 138003676356819) (lf 138003676356819)) (node (lf 3219847) (lf 9076707889463073259534) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 1117009266760155220) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 9150422830154240180278) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 6124985639985762959368) (lf 1827025) (lf 1827025)) (node (lf 3457327) (lf 91270471303206) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 11141414950) (lf 155653)) (node (lf 1351843) (lf 1117010366271782998) (lf 1351843) (lf 1351843)) (node (lf 1035945575865450695) (lf 7896134305132256542774) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105565) (lf 7748299118475156291592) (lf 2105565) (lf 2105565))) (node (node (lf 5033517067) (lf 3309943) (lf 9224281855247157641254) (lf 5033517067)) (node (lf 25841409253391) (lf 8043483061248158040088) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439694991) (lf 9372081028500401651824) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191877809) (lf 639588116256112652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898505) (lf 734173611149213724) (lf 8781560015069509140550) (lf 44531361898505)) (node (lf 16577405111) (lf 9371864809538799108124) (lf 16577405111) (lf 16577405111)) (node (lf 48934106587207) (lf 17248190484) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727731871803) (lf 9224281840953506480140) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12282224787) (lf 981880387217866798) (lf 12282224787) (lf 12282224787)) (node (lf 1564735) (lf 9371765736944066543656) (lf 1564735) (lf 1564735)) (node (lf 1126021967399051474) (lf 1126008769299300422) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293443) (lf 9076743918260092289038) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 115459727441970) (lf 2617368583)) (node (lf 96218610196615) (lf 6420151563962208682000) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486230763086635018) (lf 9298086856935755857978) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040911047) (lf 1125990075923906568) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 3416479) (lf 135247849472042) (lf 86321394720907)) (node (lf 8781505959783715618958) (lf 7600842268271616311320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 909815644542287880) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 81373255860236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6493974569610265067656) (lf 756694358199435294) (lf 16376217674) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 7527055295275178770462) (lf 8120639513) (lf 8120639513)) (node (lf 16577650899) (lf 891803996489564198) (lf 16577650899) (lf 16577650899)) (node (lf 9372076526007534436538) (lf 8781316789903305113614) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10268876937) (lf 837769597188259894) (lf 10268876937) (lf 10268876937)) (node (lf 12819292319) (lf 7600842279266732589100) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 17248698450) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 1071946881200668692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541129293829) (lf 3227987) (lf 134153975922762) (lf 22541129293829)) (node (lf 101716168335525) (lf 6862900443329807499280) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 8855365006862502707272) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 909801896485994504) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204103) (lf 774708755769425936) (lf 15972810794) (lf 17043571204103)) (node (lf 16174686383) (lf 7600770212876601507868) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 141303619878924) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 747674507313201164) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29139004497941) (lf 783718705078321192) (lf 16510779510) (lf 29139004497941)) (node (lf 3959840811) (lf 7822257243650597011486) (lf 3959840811) (lf 3959840811)) (node (lf 14564384981) (lf 108862456250410) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 7305658328797149446158) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426501074954) (lf 1080966176089964602) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 1564833) (lf 8855274920576303972398) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 1157562559697469558) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 945837291111596052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261243017) (lf 3490145) (lf 137455329378426) (lf 110512261243017)) (node (lf 1342104577880973322) (lf 7379517363785671557136) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 61028197556239) (lf 8855401038958056620110) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 1098989368880218120) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198713999) (lf 734173610880778264) (lf 1126010965704917042) (lf 113811198713999)) (node (lf 134702591025317) (lf 9371729701549977747484) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531274456747122770) (lf 945844441963970574) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9150697582724241866934) (lf 1071933684510507020) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117110136316053) (lf 900814494413422636) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 9298140884738121613342) (lf 4094074909) (lf 4094074909)) (node (lf 6376087635) (lf 1318962) (lf 6376087635) (lf 6376087635)) (node (lf 2105473) (lf 9529868302) (lf 2105473) (lf 2105473))) (node (node (lf 6375596047) (lf 1135019267223158860) (lf 6375596047) (lf 6375596047)) (node (lf 1736904) (lf 9298140893534214635566) (lf 1736904) (lf 1736904)) (node (lf 778321) (lf 6124958618387998687240) (lf 778321) (lf 778321)) (node (lf 3309863) (lf 8781596016378737475604) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1125991177314582566) (lf 1335431)) (node (lf 94569275629730) (lf 1117012565295038554) (lf 94569275629730) (lf 94569275629730)) (node (lf 1035945575865442438) (lf 9150666024534118629430) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1777825) (lf 9076464691784659927048) (lf 1777825) (lf 1777825))) (node (node (lf 111060205011083) (lf 3449251) (lf 9224317884044176670758) (lf 111060205011083)) (node (lf 91277957943850287122137102) (lf 6420178589958019465240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 91270270689318) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663295664) (lf 78074720927756) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 82209907429036952849072140) (lf 810737553593761820) (lf 8781596043866528170054) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 9150566931048665137180) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822162) (lf 91270471270433) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140459) (lf 9224317869750525509644) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14429905031) (lf 1144009973803499566) (lf 14429905031) (lf 14429905031)) (node (lf 8523341883) (lf 8855274917277769089064) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1157540566511796298) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 135249460641806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 3195211) (lf 135250937036850) (lf 1122439)) (node (lf 127004935774343) (lf 5829873768000938803216) (lf 127004935774343) (lf 127004935774343)) (node (lf 113813212455051) (lf 9150548933142830039098) (lf 113813212455051) (lf 113813212455051)) (node (lf 15503777959) (lf 7748380183268449107976) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3539325) (lf 1126008766681628714) (lf 112710479093899)) (node (lf 3288719401) (lf 7822257240352062128152) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 134151224229896) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863540) (lf 9224038646573628030988) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674638256168252833928) (lf 837759151492251678) (lf 9076870052035007725642) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 16577650887) (lf 1157536166049300518) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025499227422780) (lf 747687707626749966) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 2080612371) (lf 963870386754863158) (lf 2080612371) (lf 2080612371)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1126015363751493665) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 747678904822841364) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 1071972171041849426) (lf 40134926016521)) (node (lf 97318121808009) (lf 7822131135164449013776) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 9371927884122838220872) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 134149545803784) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 837759150552727568) (lf 1108016358136594474) (lf 43433863553039)) (node (lf 11879653521) (lf 8855148809891132719132) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846519826) (lf 747686058359308302) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905775440087) (lf 76969169731596) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004465157) (lf 900812295390167080) (lf 29139004465157) (lf 29139004465157)) (node (lf 12752224443) (lf 9150422816960100646942) (lf 12752224443) (lf 12752224443)) (node (lf 14564368585) (lf 141301337702442) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889951) (lf 9076545759876487626766) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 6241361941) (lf 927851485340483656) (lf 6241361941) (lf 6241361941)) (node (lf 1548449) (lf 7600959373956556062766) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 630578717441228808) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 7453376399873705295892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294652502150) (lf 3244399) (lf 945847186716180518) (lf 900812294652502150)) (node (lf 97318390243469) (lf 9371864802941729341456) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 9298239990318203011150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 8781596009781667708936) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113811198828687) (lf 810737553325326360) (lf 1108000964973576242) (lf 113811198828687)) (node (lf 846777897163456660) (lf 8043591149838238384156) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832804051) (lf 134151224279054) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259286072) (lf 7453376395475658784780) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 954862087250813074) (lf 981879287706239020) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107741) (lf 6862972514117985091624) (lf 8389107741) (lf 8389107741)) (node (lf 6107586635) (lf 141304022384690) (lf 6107586635) (lf 6107586635)) (node (lf 1056881) (lf 108861181181966) (lf 1056881) (lf 1056881))) (node (node (lf 14966579343) (lf 1080977171206242382) (lf 14966579343) (lf 14966579343)) (node (lf 47834057990151) (lf 9372062977818008420398) (lf 47834057990151) (lf 47834057990151)) (node (lf 761889) (lf 7453124191697502322696) (lf 761889) (lf 761889)) (node (lf 3195179) (lf 16375775252) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 89070240874630) (lf 3408193) (lf 115459727441962) (lf 89070240874630)) (node (lf 30239724216359) (lf 1135039058432458864) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 8043681238323460374586) (lf 14027399367) (lf 14027399367)) (node (lf 1925351) (lf 90169080692744) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3187075) (lf 137450094542886) (lf 42333143965709)) (node (lf 105015105872015) (lf 7600770210677578252312) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 1157502079175065608) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846348531) (lf 9224011624975863758860) (lf 16846348531) (lf 16846348531))) (node (node (lf 97316511015053) (lf 927831143905607708) (lf 16376184902) (lf 97316511015053)) (node (lf 3825655849) (lf 9372080982320913285148) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 2105508) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578857179) (lf 137448349712396) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 963870386017157254) (lf 927840490224205876) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 4228243487) (lf 8855337967672552390696) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1157555959674814538) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 1108019658282156046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 13288898630) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 7379400270195359711248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 9150566947541339553850) (lf 129207314800843) (lf 129207314800843)) (node (lf 925737) (lf 74770146476040) (lf 925737) (lf 925737))) (node (node (lf 112711552868493) (lf 3441023) (lf 134153975185450) (lf 112711552868493)) (node (lf 3288702993) (lf 9372026936926361485336) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 90169349775372) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 891802895568650252) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 954852741804097566) (lf 130855977467986) (lf 5570207763)) (node (lf 12416524441) (lf 7822230222052832739358) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 17248337958) (lf 5973401673) (lf 5973401673)) (node (lf 1153060609606975708) (lf 909817294212382734) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389981) (lf 1135007172595253302) (lf 6107389981) (lf 6107389981)) (node (lf 499745) (lf 9298140892434703007788) (lf 499745) (lf 499745)) (node (lf 16980353181) (lf 2105588) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 9076545763175022510100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 15973253230) (lf 79791760605869319544422404)) (node (lf 792726454291169416) (lf 9297870661063897497616) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432077) (lf 8043708269816829296716) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 7748524298456525225992) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81605370723237347941498886) (lf 954852740864573456) (lf 909835981346619442) (lf 81605370723237347941498886)) (node (lf 32439150206995) (lf 6641584557038233780252) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970954121427) (lf 88520215904270) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310421687) (lf 9395585036) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 83417800140907063963435012) (lf 963862690173468712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16778756283) (lf 9371864810638310735902) (lf 16778756283) (lf 16778756283)) (node (lf 14564270233) (lf 130852689133610) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 9529802766) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121508719730837) (lf 1117002669690388552) (lf 121508719730837) (lf 121508719730837)) (node (lf 2105529) (lf 7896134300734210031662) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 7748263089678137262088) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 9076689878363098628116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106507) (lf 3375473) (lf 11140481062) (lf 106507)) (node (lf 96768634421388) (lf 6420169582758764707864) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 135249057988616) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7600842271574581174410) (lf 918823944382414872) (lf 16509747250) (lf 7600842271574581174410)) (node (lf 1098981675319459988) (lf 7600896313666168111132) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443449557) (lf 747686058761961492) (lf 16443449557) (lf 16443449557)) (node (lf 136905641107641) (lf 1098987170125365260) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282175635) (lf 1144008874291871788) (lf 12282175635) (lf 12282175635)) (node (lf 16980091067) (lf 8043564134837543878696) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 13288874054) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 111060204470286) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 963886879429279828) (lf 270367) (lf 270367)) (node (lf 1468220762355195910) (lf 7896044233139708969014) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 106390194915959185433296928) (lf 9076437670186895654920) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326251) (lf 9076870022348193775636) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1105927) (lf 3522881) (lf 135250937036842) (lf 1105927)) (node (lf 1324083581899038726) (lf 1144052854756982908) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14564270217) (lf 9371864826031473524794) (lf 14564270217) (lf 14564270217)) (node (lf 1925283) (lf 11006967816) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3309947) (lf 111055640870954) (lf 42334217805837)) (node (lf 855780697969049742) (lf 8855148807692109463576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 90170759118856) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 666609714020384780) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114910844559503) (lf 1080953531236483100) (lf 1098993771355979850) (lf 114910844559503)) (node (lf 3825639449) (lf 6420241643651337650206) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 141304022728826) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134010) (lf 738671712278839310) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10330573015638421438472) (lf 1080962877555081268) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819325103) (lf 9298239969427482083368) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1126010965704917025) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 891802896105521172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 1126008769500627014) (lf 13356032135)) (node (lf 2751782921) (lf 9371648630159615164432) (lf 2751782921) (lf 2751782921)) (node (lf 981897982156300426) (lf 9298239979323086733370) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121098313) (lf 9127149576) (lf 8121098313) (lf 8121098313))) (node (node (lf 918828891648401546) (lf 734170311808974864) (lf 1071972167417741354) (lf 918828891648401546)) (node (lf 7583703057) (lf 6641539521041959993372) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 17248124940) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 1071946880663797772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220755) (lf 1116982328389730334) (lf 9224444009022999085138) (lf 1220755)) (node (lf 1531963) (lf 9371765731446508404766) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1125991177113255974) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 134151425605646) (lf 2089087) (lf 2089087))) (node (node (lf 6107389971) (lf 927843788759089210) (lf 6107389971) (lf 6107389971)) (node (lf 96718788214909369626001440) (lf 9150404811357684154414) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 1157560360137310318) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 9932455956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 134156391841902) (lf 110512261111943)) (node (lf 32438747504683) (lf 7379481334988652527632) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232104534087) (lf 9371927886321861476428) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192090831) (lf 9076689871766028861448) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431691) (lf 1116982327450206224) (lf 945866977925742642) (lf 113809185431691)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113170) (lf 1157533965415399438) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 135805189939383) (lf 1125976880844193804) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626131) (lf 1134999476013858856) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124077) (lf 8043735266125826129950) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978131) (lf 141304022384682) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445881521099734106302) (lf 1125977980355821582) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282853224588) (lf 963882481382768716) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 8855401021365870575662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 9076428662987640897544) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 8781559987581718446100) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885804043) (lf 3482023) (lf 108862791794726) (lf 2885804043)) (node (lf 1433647) (lf 7526974227183351070744) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 9372026973210245202010) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762097385646) (lf 9224479997138087886856) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9346855575561) (lf 981874339165716504) (lf 1126030756914511922) (lf 9346855575561)) (node (lf 65424633258023) (lf 8855274910680699322396) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832803989) (lf 909815645347594260) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410180837560) (lf 111060070252556) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14429708441) (lf 900815593925050414) (lf 14429708441) (lf 14429708441)) (node (lf 12684992669) (lf 6863008542915004121128) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 1157555959406379078) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 9224281842053018107918) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 1135023665269669972) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 8855337975369133785142) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 666607514460258312) (lf 2105567) (lf 2105567)) (node (lf 3522863) (lf 91270471368742) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3326259) (lf 1071947981786038310) (lf 1161938600137375748)) (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 963883583378350214) (lf 9371873831031705026614) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810593) (lf 81372987424776) (lf 1810593) (lf 1810593))) (node (node (lf 9597722763) (lf 3375481) (lf 115459861659686) (lf 9597722763)) (node (lf 61026049810471) (lf 9371648634557661675544) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 9372081032898448162936) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 7305550241306580729868) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 44533509398537) (lf 756694358065217564) (lf 9076707920249398837318) (lf 44533509398537)) (node (lf 12819292327) (lf 8855364982673246896156) (lf 12819292327) (lf 12819292327)) (node (lf 52232641470535) (lf 1071945231933227028) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827243499579) (lf 115458116829196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14429708435) (lf 1080959579020197934) (lf 14429708435) (lf 14429708435)) (node (lf 4228341815) (lf 7379535391378320605224) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051466) (lf 1157562556476244038) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3318163) (lf 9224317870850037137422) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1343538) (lf 4764852231)) (node (lf 127005338443943) (lf 6862873421732043227152) (lf 127005338443943) (lf 127005338443943)) (node (lf 1486237360156401674) (lf 9371873833230728282170) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16040911015) (lf 747672307753074696) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3441021) (lf 137447141163050) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 8043591147639215128600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 945844441561317384) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 8781316788803793485836) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674566190327676371080) (lf 774708756708950046) (lf 135253487173706) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 7600842271570151194654) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1157533967026012198) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 1098959682468478990) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 900819991971561526) (lf 14563877013) (lf 14563877013)) (node (lf 17114325175) (lf 8043564137036567134252) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1071972170840522834) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 134151425654804) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134925950981) (lf 3277139) (lf 1107996570014367818) (lf 40134925950981)) (node (lf 92919941079177) (lf 7379409277394614468624) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495245659191222346) (lf 9371873840927309676616) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16040943819) (lf 945830694041829384) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226311) (lf 783715955024183312) (lf 1998890) (lf 25839664226311)) (node (lf 11879686313) (lf 7822131141761518780444) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 1157562552583929868) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672231) (lf 7453232280287582666764) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46731190542357) (lf 810740302842593320) (lf 16779214970) (lf 46731190542357)) (node (lf 67623924949035) (lf 7896044219945569435678) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 141300532297770) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186097745982) (lf 7453232281387094294542) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 1116994973108994106) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 9150422825756193669166) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 5239505895649074839560) (lf 8523604047) (lf 8523604047)) (node (lf 3277083) (lf 9932521492) (lf 3277083) (lf 3277083)))) (node (node (node (lf 756688309946753158) (lf 3514795) (lf 1126035157779693686) (lf 756688309946753158)) (node (lf 1417261) (lf 9371765723749927010320) (lf 1417261) (lf 1417261)) (node (lf 61029271330887) (lf 9150548944137946316878) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773485263) (lf 9076707886164538376200) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 96217938911371) (lf 756694357796782104) (lf 14093533234) (lf 96217938911371)) (node (lf 103915996881045) (lf 6862999529118679597084) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429731860) (lf 17248141326) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372063017957162926262) (lf 134149814239244) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117110136348821) (lf 918828892922937388) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 9371927861033094037534) (lf 8389107765) (lf 8389107765)) (node (lf 6376087627) (lf 2105394) (lf 6376087627) (lf 6376087627)) (node (lf 1056895) (lf 1071934784022134798) (lf 1056895) (lf 1056895))) (node (node (lf 6375858207) (lf 1144026466477916236) (lf 6375858207) (lf 6375858207)) (node (lf 1736908) (lf 9371927869829187059758) (lf 1736908) (lf 1736908)) (node (lf 1056863) (lf 639585916695986184) (lf 1056863) (lf 1056863)) (node (lf 3326247) (lf 9076743921558627172372) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 11006263338) (lf 1204363)) (node (lf 98967322140834) (lf 1135026963804553306) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 9224038644374604775432) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 3473785) (lf 130853024677926) (lf 1155085)) (node (lf 97318524477583) (lf 6641539518842936737816) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 2105377) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577896691) (lf 8781289767206029213708) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072136) (lf 837759151358033948) (lf 9076743949046417866822) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 9298140883638609985564) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12618104422856315822150) (lf 11006263329) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204713140443) (lf 130851279847436) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 819742003801768070) (lf 819754099167117364) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 4228309039) (lf 9150422822457658785832) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 17248632906) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 137448483930126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 137449960325170) (lf 11208302727)) (node (lf 100617059360903) (lf 6420169578360718196752) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314784459) (lf 9298122885732774887482) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720617126) (lf 91268592222216) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835723) (lf 3359103) (lf 945866977925742634) (lf 112711552835723)) (node (lf 3288719377) (lf 8043618169236979400728) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1107974028146950152) (lf 14027448525) (lf 14027448525)) (node (lf 1117027414004367540) (lf 747687707492532236) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1204243) (lf 900809546275553310) (lf 9224444004624952574026) (lf 1204243)) (node (lf 12416622761) (lf 9297942726354516951070) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 945847192018108454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711438235534327868) (lf 90169483280398) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 3959676957) (lf 981884785264377910) (lf 3959676957) (lf 3959676957)) (node (lf 516153) (lf 8043618180232095678508) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 1157562557281550418) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 747678905359712276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 134154512793682) (lf 40134926082057)) (node (lf 101716168319113) (lf 7895918111459421437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738507) (lf 9298239987019668127816) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574799) (lf 1107960283043086344) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603750407) (lf 900809545336029200) (lf 1126030756914511914) (lf 25840603750407)) (node (lf 16174686377) (lf 9150296715071022415900) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 1157516373229092878) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775440055) (lf 891789696731267084) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 46731190509573) (lf 918826693899681832) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705696443) (lf 9297996769550045495326) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 344097) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824415) (lf 78068681359374) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4093878285) (lf 963880282359513160) (lf 4093878285) (lf 4093878285)) (node (lf 2105533) (lf 7896107279136445759534) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 630578717978099720) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 7748524305053594992660) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652559497) (lf 3260783) (lf 11140415526) (lf 900812294652559497)) (node (lf 103915460010125) (lf 9372026932528314974224) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 9372026966613175435342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452463) (lf 9224317867551502254088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6420178585566483398790) (lf 819744752580083736) (lf 1126015363751493682) (lf 6420178585566483398790)) (node (lf 1098981675520925860) (lf 6863008536317934354460) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416787) (lf 1107974028549603342) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554777) (lf 7748524300655548481548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 954862087519248530) (lf 1080958479508570156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685107381) (lf 7379481348182792060968) (lf 12685107381) (lf 12685107381)) (node (lf 8255135827) (lf 909835981346619425) (lf 8255135827) (lf 8255135827)) (node (lf 2105599) (lf 8781541969884674048014) (lf 2105599) (lf 2105599))) (node (node (lf 14966841503) (lf 1117005968225271886) (lf 14966841503) (lf 14966841503)) (node (lf 1468220762757857351) (lf 8043618184630142189620) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 7748272096877392019464) (lf 1056857) (lf 1056857)) (node (lf 3244331) (lf 135249863294996) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 1343530) (lf 872488965)) (node (lf 30239321546759) (lf 1144046257687216240) (lf 30239321546759) (lf 30239321546759)) (node (lf 14564270279) (lf 8855337977568157040698) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 891802895300214792) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3219847) (lf 9076870032243798425638) (lf 42334217707533)) (node (lf 131404458746023) (lf 7822131139562495524888) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 725157614459142152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 738671712144621580) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 954852741669879836) (lf 137452242026566) (lf 114908697059469)) (node (lf 3825655833) (lf 6862945487022662680606) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 16375906465) (lf 14564384967) (lf 14564384967)) (node (lf 140204578791643) (lf 9076870017950147264524) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 963870386419859590) (lf 954862087988478004) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 8523341871) (lf 9371846801737359360040) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 134153975185441) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 747687708029403156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 1071965573972082758) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 7600761199080276983824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 9298140900131284402234) (lf 120410416439435) (lf 120410416439435)) (node (lf 991305) (lf 891787497708011528) (lf 991305) (lf 991305))) (node (node (lf 112711552966797) (lf 3473791) (lf 1107996566926999594) (lf 112711552966797)) (node (lf 7583703085) (lf 6198817663272125448220) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 747686058225090572) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 909817294078165004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417811) (lf 963859941058854942) (lf 16376283218) (lf 417811)) (node (lf 16711622825) (lf 8043591150937750011934) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1071947981584711718) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 945846091231412238) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6107160595) (lf 1144014371850010678) (lf 6107160595) (lf 6107160595)) (node (lf 466977) (lf 9372026947921477763116) (lf 466977) (lf 466977)) (node (lf 1826911) (lf 17248993398) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 81367216242708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432583) (lf 3473751) (lf 1999012) (lf 84122371432583)) (node (lf 828755251310133384) (lf 7895963147455695224848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832738445) (lf 8855365009061525962828) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367253550) (lf 108860778528776) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 81605370723245044522893318) (lf 963859940119330832) (lf 13288128562) (lf 81605370723245044522893318)) (node (lf 1378131176279400466) (lf 6862945485923151052828) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 981902380739747986) (lf 141296774037518) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310323415) (lf 1071933684510441484) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 83418980840616371454885892) (lf 981877088682983464) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16778772667) (lf 8043708244528061857822) (lf 16778772667) (lf 16778772667)) (node (lf 16711884953) (lf 141303216980010) (lf 16711884953) (lf 16711884953)) (node (lf 140204310257855) (lf 1071934784022069262) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 846764701413179532) (lf 1135017068199903304) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1450145) (lf 8043708253324154880046) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 76974940848136) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 9224263830953043476500) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885787659) (lf 3408241) (lf 1071947978161668134) (lf 2885787659)) (node (lf 103365905588364) (lf 6641530511643681980440) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 9371927891819419615318) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 137448081276936) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574581174406) (lf 927831143637172248) (lf 16778215474) (lf 7600842271574581174406)) (node (lf 1499191) (lf 7822257242551085383708) (lf 1499191) (lf 1499191)) (node (lf 14564368533) (lf 1157516373631746068) (lf 14564368533) (lf 14564368533)) (node (lf 1153058410315284696) (lf 9076689873965052117004) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429659283) (lf 810743601377476654) (lf 14429659283) (lf 14429659283)) (node (lf 12685058221) (lf 8855220874082240544808) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139083) (lf 17248600134) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162371) (lf 8781559984283183562766) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 981901277938794580) (lf 270365) (lf 270365)) (node (lf 1468220762757849094) (lf 8043618185729653817398) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1827037) (lf 9224011622776840503304) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 9224443974938138624020) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1006706695) (lf 3547567) (lf 137449960325162) (lf 1006706695)) (node (lf 1324087979945549830) (lf 5756068777307456864272) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 972891882211819656) (lf 8043708259921224646714) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1990819) (lf 1071946880395362312) (lf 1990819) (lf 1990819))) (node (node (lf 80999653353768227677749252) (lf 3342715) (lf 115454224252970) (lf 80999653353768227677749252)) (node (lf 1071961176731410598) (lf 9297870665461944008728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465229) (lf 747686057956655112) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576181) (lf 7305577262904345001996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316510998665) (lf 1116982328255512604) (lf 9076743951245441122378) (lf 97316510998665)) (node (lf 8120639541) (lf 6862963501421172195358) (lf 8120639541) (lf 8120639541)) (node (lf 14967038163) (lf 91270269976614) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034555501002938) (lf 7305577264003856629774) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10330573028833030774804) (lf 1116991674574110772) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 9372026945722454507560) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1157562556744679498) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 909817294615035924) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3457359) (lf 945866983428735050) (lf 1122313)) (node (lf 3288670217) (lf 6346391609265000529936) (lf 3288670217) (lf 3288670217)) (node (lf 1053955576194228362) (lf 9372026955618059157562) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121098281) (lf 134149545738248) (lf 8121098281) (lf 8121098281))) (node (node (lf 918828892453707914) (lf 734172510832263184) (lf 134154512121898) (lf 918828892453707914)) (node (lf 11879702701) (lf 6862900449926877265948) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1071945231396356108) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537923153974) (lf 134151425589260) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14161191059) (lf 1134996726899245086) (lf 1108019662845558866) (lf 14161191059)) (node (lf 4094124075) (lf 7379535385880762466334) (lf 4094124075) (lf 4094124075)) (node (lf 8120901705) (lf 1157562554328760358) (lf 8120901705) (lf 8120901705)) (node (lf 69827243729007) (lf 1107975677817045006) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 6107389963) (lf 954865386523361338) (lf 6107389963) (lf 6107389963)) (node (lf 1564861) (lf 7379535394676855488558) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1157562559160598638) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 1071938082556952596) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 1108016361223667822) (lf 92919001391241)) (node (lf 1342104577880981547) (lf 7600842263873569800208) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197556295) (lf 9372026965513663807564) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735783) (lf 9224263824355973709832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113809185431687) (lf 1134996725959720976) (lf 13556596786) (lf 113809185431687)) (node (lf 33538661834773) (lf 6862972507520915324956) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 909805195020738574) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363734) (lf 909804095509250060) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 117108525670547) (lf 1144006675268616232) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 8043744273325080887326) (lf 4094124061) (lf 4094124061)) (node (lf 6241869907) (lf 108856349179937) (lf 6241869907) (lf 6241869907)) (node (lf 9445881521099733975230) (lf 891790796242960398) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414157133615890572) (lf 981896879892283468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295867593) (lf 9150548926545760272430) (lf 14295867593) (lf 14295867593)) (node (lf 17114587295) (lf 9224002615577585745928) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 9076707892761608142868) (lf 3211559) (lf 3211559)))) (node (node (node (lf 5033287691) (lf 3506545) (lf 7748542329347709157414) (lf 5033287691)) (node (lf 26941189349415) (lf 7600761203478323494936) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717255) (lf 9372063002007264231514) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372022478413690945710) (lf 5460875833932270125068) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 26939175854093) (lf 1080953530968047640) (lf 1126035154961088562) (lf 26939175854093)) (node (lf 11437512784544570728498) (lf 9150422815860589019164) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443416725) (lf 945844442366623764) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 8781559983183671934988) (lf 2056315) (lf 2056315))) (node (node (lf 12282175623) (lf 918829992434565166) (lf 12282175623) (lf 12282175623)) (node (lf 16980091053) (lf 7379517376979811090472) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 134153707462726) (lf 138003407855819) (lf 138003407855819)) (node (lf 3252619) (lf 115458251046926) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 1144030864524427348) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 666607514997129224) (lf 1826977) (lf 1826977)) (node (lf 3195187) (lf 891803996690890790) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p37915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99461c8c351866306c3f787f10b8e128c2ce877f0f0621143e39151038a1adc93f839924ea1d223ccc8950f314a1e3ba876f07b20f1c94386150c32189c33d829d1a6a00cc6b4928923894a1e3ba876f0cea19f430e8645250d45968e883f48fcf1f9c8b283f4a513354c6dd86050bfa0f6c1ec83cf078e4a22943cd531b7618142fe83db07b20f3c1e38141250e00548b78d7708c2339c944c08701b632f413b81dd06a6161c2b8834b15f629a40498baea50f0f641e3803900660a72942c03b08194a0e2b584caa5031dbc2ed861295b716a40ee4ad9873e07c21aecad906c20d7456d4ad995b20dac580527f8ed614dc2e185f4a49349240e846e78bfa1dbc373527d878e17f40f852738a8e49ca93dc54507c91fe61ae87f8a4f317d493a8744a4ef17d48fc9275915e2172939c4b107f2107a938c2c104460962937c37324db07fc0ed526b83fe0dcc1cd83dca4d32d4c2c1514d87a20f048a65267819a032c54652658d221882931c2bf04ed498641083f4a4bf153428052518962173c92e92510c2610ac2a683e6a4631dd4918468d8eea1a3292ec5a30b4a0f9a92dca9501922a9292cc5f9083d495e40a83bca4a312c4928861296a7135c26c86990b0d2c8e5a980cd01962c8a5a9cb5301922f3292ac55107c9494e102820704a1494620b849287fb0ff400a46e78926126432386768dc71b8c30b86e6a49f1a5436f524d868e0b6a925c79510d1222e3c7888aa49317d43e688a510bd491e2d983e6a48b1144249486583fe16cc05b81dc909b229442647938f2621942fa524386d620ea3fcc5970ff120ee2ce87f984d611243fc8867107522be45888aea483414c2b69048a47f2294404523d84b200f420f523b85c20ef440488a5102948e62a986faa46f132c91ac1c5246721143e2c8830f8948c625e868ca45f0d1465c522d858e0ddc1048270a4570f0c68ec3bf04e5346e68d8d1d07b948a6104825aa44f074417087cf244b223440552238d2a1882910c3df02dd487e104837705dd33de2a88cf6a43b18b43104cf78aaa0f9267accf519ee0f726a0cd431a820f7268fcd1f1a420f7290dc39b0699486601e801485c708141718245041d48263229208a42f21c43f85215888a109a909c4252306098a908c82f1089483e0028003038a1c243e4920d90b62272905c0d70f4a208a904c6250c41481e1b691f68f4b220c3d252058c92110a901c7670b861d22900c6230c411dee410877b105a10928ffc74b0c461ba28fec6450c4147ee3b385c70e9147e63b38748a3ef1da42d083bd03a220548fac8a50f9947ce422889991062262428c8b110a120f6458883ca3e3460c8c251ef8112114405d51eda30e1fb28f5c2eb042131c631186e498db1dd43b8876f18e2194463651e98c0a17f40a08584a3cf15bc8e14b8f8c1e0f6c1ec80b502512e1e3ba8773171e2e1c31e8b8ca39b47341f9482790b6209a8f2c07d23c70a1413251e1810e45a28c6c131003646e4003918d0f89477e0d2816aa3bb00540158258a37304c48dc478b8f161fd28edc7f30f0f001c3c2c7870f09475e214918322c145ce8b983f2a39f1e2c3f351658f1620a26b4d1650c8a1dc43b783cf078e35a434a91a48f47225c3d1519ba33608826d5c523007606626b4d1650c8a1dd43b8876f1ad236ac33a867b0c2e189413e871d067a35dc01491cf05fa36da8e7c2210fbe1dec3ff813705b536ae1e391650c8a1dc43b783cf1b560d3439051cd904e216c3f24dab88b635a410983c707aa0c3c8b2855b239a15fc23f842b026e35dc01491cf1b56475c8ecc77b1042474a8ebc8430996475626f83e6a39f00a432287750ee21dbc17e91cf0ef61ffc16d833d0e3a185c33b827d04421f943c3882723a70fcc8e8c40f07c5473e01487df1042087c60683f2a39b0f1c8b286450ee21dbc30285fd079e160c34c91a4a39720843bd882d085130363ba87730c82190c6064d69a2ca19146b451c9899a471e8e083f6a38b050400a51c38a160fdc8a891c19042225c421482f910620ba8dfc2fd05b535a68d386911ad146f622883e6a37701d40e4801b01451ed644a87b4a37307240e151b785fa142c8d151b5883e46ce0168014a3630b648d084ca9093216c42451af90e2211a8b2d165235b1a446da51ab8052087a8d4c13d002945968b291a78ee21dbc8ce51a5869a1c728d1c4cd05b64686424885b1009467e012828b044146768b5871c82af04c40e4801b02ad466e3ef877b0ffe0b6a8ccc14109b1465e012802919b9465609f919482bb057400a519589e205ba8c9c87110054646213918f800e20bc8c6c8830ef9462e089802b2313021c0795187a2aa08725f6c6bd17d946160428426a2fb021c8be51838fe6460642d8832a2ff020c214517d806e00528bdc113083d45963b8876f0c3619248b5871f1b1e18142fe85830ab618546a98db1010645ec21488330f0e1fcc8b283451acd45ee22d846508be339c6bb803722dd45e622f9177885245d61fb9173a2ba20b28b8c34505b545be291840ca2db13bc355516b878e0f3c1a65169806600528b3c087005600528b2cd5322a636c28b1c087002945860408264a2bf1fcc132515d912e20828adc8830fdd456629184dca2af1fb48aac8970fbd454e040828704c9454609c84cca29f00a4110514d840e0a728a5c22304a5) (ReplayFast.packedGroup 6 0xae4016880903021e3c3d68111021212940618c6f07fa05ca0c0c0490ede1dcc3ba8c83064a150c0fc929a82ff07e40d1811102f31ef444687ac82ef00dc01580350c1e182c1ec83d504b2107c40441738ede1dd430783d907b604ac53785fd094a12a4637924504d5041e04787710ede1dd4642877319061d9430783db07b205cc9468179005a05fc0c0803314ce050c5b4815b0dc631e40958b1303ea0c641c885370b8a1aec53785a106da481c9248107196105ce63187750ede1dcc641876502e6323c0bb817516d22c4c63c815b0a6e1aec18c8391035e30fc376928711260c043ca880e98c71dd43b78a17002a021c6318dc1162547761448d389a0b1dbc3ba8d04916322c44064dc18ede1dd41ed927d16d234161e783c7035e33161a68c3e995306c463e4a67a51a299c3b787730eea320c0bf818102b61b8c63c86bb1b81323e30283db079e05640ed4c638c0a0f6c1e780ad03b631863fb8db498bf0c9437681a318bb22443e0c8670f81310e045867c983b0e441de4aab86da0742536c7750ede29b431e8aaa94db1dd43b78a6d18a1304e1ec83d5245130462fa810d17e2218a607c7d310b9302e3de888d10c13026043927c97e31e443d747d391621f4a5d9d289109d220644b88809733091c1074b858992468416b4b558fc6464c16b4b3d834a04f40ca4b059aee36942858db6956315ac44a4aab8c862e7a107c205041d29b631f8b9694cf1dcc3b8816302c21aca452c1670d5520263ba87730ede320c5cf864318a11fde27f83e68f671e543d9426b84d6299c135876f0ee631843ba8c5f0c0a0f6c1ec83d5079e2ecc31e863f18862e6412d803f00c629b441b8b0503ba1dd43b78c5f14da12b43b88c631766323c1b582b70eca023c05e811101121eac555878d11461ca2135c7730ede31843ba8c5f04d618fc5cc426b87c62e14047876f0ee2318c3ba8c5f101200fc0318a6d03f60af425681110f561e343fb88a517e208245d9836b04d522963b7880900ca2ac403188a514d920265c2808f0ee61dbc630877118c6183c30583db07b20f544048a6d0256021c5aa8b05017e16841b6820917e20c7c6038143028a2cf2603c1f7244d2d561ed8b850ede279c30283cf016236d45aa821090132e1430283db079e03ec4048209018236d45aac2eb03b520263ba876f18be12b415e81fb170a023c3b98c610ee2318c3b2860b07b60f545f88367063e229455881ab02860b84404878d0f56205408683bd01861dbc1ed927d03c62d52452c76f0c0a0f6c1e78c07028605144524c078ee61dbc6308543063e1dc4631836703f60b84404878d0f76067a5c2c3d9079e09dc5c24c0385c248fc3dd4c018c1e182c1ec83d500ba48f25d6c03d04b12e163b7877318c21dd462f863d188618fc5cc8b8514da279c30283db079e2ecc65e8db501262c148f581de970b183c1ed83d900c604b259ec1ab156122960ed8b048f9b1f3445287ba90f71e4443d4aab8dfe1dbc3b88c630c0a17f41e783c706a6161c60e870518b9299e1ec83cf04e520de0e382670126030465e467d806a005213dc3d907aa47720adc7750ee61dbc6078c1102b618f4600415b95560f9c13d803f0c1e182c0ad841e8893194c6d8415b8ede1dd4607877118262aac6018c8f094e167413d803f0ee630444db876507b20f541e3803b0c7e2e1412c862d04722eb40478b3d0892056c41b878d0f56217c43b85f50cfa299c15e928f021919f63b7860f07b60f6409580e501c219f25d6c76f1556300c13d803f0c1e0f6c1ec812d175a299a59ec03b0ede09ec01f860f07b60f64007808724fa04ac6738b3d14ce032c60383f903312aae3b78775181e1dcc6088aab0c7e2e12578c14309d12aae13d803f0ede1dcc3b8860b0c0a0f6c1ec83d5079e36d412d83df18121acc1758d0503562aac0a38af082b709ec01f876f0ee630444db860b07b60f5429b854318162aac20081ab02b6005213dcca90ede1dd46078773182218fc5c2877118264a5403280631556299c0fc84ad04f6300c2ce8bad011e04443d5878d106e11225d6c76f0c0a0f6c1e78cbd012a4a2a13dc76f0eea303c3b98c110c7e2e140318a6700ca2aac94b92950c0a0f6c1e7929d07be32f413d8bad01264a2a13dc76f0eea303c3b98c110c7e2e143b883d9079e09ec66282090d654a763b78775181e12b43b98c110a8607e404781110f5a1e3c94dc7bd03412bc60ed8af0a53302bc00a529786460c945c2806515554a5615d82bd170a018c533529391124a4645288a2a2db1a4c8b6528f8d06030c32682a2a51322344534cc58ede1dcc6088775181e18f4600863f170a0194944922d02da33123e1c7950f8519f660385c9167919ee33e86150cf533163b783cf0c0a0f6c0ef8af1198a0724684528d8c160f6c1ea802d03554a26662876f251a4a24578528d8c0a0f6c1e781dca51707745785289839204f46845287879e0f1c6b48350a4ff01fc21251a39aa636c41438d34912b0d1c3f7c13b23451d266c78db1250e18142fe8d531b4a02143f788950e9149d62668847800e211c4388780912b1dd43b8876f0c0a17f432286750c2e160c38d47ef8eea1dc43b7855b0ad636ec32286750c2e1c6a3c1c6230ce91d266dd85810e911dfe312840c8e931bfc6a98c8f0eea1dcc3b78765079e0f1c1a9834b0272)) (q (ReplayFast.packedGroup 6 0x16843b2872e81ff1dc43b78775190a0db40fb81070ee6320c30783db07b21eec07f8bf302022ad42a183250342067c01f8147025a31cc537804900962e7c628810304122edc04982b507be09ac254883a82070f641ea825a8203041c3b787730eea320c30783db07b204045378181025904063b787730eea320c0818c790a6e03fc5f9885f0faa1dc464285a103ee041c3b2810b02ee0ebc1918319173e056c0b9817b034a2da42e285f503d204140808c9482ef22243b7877501fe2fcc3b98c83020631e429b810b102a1dc4642836d03ee1d941e783c7077a1bb435d815b02f62da41c58cc482e70f6c1ea860b035600fc3b787730eea320c29b885f0f561dc464285a103ee1d940328c51095617d408785c5018649f45b4410b8eea1dbc1ea83cf05720ad45cf8bb704120bb40d28c1282071dbc3ba80ff17e620543b88c8506da07dc083877319061d9430783db07b205f40c18b6902b60c641c883bd020606940968a6f05720ad45cf8c13176d040e3b7877501fe2fcc3b98c830c160f6c1ea81ab020606045374103820e1dd43b782b9056a2e7c9168bb681ff20543ea87bb0ee21dbc3ba8c8506da07dc083877319061d9430783db07b20c7c0848ab50216178c29b8c7902fa060c5b4815b07220ef40f480c3025229bc08187750ede0ec407f81e902fa2da2081c76f0eea1dcc641810b0a7e314429b8c790bc61eec0848ab5063e20543ea8771190a0db40fb81070eca05f40c18b6902b60e441de81e90572040c5cf80651929042e3b787750ee6320c3dd8109156a0b743d581f70c160f6c1ea8173028605440d58c73007e05dc0c08a6f03b6042c08841db8eea1dbc25484ab04d60f7c628410b807e041c3ba876f07b20f3c1e382b9056a0abc5cf8bb717d60194628827109562e6408580c30539060602f806114d905de0e481738ede1dcc3ba8c83063e1d9444486ed0f76042455a82dd10be05cc0bb8d090ee21dcc35983db07aa182c0d5803f0d6a217c415876f0eea32142d081f719061d942fe84ef1a0206041ef8c5114da017c53784ab0bea104c28483e90a5e31e20c0c76f0eea09ac1f1809500c229ba0bbc1730ede1dcc3ba8c83063e1dc464282dd06da16840fb81c7020e1d9430786050bfa0f6c1ec81a5027a04b4537809504d6488462884ab0bea05bc170880b09e21e3c453872b0ad205da0b9c76f0ee61dd4641831f0ee232141b685a1180d042618f81f70a8605140cf41078ee21dbc3ba8c850ee6320c0478107156a07e42a1832502e62fcc233860507b60f3c0ed876f0eea042450b91a9015a31820b9c10902e61dd43b78a170556183c404860b0302107c3168235046e2e7c0b9862d042604243b787730eea320c0838ab5064a150c0fc8a17047e29bc02482b9034209043df887d0fd508fe30783db07b204ac11f9163031210320c0c2ab10121dbc3ba8b9f0212041c1ea83cf0832019c3de811303021ebc17641818f2e0aac3b7877503022da40b98a170c1e18142fe820d014e02c45c78b1307ce1a842c086150c4e126421f8583195116063b7877503022da40b98109142e18142fe83d9078e08d431082a30c8e19142c08ca88f7b1dbc3ba82ab173e0f541e782f10f5f050c3b7877503022da408487731906041c55a83250a8607e450b8771190a1d941e783c7027a067c00a87bd0f1e0d3440b8c3f06c20e2c1de82b9056629bc0538bb685571dbc3ba818116d205cc08487731906041c55a83250a8607e43b88c850eca0f543d781430f9a487c5db836b027a067c0c787bd04461e3c5f58817072a0aac1de47cd8f5e1fdc084876f0eea041c50b813d002a02b427f816a8f5f1dbc3ba818116d218141ed83cf03b6341458947978ee61dc48b64791911a1ef211fc60f07b60f64072812a830308fc08487750ede285c0c086e7830a00520c0c15b047e04243b78775142e060400a4467962616840a28aab0f9a067a180c817077906063b787730eea320c0c086bb030e31e211fc3db181106060b982130ede1dcc3ba8c83020e2ad419285430ee232143b2860507b60f3c1e3813d03b62c4c37685a106da221c44487970f1a203445183010e560e1c37f8351187d05ce08487750ede285c3b98c8302e600540c08b69030a061c0ad8c790dc61aec69d8d6b1ad24a1c6e28349187d06063b8876f0eea32141e78109142e05cc00a860507b604f40ed8b1306da041c55a877319060c942a181f90eca0f641ea83c703021e343dd881511120684376803f0d6a09641878b9f02b608fc60e41818ee21dbc3ba8c85079e042450b8173002a18141ed813d03b62c4c1b685a102821d942fe88a30e5606c40bbc6ff0b0a31f20b9c1771aa605cc69a41778ee21dbc3ba8c850c0a17f41e783c7010e02246678d6906a6161c6798c3f0e0a31f20b9c7750ede0f641e380c3050a0a745f54109821205dc30783db07b200b40954109805a04243b7877514de183c1ec83d502e6119c62884ab0f220964112822d0dce06023c8c00b00121dd43b78a17006a09ea233cc0102110606084876f0eea29bc3b98c83020e2ad42a181f9011e1dc4642876518de06045f5867b019a0abc6758cdd021a119c22f87af19c61e44228886304d616742fa418187b20f1c112829c82e70f641ea8bac82131dbc3ba8a6f001600240838ab503f2023c50b8b9f0092) (q (ReplayFast.packedGroup 6 0x38c0ed41078c2e18543ba87710ede0f6c30786050bfa0f641e783c71aa609ac0618b510546042c38e871b15b206040448437086204a40ee8277020e20dc5a88db088931dbc3ca8be70e0a2f2a085c3d904d6030c1e38b510546354c1ed860f0c0a17f41e7835308920604044812903ba042c24c842d086e18b40838db1163a0a2418c8a5a821718141e783db0112077406183d90c1e04a41e3835305461dd43b88a63086236c41448ba702162d6452f8ae117822c9c0498cc694c718141e783db03ba030c1ec860f02520f1c93e82a30eea041c6d8883785122d645318a5f106e2b82531c64f14c6032c5964b599752193c5d241818302363a224c26b01860f641e7844917462d62224c3cf07b22e8c2244bb58ee236fc5db8b06974f042c3ba8bcd0c9e2f8a224c3cf078e0d4c1ec826b01862d4415181811aa6365404680ab08912e8e044827696a309ac0618d530c2e18543b8876f07b6183c30283d9079e0f1c3138b6916a219c4044842d086e04a40ee871b04ee0d4c0838b1d1a6a0a145d18a5b95be20dc52d4ba384d6030c5b487710c2a2d4421b876f0c2e1c6c18c4b1d87b6030c93e8bb5050a2e9c58e81bb17452ed63b88bb51a7d2c9e12e870317b5060613580c308422da40c08d5300e2185c30a87710ede2c9c6b4871d0e360cf42ad8bbd085220cc42d87f304ca0a246d84bbd88ca118469c862d1af92c9e1ec80c3078e0a8c21086050bfa0f3c1a98587164e2f5c5e08c1f05122ef25ebc4210c0a17f42c383db018649f42328bbd169203445e14b27884218142fe858707b6030c93e8bb70512119459381bb17ad09ae135818119ce022c6048d2d1ad23002604c60f0bfa189c31684909803339c04580870c1e18141e7826b03020f6c0ee80e908b61dbc2fe83c706a6161c6cf850917e63654248873f0c52366a5f9c6270c4618946968d9b1ae600a46cc91e70f2e36325dac34b176a1c045d841818c1e18142fe842116b2021c06e818109220fec5d6c45907c506066a98627030230025d5c5711b752e461a58dba96b3183c2fe8b69092d09ae1358ce70116363a224cd9f069618142fe85870ee2112439f8d9b0c5634b41438b0797861c045e444498ede03fc0858653184d09ae6a980710c2e18543ba87710ede183c3028421175a2d64043845918122e446b4871d0e360cf42ad844904d64614419885b0fe609946d886550ca2315a224c605079e0f6c0ee8d5300e20f641e38db1089209f414f91d70c5a2b8e22f8d7688931dd46d884211aa601c42248bab160e475c3278cbd013a2b8a583c7750caa19440808b069757183c30c83db07b21f9c68a812d1a6a091c10644498eea098c3f9885b106610a4224864f0caa2ea2224c76f01fe11245d54b91981218141e783db010e0774307842108b2354c2fe83c706a6161c6058c0f177a2e445e680db17e52e463b8860f0842181422c826b172236ea607c26b0eea316c60d8c550c9e2eda605c4210c0a17f42c383cf07b607743ba876f1b760d2c2b88c1f18662bec61c8baf0c9e02746604c09810e1dd46a9876f0c4e19ec06d8c0197e635a469a4bf3884218141e783db03ba1f9c1e38353084218142fe8587079e0f6c0ee860f08b236ec5f9834b0ae22bec41b8a6897e7108430285fd0b0e1dc42b88bb5975e1c0c5da4b598c2a1dc430b876f079e0f1c8d28d5308422da45ac4bad8c2e18543b8876f079e0f1c8d28181010e2eb42108d5316b318142fe83cf078e0d4c2c38cf316b20d2c2b88c1e97db47c41314bcd979a2fae32a865301fd2f363ba810b0c9e2f140da8ae2977b15c46df4bb7869636fa5d6c42107b20f3c5b4808704ed2e7e39f8d9a96b7032c0668b2a96b31dbc1ec83c719d633cc22f857119ba18b431482a519e21cfc07f865317cd2c9e3ba876f16b62d643288b2697231c0462c4b8f8272132a5b4c6150c1e17f45a8862509252d9e5e68c470ca23112535cb2314d52d463ba876f07b20f1c33d86750c4e0a7258ac1f7028e0c840d1469d8d3a1882589c2c902512c462e887629607175c2974ae5977a2fb45ef4adda2ae097a55ac4c105a204aa555c4b70b4a184a537c4bf0251077e0ff81de94cf0b2413b4a5986da1cb2450c7d3114128f62fb85fb08b1228e2a385d50962184a41dc03301dd20ae0fa849f01a2205e2fa8c0f03d1205629c819e901f07dc1b4809303a120361e683cb097602cc096480b8ed216643974809864a150c2fa8c0b033d1fae044843c8fcf183c3028459020d1f763f3821e8fa30f6c93e47cd90fe1ec643387b08f7b0af4256810c8f5f1a3c36f47958ee61dc43b78c870c6203fa3b2c1f706da168455587650e5d1e3e29181908f1b10641f1476591561cae43387d08b031a3c310453f8c5a34d2284c1db16222c0c0dd8ad283b7076c5a881b118710c6618c846786920d2c6a144138ee21dbc58a8b1116061c1418ccd5d068a35b2155c7950fb9041e083826a847f03fc3b9876f188218fc5c841db836a06bc5b3418187b20f3c13b410b8ede042c57241778696098a0b9c6250ce9042e3b78be7036a2f2a083c76f07b20f3c65e8277020e28f404e8a58820f025404b8adc81ff1dd43b7860507b60f3c08380ff03ba2c4a082c36d0b421cac94986ec8207229c3c7884f09d1040604e8cbc81ff1dd43b780ff0f1a228c3b88c8506da) (ReplayFast.packedGroup 6 0x1e5e08080c303b618b41e383d90c4a0a9431481070c32185c30a87710ede0f541e78ba10f2e096401880150fa229842018189069a1c7418c815a94c3040431686251742030c1e383d9054a298408080c30c5a0f1c1ec8625054a2e843b98bdf0eea2f741fd863d179d1e5e08081db0c5a18945d080c3078e0f64152879707fe298a3cbc101018618b41e383d90c4a0a9457141db83b618ac58285fd0c0a185430781010186076c3138499020e182c315852f07b20f1c151879716ee110c3b786170ee245ac38e85848f2f18ac31387750ee61dbc6328c6918ce1e5c6de86b90c7e30141158b9a83b7185c30a87710ede0f3c1e391a5079e0f1c1a7810103b6188c5d080c307b20a942fe860f0932041c30a8605063216145e0844316ed298e3b98a6283b70f1c1ea830f0c1617f429781010186185c30a87710ede0f6414e916b0e3a076c5be8b81173a0a143ca827b068e35aa5cecb9d1ab5076e3b786170c2a1dc48b5871d078e0f54187860b0bfa14bc3b9876f0c0a17f418c8585186230b45fa81db0d7237125c4cb890c7e308a5becd8716fa37125c0cb9f1a752de6083861907b20f548d982589653041c30c860f0c1646d2530c0c30eea1dcc1ed860f07b22f545ee8bdf1652032c5308ae30c7a04ac0318bce96ef2e045bb8d7c94c7298c5838b790c7a2dba5d0cba1050a0a2c6ab4ba1a3ba34825cfcd270a1634c25cecd4d0a16351a5c8c3c7079e0d4a5c6c3f7170745743f64b8188ca11a46b94b7d8a1636ba5bbc4611b292dce2b78c3896db1dd43b880ff18f61c0c6194637805247348a741db8ee21dbc31b81db18621c04617486d90da0fda5acd18f08512d4639f870a965b01d48dc4b27810609aa31bc7710ede18dc6154a638eea1dcc5314785800e1e143f2486d90461cfc441886d0cb51e5e3ba876f0f2e2f52536c08523ad040608088378ede185c30a8771233914fe41b87750ee614fc3818b871876190c60b453f8eea1dcc3b8853e906f1dcc3b780ff14da20dc3208c52963b1c2c8f984cc95c71dd43b98ae2960f18fc3208bd294c72fa45bb864317a10406531862b1b760c641e783c706a6040420987730ede03fc572c631188104060808db095c72f7c5b9863f17b918e63ba877318761ae45fc822b0c722e32531c1011b760f641e3829f079e0d4c08386190eea1dcc3b8876f0c0a17f41ea831914c62f245e38bc517961c0431f863d17862db45df858504b201748e24a638202468a435cbeb0eea1dbc6108651184d1fd63fa870b1022227a410c3f70893001c41088970ef109ee1e383d5061e11245dc415b8eea1dcc3b78bc117962f1c5e28bb90d72193c6de41018202056c6698487020e185422183cf078e0d4c3118d5b07b20f543138d1f1a820c3c18c82fd04f5056e080886b02b5296e44b92608fbb1dd43b987dd181a2ff431f8bfe90d718540838487088618142fe886b0b0909ee31381070c321dd43b98bf917f618fc5be91e904f521ae0838619006647120adc6270c4a188c6678cdd232e056a3eec7750ee62e045c1863d16fd056e6678cf119e61dd43b983d5079e0f1c1a78cd7061e0bf41a38bf917f6056c31f863d0d6e1f7241bc7730ede29b45d047e78e7e196a3efc1070c3200523cac7730ede1e523cbcc690ca231923cacae50f2a1ae435b8bba8f2b1dbc3b98ae502b61aec5f04749912e21aa31bcc750e0631da29fcc81173a190c62744499a6a36dc17e8d6683b71c1c382879483031e5c6da41018202354c30285fd0b0e0f3c1e383530ee2076c0c08d9f069614fc58384488a7f36541ec83c7053e089c3158b9f047d06066dd81db0c0a17f42c383cf078e0d4c1ec81810c5a18a414f8449176a104e39f8db6830336ec0ed86050bfa161c1e783c706a6183c248834b03022b8c6d841db8c4e188c31281db1b3e34b46cd8d730696020401482650fda225c3ef822105fa358a0edc6050bfa161c6dd80850c9a0f3c1e383530ee20d2c13287f310b620cc2b88bc323ae461461b8671088a1d22080c6050bfa161c1e783c706a609f40808d5d1a9615c40ed8d5717d614fc2098c1e8a7f355c3b9876f0c1e17f4248862907f6356c39f8c4d0c6e31fa209cbeb0ede31b43818c6a83b71dd43b783d907aa0f3c1e386270c46189433d8d1f1ab6351c22d8029238635343cb8d588203040430285fd0b0e0f3c1e383530c1e36ec1a58db1050e2fac0c0853f092106063b8876f183e309c3808c248203363c30283cf078e0d4c311862516d209f43ba876f0cf6116c080818103b6111431385fd0b0e1dcc0428425105a225c41084130fce15c4619863118691f9e31386230c4a09f43ba876f0cf6116c5b481010302076c0428445084a20b444b88210696104e6e28d871a7e00a41fb8dc30a161e5c6d741db820e183c30583e322f602f20c0c27d0eea1dbc33d845b04ce076c22283190301076e133827d0eea1dbc33d845b0c4a189c18c81db1b1e021413187f310b620cc135c5710851076e6c38d3f010200a413191d90fd9040613e87750ede19ec0808b688303042c5f98d9e8217021490941018c0a0f3c1ed81dd0bfa161c1e383530c1e0f6413b84590216060412e81011756363a080cafb0202306a0c0c6050bfa161c3b88b91175e2ec45d587011b3d042e30283cf07b607742fe8587078e0d4c3b787e70826)))) (q (q (ReplayFast.packedGroup 6 0x320e23b872096231c8c38e83a716213206392871b06ea1cea63fc37b0e752eae2308baa98f7098c63cc80305b131de22283e698eb135428183e5081e309a5d5cbab07e5298e09b8a6298e706ec06b4c6f89de0f92636c55b0a06318a635c14109b515d62ba857b0c2531a6009862098cf1c8c39d83bf0ec5319627783e698c71a6426e4c6189661a2a62fc42918b748442654c5980460fd262bc64524c931561c0872298a7464c16c4bdd8ada2f720edc1db0fe5314642384c8989f0b0c14f4c4d8f160982623c41907c91c8620a84088e3f1c8430d871e988b15b42134c1398261322620c28904c130fe25783e29877117c1f74c3185fa2da2617c7db077930b622d81e101f1088614280250441309e01483f4984b20fc42f4c2387ca0f8c2a285ab0c2530860d2806c983f0c3c60ec32b0321306e2648c19881e304e26f83e48d831b04321821e97b700a45ed8c12982f006c3c34c138ada21f48c28843088a45748b24c0f850a0982419c849230215b409c8832981b08ec1064c0b848e082a604c7f304c1301e013846122ea1092602c3e307ce103c26f83f523821e52600c787100a0b5a5ffc0190f112ff63228627040e49925fdc6910c8a1c9439187510e660f725fcc2e5048a083a5fac2d702961e52444c88917e74a443964beb8c4e0a445f4c24304692f9e22b83e697c712cc167868c97c30bdc11c4bdf8a06116c2064bdd88522f6e908887c97af15b443e921123092f5614c823497a70dfc39d4bd1810a15b443e8345108a1fbc8ad82f7179f099413e8238979b1a443988722912f04ec0428896978f0d145c34bbf868a2ed25dec6450c4a2c525ddc37104ed20ae1ca882a97731e4c45c4bb788b610925dac26305b22ec613382dd04212eae2128ba9881e11141f14ba794b61de2438c02710e12c56102926494b310640188068912f15b41a28429111b0b6c441c807106921f62b6915090e311841fb46c38d86133439e855b0e4921a62d285848ff30adc3fc41058ed20412404c1f91011219e1b28c0690c71dac62f486183ee47da42dd26724b5207e29e8b14902b07e440a48118ed229620e8c1f703a11d163b387448e8f1d9c3a347418ece1d023a1c7670e851bb63b586ec8e531da4394411183f60442086c1fb0219068e0fc81a2833b07e40ce419f83f2067a0d0c1f903411cbe3b4872e8e5b1da439646838eda1a0a3fec81f0ff91f6e43387da8f1320443c448079022201a3e5c8110f951f2642d87c88f6f216c3db47a190b61e8241fc87d107d20e643e88388ff721f43fd4855911a2152427c88d109d1f1e43887c68f3b220c3ce479b912e1e6a2fac8690be9217e43185f490bb21842fa481b90be17d240cc85d0be90ef640d83bc8eef20641de40078eee001a3c4c789000d1de63bc8006974b1dd4080876f0ce9043e0fd810e83d307d40f44b118ede2c425d1c77324712c4e1018b1294df080c5374ba186e2498a5cfc36710151ef60fd87bc973b00ec8b74adb83fe2b6a56cc1fd15b12e26197921e825b080c09641278406049a092c203024904ae101812a8253080c09441d983fe07620ebc1ff03ad07760ff81dc8d171dd434546898eea1a22343c7750d0d06ae10081aa8467081c1194235840e08d239dc7710e751bf63b986fc846f081c11b4239840e08e23b1c76f0ec51bee3b986fa8df31dcc37c46f78ee61bda106c2050419082e102820a8423081410841f183fa07c23b0c76f0ec11d7e3b7875e8ebb1dbc3ae475b8ede1d6a39cc7710e711cde3b887368e6b1dc439a4ab584062ad2432c37d10c92cf60168b3c8fd322343f44b8785b6200c131481d877a17d4925881c9027204c1de4b81877a207c40e4b79868a2da616d82651007485c4014b298c4a123458bc03708192b8e04381130179298e1a291be906f0d141314833a30a1f7626587d1888a475224dd2110999125609d91b6854f126c2fd849485430a841e182a68f4f1a4c3104795827613223c0c6970c4118e634c86208c1f009c8bb460b8e164834419453f8f02001a1edc03903310f5619e87ee863303f406a427b8ade132a11fc56f0999076e42d87a682b715bc8a841018c1604040ed8b78820f00c400a41018202030c1ec83c702b6189c151823f03b6041c531423f879e0f1c41b834f02b618b42fe860f0202030c31384990c561dcc1ed927d063221ac11f8dbd0c722e240688b4d0c7e2c5a0adc3d9078e0404061829d07aa0f3c29f827b1742298c3ca83fb0c52356c69d830f1ad635a41a7815b1b891e561ec83c70202030c14e853f04f62e845718a6284f70f641e3810101860a743118b691ab634ec6b5916b0fa20a146e2834704f514fe1ec83c70202030c14e83d50d6a0c3c29f86251742298c1ff87948a7f1ad408080c30c5e2da43e883190202030c35a862f16d21f448b581db078e0f5418783d9053a1dcc11f8b2914c61f745c38b810d7214fc3208c18970335741428d3e8c17076c3054b7d807200523bec77d000d1f7e228843e8c1700e43ef41078c5a041c30c860f0c16107c5bbc02f00292b8e59481db8282076a530c4cf07c9215e41f887d10ad226e11e821e8fa3076c30b86150ee21dbc2bf871a8f2f21c444d41db8202030c1ec83c703b618943168629054a1e5c2818ba10fa21e546db47d183b618a431683d5078e0c3a0adc34702b5) (ReplayFast.packedGroup 6 0x19da945c5d10e321d7a944c553250f153c1f2527d8756365293cc71f0e4a1a4439d526b874e1d7a933c6750cfe0b1434652618b9a0bd492dc54724f549461e785d507ca151417a524b87ce11041f1854d0b9e168c25882f49b4b17346d24ad5827a2b52924c5d91ab1317e2b58c5ea48b3704396523f84220cbc106424f849e083a91ec7cb106934c601e8d30a47312f4345522d848e4882913c0350c4e0a6411c5221841a0ddc107521f8a5a065290bc03d0819484e2b584cca40312bc24b51ad8dc21ba48d3c5490df9468e2ed87609b2b176c6ca516f866a063a8b6c02f049608ca6aec62d1ab936ee2e785d509b92f762858bdc9b6f0dfc1794db58afe318a6d8c2d10d1536962a383d89aef119421446c59b1a1b143104d67889e105c17a4d538bba177c33f4ab384060804017824700cd1dce3148772953301f43c44a2b840607f41008ab31456032c54c4d318c5a102268ac4bd0d0d33ce30a803108321e341f2840b0812115c257854519cf175417a4c438c461d2c36f4be38cee19fc5f18234987b15fc2204c238f0a087a5fdc08702262b8c05d8bcb86fa49b25e2c08b0c9211025e0c5490df52e962f585ef0be21c0c1c68d3097230504292869709b12dee19b86fc96e70c7c3764b6d856e1a0a36dc5d70db52b960c580f68db70e9c36d875e95ab081400a4aab86fe1ce2551c557067206aa451c2d1025921ae2ab854b0dc51ebe2a3855503291dd6932873a8ee700ec296840c8ee3155c37e469f95462dec0a38ad4832f1a7c1bd86210c8a1ce20c9c1930016065a3b7c6952401184e2d285ab09b515d605f80bb059204aa07fc0ff19e5119e07f8bfa882703fc61143dd81fe15d21ecc0ff15550f3e07f88a286af03fc928435581fe49aa17ac0ff0c250bce07f83dc83030d541df835682030bd41e482f281ff03fc8d68d1501fe19248d340ff9b76119c1ec861b0eea1dbc08080ff0cee09f468a8ba5090e116c8b68d531aee339c03e802704ca1fb48ae83f703021ebc6da43c7804e0fca07fc3cf078e0d3c20980ff1b761dcc3b78d531ace0d1c57246058ab6116c221441387b2104c3478db4882736c42098dba8bfb47645b2443983622c021eccd1502021dd43b783d90c8e19dc310820722dd0f666a98dbb07b22e446b38347087205046dd876f0c0a17f46d2858516e510e66a98dbb1b620f645c88d67068e04040098621025e1dcc3b7873f1b6e1b8417b82db1002456c8b08d150eea1dc44358651086a30f43808b6c84bf303412f43d9887236c46a98dbb1a2a0f641e783c71ace0d3c1a38bc1053e0a8c33ec207188510e66d88dbb1aa6345408083cf078e359c1a78347178a081c310843917960a2433e8ce69797116c8d14bc997962f228d1cd531b760d1c08087730ede020409b916116d21fb417b87490dc21f9c6db4bcb97961c045e14bc59b62345408087710ede0f641e3829f23462f2c4bd8bc90e02188421a8bc4a41b120422152078b960e6493c51f787321d1a590c5cb0732207258fc8af0e8d2ae655c8b21036a2c7a8f8c4cf0b05363e06580c9189934568f88d151b1e359c5df8d52a3e306046d24b9b87e62ea45f24b198696099252bcb191736032c52b51e989e20f9a8eec52d061d476661b81af161d475e2b8834b14d9475601e8236a38701f406a51b9807208d28dbc73f1639035e0ed80d6978321ac5e047df81121f7a8d8c04b02fd46a62078b0588c2009c8b9927e8f5f04043b9876f0a061ebc58251a5807a102a8cec29d0ced465e017824700d945ee129806aa2ef091c1065175827646c2626c0851899331e11d8cc6989b3134212516f82021dd43b783d9078e0a7c14e84870ce945b608087750ede11fc33a47f58fea09928b5c7970fe14596145802504393ebe018840a9b8b25644af86511289370e4c6864f130d2f163b88b6d0ca22f145e14dc1a522206a5e2c65117892f960428424978b1c0c5f24bc197821dd43b78bcb0c9e2f126dfc077170d36f68ad91609b5f091c6cfc02f0469366e41f88b69b33008c6a54d958ce61d8a6c6c32d0df5049e0048129024e0b340364d8783b207741bc816c9afb18042fc85510a9649a26b9c5af06e607726b6c5a30b0d35ae0768d589ad3022c00a4d6386fa09da6aec03d0471356e15082a3007a0b0411b4d59875207c26abc065066a06aa6a6c41707c9352e22483f2986304dc6184d478746350e195830e9a8303e40788d3f858604b25f0c27d17c134ee22f84249a730834107826705ba31ea618c3451861086e143821a9a6b152c0d547e182761f82698c72d2522495a3ced1db04c5028e0e480a30f3a1df2696c39f0699349e1028620981b099c6064d21869a1c92684c36f069934161e1834c9a030cc419381f1031d33ce1bb82bf07b933c6312840899d71a44671c6a90e45333e8ed82608fc708ec66747e185fa0b5a10dc13b05fa086c3f087e322b6464c1308bb105ad337665e82cf07c6335e25c868c99a7106412c4ccf841e083416e826705ae200c1304cc785ba083a60bc131182d2eae0138baa97b7142c5ed4c278a16309a5ffc13517fd3316259840897ff00845ff4cc1865e096265ed231059e0b2c1064cb18cf20b440794ca985ca083a64ac4bb16252efe09d808510661fcc4028bbe991f04ec09a8fae990f04dc5df4c4d989a20d2642d1930a7d)) (q (ReplayFast.packedGroup 6 0x80c5288bb9068207cc0ff83cd0c0e28ec18083af062e0c9418e8b3b16c62cdc98a8b61095a4894284923b0d6a1b445af85c30e8a22e43c98bc926331a9439d523b8c1a0f4c37d52258c1a0f4c36586fa860315a40d781fd068207fc1808389070e0e345958b3b0a12088c5b28c8b19270f4c1e2830e99171d2c6dc4b6587ae0f1414f4b0b8c220f5c332868a860315a40d7820303fa294418088b1857a22c2180c569035e28ec0fe835f068218340f98b81115a0c0459b8b0b16c62dec3528bc9161f1cb45b24b0b8ad206bc0fe93150c622d82565c1c9022128ee0fe876d11634c545b0430183fa15a40d7861107ae0c043b6868d16c10c062b48bb9028a0d7c0f983010f22067a2b4cbb9040607f40f981ff079a181c1008acb14760e2c2b48b0f0e7622c435286a315da05c4584835b063a052c645931516160af491d42e1a44a0b825a1c0490572324c0d148b183fe22c2586c08f022115a60ff856911632c340ff83d70c221a343188b0a8ad31c9c1a085690bfb1c7c6dc45698e4e18342ff83d3078a15a43b1875f0df2191434887228ad307f4100856885ff204c45882fe868317fc0fe83c504021bfc2fe875f068215a636586c90325158e42e88550a190d062fe8607079a1bfc39c81fd03fe0d042b181bb036a1c1456845638dfe17fc1e2875f0d6a1d8410181ff15fe158c5a181b1146612b42528afd0cc62bd22b1c8930a860c9430383cd0dfe1ce421c87690ad2158c3e1c1f30f852d3610181fd148a0af45a54aff83fa07fc5a681b115fd10e60fe81ff08712d0e10181fd148a12b42528b4b0cc62d0a449c1fd03fe080453c81b115211f0e3c988910dd90d0637f85ff078a17f43af86b50c0e0f3439c820303fa07cc30883d704021a3498e8341169229a461b8aaf186a30cc3b4836d064a150c15e88930f661f0c5c081e306871ef40e4819e8683080c0fe81f306820d0c5dc81af16c62d94528931916c14c7610181f303fe080457d8b0f161a28ec5428b0b06820d0c98cc769064a150c15e93119702224e44986ec979306bc2d08b64977307f40ff8201153606bc54245fd8c0e0f3437f8739040607f40ff861107ae14242fe931114d22f245dc82bd26352ee60ff8afb0c0e0f3437f8739186e16841b681fd1692172c1cc876703e618441eb8bb9170222ec8fc86b526324c6e3468c32a63307cc1008aaf040629a430683d3095a20742a186fb18692ee60fe8b490b960e641008aaf040629a43b3860d07a607cc18b8325063a2fdc61a8bef262a30cc25686fb25fe1ad43688c2923f230ac2998bb8a62b18441eb868c9793181c1e686ff0e7207f40ff85090bfa4c4457d8c3706da2d242e58399040629a43b3861107ae19343458c330ca20af4256931517914c5e3e981e8a62b0804557820314d207f45a481f307ae0f1414f82a301861c1c5fb8223171601241909313821e30be5f887768e0f0c5c61781e88bfb07f40ff87070e0617f2988c1fd03fe1c0421cc439169d4c3e1438c30987711443ef8441254a0d5c1f1426b81060d242b8826b0e7e182a3bdc45f07ca0f9c20784450ef630ea986c13102723e82985c3ab0cde0a943158762979b16945e653098b5249b2983c5a91795303e03e8c0ea60b07dc0fd81f5145a0184560530386620594980c551035519661448658a5ff0ccc35386fca5fb0b2409652fb80f604dc3c452f989ea13ec17a52f7827649d297ac77f1b4a33c2979c0810f114bc60148788a5df0c3491352ed881612c4206523586fe0afc13840d781ae099211fc23f0ade48d2975c441095e110a7d7c4191f5d4ba600f846516b14b9e41a8428a5cb200442282d909960b7426f816ea5c709d44b352e18bbe1d7a96fc5a507ca12dc93052dd88a210f296dc649190110de21a842b086e492a96cc64708854b5e09a856b23e7132c8f98708a5ab16c41f34aa9881e2aa2969c20303fe02ec65d51dd87a607f41e282010076063c8ee8190a59b080c0fe92cca5a31d2c3c152cf840607f41eb83c501ea03c401a829ea59b00cc07852cb8822329a964c2030402019a963c20303fa4b0601b848101e132e604092c100ea32e410181ff23dd4b16962808500fe3342962cd4900fa3382961c20303fe02ea3c7c1fd040205043c752c1810602046a44781801a188c3c04c938f220c025bfcc8505b52aa61018201047601240378c9294cb080c1008b7f1552012453252bf865608da947c4b5251d47c61978327046d03de2d185cd23e103d607a800901ed09e6033806d097e2c4a13ac275079609e295ec02708c2208295dc327041d4ae603680670a8e12fc17a52b78752177c332876282f30c942a181a102f2043a95ac5470a5d4ace064839503d149c61949270a5630c9437652af805a0662715c025003e38aa13dc13904f54ab622883e2a55715342a2840aa55309b413782f2a54711e424592a305ea105c20552a795ca1032952c08b090210fa951c3f924a20f8c2d583e4a543103433c867b0c8a1b6a662d231198a1a325eac0350c4e2f5294fc62b24454a763238487087d4a6e01c830704714a5e164820ca32f12fc09550d980ce29bc8cb47378e6e1cec2fb85a70ec61c927b0cf6121b2119423490d4a1b3438423090d8a52b0eb42ef81f097c7189c5f152938e721ac27b0cf671ebe117c7b0528f85860394094528d8d1a) (q (ReplayFast.packedGroup 6 0x5fc02181bb040607f40da8a2d262a2b3425682bd0eda0804538834103e6065c568859306c21cb445587930a7a14e42a18ac715922b3c3538acb157a142418e8ba4832f01740ff817f008606ec10181fd036a28b498a8acd095a0af43b6820114e224140f983cd0c0e1ce434881970d4a1aa45678ac70c420c942a1858f0e1a1e4c284838d077a0cfc6a841978c0e0f3439c805d03fe05fc02181bb040607f40da8a2d262a2b3415e876d040229c41a081f30c220f5c1e28abd06b60c740cb850924f20e3432483bd17021ec445d87470ca22aec15180c30f7a023c22c82771586025c55c419783fe07f430383cd0e721a44482870d0c4101760bf8043037607fc0fe81b5120a17fc1e285b90b7a159c2b285bb1592142456281e503fe05fc02181b5037607f42dd8ac50b7a142448283cd0c0e19b402e836106b62b4455e81970e750176021817f037606d40fe81ff0b7a14242dd8ac50ce62aec1c4866d0cce080453889050b722b245658acf064a178c1018a2d262a2b3425682bd0eda06f40df83410c1a07cc30883bd0c7a18fc3d887c115822adc1fc841f039e00fc02e86db1b0a04440d1823907de006c69e92f11051010e30883d70d1a07f4021817f03c62bfc3188b4a839f1d2c30685ff079a181c297869902821c8c0e784da83cb1d8c3b086d70da60794324862083cb17fc30884910a42362a0f1c1e503fa010c0bf81ff03ce08640f185b90b7a2d1c565850883cb07f4021861107ae1db40f2421983fa010c0ff8abf02fe224c30683d30a7a14e42a08b45168e2cfc5658509262a2d3410c86fb0dfa4bfc36886a316622ce421c8367028a0c741c98860843307f41018a4503fe2afc04a83df1681079e0fe8203148a18441eb84ad03c9078e0bf81fd03fe010c55f859503e61e4c40d88ab109a078a0f2c68d1695078e0bf81fd03fe010c55f859511260d040fe81ff157e0f343038811169e1cec3518b45028e13a2021c17f1126080c0fe81f303fe0f343038201036216fc51980430a121d9c98a8afd095a078c39c873b24f219240f28aff0d461a9457b8ae702e2163c29e814b103633f4426856d09cd07960ff817f03624c543188afc83c7010c1a085fc836f0f34303864524f1010e0ff817f036218441eb80430d1a2bf2021c17f03fa080402181e7036e079457f41b7840607fc0d88a3315be0324256876d0b7e224c0f9854303c606dc40c41e383fe080c0fe83cd0c0e164c2c7855f16022bdc39c873b0e1a078c33680f509de33920f3c17f036207fc0218adf040628cc2df88930bfe0f143b181e70d6a2bfc2a192b1110e06de3e992b28087010c0bf85bf0362224c2ff81ff07ae0f140db87630ec21ad40f38aff0a8608642c98b010e1a078c958930b110e030c98b421982fe224c2a18325040607fc0d88a33095a1db42df87c283cf07f410081e5a44a2b2c0c941b7840607fc0d88a33095a1db42df889303e61934334866f0ce62bd406581e3036e2bfc5658af90a72205a0dbc543036d078e0ff890f079a181c2c9858f16022bdc0e7c69d0e7506de10181ff146612b415e876d0c1a07cc30888190bea20f43d9846f021e18f41f4803f083e2bca021c20303fe05fc0d88a33036e06e4449834103fa0ec41cc81e3072a0e442848adf15de2c2c9128afd15fe12b40bc80410092010c3c38ad70fca088c10c8b651a7a1d2c649417f860218441eb817f263507362e591f682ff08041808aaf075e30d42a183250ad207fc57d820314d207f45a483d303e60f5c15e84ad03ca07341b283690396073c5f78baf02fe00fc0249229171507961008aaf040629a40fe8b4903c60e541c8817917862fdc01f804924e22e2a0e6c1e5095a0af440e83bd039a1f040cf41e5857a079c0f283bd0f621f041a143af8ad20c041008aaf03fe080c53481fd16920d0430685ef075e0c8418b831d17162fdc5f79315244a30cc28484ad0b962dec1008aaf03fe2bec0fe8b4903e61a9c3528c2923b2166c29e92448ad30c044e181fd16920d040ff83cd0c22181c1eb876d0ece1da46488c330a124764386868b0cbe1dd21d7c301116217bc1d78201155e07fc57d820314d207f45a483410c1a0f4c0f983bd24ae1f0494885eb1716012440f8c290ad21bf22f5c301116217bc1d783410bd522c60fe8b4903fe0e641c88509244a2fda2f7c1ff06022bec0fe8b49079a181c1b2836d17de4c648ec45eb84022abc0ff8afb03fa2d2430681f3077a495c3e0929116f615a4614853d028e067a2b4c6a323b2168439643af840629a415e931518650c061a0820303fa07cc0ff8bb90ad206bc1af8a510602178c2f785eb0a7a14e42a18b5d16be2d8c1d78acb0a122c3c58d88b117012c6e30681fd06420c7458d8b370d4e2dea587c60d07a607f445d88ad0e8a1ad437c86a3161d2b2e30683d314771b2437d43af83fa07fc1c3838d16764894284430183fa15a40d7820314a20d7c5dc834103e607fc1808b1b00920ae419083af0a1228ec5b0876d095a2b2c1c38b3b244a18fc5b14acb86420ae402483bd16861ec45654a3b840607f452881f30c220f5c345866316162d5c07a8b2b094a2d6c1c48c8926250ebe5dc8321040607f40d78a51057201241af81f30c220f5c3b3838d16862e041de81c911761ec408885e5095a1d1c5b0864d0d150c060fe8569035e) (ReplayFast.packedGroup 6 0xd2c8f2534b8bae1d8231cc6450c714cc60a09330a693050409e8fe6a68f0bdc0c9534588122cac2064d5180fa3542945d28b0dbd4d0e09e8f96a68316ac99fc5af0ae94cce3f99332a67b180c2fd84b70b0a10f2996c53f0f0e4cb26d7cab31b5d4cee8fc82ab83d20aac45d4fcb827a3f2a99ac081050e1e1c3f287f32669488e3249222965719bc2408b2b25494ce613d9325908a4c944255337850e4cd61308c0d04394cce4028afca66304f47f2532f8ae2109a2c4c6af0b121ab26d7d22d1b5e091c8bb8237041e0afc1d191f105e503fe8f880fea65b464c3f98afca6570e843b153298d621aac993c33317814c6e00f92faa5ff4bfc24d931b0ee617746ac4b578c8e2d5a992d15b2647201c57e531d8e4e4c72990c3450692407a98fc6490c714c7616e86b0a6371dcc97f80ed09354c662968b289aa300946a85317875619cc8d15315868a15b45e88503081a116c44b8be114d94c4e09e8fbca61f050485e530ba3b6479297fc30d0a5a2cfc11b859503254bd601292faa5cf0dbc17852e585ee357291ec08524794b8e133921ca5c3020c040909ca5bb020c04090b0a5a3122c23c82f4a58f149c245840ca47b461491e81c49b2b365416d52c18ada212c41a887d0a06103422d917ea57b160c3914e8980ea3a2276fc0771dbd35463c38d50999f044c05d4c3b8512333a572cb29091a0a649138bd5257a30ec57252bd9652123414c922717aa2b940318408a2a70d148a952bb853a19e2958c3a305394a9e005800f16520a64913848d031603e293cc44324f210fa950c34921594a2e37283a7234549e62158d311b4a19a228ac5150815495e11e821c988b020c622524b8282409291dc14121cd48a62c18724990f020c2308c8725cd489619686fca2b305048ac460f88c2183a90ec44515c5485e0a781c2a41704f47dc4c2d84fa30b2903c34704c920de0408836a3ff04f40a08fd8a3ef0fb443e51eb827a05047f151d9827a3e8a8e3c1412095469609e8f9ea2e745cc2125191906a34ea8acc13d1f89454613e883a8cb7196c37450d980ce29bc0364e2b85961a326abc40f1aad36e6039878696ab2d5410f40d38f46034a6cac1c50f9220126c5c02724160fca6b3c2f7244d355e07d806a9aa31fcc6074d3d84fa126a67ec02700f61e1a673c75f17c530ee1668c3a8cb71cf432d4c87804e321a649c113017132461238bd49917471c2644c89827a3e6a643c07b0f111816414884b0c09310e09e8fb2987b142c1fa4c3b846a08e4194825a986308f47fe4c07827a3e92585c56d01062c2a5fbc50b07ed2fce05c80bd0b6649b25f7c5cf1ad92fb6281866897bb148c2054bcb85960b4405e4869888610fc2e6886897930ddc1394bb985de0de40b54baf838e070a5c7c37906ee2e3c1e5837906ee04ac05c4af983ea2be25d5d1a109912e961ba834c971f02fc25d80b896f70e6c1794b39889a2ce25b2cbcb01792d8e1a6921b073a35725b0c44325d6339a5afc20103fe05a239ac3ab0ec1169e2d3873496bb04cc16c4b5b8ada2e3a5abc47f08864bd421f4605a2a218141fb4b4d850e3d4a5a5c5a30b5611025a4c54f0ded2d1e0cd8054968b0fdc5a1c60509992d062b6808323212cfe296803b08151e3e281878e96770bdc37447ef869215bc3f74b3988a60bd259bc58500852cc61a4856f22e92cae6d28442964302242bf87b308a64b6a58dc2c505392c3e0e38267017d2c2e42384ca95ff01fc5d54afd8102321a57cc76716411c1e0fc870695ef091c86c4af582764b92579c07f2579035e03e80d695df07d490347f9810230c2253c4a70ff10fe61c383f895cf02049874adf811230ea56bc037254d2b460418bdc95971894950423f827208fa561c4151acd2b06925843e957f01fc60344678086119a404c76b1011218e0fc8862957312bc2b34565857a1592555c329257528ce10292e2916302145f648a3827a46ca3b7c6450edd065e256819684af13fc1f2425584ae0f4412a4861804e38aa40fc64525a120762a192b09023022c96047cd828245623e1c08925b91ece3248c3c8f1f1a548ff47758d2a310a386c02904391b4e2d08810893700e424d469d8a9e4bfa341c03b0f1d19be04592c68cd318b490b465f875a4b822fec62d234917d626088a28bdf0e8494545eb8b622aaa2cac5551aad162e10291ea8b130dfc2d687388ad3081c90e456789620f8a2b2c4ad021a1f340cb45218b1617dc2c4449b8c560c3411c4439857e0a721fcc35b06261dda1d7c2c10746088c14e436587a20f2c17643438c2a0d0622583e3096210fa19fc5a10e5d0c06041856d25ed0866044844083cf142c60241e58c4e1d8a0f1c62b0c41073e391871f0d2a36520dec6230b0106de24392d8832f0af4341417f8936109a02ec46505123132021c1fd03fe0f34303834102fe010c0dd81b500ba065c32681bd0a1206dc1c687390e8e2b44459859306c22fca0dec17f008606ec0da819703fe07f498a8acd0682322c0ff81fd0c1a0f4c37d8631159d065e0fe82010bfe0f140cb81bd0ec61b5c36c8192837b065c30a8341079a181c93c8db8832f0d041e68607032e1cec2fe81ff02fe010c0dd81fd036a181c1e6873b15a20d842c9805d040628b498a8acd095a1db41a081f3248a07fc0fe820114e214e42a18ac915962b3a0cbc05d03fe))))) (q (q (q (ReplayFast.packedGroup 6 0xdf43f440dd8482022c04381f903e607d408c80dd07760df4432940104e22b6c0ee8aab0b6a0d5417983a70e3e129c54a8a9315362a7c54887051b39129e02f8161041d0eee120808703f207d4545806107c60ede2d981d902c60f92120c241034a09042538057076e0cac6a781f510f2029408f8355077605d4550825d1627249c00a4aa1925a00521ddc4a710f202941208057076e07d41dd8a9d924e503a1ddc4a710f2090402b80a5023e0eec544c32b03e607d417983a31252503a1ddc241094e21e4059811f014a023c02b85f3077607d41df838115122c949218b2e95130a74103940e94a7050426b487983ae07641e586030251129e1db82410656353c0fd81f5147e129c43c818303ae076452783bf07960dcc1c085af0b52291452a8a4d281a294412e84c70e0a29046d68da908ce0a8a253c241034a07ec0fa84a7149202b42d983b7147e09046a78bf324de0efc1e58a4504ba290414e817516ed129e0fd81f5094e501c5224879834a0902253c3b7088a02f4007808f03f607d451f82410656353c0f9825d148221e40b181d3149a4f742538a5290f307d40fd8a3f04ba29041d7818310f20de41058d0e90f307d40fd8a4f24da16bc2d48a4d09ae29442638da0876f09040fd81f506fa0edc46087e9015600b4a0747e983f607d40eb8adb03ba050c0b18a510b6a293452a83b5243629121dac5f10bda0ed43828bb2848307e40fd81f5144209041dbc37d01622c4c30181dc848307ec0fa81f91442353c2f983bb076e0ecc2f4803f1516501c548825d151a0ebc1d182c305460a74544864d042609043f488b510f20d2c3a38b6d1542199454e4d0f868a343aa0cc37306992c4e0588b12a82f075c6b9816ca7cb02cc9f24d9d88463672a0ac06706525012a09c02d0dcd093e193824e976713a45d9872ca82312ec1f142d189820b42a07c175002950360c181d90b5205d426b540b8aae36329a7c24d041936e6012934f004a36e2a04c4ff02d950161be82f3058e50126b1c2c71ac5501e1b9921aa80b0b2403354038c5a36baa00c37d0156075a5bdc32716f54ffe1a28c79106d4ff609c8786a7f70a1c10e4be9851e2fa2360c88122aa4574014850b05fa1b04613486f94c6020464247e78fce1cfc43753f9852e4a6a9fbc4df02d909e601681a504f14fd61868039046d2d56108820d05ba08ec5aa53f382d205b42d781dca4833dcc2b88f86a13349042b8856f207d423601c818ea10b147c26e5083a13215c4841507fa10a42342b8907ea10b15bc84253d596964f529f8c5a50856161a437c70b0f2e21ba9f7c7490fcd4fb692e8584a7d71a3433d53e386b64f8a9f4c03504654f9e2da81dca7cb16cc0ee53e38636204a9f0c16124d91ff63fe88ba85a30b4409453df8d26136a9eec3a3058a0bca9edc6910d621aac2a983330df54f6601d85170356063a9ebc69309de13629eac54516c136662088d98a7a7168c2a285cd05e94f46355837b05d94f069e083e4a79f0e9418753cda5d64a0422153cb8d5a1aac3728379064e059c17653c98aae0ce437d53c7840e08147fd521190fa484462253c59b4a113c1e78442a787175c39253c187ce369426d53bf8b9e0bd29dec37b05dd4226142828921112dde1038b768f4b0a1414590a286331e9418c53bb85d6083a5a2c82910962d1291bc139246d1c1e1c88706a54700dc9514af7805e2bda415c5c910554ea609b93a8a34304e48d04c5b8272316a99ec4b12679183e03f860e95cb18945724aef8ece2bba0f1c20703c536be0178dae9657022c5954b218d322c8296fd2df07cd1d963b48764861318ac18452c7806e4b1a59fc629167d4ee6089802b00d54ede01b8d68a76b1db43b38656a53f081c94f53b3850a2da22c0c2050b014ec6163837f04ed4ebe1b8834ca74f071c9d353ad88fe1dfa9d5c56d22654ea60418b78a74f0b740b753458116120401b9344962f120458b53a585fa08829d1c02926594e86172824ea73f142c80e539d8336064a9cdc45f15a14e6622d8c8a975720944149193239e1f845d591bea72f0d149c75395805213248e083f49687142c013807b16854e4e09e8f9ca72304f47e84b43825e003c3c4882110962d0a56ec50b15ba1324421884b22aa201c5d587e09807300c0d1538f80520a1c12f4bab85ba0b4c107823b23552b762858bab237d097e56e82dd05b21ffc400915522b6097c10e4add841e084411d826715ba08729c6c5450dc94e2e1078211048a4aa2184c309052a08e29c4c2cf0d154e1e32381bca70b142c8db472f8faa4a443975383a63a14fa9c0c4df263b464c3cb82d9263a1c220f1c68f03c505de0408176a6ff15b485c537d8ade44229bdc50b02b54de62b6917ea6ef0b3409553758bae1d6a9b9c73f0fe94dc613e8b18a6df0ca4187536d875a1d8a9b5c13d1fe94da6036806926cf0b3412953658026315a9b1c28916312d462b78b5087430e841a65361a4662cb29afc2fd233d46861a4827b234246fa9aec26b17be46da44dc02111354d6e2c1804298b715b462d8c4490c7150c4315359851209929abc085068e2dfa9aac6550e154d4e428850ea61702142144b37804a0d1c03e930a86a30f1430383cd06a22cda97fc62900164bfa974c07f25d142162b69084a6a312043b952ff827a4bfa9a7c7e5043d2c660408b18a69b) (ReplayFast.packedGroup 6 0x4d6a511c20716f9288609b8a2083cb17fc1e2929f03c9239610181fd11c928860988cf886a7010c1e683c506a5239659188e514ba034452348e5840607f45354879867a010a41cc3cd078a1b9a3f4c7e919d23334143845f18991fa6230805d189a0a1469b46e7869a010a362c1a709f205aa330c4f717ce353417a44f789ee13f417a465d8076487a2f9c3370be30b1c12c45ed805635a22d4c5ab0a01129e1078211048636da237d2890df5111e1da823907520bca126c24d252e01ba1ddc08b01f10ede11c802f04b50ed611b82c104710ece2a5855109b10b46166812c849f15142d682f484830f041df82ec82bf0e940ca415983e2047e019819482331d84638875e81571c4432f40a9805a063a052c5af06fa02ac936815f0029016602c937d220101662b685712221015e054817b00ae00ac05480a503ee07ec0fa8a2d120a016406d940e81bb0fac237405983ea07dc05280a900ae4c140fd8a2d0236017c55b8641159a046406e8ac500b2047c56986cb0c862b3a06ec1f703ea241432180dc80b302940fb81f5157602a40fd8a2d00be2adc02b930501860cac2f983b30bd2195408f86b523f222dc41f846f07d60164564411f8c86502c5674057815202940fb81fb03ea015c0ac8a2d260a017c1688ab70c822b3202bc0a902f6015c05480a503ee07ec0fa8a2d260a241402f8121023e2adc3208643159a0376567868b0cc2155c32e86c480b7022400a405780ae07dc0fa80a5015205ec0c18ac880b3190c56786d11781015e05480a51a9e07dc0fd81f50a0603741278009005e016c02c8057145a28d451b80b9074a0fac21c8cd9048228ba127c50301ba02a405281f703ea05649828ac507d633646a780a903f602940fa81f7145a017c120890505ee05d400a8d5f01124ea46b7424184fa0a141448d231af2189c6cf415982f602a206ec0a9014a00c4203840f02f64c12054c0a501ba07dc0fc81f514e20e9447181fb143e00b40c28015015229cc16480a7094d02a60fc81f7014a353c06e81fb143e056425f80a902520f2c1618a7504ba486c53c40a983ee07e40fd80a5143e0564031802d11c607d453881851a9e037400a8071074a0bdc0548089252a07c453e8a870ba617745428a7f0846337c1208d61068a04dc5b4424184fa19541428d911a52189c8dc4159805a07e40fb80a511c607d453881851a9e03740c58a83002a07ec50f8a7b00da0b341d78a7504ba29e456c85fb0ba617740948a8514fe101c054808907d629f42118d6e81bb07dc0fc80a511c607ec50f81f514e200ac06c86e6814b03740c280a501ba0e940f98159064e0de41798241023207c42fb81dc8483090406e837903f207ec6a79407074a07cc19382f3049e0b041aac02d00cd093e1da83b682b3090406e8d4f03f207ec127802d02b2081c223837307760d541db80e70dcd0d561dd844706e60d521ddc44706e60f2c127802d0482029406e83a51a9e07e40fd83bb075e16a21ddc241014a43620acc241014a0eec2f6802d049e090406e8d4f03f207ec1b98355117a05641db4355805a093c12080dd06aa353a2f6c24f0482029406e83a51a9e07e40fd844707960dcc95885a9876e129e09485fb03e1111e12080a507774fcc0eb435581c203640fc815d06aa00521dbca2514460974513424f8482029406e83a503e60df412783b5805a5012127c3d1049e09c2120c17b01b905660738014814b03740bd802d01ba07e40fd80a50226021c45e86e6814b00b406e8d4f03f2056405880a5023e501c0c2815d28262ddc47492b104810d56474824184ba23aa0aec8f10029056601680dd074a353c0fc81f303f650540338a23075e289412e9407144d03760fd81f5048200ac06e815d06aa056408980ef147e09f415f837d15110566120802b01ba05741aa815903ea075c1be8a9c82b307d40ac81611626129c1be82c90162017c107827086ab057412081f903f607d45108a8b016204641be81d715b607741388143153616bc2da8aab152e2a7c1aa83b51521057606e8241005607e40fd81f504ce0edc1bc83bb11ca2884089815d03ad0eee1bc816127c2075c2d98ae2876f0374120802b03f207ec0fa83b7022628840ba84a6876f0374120802b077616a40ec815902c6129c03083b7088d129e0fd81f5094d16a62d985af07760374120802b03f607d40ba8447094f230400a444780c20f821ddc0dd0482353c0fc81fb03ea28845478119280e2a4412e8a8d07464a3c1dd84a70b5e16cc54b84471525129e06e81f503f2239445181d8888f07d40fc8381153e17c42f68b9f114e22a44278839088e2bc40ec444783ea07e454a85f30bda16a454d8423088d0eee0fa81f9152a07ec51081f327ca2b6c0ee82f3152610f454d85af0b6a0cb421186b31b2d03761208d4f03f207cc0fd81f5001e021c06e83bb1442046406d8a8d04ba2a441b98b7b282d0eee1208087077601841db84a703b216bc1f044a784820eec0438061076e058c1f043bb8482021c0fd81f5077629242d981a503b10eee0fa81fb048203746a7808707760dcc522825d148203ac525808b034a060c0ec8a4f0b5e16a4526940d14a2131c2118d8885c30b8445343bb8be217b40fd81f503ae07740a1816102c616d45218a4d14aa040e0818b9e81bb090404381f903f607d406e8a21147e)) (q (ReplayFast.packedGroup 6 0x1264306852f11ca33946778ce90a162d9c624864f189507ce4728ccd19d2325c11e8b9516de194c5c941578c1a17fc1e981fd078a0804297830f032505260f98ca6819f004c11040418082033c00983511aea05243148352829335d46d180cf0016004c007814900820f4c10181fd079a0f5c1e2820106aa0c3c0c981571a1633d452c81b905fa326431284031a0e03c412c82a5199208f41458b6a82af0d54281800b0026003c09d85ff07a6080c0fe81ff0c0e0f5c1008a5903720ffc20183e501e2096426f84c91082212c3da880706be0b6419e80430b0647bc0ab922e86bf0b741078c9d1996006498d40cf8292368c0fe820106be33ec0678193031e02a4281801d0066336c65180190276183430892fb1096107c60940cf819e05241af8cfb0082368c09d81fd04020bdc1c4830d1a4a0f540c886dd06a2192458a8d1087ab00740068033005a336c651807b00321e1c3f2919f270e35ea1c4c60d0bfe0f4c0fe83c5040214bc33540cf82920d7c67d8da307a607f41e282011ae20f5417b8389019e140c335c30f00720642067cda306be052467d8d7107aa0bdc18680cf1a490f560fe82010326063c0548503003a328c00c8300819f0d7c6b8814919f6368c09d81fd04020e242818191003a00cc0168cdb194601fc00c87870fca467c6bd80cf1a210e266b885ff0c0e160c2b683d500850d7e02091dd06ab18b410381b986a60d420a4c13d03fe08040b584ff0083368c09d83d303fa07fc1e683c50402010409e816b16be137c16e82ef040a031400e8039007600cc0168d2519b6328c0a4850303260bdc18782d70ffe45548cf8d7b0ede0d420a4c13b0bfe080c0ff86070992212c40382d9067a010c2ad8cb90b064bdc8f780171975031609d81fd0402063c0c882f70a062e12020cd030c0e18342808da303fa0f341e28201008235fc062814502a22a5c0d7834d1559031668b86070c1a140409d81ff079a0f1410081b915020524062855b0dcd03160ff81fd158e080c51c85ff0c0e2c242658cb90b06212c3378789018a33b20dcc3cd07a60bc4303860d0a0217fc10181fd03fe0f5c100814b143e29c41f383e5041e334c0dc8a850b0610ac3378a7f019633b20dcc20103fe07f453883cd03762d8c4494041879a0f4c17886070c1a140409d820303fa07fc1eb820106aa35fc52c8cad00320d7c53b8a31157a0124020804b0d3e2ba466983e7071206ec0dc83f7990a0b621c4c5ff03fe181c5768cb90b0610ac5f692f686bf17fc10181fd03fe181c100814703922a3c66181b123de160c553435583fa07fc5758b35036206bc8ba4353a4ca192451243518bfe0d42140c683028206cc9eb8d7e83e704f467f80190016004c097800f00461dbc0f9862b0443488c52341f39b4e080c0fe83d7078a34bc0f98ce5053e03ba0f9c1f300f611a4048877883e718441eb827d0516369c311874b0c8a4a320d9c6830a4a36020d6c01b0f1101be33386e880bb289c02e820500de00e48e28a2480df289402e8a270c1a2acc3088683083e01bc1f1410b8f361de202ec05d001e00241e981fd078a08040c78191061e149451240cf840a1dbc1a940c7888a22c2057d157044101be1e683d7015e09da02ec05d040607f4037883b259a19c43358353144a1a645214091805207f4100915d22aa0fdc8a78503268d01be0378ce10fd234ac14292c504ce09840378ce10fd234ac1428a451ae21fb48aa870d0476024411e8ca48123080c100835480df1fa452285ff0c22124c1e28439258a289c0378091088a0f341e286e70bfe181c2c18c6519d902465138a45258a0f1421c85ff0c22124c3f4806f04ce20e42ad88b1068a3352037c267040607f40ff806f08c2349460782850fe646040488a41145e031c0d89184818f0814133860d0c2211149618cbb013235441f1812f2369024660787f323020a1423081fd03fe032c55d8091084e111404a92d28123156c41c406f84ce033c0d68a29021631345f28d8f06be0e241428281018e20b44178d2522ba01bc04881b30ef901be0fe820110b60f1c646820303fa07cc100840f009612ac64f811100de1ec410483bd063a2cca514c1ad040207f442d8267088a4b0c04a8cb7197600a460782850fda45748aa83f315521c320d6c1fd03fe2b840648ac4819f099c10181fd03fe297c5258a37050a033c6928a29088a4b0c65b809907c6103c1e38829035a1e22514c1af02151fa652285ff0c22124c1e2843907a6080c0fe81ff079a0f5c1008d491a3e35146688461145a28a43f480bb088a2c1455f927f081e140c416915503260bdc8d5823b009e01bc6504a2d83fa0f341eb820110b609dc10181ff040202ec2228b05081e012c650802d00d11fa61e683d704ed01762ff8611148a124496783d7078a0a7c513820504ce080c0ff83cd040209dc05d8445148e0054516805d1ae234ac6c98ce108d20a2c6078aa514be1fb48ae83c7005a012c652405d8fd2336c02e8d7a945b0f5c1e2829f0bfe184424883d304060f341008d491aaa347c6a28cd1145a0a2c582802d154a297c0258ca0948f05045124a45878a17fc1e68607069a010c34185829487349c5134a258bfe0f3430383c5144928fe3068611083d28d630686110ad2107a516c45f08ca336a1a9c5ff0c0e161c1a94a27879a0f5c1394a25869a) (q (ReplayFast.packedGroup 6 0x1a7e007800b01e51a0e25884bd103d010602093c081ff010407f44f7808213da253c041094d093e020824e8ce301049ee466180821982337c04127a919ae02093cc8c2301045b0460d80824f4a303c04116f517fe02093c4888f010422344d380824e2a224c04124f110de02092d08857010459c441380822d5a201c04125f10ffe0208ade87f7010495143f580824aa21f8c04125710f76020843687b301046d243d780824b7a1eac04124c10f4e0208cf2879f010492843cd80822b0a1e2c04115810e26020841286bf01041ee435780820f621aac041079d0d4e020835686a3010494042f580820bd2179c04105e50c6602082a5087e110c1ef93d308090a9620a828188960f8a110c041006e022c20393d3088505fe2b5817e836f022c0db4203804e11241e34201832207fe19581aa83fb01040a084190a46101c205861703ca0f943e68613095e13ac9df41f3888a2eda0f2c3fb07c506e600480688367117c593418d81164a720abc78722bd052618c877c82171f2459640cf983630f2057c0270f0d017627793de80a701d460b40478216014a020c0411ac9010e05791e48083010c01681571566017402086831a21010e02e80410d0605040fe8201008e00e4846819105ee010c65180cf1946007c6a2807b026e0d145bf4043840e0f341e28cdb1a8a0d3409b834500860b6c2ad84cf100a1f240ff820122c632ec596816b19f5033e00c814919f5011e02083d3078a011c18786b500ba0a02023c0cf081e0174020868302ae00cc66d8d250366328c0fe8201032629840108043067a04dc03d82db0ffe20148aa821f008e1e1a067c15700660104341805d1a4a06cc65180cf031a18341e9861107ae107c12c8a64831b0174020868302ae34940d98141031a36d46c2813706920b6c3ff91551135055e020814107a607f41e2820102ae0642067c0410d0601743068611083e033a0d9c05d008207f410082f705fa06cc0c940cf8bfe18442498cdb07ae0f1414e88e4818b0a143fc405d907203141e98041028208040fe80a9078a00b40c88525061e2acc5bb850305ee01740a4840f0372022c0678ccb0ffe009c52d41b98082050402e80c5005a08040fe80a90322140c1e983c50a4a0c3c5bb8ab30ab601c420781b91996344c013846123960fc20dcc04102821a0c062802d040207f4054820300ce06441e983c50a4a0c3c115822309a6081c2ff86110c0e03d42c391fd09210316020805d0d0628fa02ec041028201740fe8201001203140c8414983fe0804278816a818b0f941e683c5099e1b9a02ec1fd079a0f1410080c500ba064c37380f707c90176062814900820f4c10183cd078a0c3c5c884f1037201745f941b98c22181c5d640c5829201040a081fd040207942928b910d2e064c26e93d7032213c4019802d1442003400e83cd07a60bc465c82f70d2e07fc10191ef0c1a18441eb83e3085610bc310878104b21a3437e86d9018a083c1a980cf037232120f2c14900820f4c0fe83cd078a0804187819314c21b9a0dcc3d7078a0a940dc83550032005c65941b983ca11a400b8cbe82af063c292830e829301040a08a22819f288416d833d008615fc1e983cd07ae0f141a48d1a808301046d9409188be45ca020c04106a2055c10081fd0122064c28181b9031e07cc06786cd0c56004c3b7812f001e1a44101814900ce01a411d835f07ea08844148d2f1b4e473c8b2870d22a233921afc0291a6508861fa8c05104a0f7c8c991af0d5e133416e855b10f20b620a4c0cf0c5604bc1f4860d0c22052420f83e509be13249ca8843193e457462c41f3819e18ac009876f025e003c10181fd0402103c03483e50292137c2088c9f0052322c22d80f103c906e610081fd0122064c281815706a201041f4860d0bfe184400e800d007200cc01681b90ede126420f86d704ae0f940628a2109be4b2c645841103cb079464b409182ae0d4402083e90c1a17fc30883d7078a0c34048800d006600b40dc876f054a126420f86d90d16095c51080c5259608841a940c58c220f5c34583d304b20f1415288e5199a33a464b8b67047a2e543278b968123055c0fe82010122003c00881910dba06e2048c157061a0bdc02083d304060f5c100809100ce08ec12982051146288410181ff079a0f5c51291ef04ee084416e82d70ffe45548d58d32812318441eb868d02ae01041f4860d040607f4308841f04ae288406292cd107602442438a24812309f422d830d05ee0fa42ff861109220f8c2158043067a0b6c3ff80911a6503160ab830d06a203141eb83c50c4619143a5919c818b0f4c0ab830d07ae0964306804107d2184420f85ff078a0a9424c81f3008203141a9c411192d031602092cb0c220fa42ff849907ae0f140ab830d054a183420f825714420f4c12c835103fa0804013822106a6033c0c88a2507ca140c26f8c8b018a11a4683861d06be2d12110c3d3061a0f5c12c860d07d2184420f86cf0dba0f9426f822107d610441aac3d307ae096464f8cab05162dc45838bd88443009c10181fd1456295c645804f03cb11a4655415786a21a4402083e90c1a17fc10181fd0c220f5c100852f02ae064c1038039071206e4007812f0c2a08ac31381e504624b2434580ef146a0f9426f8221259610446578c971956142c23480271915088630883e90bfe) (ReplayFast.packedGroup 6 0x13c4674a9f8bae1c6a54ec2051c2a10448104a9b9c460bf47084a8f950e1bd4009800d065a0ce41e883c1151e12ec0958a8d03292a5e1f58058934f252402789a6951b067417a800d040e004430e861915192a56009800d03292a3e54783e2952717642974a91922224641f58914922f052c0a28916951f2a1c37a819d001a081c008861d0c320f441e084bf05ea04ac20f840d151b17642eb80f924ce0a7a545c957124a06ec4a54a878dea0ce419b832d150d2a26473821511d52a1e0ce800d00da019c25f82f5002600340ca85d9015129ce103832914e52a16103936e95071db415d8812950317142e58a0894ff08140b082ec94fb0e6c6a14a7b837626f253ccb1b0ce929ae30f801314d529de27b83e4848328c4103820504820a7a53ac32b14e70e9c1874a71840a4072535c54d0a8e136223bc19d001a18642058cf10baa11dc17a4a658026003410381911a8e0662530c56d068a48f252fc207040a00fc0248a50895312a42ce810d0e5a4a443d54a5b833a004c00880bb14ab058c9344a5184aa251a527c1510296238a526c61f040a040419893d0949708141038254948b25644ad863d1299290e163925294730034034861f040e08145e4827307920dfc12888df13ae1ab44ae804d1c4128de4f783eb13a9057e0af81f0833b229c27d819c946b272c32a897a833b4b540ce861f0d62229e102905686e30044102827506e2229a508c5770881229e05d82c904e5213e04e8ed48ecb1fcc3e481c28e0b0dfc10282cb04e51c0e2b8834b1385184e1e5834c88db127c211846c8beb081c1d0c2bf053d067630f861d149628dc52185a507420672229c13b05b106761028705033a0d241a5900e833b1c145268a430b4a297c0c0819d08a61c0c009861f0c26292c51a8a370d5617dc4878093119a270c0478013001a004430e86190ae215bc0e481b115424a5432f83ad01c2038c36486cb0ec2110c33c81591fb206942fa4705949a290c2d28a5f0302067422987030022004c30f8613001a187410287051386243c04981b1119a2a8494a80e308864262381c923142206d44e5445388a6290c2d281810eca1c0c38089c28ecb081482d4705840a407c1028345205d114e5268a430b4a06045258452833b293452185a50302292c0ce8453924227240da8a0e833b290c2d28181146a114c0ce89bf036a27da229c013149a290c2d281810c3e184c102890f12361c1452d8453213113969bf90c2833b290c2d284e5033a1d940ce8a430b4a06043e7ca4f13851d96382858d835e24e20cec19d02861d920cec4e514be0dac0088013149a290c2d281810c3e184c5258a35146e1aac1998a450bee16340068207040a28c417683bf03e2213c0ce845314c209443e787bb23ea074451c88a68f9f1f3c38288fd14ca255a51cc1b506920d2c47e81471f6d1f3e51c89c2833b0dac009800d040e00441028a510f9e06743c8803f04a229540ae894b14cb051c29e8321033d2946009800d0022074452a88a7828e05720cec013001a00443e7879114aa05740a3853d0339213e2fb8a4d040a187c5258a35146e1aac19982ed077e07c4522860103562984102861f149628d451b86ab06660bb41df84e50026290c2d281810c2629544e187010ae215bc4e58a511df5139652f836b149a290c2d281810c3e292c51a8a370d560ccc52286010bee163410286d3114e22ac427872b03a2050c0a382ed077e13944e188fd035e06ac49c81f114c2296e52d8edc94c3004464944e58026003400881b503620574550817d1382131c29984e494bf290c2d28a4d148a297c5258a430b4a187c51b861d07432f3438d836f0741297e52f818112c5297e4b681b51211297652e90a10692432a52ec345069643da52dc34b068a3baa52ccee3068a3b52526ca35248d28de51a9247040a04045258a350c3e004c30e816b06620bbc1b78a3724ba1c8a51bca4d146e081451a8101002605ac19882ef06de0f2c522925d17ce25b44e18a5911b2024c52b4a598c0606940964a579e2a295677183471da9293651b925d123528de0098205146a04040b5833105de0dbc2ad861d0c3e292c39183bf146e29340da89c914a2272c380914694a3004430e855b088617dc3b0848703e2293e0d8892c949b187430f855b0e4624844878705228d28de009855b0c3a187c39184db146d292e51a92d4949301949294a47812602544b34a45946a08145f38274948728d41f34a41840a09d251fc03f034128e637f8a37840a426251ac6030bee081420184f7020128c61028364945f0e7c6844057840e081402b8d0d047a326a516c2bd021d28ae1e583d105e128a609f84f10081289e316866925da09e62e782f4814f00240d28279014e019a512c0112411288e2e785a309d610dc17a8353187d28860078009081a185c26c41ff832206642a881fe943f00ec5ee48e5810a01dc7634893840e486243cc1350ffe210c5fa47f58e7e0d2c14387f490b704f40d28190819f142c09787ff100a457442480ce908346f43ef84df2731092e124824b05e516d62da838124d920e62ea83e3095e0e22412c2f724991fa626c8bef09b91ed634984ef00811e0622a83888dcf0f2419793f28dbb151429746d9804a0a1406b46d7827605a40b582dd09be2e12367c6492689010602084d88d9b0f9c1f284452351)))) (q (q (ReplayFast.packedGroup 6 0x23d68de860d0f85232e32388c988a20f12456c45f050e29b2379c4b505a10cb609c9274856f15ac09d834718be132c422915b11324d5413241a3865a186430f81a3056e1bcc2fc85db0baa1ba437b47838aa61c1e25882f48de70adc0ce92890d072ae417a4339954a23d445e42b7833a004c006832d06720adc34182f50a920652341c32d067214aa15dc2bb056625ba2ddc98113da19444f9452b802600340c785d903290bfe293840c856f0adc19983390a560bfc4768a5f009e232425f89928a570ce419b8707069f003403384bf00d90bfe17f85bb097e0ce41968337056e14ac30481a3002600341038011040a0f241e086f718621a0c169834f119a01240ae45bb85fe0ce41968337056e14ac30481a3040e08141e483c10dee30c416985bb009e2a944dc84c1103e0d3a2ddc013001a0044479815d009a0d3c45e84c1103d0bfe19c832d066e0adc2958207040a0f441e0829f05fe401c2dd86f30f0623ac4798653009a23fc26088bc8f07013c552897d0982194c4e946f391ee013c4e645bba78e08141039007001a004425f80f30b7623ac02488c68b770a24796452b91de269c02484bf11950bfe5448215009e01244be84bf118d0ade0d182b70dee0cb419c854915290ade17f83370672068c0068205065a1bcc29582b7096a019c710452b8de60cdc0ce800d06720f241e085bb0f0601b425f82f50a561d342e885df069e2a2a295c6f3033a16ec19c800d066e1e0c03684bf05ea0cb430f86190a561ba23c1c2ff0e0f068c37ac2051c4117a625d84bf07c516ee19b86f3033a0cb419c83d107822a5436485e90b7617642f7c2f50bcf12e42f1c4bd07c516ee0068013031d0bfe19b833911ce07e41998947065a252418883c9078216ec2f186b50bce12fc25e88c312b20af43b6834d12960b4c1c3835b05fd17a64ac88c312a2003410380110c3a08144af87830c9e0a7c4a280f3019a3cea2f3c8e7129a012ca0888c28bc74a240d186f68b774a240d186f706720cb419b9289056e067417a85b7007e239c4a4800d040e00441e883c10d6a16ec29386c90bb2107c4af8925129a0e4c02588c30256030c07c81e9053e1f6c32688b923f116ee4a8819d05ea187c009800d0022187430c840d0dd2255420f874d0ba22534221895709ba2a5a231c4b50962230c1b0c04b1299077e4a788c3002202f44a180971bad068e0d186f5065a0ce40ef82b7833a004c00682f50bba063a0efcab903471bc437a819d0c3e003430c833706660f040ef85b705ea068c4a885c70b8216ec4af895512ae1d7c38786b1099e1c8429741a38dea06740ef85b705ea17a42f385e10de2187c006861906660cb418883c10346263c4ca85c70b8216ec4d1899913361d7c2f7870f0dfe264435889a1070e0d84267872d0a5e22b42048b81097e0ae446441a387820ce41968333066e1bc454381df056e1bd40ce85b705ea0f2438384630b8e068a231cabd13520b4c1a689bc83472a1c19683370de2077c37a819d0b6e0bd4188833906660adc3838abd0bca178c008861d040a16ec4d784bf096e240c4d5843f0572050c0d187bf17e2043c2318e18935f077c2dd85c1065a0cdc37886f5033a16dc17a83c106720ccc54382b70e0e003430c84091552187c4d789b7135a1d7c297870f099e1ac2383c207040a013c0248c310e0e171c2dd8903097e269c4ec89d105a617bc4dc49039196238446c82d30bde2332383c9cd097e234a15bc013001a081c008820511de23b447388f70b8e16ec48188fd0bde05741698c311579077e102833907920f4415b81df0e0d23d602688f283bf0ce415b8a8f117a2a3447a833711ce0ccc19688ef150e1bc430f800d040e081430c81df0d620f7c20488f3009a2a6c54e41df86720adc19988ed04ce2a3c45e801300220f24351816d11f22fcc0ef4aa995522af2556c23d1f2d077e0ce820503be238c52780931d2d2a3619c88bd040a0f241e8853d0e0f09cc474453d888a00441028267012e02f475d42b7951e2a1c37886f5040e081419b8333065a0c441e483d115762ab44a4894712a2230c25282b704e2250c1b182b50a7a253c04b8ec91dc60bf4789453d833a003430c84b705ea107c1ef840d12a60f642ec85d70a7a255c492895f0b1e2be215bc337155a25445478333128e0cb44a48abb150e1bd40ce800d040a18641e483d107822acc4a784b705ea107c206923104e62a342ec895912864534492876d056e0d8c38389449567004410283c907a2111455b4aad955a2a3c199832d07920f040248ab311952ade13980bc8e0f03443834ab39192081c1028c3105a60d344664aad951e004c1998339281226ae54386f10dea0cdc199832d06220f2455686a3135625244a389531552052c6ff49ab840a2af45598aa91356052c6fc4ab3957a067410388c9132a2acc4cb84a5057237ec29e8147034224343df81df17e22c32556c61f0d6213bc55b4aa9840a2ab45544ab7840e081455e8abf156e384255fc19d001a186420687210a520bd255ec2051c292aee5478a870de200341028619066e10241f284ff18de2aec4a68aa515522adc70a4abb9576013c02588c295771864006840915522a7455bc2051bf221e670b8e231c360bf428586c110f12ace102898f155b0bf47114aa9840e08147084aa786920d147214aa58092) (q (ReplayFast.packedGroup 6 0x493c0d1800d002606442ab86fd07ce0f8c37f8619249e187430f871d0dd20e6c38d93af0f9e003400981910aae1ad40ce8207002213fc68a8aa324de106c030859f05ea16dc2e780f1069a0a841ac88e125221cb44908973142a237c4f8898b013a03342b247cf8f9e24c23b8c771032133860ce80110c3a1a2c63085fb19bf10fc2c14cdb833a081c30c8ac5103e0a742e789e788f60bd23e7c9e713ca073445992910da65064489459f8b3a167c490458d8f9e06d42c64cd98eda1dac5094cd58e8e07342e1893695b3174c56c4cd38bae4caa668c39b061d33361d680f899973a1401a8ec4955b04dc9ff491d955a37e2485c91d0c8224423a1c92312162b0c48a42ab8b960aac3a1481b83f614d440d4cc98b4a173417a4c5d98ba067a661c41d07ca15440344cbf80764bb265dc1390ada4ba2639c6490afe10ea598c46518e62cc265cc00b08ba102a65bc3c705124fbc3f64cb38d2e1372657c56f26c209ea656c17706961d92655c3e707c612c427b4ca7806e33c2642c5fb0c8e3212652c285181e00948f64ca385820e8c111829e994300f43168234993f008c00b8786843f0bf410f47158e621162238c47d08e213dc38a8c9d879a0f9a0dcc1a50371326e28591c89933003c3da4c97916a21542874c9383e2064a626c6bd1899206e255881a876f0edc1294c8d8b0a10ea352c37b0d493216241926691c322cc3ea87411282263495988e0932b268c4ca892b12ee2b0e1ca8ac298e305140a3899698d3068c0ce861f0c3214ac8d686ef05e90b3e167825298b3187430c92670d0d2d263518b48989b0e4c9014b1f8ece0e3458f93e298971d9c2e186bd24ed1a9619986a505dd31261cc8744984310fc2be878298370d5c2be8a3c82ff04d40bf478187b217343c04c178c9210ea1ebc4cf07ad304e22291d2980b006c6e64bf588960bd2597c6490fbe4ab48de84b1165d2fbe0128de68be70bac2c593bb0be61aba5eec51b17b313b417a4bcd80ea4632303c0bb260e02f21b2c3650c0d2ee630d86ae976f185c35742ff8c520bfa5d9c41505e92eb625884bf01e12e7e3019340972f11d421f4b9589e20f925c9c69914512e160d280a8970702242288440919702244654b7f95720f3a5bec5fd107234c25bdc50b09912dbe322881f0cfe0b149584b6b8c2e08dc1078235045e0832307c55b0c1d0c26315803506120ed41794b67806a0c225b1c29525352d5e1718b5696c317342c34b5f852e2f8c1d3823896af134c17382f296870014001834718f52ce62b78571215d2cd6413918115fd23d6206872111e92cc603f8d7695930afc13948a18ba63562069c073003e03f40698778877b0784281819886c7022c90642b385660d8c1de46e380c22b22303c36f0c0d19be2e784af05e90b865cf815105c111762ea8388867f153c9c641f387be2fea052c12f09be050485d90a103e642a405290b125ba15b42658843108a212c3e2882f100e431c33790cb22fe0d2422e8461246e070c16d91f3072207a4450833e8cdf004c9bc845f218a4d943b7862721921b04837441389be111462d40a5a18e07cc854814121764c4c00784f509f60294348864918d20d0c2018b2f0afa4ab433784430cd63b5424287250e36006c7aa87330d462d0c90d86e3219102960a090bb09ea07cc85093130016004c00784df219609ec59883490ade211416e87c5202e2cb410782111daa029495691ef267a018c20f41f3828242ec85093130016004c00784df03e6104c86290c7166a432c13d8b31069215bc42282dd0f8a226480b8b2d0e16083c1088ed50e7e0b1c0528451255a47bc864878d082a4d440954b358016004c007864924ca0d0c2018b2f166507ce86384df025e050485d90a1216215b42658845105e212c96e9313001613d427d81f30a0614a417a841507c6111490841f3966a38f420c878d03e6101a59ac01917fe4c6c8378f55086e19a2599c52908fa101a597c64908060f7c2be8440964b0a3c1194943877e0f2c14e43c780fa4d62118cc4108d22e0c1e3422f845e08c44a14b238c5a4752092c2cd0249269e108923f0582269a589c2fd11352c3619a82589613189c6d74b0783460c14372471587c60f9425784f682e715dc38a82f5097a05ca582c30d093635640cc46f390761bcc07c4af9a5360c1c1d4908c95e300b46104aed977205b2575c3cb07a20bba574c03b08112b8e08b80ba95c3361c0b54adf8cde136a569c11b01e12b3e2bf84da959b04e403a80170a7d2b2e34984f309b12b261619196952f170c54b4ac7859e0ca41794ac58e96191433b4a118c92284206ec4a101b92b0e2e580d10caa4cea3fed1f90ffa0a32560c13d22d12afe1c885c903d12aee2e78496956f0eac3af4a2589da0f9a18cc47f0c8e0a9431284ed09d60c6417a80090a364eb23d6c6250c422894006841287731eb45f8879110be0ee40d04ab3866e0bca554cbe5010a463a19fc36d067d2a960fb85a11b821b4a54ec2cf24712a6e35186fc952f1adc3a246f98d461be2547c5d303e12a36157810e951714ec5b94a89898e16e42b14a878b92205a52fc4b705e903762e080dc945b12b451649af89560c748d849ab9e92422483649a985160a1c7ae49a786de0e7417949a1807a18b45658238931f00f4316823523aa083c1068943874603fa481c4eb05e9) (ReplayFast.packedGroup 6 0x1b2c49b861f040a18640b08365138206bc48c85b52796406a1b2c61f040a1c441b286ad2035058649b8057002600340cc83a7068a270438c816114010aae10382ab053d195608d80ee8bc31e947a742d5850e3d9a155c123001a081c00882a105822eb403542798c3e08141bc82ed114a0bba0b0c1b1069a0dcc48c405782c224d44a08057002600340cc8191065617841a289c082c3058449a8a090556250454081f500ae187c009800d040e187410286ff278e0bf44d68a650322260c19585e1061e1c944e083bf0786156c13c899513320b5480881af00522464984885b02c6094426c8955202a0ab458f865519352656103832b061e0efc2f089c114fe06bc48c49358556015c30f8013001a187449a874303220cac2f0872504f2265410290110a1640524d1c9cb0d6e271a4cac0570026187c3a1800d040e0644195861d0bc21c7418783bf033a1cec00993d6926b0aac02b8013001a081c1028a650332064419585e1061e0efc1e18273279224d44ca86b7139609744c64995938e09744c44975840a413a4a0c205204d24d64ba86b712e1249e35b86bb136d248e50d86bd13652386009800d19ee0642459c55b22f11f3e1ce834c89d3130433a42ab80ae0aac102902c84f3003430c840b0aaa09e2155c013001a0664274816100ae004c00682070dfe29940c8832b061e0e143e78a71068a272c4bd8287050a0aaa3e7c207040a402a274c05709d11dc603e93b28bcb0d7c631438d873a250c1a64279833a003430c92ed04f210320b0c161126a250449b85c300ae187c009800d040e004430e86190dfe29940cc819112520bdc1958551072e178438e872515421be42ad893d0d6e14dc54b88b511162154286838d20f24294143825d21f6249c3828676871b04ec265884b100e2dcc16b416180ae187c009800d0c3a17940b0838d0e491d0e009800d0331179602b861f0c3a13a438e45e1840e3342274c013001a0e36103838d14fa06621c6c013001a06420b0c013126e14cc4a0800d00221bfc3898aa1071a178449e86b7152e22cc45a884d11162a2c495819109be29340a1816109d224122f0c013001a015c9e4819085c31e0c1f240578c32493c17081a30026003402b87330ee1015e30c861f0dd2486c30c924f00ae067430f861d0e4a173c3c185e10cde0f8a2f0c19d0b9e0e6e3c192868617058c28040578c320b8430f86e90c3a015c39283752435015e30c861f0dd20c2c02b438b840e0814129405785c21c4c1028619249e1a940d1861f0dd21ad410386ff0736015c0fa8a810bc20e2c3b38399189222e445787db03d2030c5b782a10e8626541c082f30552179456189bd27c625422f2c97b27c625121c5c00d002208144e589f31346248c4af838b06b60e0418d85e50e0a19c44ba898d01f2034412e8f2e8bcb27cc0fa8207103e285c54187d303d2030c06882a11319178602b82e10c32493c0d1861f0dd2003400886ff0bca272c4f9892307020bcc56382c70582207c2dd8975131a03e406885e08bcb2a0430c861f0dd21ad40068207040a0e6462488b90fb607a406183af0e8616d442d825480af081430c924f05c21a940d1861f0dd21ad4009800d00221bfc550893712822414499892b071a170c1c0874505e622bc02b8925158e0b1c16082cd103e249c07c85bb1252230406685e184ba3d5a02bc2a90ece0e3402b93e28737003400986190c3e1ba4927819105c21c4c10286a50d6a004437f81c7073617842f285c3139e2a841c68745116e2fc43e788e102dd273e35a82070c321bfc1cc8c49035e22e44de87db158607a44bd80c316de0a82470c55703462a6a3e7c933001a081c00886191546165401f8061124a230407884a505722dbc150810f019a24a22f0c2e112821c4c2f044e98b3613a2309c1a30df90e6e1cd89410bc306bc4e5439b8bc217941cd89b9035e24ba2f2c937035e27021cdc013001a004429a839b154224cc1c683eb192e1d121cdc535189206bc45a89bd10aa0fac28742e18c32493c30f86e90d6a0674009800d0c3a1bfc38e871b073606442ab86130cde0b84a0c87cf0bc2179447089d7140e24fc4f8853507d6325c62445e5920a24642f08a911222312429a8c968bc317842f248e185c21864006819d0c3a187c38d924f00261ba438e839b0322155c309866f0d6a1bfc2d087cf13b217962f285c30b8e23844e749d98c32493c30e861f0e3a1c6c374839b001a004c0c885570c26067433787cf0b4207dc17087670d6a1bfc4ec8c4911664a4436949d9926e24cc344892e8f9f068c30f834d06de1bf41ef86b085c31864006819d0c3a187c38d924f00261ba40d1871d073606442ab86130cde1ad45048941143a27cc2e281f50ed20d341e5835906de0dcc4d189230b421a244ec8a4912be0c6c17083df13fd1a2629a83eb09424d4c40c46138c32187c374861d0e3a0e6c30987cf0c9a187430c924f0c3e1c7438d86e907360674103829f0d1233842dd85cf0f060f8a344c6190c3e1ba430e871d07361f3c3268207053e493c0d1871b001a004c0c88557040a0d7c37e82530d122b2c55185bb096212d403545bb8b76370c32a8653142d23864f4893313e614d457747cf8c32493c30e861f0e3a1ba41cd871b001a004c0c88557040e00443e7834d0796336c34684b3098203c45b747cf8c32))) (q (ReplayFast.packedGroup 6 0x15c1d685fb26da0aac326853d032e157e1e483d1040a09cc4b74463835e015c1d685fb26da0aac05583c907a2081437f846304e62312231c8db0792193424e819d08c61cec46f446386d62db443b92910e510aae26082aa8157015c006801101560fe625992b7070f03cc94a435b840a235c46988cf03bf0fac81a40ab835e068c00680130156236c46e863f11860ca419a81948157157c3878057015606bc00985fb00ae4db41d6800d03be0c9c198819483bf193410283c907a209cc31a81fb0026187c26e81a319b20c4430c800d25da015c0ef83f90a6e118c32a89b1138a25bc4ce86bb06b60e1c15a93108cab18d418881a307f214dc32a86bb0dda158c44746558bf6004c4a4833502b10fe666c89b31426271c1fc899e88c7081431f89b1138a267416986bb2059077e194832b069e077c4ac88ff00921a120efc32b065208141e483d104e6068c15e81df0c7e267c4e3835b0ca9077e1a781a307a21274103861d0c32256c4ab88e70a6e16e423181df02f212bc06192ba88c707ec0d18cd90c9a127430e861908c51956194832b069e07ec30e81a319b20c44326849d0c3219544ad895711ce14dc2dc868508c7118c025867912a225348a684b7018611b44a74685840a387232ac207040a18fc48085390092300c55e88791c2118d60d18cd9140a280c4e0865513320fe44d683290c690fe615e81fb0ac60fe232ac1a3140a0cbc31ac63f12a9157e0d781a30bf6015c1d6861f00261ab4193833102b10aae30e8619096a0aac0708678863f081446f89e5063e25ca0d7c057035e4a5218fc097206a3c4c2858f068557081c30e8619096a246433c41af8c121bec1038057075a0c3c2fd936d0c9a0814061847b063e094c179835906ae4adc07082ab19b2157c0d786351425158e43d8196835f158c0d785998c7e27b22b1c63f11b506be0d784b70ac3190c31f89d2835f004430e843f035e18fc4f041af83f6170429b85fb093a067437f846d0ac21c3c2c184c50ac61aec4d881af1369158e29b85630b3a18fc50a45618c7e282a2afccd9093a1bfc4ad895112b2230c29b85c103f6291425b894f035e2574236870f12ad11b6236859118490d5e23d800d0022187430c80f3098219e218fc47b001a0044149811d01e50a76006820700220814160825115a60a72185c2c1053d06be2ce876d248905860b08929019a23020b0c0d10196231a091c1a3040e08141674121801a187430c875105e61a140918679096201aa082c00d002203bc25a80f880af24d430c800d0caa4bb4304849d02c2015c0ce861f0026081c30e86ff033206441d3832b061e1d2c365812109ba0d5c39181af1a121da4356855f127228344cd81f50b8a14dc5b9831f112204143c9891b0b320c2c4fb455f8c1212742c9855f103214dc2998560903307d42c985b90ed2067442e8a89111615845b989970a02058c0d8890c8ac306744fd850102c606c448f455f927a24ac29b836711122dca1abc3a70e2215842b3856100221874975849d001a238407c855f098212f438280bd06ae24e44f589d111b2277c4b683eb0196025c74343578022003407c8357103224f4498892f126623043b5859103f61a2240cc90510561dac496455f86ae004430e92eb093a206425f855f0a6e283449e892d8376271a2afccd90abe24b43188a0a925b004400680f9105624c4499893b118224a42118653019a3dda40cccd90022003407c8357120a157c40c882b126224bc499893b1252164421186531b221a222afc011001a03e4506893d1312157c4f745618c3a0044975849d095e12dc25c88e10ac2241629b853513a9158666c8011001a03e41ab8905141a24f42b089ee920b004400680f906ae206449b882b94f615862af81bb12f5157e0fa839501a2205c2b0855f1ee520664e8863d141506be30485fb093a187c30e8723141e2864684876b0a6e1ab40d784b7097220620d7c93f03ea06744f28591151227f42808cab11c227c4415898a8243195409081ae903328644eb863d14290d5e2e285c1126506be2fd819d0b060596008861d0681048602b87190e1e004c0068199040e0e9c0c8832b061e1b2c49a865502c213145c881af125a0484482892103ea171448f876b0c1217ec24e800d040e08142868851110e2dcc40c890d0b3a4c0c0b28a3112260d5c25d917a824300340098191033a00440b181ff03b2048422a8606925b067400885370a6a247c4ea8163097e12dc30381d8835f127449681af03ee127449e893f0ed614dc2d085630b8224cc25984b1126f24ec31e892e925b07dc49689c7139217143b585370b42158a49ac0570026003410386b5033229d40c8491985860a72470c00d040e004414f82a1058603c2452c00d040e08149b446558e86004c0068c1d00ae0e9c0ce8013001a081c18781910e9a0d9667b82f482c3015c0ce8013001a081c0cc8191074e0cac187874d02c2238417a416180ae004c0068199040e0e9c0c8832b061e1d2c0b083a7040e0c3c36583648bc3081c102823d1e590d96103820504aa0aac68a82d589720f8a155c955140a18fc501416180ae081c009800d03320e9c0c8832b061e1d2c155898302c20d942f0865505aa3d0a32ac207050a0a2483b45e18bc24f1a1b2c00d002219520b0c057002600340cc83a7040e0644195830f10b6) (q (ReplayFast.packedGroup 6 0xdfc07982f3024a12c4163816f00d606aa1b4c61d00224bac1ae831f095e24544de81b513d50d764848963036a25b218fc0110172074477e835d054f29644e1425d80ae0eb42fd80130022044408e8159252a187c1028619009a1b9435281a30e960034304820708b603cc14f82c1024a05bc0d581f7883601aa0e8c1d101260c7a0e8c8bf012e244a08ec057252a013402b811d022104960d186091535047630c861f0dca068c1d6838105e617ec00993e702b216d40b1811d10ca0f9a08ec11d0022115405e41118c32187c02686e503461d2c02b83ad0bf6004c30e8111252a056409281d128321c8a0e8c5fb033a004c008861d03a212ec25a8117087e29540ec41d18bf60674009800d040e00440e880bd03ba07641e58163053e49a423a80f283a317ec0ce8013001a081c00884af01e60a7c1e581dd24da113452a412580ae4a54026874b075a17ec0ce861f001a004430e85f506fa0bcc16493af24da03cc23a872310ca296c52041118c32187c02686e5034606bc3a586b500ae004c00882050dfe0494088825d04ea023c05d84bf096a242c0fb81d1140e28544f289f113ae1db42cf82a684bb1bfc02b804d0e9606bc30c861f0dca0494088856704b90c7e15588d084bb1bfc02b804d0e9606bc30c861f0dca04940888011017e0034976861d040a10fc12e84bf0d0a0c7c45f8909122a248481a809706d63bf42308564863f1874008843f0d0a0aac05f82b5840a3aea155ca47013a231212ec6ff00ae186430f804d0dca1d2c0d7812502220f8a0e8c5a106da1cb4455872b075a18242fd81d102864a540ac811b0355044611d81a30c3200349768609093a12bc25b84bb00d6097415d835b058a077c3b485a10da622a4455929117e21cac1558093101e04440a181ab06710aae4b5831f12d109761d6800d002217d41c341258022097438c86190c3e013437281af0e96015c1d6800d25da1bfc09284af096e12ec1558386854f170434441df83be27c2092c0130c3e13740d18619001a4bb424e8011040a0dc405f8125054e23444f089dd13ca244c4ef876d148e16e481a8f070a0a2a92153c1a3002202fc092861d25d6004c30f84dd0c32003497683f909860a9c06180ed06d2242449082b5012e0dac2544369948e0da44b78973057a0db42544369840e0ad41b48f0f1daa3b2425482871315130e0d18011017e049430e92eb0986157c4a8890712ae108c5238efc8abf004c0068a4b00ca0652092c3ad0c32003497685fb097e12d423180ab1926017c09243f9917e2364462809d1dfa0d762b68f0684bb186430f804d0dca1d2c02b83ad001a4bb40ce82070022187437f872304ba12fc25884b7184202ec342835d11860c2c2af435d840a09d41fc8909122a40d404b835c87f3081413a8a470b260fe44f845938caa164a342c205002202ec13a88d113b6244c52383f9a06a0d7677e845f1e1d097602b8011040a1bfc1fc84af096a02ec13a9295018603b41ae88d11376244c4bf8a33148e097476a435d840a004405d82750abe1a14484835d1242025c2b24685840a09d4523859314b227222c9c20504ea291c1b6856514b2258a2b2c2b50951157e1028275118e233445f88c504ba213a1fcc6190c3e013437281a3035e1ad402b83ad0bf60fe425d8463192614ec4ac8955129e25444a689070eda17042cf81f70d1114ee1038205059a017c12844638c320034976811d0236494c05543f98c3200349768057075a01343a582ab00220e1a18fc9650b82206a162c205152240d2155c207053e0b0405541df840a281c0ef89d6835f01343a58057075a003400884b3098202541c341978c3e186458340ab840a25544a881df1299025610382c5053d013602b83ad001a17ec008936d05560fe402b8655035e068c02683c907a2081404a827312e102560d781a3009a284c2318057075a17ec9b682ab0c9a02544f184b713aa18d43208a44812b025c2b2404d88c607ec0d781a319b2015c1d685fb26da0aac1e483d1093a06740098011040a065c43f887b0f6201342228593018611ec29d80950a6e318c3878273017a07742cf8684812b06bc231819710fe1ec40268593018614ec2fd805726da11ec222887b034633641d682ab01560f241e88619001a4bb4304849d0022025418f808f017a1ef4133855e863f11140fd819d040a09c439d831f0b3a1a1642f85c112d227b404b87bc8a770f241e8820514061ef4047809704e225aa04ac19d040a14dc2a1853b140623ec4fa87bd0a02023c04a809702c609c44844593a52a015a026c19708c606bc02b83ad0bf64db415583c907a208142c9804d04e6259a32ac0c32529013643f87b110ea20f4326849d0c3a186425784b70cf24534061804d0c6a19544aa4635801a081c1028634809b0f241e8820505720434087808f009a09c44b2459390ee4a4443f87b108c6015c1d685fb26da0aac05581af0792186424e819d040e187410286ff056a164c25784b70cf24534061810d021e023c049803f04aa0774483804d122119564a880dd1299164e133819d002202f439d89e506d61b4c39689130b262b6c4ef419780ae0eb42fd936d055606bc1e483d1040a065c32a827312de259c25b863d12c91956326849d16da0034103820513c212dc4e9864312b218d619a853d80d209520cbc463035e) (ReplayFast.packedGroup 6 0x131c2c780b38a1a139c4268852812705ec0ce82f509ee1562027c0570bea186430f8197035201340ce82f50a0a004c0ac86e502f64a5435a85a1009e240404988f3114a292c32188e68127240416e80c3033a187c009854d11f21abc545888f08c62fc40598ca3153a23ac47f865311ee038c45e8a2d0f7a00fc0478a431b0e024a059c54d05ba187c3578207040a239c20e8e21047a4022027c0570c32187c0cb81a9009a067417a850500260564372817b009e156420e8197009a06740d482f500ae141435a92950186004c0ac86190c3e1b940bd804f0ab2051416e86af002218741028e210caa0c2c0a5926d03b216d41b984c301661c8c0718cde8cab0c742988207040a067c3e088910caa2a2c48e89528cab081c102891d12b505161038205153a095418e8531033a081c102803f00c6068412987bb0f7e1f041e582c723ea2fc4448926d0616051454589f9145a23520a2c9fb123e23744b8859b101d013e30c861f033a0bd4282801302b21b940bd92950a62153402788a51495013e35a819d001a081c102806d009e27544a68655123a0ce40a2891124da20341f1404f85ba187c10382050d0a013c48e8e210caa051435685b5123d1a164ad89550caa012c46180e312a20fac2e0850f10a2221c5b94655863a06843e088911039168602b85f50c32187c0cb81a9009a067417a850500260564372817b040e081432a85a10a9a1a144cf89930c8622945284685809a06a41028403020116862d089968cab015c2fa86190c3e065c0d4804d033a0bd4282801302b21b940bd8207040a137c2ac8655083a095232ac1970026015c0d4804d033a0bd428285f502b2168430c861f0dca05ec4768559128e10740d4819d0c3e081c30e8205123a0f9c638890d24da07642da837308a24af20acc3ad0aae1b2c0ac45f580ae065c0d4804d033a0bd428286192512493a282c013001a0fe428245a18c3e081408082ed0e661aaa049c8e311d2024c45e459f83f607e445e4599801a004416482bf01e5164e00680110c3a18641498cb08acf2bac345456585160a249e3455f8b1e2a2229ec30b18e223b2282c1950f5e49521fcc207279d06a602b861f0c3a174c2ef83f90e360e7c5d24197832e0f240268057033a34b41fc81a905e90d8637a833911860d8447344c391f2254c02488d488c7081482e4197832e0c9c1e481a3009a015c30f8d2d114e1abc20183f98c3e18742e985df0e490c2e527891711f1065e1e483c100ae187c30e81970782015c0098158832f174c2ef8d208157187c30e871d073e0fe2026c5e708c6013402b8197058a130c18584b50b7612fc0d18619001a4bb4304861f040e081437d86fd0dd21ccc1d2817b05e6229416682bb0155118e0268057032e0b14261830b096a16ec25f81a30c3e081c30e82050e3a1c6c56c846302360aee15d823d200d130e02b804d032e0b140d186090c3e186437d86e9074a130c282856707f114162618057009a18240cb81a30dfa186430f86fb0dd20e9454d8733009a17ec02b819d0c3e004c008861d03e234b43928b9724d1130e02b804d0c12065c0d186190c3e1bec37483a5058a12bc25b83f915360f921fcc61f001a081c008861d0e3a1c6c56c8d2d01e60f2c14f4387840a48aa0e8c2051d7904960e8812512cd0dae1028fa286d3081c1b542c58c32187455c8674832f013430c85fb00ae18740cb86770cea11ec6ac4197809a015c30c861f0dbe065c1a782c5040e004430e8369157216ec1d4829f07960f441c384b7087e106c1fc444d8b3227ba1fcc04d0c1217ec0ce861f0c3a06ac514834d24510e1e02b804d0c32187c36f8197069e0b141b48ab90b7606bc1c38a450ac2286c3278a12870f27344f7863d13d90dae07682a086d3081482f434f840e0e946a142c5858a248c50241978bd2065a185c2070752313a0cbc6190c3e013436f8057002600340cb82ab03290b164938a090d7226b2155c3a5150906be10383a90615065e02686ff069e04742588197035e257c461895912aa25442e186b70c9e1d042b188b6835f01341a7811d0962065c30c861f0dbe08140d78a171406236c47f86b703bf012471141af809a0d3c08e84b10c7e065e30e86190cea286c50988dd1202256c4f780490c9e0aea08eca4502231584509864113a9013630c800d25da015c0ce820700220eb4026874b035e0444365811d252a05ec0cb82ab069e077c22d85e901e60a7c2fa83cb03ba02f425b844d148a081419c82bb058a117c70b42c5840a386215dc2051c3d0aae103820519464d9c00682070022081407984b10a79077e2f482ab01da077a155c00d00222ae407941df93de27b431f8950823b04741028275023a17a408881af009a1d2c02b83ad0c320034976849d040e004410286ff0556111425784b708960f94162835b02f601a412a80ab05760ce494a80c301e6043c14f87ab07964a441b486d303bd0da655e805703c2067430f8013040e0814387873b09ba13fc48e8133039237346ea8a611ba50aae3a583e309620aaa0bcc04902f10aae30e8011087e1a1412ec2b5024b07441558908823b17a4026874b00ae0eb40068011017202ec2fa84af23124a52088c5e900ae0eb42fd8013002204443878711023a056494a861f09ba081430c804d0dca1a940d1874b0c12003412e83690bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253c4a380c902cf0d9c254414b809a151c0a54165809a187c30e85cd153d052e026819d0c3e187425b83d9153e0bd20a2c1611266234c0648980824b00340fb410182c215944c04093840e081415d4057840e2462027c04d0bb2013c30485470711013e027804d0bb206742f482f4809f01340be8101009e015c1bc819d02ce49b202bc09307c9013e0808125012601342ec861f002618742da816b02da093c02783ad01ee1c92027c12502020e040ce873b009a17640928013020216d40b6824f012607c4027854502d600340348057040e081427986a30a5e1ad412a80130b6a05b40a1800d00d20cec0a28339157a052c47788f105a623b20a5c5b50286218c4ea854102950516473814512b50496080809302ca04920b5c19d073e0dcc9374165809a17640ce854505ea187c30e816501ee1c6c39183ad06e50596026819d0c3e18740ec926f0e461e041f14125801a01a40ce861f0026081c102816d0d6249b41e583c904a20d82080c093009a176430f8011024a02ec05c8101036a0594358816b0596335a0b5c197002605a40d44165809a06742a2845505e904060088125017202ec049819d0026081408087270d4a28e45e9819f146105162a18144820301342ec819d0c3e004c30e8205145e1c74391929502ca0bd4306854902d61aac0804165840a12bc2cc8bc8824b024c02685d9033a187c009861d040a0594517812502022b842a282f5036a1c8c07bc28101ed06d60ce816518fe04960b28093024a1aa41f24125809a17640b28a2f0126187c008861d0e3a1c8c1d69295024a06d4355860d01ee074625984b9087d06d60ce854901660bd43328356824b0494364932682cb004c0b48165032e0daa0d4c1a90346469a0b2c1b5012601342a281650c2604920b2c04d0bb206742a282f5036a024c30f861d024a068c3518bc10d921c6c0b280f6836b024c02685d9033a06d42a282d505e906d60cb801302d20daa0d4c00d00d2081c1028a4b123a2912092c207001a01a410282550239024e1768093048201342ec819d0a8e0bd40e881a90c3a00441aa84b7087e187c0068205024a34b43918725252a03cc91a873b06ba1abc277831e824b17640ce854705ea12dc30f812506ea1ab44534125840a09d4092825d054e244c0da89ba85db024c120804d02fa067430f861d05da07746b98c5485db06740098d86812709040e881a9009a05f430e8011033a0d542ec854705ea12dc21f861f0026024c38786ad05da03dc6c342ed833a004c0b483e70157133c92f4093848207440d4804d0bb206742a382f5097a0d5402b861f0c3a1864370867501561c4c04983c307961cdc35784cf082a2a4a120c011009a17640ce854705ea12dc05e80bb06fa0d54102824083a300440ce804d06aa17642a382f5096e08140e880bb017a0df4120c38705de09ca0e8c1a3009a1874008819d06aa17642a382f5096e10fc30f81d10796090469687250b06149437d4241834601342a38a3a83a3068c02685471476024e1028275009a17640ce854705ea12dc25e83550c3a186433a8093015616ec0e88125070207720d4c04d033a17642a382f5096e081417681a902021a9c1f341a9802201342ec819d0a8e0bd425b8355097a187418580bd02fa10fc30c81a904821d4433a430b840a0c2a176c04d0bb206742a382f5096e0d54008820505da02f4185c38717920bbe2cc81f085db01340be861d002206741aa85d90a8e0bd425b843f097a187c1028619035219d41d6824102020bb435580f71a1233aa176c205009a17640ce854705ea12dc30e801106aa10fc0be8619097a06a433a83ad0482040435483e6848301340ce861f00261874570837301ee33ac63f8722835301340be861d002206741aa85d90a8e0bd425b843f0c3e004c0068205035203cc0f5809304822bac570837301ee338a0d4c04d02fa06741aa85d9002608140f89295077e0f0405582ef03ba0bb40cfc6a902d5065e185853d121902ce36487628127081c1d4829e80af062c026404f801a186423c8408809b067402681a905ea4a24027804d033a06a417a819700ae1dd41fc809324aa2a52049c04d033a06a417a8013001a1eba027c04d033a06a417a861f0026013c27584d8809f015c0cb81a9009a067417a85050a62187c00986190bea0eb494a81590dca05ec02780930166153427c819f063a118c4ea431d840e081445282550d0e1584522419f80ae17d41d686190c3e065c0d4804d033a0bd4282801302b21b940bd804f06e6024c05984f90a9a050c94a86b50a62081c30e82050e46160c210831d064a067c3e088a504aa2244190894d16e615842b389928643081431e864312b21a2c5b98aeb128d0c760a180c3140a275418e819f0f721efc41e8bf106420da4071898911ba12ac0258a8c864327544f78a3709421704235431d840e081418e8321133e256c575825286e7004c1a6837306de05a2231c013040a052c9de81688297050c0ce838102ce0bcc0ee899f0552045404789af11b902ce0a180570c32187c0cb81a9009a067417a850500260564372817b0d6a14c41028aed0d561c3c0a28a0d13f6163c50285b9098e02ca0a2c32518ba2072049c14300ae186430f8197035201340ce82f50a0a004c0ac86e502f61ad4298820511f6024c2a68aed11f21aac38788fd0b72) (ReplayFast.packedGroup 6 0x19243d6423180fa08c2190c03d144d0c7e09e86c4863b00d457241a9873206a2185c5cb18910bbe01a8b2485db00ec59942d58d322b3a169c07d18810b3e2a786f8857700b442d41fd806207f2140c08504c1090601a8be883ef123465341d18c4e4fe20dac5df26d9065e31492c682cf04ec56e4165826e36520b0c6e50bae1b820a5c08516b1051625f806326ed049e2f6801500d2022409341218016003c07c80f10242504469f41218016003c5d68d408223002c007829901f1040601092568167173c9f8404f87520e8c0c7404d809a496c0274061810204dc1a2876522c1013e03080b30bc601840a581210186013c026819d0c3a186417a8161020207446d881448203081c0cb40b380c2052c026819d09720bd42eb8c5880c3052c09080c3022202cc027804d033a081c30e861902020bd42eb81b5054225144c381450b7619044be863f0126262403081a317821b446344101801a18640a585fb02020134453881f02ca12dc6418c65256905960a585fb0202207c30c88a7009a00341204121809a0674090804f009a0034008816702ca04042eb816103ee03e41ce88e083ef081c10282a10b763cea080c1110166013c0ce800d040e004417a81f7096e12ec03580f102020a844a241f7801a00440fb8bad07c509ce327809283ef1874008843f001a081c30c82a113021c8415d4165833a17bc0b385fb02c20594682868a82cf01340ce816704e612e417a85d703ee0582139c167114e01340ce800d0c3a18640da881f05ea12dc120c40918de14ba0b3c04f009a067400680110c3a1864140810d048206d40b383e284bb068c5e042418022013c006828101f20a6c0ce810d09820bd40b081650699065e1ce8b1a822301340ce861d0c3209f40a5811103a217bc33c41118022013c13e800d029603e4088827d009e01340ce861d0c32065c0e882f504e6187430c8679098205120e8c5d50bae19fa059c04f009a00340088241016609f40e885d501f204440cbc565040e08140cb41d1833a0bd40268273009e02cc13e819d05ea0414120804d04ba059c0e842cb850e3e2212ec241009e097405942b5879649b212ec27d033a0bd4082825d07c509d6068811084bb12ec0e8c145022102ce059804f009a0674008861d04ba09d4308857d05ea0ad40e88986856b067417a80110c3a18444b082cb130219bc25a897f118e02f404b82b48597067417a8929001a081c008861d040a116c21f84b70976231c0a28255007e01a451681830f5225e43e98abe84eb013c12e892901662584120804d0dfe09d42fd85b70baa175c4c0898d07324e244c385bb09461d1c45b887b16d909d612e8241009e0674006861905ea041413a84bf096a260420482bb85020aec889846522050aee234846122450a9e82a904108be40d2140c2051e7109d6082800d040a186413a9201096e26040a284091e763cd422f8f3284eb081c10283e30836095212ec241040e0814160825d053d0906027804d033a003410380110c3a081430c82750482175417a8251096619dc160914d04a509e609b834502ad090613a804f0c3a1864933861d0c3219d433f819d001a081c008820504a2090213ac04f009a0674009800d0bae1d443a58a7305ea09d493e916f053909d60ce804d0bae0bd4103861d040a186413a8679097a130431a82ce84eb067402685d705ea09ce1aa8c3e84bb0f04129425188f613a408641f7809a187430c85d503ed093e19482528483453416741f782ca1f3c33f41b58baa175c33a416582ca0dd40b040f7833a0f3a055c0ab01ee18320d4c5cb03d1067e1038205058209441e0829e832f4064142900682d70bd41aa927a8223081c10281111e75059e2a384bf05e90586026861f0c3a17349e14125876e0472059c04d033a187c30e8a41016602d405881250a8e12fc17a85cd0bae0dc43924125948202cc05a83e28167013492d80b282233cbc064c2871e5902ce059837f040a0324163827281930e1c08880b30192052c520837f009e0404006806b00ce0584026819d0c3e187409282f50b9a4ebc3924161809a067400885d705ea12dc05d81a524d9052e026819d02430d542ea8c3f05e9044606480b30e0a013c026819d0c3e004c00682070022187430c8387021a10e433c8677158a0d5438784771606136c5a48110821b03c424789e6819302cc1bf87051482023c10288c31592256425682bd009e249437f8945019204343d488af02421c44387894b0376255a090cdc5039a257a059ca41033a0044102816505ea02cc25c8bcb01760df41394101840e004400680f10542081404981010bc2378a059c19d02ca0bd4027804d0c3e003410380110c3a18641c38121029612bc07884390cf2058405993af0e3905861038205023a0b1c31a8252824329040b28387033a0bd424e808f009e013400882050dfe02ec1be827305520f4416382bf0242059c059827902c1059e30f861d28321c720b0c16b02c2065c0cf81670c7e278a0cfccd91276284c46d899d142a07d41ca8323021a0d9c617416782ce18fc4cf41678c7e23740b38a18832f25dc4c588c702ce25fa0b0c161033a04741aa844c8243013c0068011040a29040b280bb06fa09cc15f82c707a20e1c0ce82f50026081c30e86190cee2b14090830f031e06ac0b183e682d72494461894512ba)) (q (ReplayFast.packedGroup 6 0x230c86785712165230e0268181050a3ddc3818f92918301340ce88bf8ba6161a027c013001a081c30e86190542013c53c48a9915621a430e8619115219fc44748ab809a004c006929503221b6c0c748a99282013445593c7069242e47ae89a9115122f64348941009a004c006861d0c3207840c8818f11221b6c453867f114a223c455834903774f1c02689a903762612455c345128122a62328980911f25041a2888e914f081c30e86190542250c8a686710ce922960268181137a187430c897b0cfe28d40688f771f261c0c7ab4891809a06745b0488f928201341a490ce89cb2ce402684e490df013429089410302081c83f93c7068a270a434c04d033a004c00680110c3a110c437858510d2174c0c8486f8c3a0044221843f0af21c1430e8011088615e443748898f621362443c61f0026004430e8adf09b921fe026819d0b9e161a43dc19d07ca0f9c2a38a5e90f315c44e1487783da043243ac41d087921be30f8013001a0ecc289815f82be0642431c0290822473408043db8bb60f6a42fc28902ad21760138bf6813302640e1485b8dbe489437442bf857e347414f46c5807605042918b9d080e1b1430b84150ba62f6426c48538a46050401d82008ffb06ac19587fc8eff12243bf484f997a0f8a426c4f5237920f62968198905712f417a481f8112181a273c647087611cc273481d86920b6221ec4750879206e1f183e71b5e20662a6841e901f157c8b147418e820a2c144906a8e833d1c1438f508deb1d0437a480d8c9a2032248c0ef0bba1242406c9ab05162d323fec1411b551fd62fb85f90a011fae30b861b0cf11f3e8448f808e8313ac20b83e08deb1f3c152874108fa1bd23e7c5110c2a186c1f384eb09da0f8c20a87b105ea137423e800b08191eae3d592a4840308040cc45a589ae13c409f85a50b9e49a23e0c141006607fa37dc5ab12050cce30b87930df60f2419992928f27185c5db87930d551efe17a85490a9e2d4a3ddc0e11ab11ee601884068f6313ac18c47ad86c61eae30a8b168bd717ac39c837b04211da63b492a121351da63b4834b21b51e4e1bd87388f0328ac1bb827689af13c409f84d68eeb13bc34984d48edf084491f92e68ed30d241a290ac8a3715145ec45118a36144438287690a3614443828bdd07cd1d0615283190875100604481e50e82005420092ac8ed310541f14765858e2eea3a0c451011218740ce843f06aa4ab239dc1e500b51cde143915716311cb634993290b623192395c45507c51ca61e082a28e4f13b45f347199902334c63346d58c924a9459586d48e272ebc0b7471188360bd2383c70509da31cc38383e28e1f326463285ff18dd1c162278bf48dfb17342ea843a8df3022c5cb46f5944a0bd2379d2a50b4a0d8a36ac03b09020bb42258517080d1b4e20a841700760bd421b852903da04840c845178a2e0bd21afc69905ea0d7c84246c58f9a148c30b928488130d2c09c84088d6f106412b45738fca040223fc1390102055a204c56f1639101600d80171bf10f6e36a926a86472d3c58081b1186d0c662bc83da82e711fc312864702e60a9418c800925b210fc2bc8573079a0bd4288840486330c6423f862508124eb435b83e682e711fc312832302e64b640048409275a1ade31283cd0bae32120b9c3230b4a05cc31285850d5f1744642432388fe191c21d8173087e00249d685cd27d905ce01d847f0c4a1024323832302e610ec25b92670e9e0f320b9c47f0c4a10249d685470c8e15f40b946a595d24a142948a5e8d4738d408090688d130a140804687801e0bcc5c784d28d0b090c12282f28cdf090c12284d30cb70ba417941a1864a068232ac6910e661ab2321c3e50b520f8a160c2c1229518d61638ab28c270834107826705ba2d0a307c08b031a06dc24385a50ace07b42c2460d9696153417a40d980fe1e1a036c1a5005a06e403682cd01b2094c2fac3c103e1178e17e85e285df0d140b242c38c022b8206dc00900da019c06d82c314dd092612482ee8bdf009c2348b8d078d010e17e8347008517a609d85e08bc70d143b845e18a162d122ddd3d700ba140c30745b9809a1dba2d0c1e1170916661b7921a8b1f152c66445838a6a312a2b3c03301f1017e02f80a8816b02d464a443580fa0a148c38778818f02e405d8267018d0ffe232828914d90796005800f08a246f495683ff0fd61e340f292ab082a120423e933f05e90ffe00583ff0c2a10d447a4561804600a4708455f801e46f495687df0ab32d2c2a6843d890a0bd217fc00b0986003c20482ff079a0bd492e843c8a7b19249324515882e14442054505847a4fea27cc0191c2113ce00c8e1e89d311440c644e789060bd20edc1db2385130e20b851489530cd495f44a38782096a250c073003614fa23bc55b036d11ae972924c88c7467c14582f70cb511760f080ee889b0214903417190ca05c221cc23d22c90f6e2b982f487b317740af43cf80764f640cc43cb8b4a28f42c343b9861a0f6a1dbc03d0c5a0e7e7d78419073a1174204439d95721c821c3c3970ff90e0601986f286ff00e458242b7810a0ada1bec1f907710dd6299855e86e704dc43743718c5a4c521b5c089165d0d9e0408cac8637189c5af42b386360aca069c01701a50d8604087f484431204110435d82722d0219dc13916150ce6041932e8647) (q (ReplayFast.packedGroup 6 0x12ac025810f0f520df445788510e8a1434262855d0b0a270a08dc2f708b601340c080931382013c0618941033a187c009800d0022186455085c50236468c4e5839903521f5c3ed88551172058c35a928b23f206442ab843d086e21fc3f4886f1386139402c82870c6e00a48cd8535027614320b1c013001a081c60f411b809a060404989c1002600440068aa10b8a013c061861f070a0f0c1d383a303d2272c4bd81050fb622e408d819104ea13744e18cf7009e01340ce843d086e21bc2728059024a0a1c2858cd50ae2446a08dc9cb1382171435a91f90ca231844e240b3801a004407c83a311c1024e0268181016625ec04985fb0baa17642eb89bd11c2272c1e1811b0c9e1a2c4e2411b809a0604059897b012617542ec88e1074626941e085d71396004c008800d15420e642e685f90c3a067430885b7009e030c16788b90fb606a2049c04d030202cc4bd804f033a1cd44e580f705ea058c4de81af0982046c4e2819f0c9e024c4a541af809a06040b189bd016625ec39a89cb009e0674006801101e207ac0d7817d012a0fc44a582731389058e0ce80f705ea01340c080b312f61cd44e5804f0186004c0068011096a12cc2578369119a271455080970f7a1ea43e981a8812f26ec1038205012e0afc4b140b38166013c006827d0022062c07c80cb0a8a06741aa83e4816709f4027804d030202cc478854b02fa032e0ce800d002203e408285d505e902ce0268181134a09f40278941033a004c00682050336063c29581eb269603dc17a80b30196161c17e89c3024a149484c4125809a047453882870ae2452208ed0b7050e44b207bc54510f5032e0268181139609f4027819d040e02cc2c389c3210628d432889bd09662712059c00d0022187437c8475097603ca034c19d0c3e186419f82e10dc9013e059804f002600340b1804f033a01a41aa80cb01ee12cc14e852504ba0472034c04f0baa0034059801300d2063c0f883c307820e2a034c04f033a0d5406580b3001a03dc30484b509660a740348525024a0ca492983c3150904966c6811c81ef03dc02740cb8166013c0ce8013001a032c092816387b20642092c5d50a2e124a065cab9009d02ce02780cb01662ae40dd40b3809a013c0ce80cb0c3e004c09283b305ea12c444380b307c50496065819d053a0d92065c941024a0d14027804d0302067410380110c3a17542e785dd019627044e1858d121e06c42418441054225ec1ad84c7137e058c22881d886b7081c40687ce836301340c08941068a013c2e789c30196176c2ea81370c3e186443781b10e0615bc7b985e30ee22cec88f41b1809e032c4378013009a06044a08345001a17742e789c30baa04dc0cc82f70ee23df42b69240824b013c0d8887f024906ee0ce800d0c320bd4249854b0aaa102a0d8c1b11282013c0ce829d04ea0d6c1a48365009a3d7402782070bba120c150888f0aca06ec494435b809e06c414e8275278e01340c0819d040e270c67b82f509060a844bd835b0ade26a4867435b840e203485e42758b9e09d214ec04d033a004430e85fb0b0a4baa0d8c04f033a187c00983b301961a0a092c941009a06041029321203e21e480940cb8c3e004c6dd404f809e015e0268a5c809f013c0268181002218744de8125087e110c02b897b03620a740658274853b01340c0804f137a0494008861d087e110c02b897b036227040068619081a004c2bc85d10ba6272c33f8a35154203447b78f810a162b0a13ac04d033a187c009858507660bd2065c00d0c321034008861d087e081425d84b701960d6a0d8c2050b1e12ec46680cb819a3ce202bc61d00220494221843f009a06044de804f040e186415080570cea06c425c858e80af004c008804d030200344508aa1040a0eac02b88cd01963ce20d8c0130022003430e81250886228413a4125809a0674009800d10d204942c388910ba206c413ac8a7033106c6092819d009a161c2e88013002206040068869154226f430e861912f619fc13a4125802600440268181001a21a455089bd009e0674102861913860ebc2a581b10bae1b6c17a829d12f603442e4875b0ec21b241e083c30bce108c4dd84b9096e04922f3c2070e823dda2e4c19d0a960bd430e86190bce19e214ec5d7009a081c150914d0cca2adc1d589c50d920a7445589c68363013c0268181138626f40098011001a21a455085c9040e187430c89cb114a0e64150914d114e193433a89a5059e22e43ed81b0859f01340c089c31282187c00982070e8e47e438086b505fa1ae44e4907f138e0b3c26d41b1a29a081c4a1804d030206740d480cb0362233448786e3156a14ec578926c875f004c008804d030200344348aa103320ebc45388a4875f22a4026818100260034027886903320cac10386cb138e20ac4a18671075e2714455c63f129520ae454804f009a06044de89c10026187c26e89c3001a1864206805907d626e42aa84e510de067430e897b050e230c33c8753105522a6027801310d200340cc832b002201340c08aa1040e299418783a7114921a602681811182270c027886909ca4a544e5861f0c3205f40bd89c10dd2269435e88a927564502454c7030ade447a434c61f002605f426e404f809a0604009800d040e004430e861910d222f4455804f0cfe22a44de8aa112f628d446089c32106) (ReplayFast.packedGroup 6 0x2a842e5933a812b012402681810d9602544e540b3812e0124025804d0302187c30c86eb0dbe02cc98b866312f60ac44e240b3809a06044de80490096186430f86eb0dbe1d4c4e08537012e1ad4326804f01860674009800d00220c1406589b9016602c40c88bad0aaa0bd2059c2a9040e08144bd82ad04a6252a058c04b009e01340c0866501c2271415e88cc812f0124025804d0302004c0068011040a025c4e586db0d9627044e380b102f6057418280b30cca271431f82c1129502ce19281f90ed614dc024804b0eaa1d4c35a864d009e030c0268181033a25ec1ab82f5016626f42c985c105e60d6406589b914d615342c2860f137e270c43784c709ca14341418b8110b1032e2e083eb01ba215c28740b383f21dac02486b50096013c0268181090e198c071887f138a23344e184ad0c7a0dd44dc854d137d02c602681810092025c4e586cb138e1b6c027804b0ea60674009800d01620644059835706c902ce025804f009a060400680110ce6199407889c50a7622aa058c013002201340c0800d1542012404b89cb0d96271c3b586db1382012c02780c312820c441958327065205744c8894b01620e544bd86650c7e2712058c5c503ea07a43eb87d30f22204c16f8814812f012435a804b0c9a013c061804d0302187c009800d0022186439e80950dbe062c55085cb012d0256025804f009a060402486b50c9a030c009800d00221b444e085c3012a07b4550809787324cea04ac73d0096013c026819d0c3e004c008861d0c32025426e84d90b0e153c21e843f063212e433a4095809e012c594804d0302270439e819d0b0a270c0db8059012a0bd423d82c5137a12f41f589b8812b012402681810a9e1bbc4df84c712e9024e39e804b009e067430e861904fa0d5c33f848f05ea0e6c025804f033a123c024861f0c3205ac36f40498096013c02681810c3e004c30e82050c32012432f80930cfe121c43f89c3012a26940c587e92131025602681810092197c4e5804b0c321874049867f009e121c43f89c30b7a25ec0ce8d5306ae0bd429883970cee19344a0809505fa0be410a91f9129622d4091888b0dda271a04ac04d0302012432f89cb0096186430e80930cfe013c243887f138616f44bd80e3119a0abc1ab8d530c9a030c0ce8013070e21bc35c87bf138d024e02681810092013c07689bd01c2233425280c3002600340088093069e0fe4155815d0346252c4e382b902f1024e02681810092013c07689bd0cbe272c025864d01860674009800d134a024c04a82f50f5e26e407b89c1189a366c06e4095809a0604024865f13960e4c02780ed137a038446684a503f6171c025861d0c3219d43b3864d0186004425e84b9137210fc4dd88c11386164423685830a8227040be88f0812701240f6804e809301340c080491396024c55b85d714c9024e02681810092272c0098011001a2a84025804f033a25ec07c80ef020a121c247866306a221fc935875f138a14c44e183c107860ac42df8069809a06044d2897b072a012c326804f01862504009800d002208140f487d70fb21e443fd828d05f208544a5853b04b628fc0ae4049802600440268181001a012c027819d0e7a01a402480f9020a123c17a8093138206442ab89a281270674025804f091e05aa024c013002201340c0800d1542013c061820700d2024c4d281a90fae1e443ed83990ece07d4025820507462994149830f150a060c1e481a3064e252c0ae89c71322150c0d082b3021201244b1890f119a02c41384093802600440268181001a2a841cc85cb0e7a012c326804f0186067430e86190d7a1ae40d489c1138e1f6c2a481a31172032c086825101ca0bd42e692d9059d01a60098011009a06040068aa10732172c025864d009e030c99d404b809e004c0068093009601a4059819880d301340c08069012e1d6c4e58093138202544d186bd03460fe44d2409580d2013404b875b009606044de804f040a07ac82f89cb146a193c04a89c4812f013c0f680930096025c3a140698096024c027861f001a004430c8069012e1ba42ef875711c203e204bc04f03da02ca034c6b5009a060402589bd0126013c30f8013001a0044102861900d2272c37486df01660e940bd815d012e1eec6518095119a252c03389c50092193c70f4097809a0604027804b00d2272c04989c1137a1704061819d001a00444bd80f3146a0e5c8fc88b7107e03744dc84bf0aa60bd2034c04d001a00443b087351999012e049804f009a067430f86190096025c37493170bb6468c1d6810500d20bd204bc04b0126004c00680970bba066204bc04d0302024c4e0804b134a04944e586bd0b861d9c087804f018606743c189b90a6a058c21e82f510fe046c24e84b5096612bc4e1897b119a27144dd809703f60af42c88c1082c7024c009800d0aae0652092c5db0eb5043e02681810096271c04989c1134a1aec0278013001a0664076810f12f5046e049804d0302187c009887f0fd221bc09289c2821f081c102900b20be0a1c80e404b809a060404989c1009e004c00682070022081408d80e3074a23348d1817b02ba012c1878a850346252c03389a303bd012e02681810126270400680110026046c0bd815d0a72013c076897b074a468c4e583970b86038c46682af0bba030c0ce861f0c321ad494587831372)))) (q (q (ReplayFast.packedGroup 6 0x5c70982fd0a16003c0d280cb01b61b5c26f837900260f9a1c3ceb106aa005c0bc8e1286eb19241629027015a00a41b293fd0fe6405c1b9915306ea3cfc2dc8f3a86eb409c1a2836523c50da6324860520b21e3c82a42198b724062056d027059a0dd41b48001042602b4143915315ce1fb48aa821d04320e141948388870b05643149058843308641c28009034e40e21c2ceb50432005c0bc8e16815b3ac41b183552022005c09e8e13015a00521bac38706d30e141b4813706e90e1e1c380251e710e1e1b293fd0fca1fcc8a9838720690e2611e8e22870f3cbc9af832920390dd62f1837502e60ca482f43859e6605cc79d437d9d6a05cc75e4375a07616e481b4369a02205cc80c436580ea01ec7404363807640421afcebd00363e921adc4051b92006474b4359802e3b021abc5b920390d56758801b1f31086675a801b1f39037e10c85f90c9211443ef8cab01bd08660448649043210fc221857d085508660448485087a10ac50841f989ee0f9a06fc08908a21f7c55c821903f2037c30342b58272137c2638712825715d415a812a86a300a48e88d4a837f06fc266434f826e3f1219fc08b03750386413884900bb03845bd4049889616ac2bf805d001e0122197c51f0e0d01762bf805d1b6a146c196c5d725b50cae285832c865318a40c1431f81024ff43f293fa862f00c40ef43158c920d8c2be86f309024a9401b86d5079a101a188c02117dd0c3e03a808100f63a0a182c4510df2157a170c0211bd50b0616082c4859f009421a42cd8c920b1695684510fbe0d4c10c42c181124ab48de87df0686156215fc70f0ee90ae600787b325d6113c02483e50bfe1352159c74f25b50ac6016805a855f137c62342ada3024c2a155c03300290aa60a0800c853b05041af4275a7ae09d402e425b8952096a14dc55b0ee90a4e27f825707ce0a36207844522e509d628188b284e7117c64584df0ef509c624d830d00724bfc3b9883d0bba35aa0d3c25709fe04f400a80f707ce12dc20f8601034e0c7c57081d30025097601a816284a715ac5ac4251820e484a127c347010a4d5c5f08156849720846368b58812b149404a42498c164c2a10fc5d110b5081e0428847250508169789190801b00348f041fb801a18e20fcc00d101d077e006873a83bb00343d341bd801a14f2093c00d024d06ee0068ac08373003462b41b1801a4e1a0d7c00d2531068e00685ec834300348be419f801a4eda0cec00d0379062e006931e83070034911417d801a459a0bcc00d114505c600691b282db0034932416b801a0ff20b1c00d22c50056006801481630034310406d816201b20b0d1e90a4616945ce406d970a2cf42ec806c82bb13bc9eb805d0e5a2d820acc031073d048e3c2821e8237103c9dc4119804a0362087c18f24920652086c19504762d1a084c62b0dc2058439a849a820f116c5f6406585d6162c12b806501d9041634784ff0be503de00681a5114604f427f83e723be05b41bc801281df18a420c803108160e742938388815b106405640e39756038a076c4ff02e20f9a071c16701c3306461340dd98a230645d340b385fa30043c382dd0fca02cc10740db819606949fb40cb8052142c5bd93951086103c8aa8af1016708ec10f40b1837202c457840ad83722bc405680b1859a093a056c00d020e2cf45c2852900d90256006862b0d2e05045c8830d1966025437440978ba21c5c6b640958ba235b438b862080b7003402d40938afa15dc1f28091883a1c42034c3e5088a103c048405788be0a1c431404f80421412026c00d006a458c124824b16ee0bcc9f4833101b5012e5ef927480931a6422c84ef09d6192433592da802716cc05681dc8023148c529400d80ae013c0268181033a187c009800d0022012c024809501261d4c3aa809706ae0bd403489c50cc603e428c8159023101a602681810092186430f8095033a012c0498753009e025c1ab82f5067e26fc29889a512f60e3c35a80c300260034008861d0d020ac433c848710fe270c26d886f042a252c05888cd01c60b3455085bf03d201a43eb81a3065e222c4e38a8b132102c60268181012a012c0278619012e18743408679090e187c024819d01261d4c1ab82f5067e21fc4e1876d137e1ad40fd84ad06ea14644e040978092012c04987550ea601340c08095134a013c4a0819d0c3e004c008861d0ce6199414989c50eda025c08c81a305e60d6405981590162038417a88cd03f6032c1c5894b062a1ddc17d8641137212dc21f88c109ba21ba065c04d0302013c05980e1119a012c0498665138a19342b140b3809a060402580930ce626f404b89c10b8201243a9861f012a1d5408c89a50c9a013c061819d002600340088aa1072207a43ec883f01ba26e42a98bad05e9025e02681810092024c36489c70096199431889c4812701340c08095134a012435a804b0c9a013c30f8013001a004430e861913961ba4370876701260e4c0d1897b05260a6c1798359012e03840be80ed119a05744de867523f6048c4a5859f062e22ec15c8b80812f01340c089cb012625ec04a861f0092186437086e90a9226941c986b50096193402780c3033a004c0068011154204342e580e523f226f445c87db157d025602486b50096193402780c3009a0604009800d0022025c1d88095138e02cc36d818b1396) (q (ReplayFast.packedGroup 6 0x6b601381ac8ad3142c00d85571c3a068c2b48f3883af0de40eb458588b61f0a2b4c0270ad11026285873f0811160e27585e48aef47045bd432b80ea0caa2b4c0730a1615a20d6c50b026a21045a28ebb00e606b22b4c135003603722b1cfa920ce3b042b185658ade2f322b1c34b20cd157e31d846900f6352a027ce1d0e6e013a2aec4690516218a2accf410e7e3cfa2abc02308222e9a2a7d2ff061a19722a4d2830ad6151626f8539a42a0f9a26ac13b06924d72025c07f003e012c5ac41078ad61cfc8db81070491036600f80d889930044825442d804a1e149d24407868e144210dc28702760bf43f1821a87230bac26a438f85fa2ac20fec7f3100a07de216844c82d701fc03c8e8a823b04740b590de823b15140b581fd023a03bc20c81f700620f943c685ab071e0e4485a912b15ce44c21c8c3e509be13d421b84070a061e5499290b0871f411c8098ae720850476077816b0a8a14e40fe8419027200c4008815907ca1e3430a86170c4a137c08e838f1096132426585030ab6101c90085db0e4a1c6c19e8391224a1aa4108820f04ce08ec8588ca5170e0bf47bd43919e6a404c0629046871f473c3c58807071e2bf41c88f50823b084c1508521030215241a4856f234204745e14549a17244cc0628f7c8a8b05ac1db90808a4f1fcc58c4523804a36e46638c0087330d24657438fa026454c82141fd82d6004488c416b871e0e6400890e708320044077816b0a4607f489a4523802242ea0fec01115ce44e20b5c01116fa421a0b0c78b264500460a0852302d600dc0088481162e1eac203861707be1362008c16b006e05040fe816100220054291816b01d21b142758a208a0b020c28240118282148c0b580370322214c3e08d7d0021136e09b881c82c3136c0b044978ae20d2c5964125a6ea04942064423806e108a0b5c16b092d1446012852688d70de4178442d84fa11aa0b5c6f50a220a940a0816b0c2e22243e6416b807605042068a1f085a05aa1e6c5fd0cd211f41e64543857236d22a0c1370a7b0d140364391872242ca29dc34700d914e6040807b1ea1128e1da8b230946356a298c5310032006c6ec4537882a1caa29ac5350032006c6e745359bfe005c74e441388263e6a298cea7002e3822295ce99002e37ea293c28504bd14665c3826716a913061a3825e892f130424b45179bc6006478e45158a2a377400d8e0c8a2b005c00c8eaa8a1f005c00c8ea88a1b04fc00a4505869215c40b244e785fa2d52272c7e50fe64cda25ec20f0be2084224bc03b0282148c0fe84970c2e137425e804089b7185c51444d5898e05ba260c625098113366a88c0d059d131e1078d630421130e03c8e80892f148c65f8b9d092e17e42ee816103fa214a260c52300761dfc01d81410a4607f428a815f02c21ff42fa81aa897b28a451184eb0d8a080225dc5db0cce125a25cc0a7041912ce40287f3096512d622d8b2689670d1c5da44af89d61c1a06dc07301b5038e09d80e285ff18a417f44ab866a1b9a1b8c03d06e103b6076858a820b019408244a988960f9a252c5b10bd5019603293ba893b113c1f344938c52130a248c62b27e9123e03f8b3088f707d4543447983ea205a055c5a3015509e6040827888eb0d244468b2688db192c2b4443584fa464c2354395810604e41ca442b8b7240b21d9c40b027a3e8c1d9842b20960e3c21a442b8766412c2158001025e15b481a9055072e117c416883122ba46bc1f98c19099510d600c8e1c885710ac21a443f82a62dea215d027209610ac81a44358b724162215c6c10a16210c43e442388f21c82209c0191c290ece1d9840b802641021fec02106a50ece1fe904b071e0eca202c02506a50ece82583b320690ff670e83fd00420d4c11e8021025e020c3c387e5162641442dc904d27f640521fec02106a6492a1fcc033034d0fc62b68083068a4ea444b8c2d02c90fae55c849087b34d242dc9330876700a41a943b188be304c69d43af827603721d6c03700290eae09a8fc2874f020403a8ed08377021c0dd411b8476046a1d1c71b19a61c8a1cfce5d0b7239621cdc62503710e663128158872f117c9bc43958f1220d49bc439388ca49fa125c45f04950e469af90b6871f10641f18413188d0e2e7f285b91fcd0dd62dc8fde86d3208c8ad82d286ab04e42b68c8686a70cec26f83e7088a0d72197c08300f63a22166c13902623f3a009c649002615fc5c180130572004c024c6990afe192426e84db0a8a0afc27680490dfa139c292871885731a642bf86490571037e00b8d9881b7009400b80fd082208f402340138026412a065c6990afe050426e84db0a260cba056c353255901b603e885e8027131400980df1d761314009808b00da06ec065406d80da00a426290270026022c09c901701020d141b992f30f0e1fcc402915305b60bdc1b4406d898a004c18a903480270b341ba80131d02006c00b8f1d1bc603dc79e401386ea02b41f49027026e004c1a285e30ee20bdc06d8009001e01b42dc9055043311a42f783bd0db101b6760801b002e3ea47118b85167a06942ec8a930dba0b0a009c375000602b400980db1d620d5400b8e13001e084c036840f043211a414586371b160bdc2d040db86ea036c1c3c0171d75036e70e81791d76032e00d8fa280270dd40569027026e0e1c758901d06aa) (ReplayFast.packedGroup 6 0xd1470e861f06b615040d0461f8c624012305d027202e188401d862d0d9e1324302c371208115061d984f886c7065c1b0c4030c3d00ee016803b020f004481a403b8c4200ec083902f06c63ff480790250ade0d84077902c820f188401d811d261a041c2a083630062077c31d8fa3209615bc1a48b2d0c0918261388ec08c0b3ac431b8e808a83188401d8363201a407c57380ef20cd0d8e31083b70075041e310803b01af088408e403ba04e188401d84c92132041c986802d0c724c8430483630c820ffc06b8cbb1e5d0ffe1ff861c86c7060431084c92132148401e864e8077041c01d8fa11c363cdc00c801f0a8240520a8c07b069215bc00f931b27fa14fc42588050f8e054413d40c984e2388a01dc1070c424c3431c86590c120d2401686050ca20d8c7cc80c90076182a1b1c6510cb20d2400c863f01920d8c0ef4659810201ec7974651803e008479646099c2637e431b8de28c0b00b430486051f320e2478e4605807a077c31f801f0c0a3cba31fc30f0aca1e1c7588e810fe64d8a31cce25035a3d0428bd01f0713007c2a041078c424c3482d8389204a385420985172046403c1a586311ffa041c138902c8a2f40942b78e150902403c1a586311ffa19a428191b70ee640b21c4d04b0302416c3108037261a18fc2909099069218e432782551716145c80b900515ce0e22320c6110c81193e1a4862d04e2049461c873f208e0dc480e463986920d6c31c8f991f3e37e431883711f2d18e61ad86388c83404c70c8631200118e61a49041010618e422d937918be20c43e3919302a305440e1463f806e00b4305848103be3e8c31cc3490ade18e431d8b2d1d6237243188eae8c771f1c3f8901722a6401231cc3490ade19a4281815b108a1f145968eba8c6f15bc9b182890fe61fc403088492326132c0a8c15109b518c6143802108fd188601690348a2f00dc31481970c3e0e7420190568293007c0a443ff87fe145a30fc3e51a9a2f9c0cb8bb28c3b3e6400c8e1281af15ac042834707fe032406b80211bc5012e709804b1e5d18662b5804a8c13182c01e8608844310640ac8c47054a0882308d0311f3e047400c8e188c170d6c0ef86099f3a006470b4607a062404c8118f352092047429d801f1c31181679c8e1d003e14ea110c615044110d621a853e835b06b471245ff82a2070a27cc4f91f2d130e03f84c28beb050415545d58bf217542ee82008bc704ec2f140e181c222122f8c45f00320e522f6c093089e10742b445eb802e3ada2f3c1e320ad179600d8faa876b17e40d5425b8c560c3424d849100720ed412d810e829301cc0a445e38ade0d249c245df98be175e26f86cc875f142c1d745cf829e09ea124c73f0ae209221dcc52509360a6c45083b8819314ec0648156886711a465b410d80720c3408684908557022c155402d805a41521acc01906a5076657d84df248e07621a1c01706a50a6e2928cb284eb16ec81542738ae240ba016c02d204d092e414883515fd09261a5824884330d6471140d79e5a40342b583fe80d3142c139404f88d20a24436402d853600b4027814102e2326480d404f809e00b414d8e130046404c0a0806904ea406a034c07f00f23cbc0068eb0805b10cc14d814101ae092c034800d028205c464c802d068a04dc04285cf050e2da410c8f3c80d3175c1a18f97005201a21a1c14102e232641a185cf00520a1c13c45d7828213c40d291df248e2b822e7c14102e232648044069828205c464c8137010a117c03484091f4e0d0e00d8ebe84970d1409b8141010a1584034824b001a117c20483430a2d171659a87f281af00e42e285cf0bae0d1409b8141010a117c03484090a2e0a242f780d70a0607840ff86cc8baf009c0118de28b8b17142e7c14102e2326482b45c58282003412580231c39092e042824b00d313c403483e6849704dc042845f06b6052c6a5824b0ae2103c637906484330bdc10c45bd904a08e21dec2f70779052600b81488537412c80b829b08660d142b688ad200910ce0279040881302145548ba91a950d0e59a87f3078d0a9e03b8eb68537405c825804f07d24104153829b20b2126c13e83450ada29b214dcad1208106b600c8faa809f41540279027202e415c0d684c5193213bc2d091bd1f4604dc75d8081068a0a6c70e91c716ed0a6e00d80230aae2f34281829a835b412c0d68ebb06d646f482d84df068e10242e29058835b412c09b80770866416c32481e320b2142c2e48e1d005e06b41a18fa28ad3022c21e920486870fa40d341ad80ee142c2e48e1d037a19242b4800f035a0d0c79c85cb012616f22e5c4f509f6100c21e857d2409172600b85568867412c09b83470b923874204905903c6172c7d184ff07ce10cc0bc45cba096102482c849b04fa15bc0e480608b9301dc0118411002e055c5d3827d0a16126c82c45c7908e09ea2e2c27b0936211413e8dbc8b87005c06ec50b01b915961a485648b7b0f9c1f29205089e21d22dbc3490b6315bc596404fa0aa013c80245ab826604ec7d0404f8026416c82b85ab202e03dc02745ab8026416c8139017050e00a41a38fa3009e454c13c87f30fe2006c42491931d762d74158815304f6471a2d2c451237a13ec5fd45a3a67a107a2d0c6931451167e4148c748b274e0413d45919f522f34760458f88d221722c6c4690cb1))) (q (ReplayFast.packedGroup 6 0x464c8d78c07077907de279815106ca032400f84a305ee4c8416d880510021e1c8ad801726c63ac2064c0111c36378c70f8e13264215bc1449373019105fe26484c304a22274402856b007a18b41a492c10e160b6c17b8d5d04fa05fc0fb8f3b04e215620fbc4c90ad600f4316931b002e182426a8ebc82ff378c70f84650022386c70f856f06921f9c0644151802213cc7a090531d8638940a8906102e605fa0a8c0170a2d012e279803b009604740b9837d20c205cc31c8011024a0abc1cc404b802216ac01e862d06b6054426484c3094215ac12887f3100a07dc02542518ad646044248251085112862798151099210840bf415186b600442d584f3094205cc26490491e6a3e7c0a88e18894300442d5803b20c23cec31c8e1f1d7a007c2509019232618ec92642c58c8e0b12329c1a50ca3126c186810e8c1b1f1c8c9860c8c9f1ed485545458a8a4a0a320c4ef2379150601c85408c7f155420f45c780f6171a31dc2f7094518368d783bd82760d242b7815b077a0b6a29cc01f0a710ef61de81c48a8304f402d453980e614e2279d02709e640d229cc0fd008d13ce79c84c9202e0edc27985390c5a06e482b4539827614e403e828909460bdc5bc44f38c5a1502251c03d0c5a128c6ae4441807613cc31c40ad801e1f7c22880ad08811126316800f0c920a94224847d1972183464e4387870e38722f5c5eb1c3118e601d8fa48c6304cc09d8fce8a5f17d404a415d8a5e041e0ae810702210576088856902b9188633b83db0cf10576088814102b90616016903682bb0614210811102ba415a305c03b206d181631393648ad300b4286c62703f506162869041030a19f2286c111002200d40169037206200ec045850c822304448254115822a2fca088c111204d0c7601d90428223044418e862d0d9e141229cd04306e24062282c605202d07ce1f384fb03e50fb682b8bfd00590c76825831d02220fb4282862726ca40aa282c31d07da04443139365203604443139365244e0bdc0c2800f006a0fc482243ed87da0c7225ac12f188a15b43ee43ed805a40dc01d814327250c768259027206a405c016867d022200d414c864517c61d2c313922705ee04ec00a8071010e0d1416d88050f9246045c390410ada2f4421381c30a16027476042bb8afa15a215bc50b0d850ab6011824e824b00ec8264111824a132415b811082cb15c419c8445057504460928165025e414c3189025202a40fc91382f7249a141440281e1230212d4088412582ca0ab497f853902ca0ab41f683b7063a18b401a860b0ad614840c08083024a403c80e84d52031182e81190430c16050c8d2453982ca0ab41f6817e890f00ec83043ed8c5a00d458b8187063d0eee90e9184874f114c8ba880509be460429c42ada06a059415b8621244e0bdc1d382ad201e14bc9cf87ee855b059409e82b7244e0bdc3138035061a0ab41f6863f20590e9e0078035205e41241f8901e857704bc007834b010205dc58781c2856f05943108185806a0a649138487030a0eea0b2c1652095093e040813723b620da092c34b024905fe0bf901e8493020c1d34219a166178c85b416582ca067c2909099063a00d40c08219201e407c327901884330c7401a808102fe0d2c138812582fe18b40928c3904320dc4816824920510866823873f208505fe81783712091059612e816525de05fc31c8139005a1da48109037202202042b7867d20620adc26f83e7088a0ce4418882f0f8e2ebc57a41658c7206040b2900f203a4044285802d1ace1fba0b2c17f0c7204e401a834b010219f429090990c76189c91382f7055a40d431f902d17a20594127850303c20aec10c463f8a16189c5e89026855b0ab4818463b805a40dc81d873f236e30e4281865f0eba0c1c0cc4639806a40bc81e802d0c4e489c33e901f20922f44285830d20cd18c60169032849315c41a5873f04924dcc22d865304fa34c463e8a9d194105fe0bf84c902fe0c743168035007640648308fa5033e410c2b5834b25821f2c59681a11d7918760ad87ef108a0bdc8ad93711ab905fe81a817f0a5f4bbc016417f82fe40540bf852e8ae7117c124452f8cfa00b484c8fa120a6489c98682f70a5e414c1a59025249a05f4402810b1d7114be1a58fa1006a386c00a8023010e2f3475c417f82fe405a27cc0231cd105fe33e802d0c4e489c17b808102fe0ab21f6c03507e2021c1f6417f806a09741f6902d1f3640bc759850b02fe0d2c3e88cae87db225c5e883ed0a16158a156d0232092411c28587ee849f15ac926824f156220141f682ac890b022c2fd84851a81104e2fb86010a5e080201dc64d00750ffe232802507290a9e04282a680db007c036431f890208840ef8120853700bc02d416d82821ed206cc141053500ee016810700760364310811d00260edc80240d9863e0364209862100763cc470a90251976408c32480131ffa18b40b6902a81b3182c18f8621261a18c41ff8e130c3a3cbc7fd80d9051615ca1ffc4c91c3a194427c8287068a15b41ff82788c63188430584c906e2405a308d25f07cd182e18f8621261a00ec016860b0c22004c27c46119e6a386480090130c22187e11e82ce8c1718b48208541837a415a27ccffb09f23cb41c48e10863f182c2a090251c2a104c8078ffd004230c418f4541a02e182c310803b0992) (q (ReplayFast.packedGroup 6 0x29da10ec285004a092c8e7878b043a303460742a180721942149c08b0b950a3603e842c8517005c29c427580160c7a139c087199d094e15282fe82bb2bdc0254149805a182a056c305015903b617580ec824704f48ef411981aa400a088c15d0095041e083804a81c313b424e40d58222012a069c4190da5031609d812280873ce4062804301c2132481940438096010c80240458fa24a0a021c0e1206a09d4021803b20a9010e021827520ae004c08e80d3004a1fdc222905505164104232839307fe20b43d1915501aa45940228e1c808709d482b80c500960464129803b090e4c3480c90290292010c1c242538fee1adc09c901704a64104228838684a709cc59b8253059d09ce80f861f1c490466210827520ae0474146811904e6110208cc42102310a36210905704ea047402582a1018a04ec986902f1c2a1e9481487f704ae15ac6188465096e09545ba8abb16e109d682b839b04ea05cc8204275a0ae10140b9811d04ea387400c8fa284eb1fdc222807f188a316c908883120b61f1c8c9902709b60d2416e813d0569046608e80d3004a04643c487e5109620d413a856b203e1a2471242758fba109a139c7f7088a311441a878b20b64d3480b4253986238520f1c7c7175d077609c85c6829300ec2208b3720310386062904b01c2012c80240e181c2052409c835720b10526062905701c203f403f8461004e0a4c986807f0291069e03f81a68293069c82d40e18292415c813801303ba411c17e813b0d2200b432286c10ffe210c8df833d01c20ada0eec02d0c8a06720a4d02720ae052482c905b0086405a0a4c02d0362410207ec5b90059034e03e807f2025014617b8073002e001c3cc80fd0292034c10a81e1273a01420c2c01b01b903160089035009603140c280132009061601680c50c8e034482b414b8d2e188c05840d18d2613bc15f80b10952127418c87930aa631ba062c02d0096034406285b92082401480b8285029641942e2844c8297118401385bb051a04bc20440c5a00a405c062905881a3408c262924b04e903262bb8c3c809f009c027404b81a20324798804b030a408c230814b051a0324815414ba046052c811812f04e9052e8078461004e052c2b48272830b0324068804b005a077481540d181923cc4807807d204a012c068902308c2061400281e30bbe40ba0f1c04b01923cc40689023030a0014812802d06ae10aa0c2c3552049034601c81e3000a03248078253205e4094025802d0c8e3cc403e81851d66005c00d8e151f360d2c068902d1912194a0f1c0c9201e4094025802d0c8e3cc4013813915320f3481681e3205508fe0a083b88193032479c4143868a070c9d382d8819303240a1804b2082415c27786cc834f11842ef414384a60324025807b2642050c24d827d202e09943f98b352081050e990807b026e405c825905b01a24162064c04b005a08fc025802d0c8e179c12980c9009600b40178143026e009c1f48365202e4c848259057034e158c06883af04b71794761425387da012a128ceb700363e7a11fc1dd20ad0326025802d0c4e094c064800504a208fc82982c5207e118480a803908ea2f848eb423f84a20324002800304a6023c025837d21324c8411f846126f220c43e39193235e070c16d82d90996053c2cd831310cd08fe064825106fa012c990800500063864824901300324694068825b208d0346013850b079a479c11f878b01a22c621abc461004e0d5a1bec2c504a50946825804b004e094c064800508fa00b42dc8bfd208a11842b68c9b20c5032612980c9058a04dc025837d207d0326129825102760b14025802707d200e41aa90490192404a250c80707990b1602582c500590946129804b094211f4128903e8943094c23e804b094200b45fe85b920c5128609d80270a162bcc809807d075d11f6025802d0c8a02b401c805a84a70e1c12943578a16175c645425388fa0d5c1298e1b026e012c230807f1b31094e025846100fe009c09d82531b32389223ec04b004e0fa41ab847d209240fc09d90130072032223ec47d00e63aea23ed04b009604dc01383e908fa00e4064905a88fb00b432380dd203a078c80d4357809604dc1b2904b004e0d5c01680af100a1fcc1a282db05ee00e43138bce86af00b406e8356851b000c00084ef18ca0a341f2443589da15fc2a1832d095d0a6e041918110924ff48fb93788287050c14d4429804e03721e6c829109607e21d5c3ab21b90df6013837c877b3c0c77f85b91e090df603f82c18ef21df48ae882f15fd076e01384690512076c16942af97fa392a095c12b16ca15d2128c02725f6092a0fec6270c8e02c20eec6270c8e07720fccc3d18322dea0fbc027027614f20efc61505810616056805a82ff15c4596415188d205220a1c6470159012e025903481930d1c03e853b02ae14fc0c2827d2326189c2de404ba04e012c28284c8809700f40ef83b702a2012c0b984c9027605fc0a180c9000617ac00b825103fa3ac2064c01f027600f431686191d6e0324809404b826e012a0a1cf2f02863cd20bfce191c26050e261825103f903260398347086a055a025c15109e605fc02590430bd6181a025c151009600440648f2f1e6e1874281866908fa00f431692ed079a07e2064c4f302a20d94064804b028600f4008801f03ee413475e8acd0f8e) (ReplayFast.packedGroup 6 0x42a406f823d0b92104406d889b0202116c02380550a06066c7aa40df9daa037c854449d80ae1274257445989de1ed463283e5057212dc22c8601083d135e010932c89ab006400b8e9a8997434c2b28fc084f71e24425834904f615bc26f93828773132c85c83b92185132e26d82dd04b3084412c820e89870d4c85844af804210aa255ce9301c63a2a251c01700ee4cb21c2c02100ae0e14250d32d093b006400b8ea4890f00840038799193e1f9411e80df0b92104406d81011136011c02a845b0a06066c7b1447d80ae11d609787b508e304e4205444d883e17e42a385870ee9066e13e82f701f6066c2264465868e10b621683f6889b1a7c08f44419cf20a346f944398ece1dac6c182fd0d7d10b65d8879c88570204996441b827604d46ff440b82620d3a202c4051f6e04d484f4405827604cc7dd43ff85ba2ab2033c20d2442299c033421f843e35b21f0c6970a4a1ba2131c13707ed087e2fc85cd043d040e2b58085068e04ec1318c7b11621fcc3f888490f2e041490987090b2e14cc081434385ce09bc10842c78ad6021409d834705b231ec40288012302456c44c835526161134384849f04fe490a058c2c70c9202c413b93b10eca1954363871c84b30b1c13b83c904b105e617e817882870fd410641239c823d6c21c90cc820b04ec26540f7a39e1e2c99b405781ee2e4c02b8105204d015e082805701ee004c264840b0ada04ec202901720ae13fc3fb8445188a20c43e391930766050a02bc10500ae40d2082c0f70246084c08290f2856f0adc7a741bb804a00846f8416b988a1f445ad4123824605ac1f080f7062a084c08281bb065b2efc89b412387c20d0c10980f7020a048c1fc8173065a0ffc2158081026e0c4c20d8ae71be510ae1898f9487ff03dc109810507c2048c196834307f20c3c1ff432d88e205646238419056a185c27e87b90afa0cb2091c0f704260414091441b80422c4c3f28787002e3a421ffd0d105fa0ffc09d90ba87ff3d6476c83651c7d0f8610983e101ed0fe604480fc8687015c10980f7020a0d0c194911487c3041402b9114868703dc1a18213020a44da1a1c1bb177e05ae0b580f6837703dc10981052249015e0dd8057204d0aee2fc82ba837703dc109810500ae43ca07ec6491191015e07e81bb00ad0bfe043845515c505ae1098105218d03f607b821301fa13fc12b87f7020a12dc009802d0e2a19140ce93da81fb05ac07e904b026e00a480d90630942298a07ec0fd01ed05ae02b833f02d50afe040817882d709240b5834305fe2efc0bc82fd227d05e61a28137005214620b5c057067e03dc2dc824902d6431c1fc8bbf227505ae09b90b5068a4e3c89541058d22041209fcf8d01c63dfa082c4ff00ca17ca02bc04300ae0194879810501ee010c02b8065005204dc20d804302f2048e1f0813f1f05015e021816b01ee010c082802904260afc09b805707c2048a02bc0430b7205e41f0813f1ee63d4c6f780571f010f8618990c682f3077c0c1413f9eaa2efc1f04105820a010c1ff8179020b010c082813f00ca04dc014841b824601941898343a1a2038c85f413f8426010c15f8105026e00a409f812382464ccc99288271f2a07e47c1413f8086041409b83130685041607b813f0086084c082841b056a1a542fb857d0e9a4b6a20dc0f70086084c08285b9026e010c20d8f59068a4e3c7c8441b862638fc2ae80db1dad0d0e1a180e31c76036c76943439c82036c76d413f827e0d0c02183ff80ca43ca1a1c13f02f3010c0b5c213057e43ca09fc08d02f2010c09f831304260afc0b58f7885ff44c4071911c827f02340bc8029027e379c7a98e8306863d4209fc137008600a410983ff0d9a118459a824b09be201409e82ff027e0b74416883105ae45748d7887116b6140c71d80511da50ffe76880db1c7105ae09b9333177e05ac6f74313826e0d14288428581c6432209fd2f526f238ec00b8ed282473d4c0718f5a81ef03dc09f84f123d20f9425b812308a22f9c142817d0626151c20d428581ee0ffc8f4812308a211142d0831908560b748798285228d10ae85a90df07c304dc1a285111ef10c668f4821110ca4652161c0110c9d048e07b84f107ca47a425b813f0022048c20f83e105850a1619c888309b5048e07b84f107ca47a425b828509e2048a142c0f723d20a1428f8318883713c409f8011172a47a45a9845524b1101604080832025048e22c85b302450f86008863f17290c6627883e1172a135c20e831887c3106c22583e087ff03dc2d0905685c300941704197832e00dc314849308460bd2189c1a102fa107a07bc31301ed0ff604283f98052139422f882723022e6a1f6c56b09664604424854487733b741a18e428737427476683431c690e4e99981370f0d0e1e7258ee50686438218fcbbf225d0c4e1098305218e0c7c1098305226e04f41558213060a43cc09d8313228d0c7e1098305063d0e1603b80851df90df61a3813b0a210b2e12f851105950d9600b852286ab15ac8c2431fa26e431c8928bbf21e50c4e1a385111f1503de021833f008606ec82b83f901ee1324820838707fa387217fc2ff041d0c1603282be85ff12ac25e416b82d6327c74542e180520b82162cbbf218d0afe2c593bb01da0b1c58642b784261e9435142b5850a0f8c1f384fd01210a16227844b0122))))) (q (q (q (ReplayFast.packedGroup 6 0x5c404c8e7f00c63a8204cc05100ae05c40018005096646043e4834701323f6a0b8c00500020d1c12f827d0006015425991810f92006c1318f0704ea018c046814102e109d60a087b51e01018e00280030ae245fc19c81c508b611140f083e300c603d2131c347000a000c129d3390ade485a10dc05900ae1da499987c92302086c002800304a6006c04c8fcc84a707640a087b51de9092600d82c70ad6054c082421b9fae006c77c4059826e02049d1805900ae1da47788fd1099a3db499987c9222e17d4596856f2215016612493a304921da402c810b8282042a02cc05703b201647e68bbf1f9d07667768bbf1ddd042e3da911480b301640859111177e4422085c10b0965066e01480b282ff00941678cc702d70d14040826280ab184c232405180a239240288e3d02d601440bf801108b204dc6ed801108b2015c02a801b1c150156008845904a6399403b801108b201540cd81791cad015602a8e5a83374e8c1cf417f82d6014402b819b02fe37540ec800304ea37445df8dd302e60ca46ec821b1bb909d60718ddd0b724e5c6ec41d984ea37445df8dd3062a076403e8dc684eb00a40718ddd0b724cd46ec417f80ae01dc0bf801b1c0a09d47008bbf1c0605cc19485310436145213ac05701c614542dc93970a6105fe03b817f1cd62efc73181d982e60ca418a8441099a086c6fa417f80ee4e8c72b416b80a205ac0bf81410f6a38fa0bfc05102d637340bf8e3b00ae37f472181d9062215920ecce3b1b9a37f472181ed0302148455383990ade07240ec417f9c76015c6fe8e431c6e00a42b2416b80a205ac09b817f02821ed46ed417f80ae01dc0bf801b1c1e0d1c25985110f9246046f085f51c0602662b88099067105fe03b801102fe4e8c72f417f80ee004402b834709661f243c3802905c238042fa817f1ca505ae028805702d6066e20d81331c0905ae02b819b02d6000400182b90036377c6ea83470966144412f884904ea371a15cc0030002015c7028e0f068e12cc288825f1092378413ac287057214c20b5c16b1bbe375459b8dc703da06ee5df8dd282d701dc0dd816b1cde39ec10d84cd1cfa0b549a88df682d701dc02b8347166e12cc3e49181109239ac0b581ed0b6237820f6c19f04ea07b40c393ed0f5905ae1a3805702d615bc5968e02837701dc0b982d5096606ec3c342d59cde2efc73441bb80ee12cc4248e6b03760ae6594850302b5066e02b819b0002000c15c801b1ba2377c6ea83470966144412f938f230221246e3827d0a62183c0b58dd28573000c00080571c0a383c70083470966144412f938f230221246f0827d0a62183c0b58e028337066c6e880290855066e03b93a300ee015c7008e5f1caa0d1c25987c90b61040600c80171d45015603c80f280930ae4024400780421e1c3f280070f32443c88f8f85081208f420885570202226c22d804700aa140c0cd405da22244f41fe912080a3017402842b7a1aa037487142538d320ae421a82d4840b3b3c76980e31db503ce22f80f30409065e0a0804082470dd47ee405d826e0174028c05121e503ce222835080bb017402890c680bb014402e80771e21017602880570a1e135a028c05700ba0044238805d01e601440918ecd032e01e4039909d062a3d3a0cbc123004201740798bbd00a2015c29a87870fca065c18a82b6832f017402881230022427c010839a82470204010805d01e62ef402880570a6a1e1c3f284e502460c543448f668247014402e801101e62ef401080570a6a1e1c272825280a30174079838700a2092418a830e80a3015c26a8bbd00421e1c05987e500a20ca418a812280a3008402b84d50f1220d442580b300220144860816b216d0146010805709aa1e1c3f2878910e62ef43488629032e3d5402887730a5a3b5c22d8462832f18a43c488350d2200dc0cb84fb24ba1cc41f386b10d56111416e83f7067a1c7c364840d08b610948584387870e01f403b8249062a3a321c3c02100ae1282079c05d01e6015c008847086cb04ec20540f380ba03cc1b290a0870b429c2a4909c86cb020402e80f300ae14d4010878709ca0d940b990f086cb008402e80f300ae14d43c480110939094e1c390e881e70e1476a83b906ca01c415280210426094c27392fd061e05cc01b8481102203cc1d483a084a701cc7aa8481033e094c86443659daa008402b84d501660ee43c387e502e611f4091805180421dcc2968f5508b601441b2447d802212040cf825308f90ee6124805709aa00841098787100a0ee2037c6290d1e16043b9852d00de192a1dcc011077111f626590c0870b00841c2817308fa128c99684cd095e3a542438e8e895f01c41528173006e12040cf8253095e097c1a38f14895f09f414380f31e2e4bf427344a38042015c00c85311d5a121e14384c088fb0084251405d88fa017206dc05708e1017606d90a10102036c02b8535095e116401090d700ba121c770405d80ae14d486b8789109620a402e80570a6a1e1c27290f50b7243c2257c0db2142036c257808100ae14d426680210f0e13948788647036203442798485836e4fb42e98033090913ce7af8f6301ba3da2257c0db095e12de0428ede895f036c0b680570a6a00843c4849d906a212c873816b21bd036e24e80db01bf01d476a40db80ae127426a80210f0e1f9400387991daa) (ReplayFast.packedGroup 6 0x435a06fc3c30229036e0cd80db00f207cc0cd80df01e6021485040f380ae00a4070878901e620a441a8aff1eca036487840dfa5c200a43c4883510963924873838501be43da0f9c079005200640cd8e4903e6094c0ee90f084a7427c1fe90e883e7066c002805701c2439c06c8f65043a069c85340d9822600ac66180d903e60f8a06cc08708aa115c43b82f481a31bc42c4407980f2016486f407980b201e4262809781b2428203cc05921ae038402b847500a200a4771807900361e2441480e121ce1a4c068809684170d240e141dd88be0e5c416883122ba46bc1f98c1916b5066e0b680e08317112c37d809882ff3fc42dc8fee80f70d242b7813503ba01ec29f83f70f8e17fa08bc3350415028e00d807501450386863817f01c243cc02c82530112015c22891bd11960f1409487f50336180c2d787c3017e099c08b82731ce60084091c019049d045e24c83d30ae9038609180e121e60164129802900ae045c4139332822f022422892ad078a103c0cd858507e503861f4825321e601640448057022e1924590857f0316481497585db0cda038424c4117a1e60164129813300ae045c2888347228d045e7c580e1a37a13ac0708451087a1f0c3d88117103d094e12990c6823745548ae802907e6046c3864253a24a094c19690f284a7094c0089115043a0aa47c5426382660eaa129c05921e5088600c801b1ba1087e03a8ece840f13541038dfc843749741ea420780323012012c029004a3db2102cfd9003239820fac0bb028a0f8a0c6c56d03890406080818d1c0905e61088179041d07a667b81aa83b34ad436e83e483af34d40cc41cd9c02005c74f419b885e4974094c61107c500c601882a5083208846238643198615441268128831b040400d8dd482ff015c7f640df8042037a0bcc589066e12f206fc135010a00645ff80de82e308443b2820e8297075c2634115810e0bcc1fa81148247004488a40d980b20364771805700363f1a06cc0591dc6015c02c80d908e201dc86b80290f0e139487380dd21ea03de87981b121e1037e103883509be31dc1aa40d981b2016425b80db25e2127206cc05921ad03463da8c6509de04bc1f292f1083a306c2cf409798ca13bc1e58c7480b301640288097023a106462382a5218e02d61768402812f016476a805700b2025c00d8fbc81330f9c1f2841d0e09025e04c8059026e025c02480b501be4bc4863882901a102d604b805902820b0a04bc09900b2014405a8649012e01c418783c5089e0aec382809107ca13d48634097a15203642dc809681b300a409b87870fca431406c8f550abe459206cc6490346022c05283c50bda0f9205ac05901be015c02c90a9005204dc05990bb218e432c13d868f0996081204cc059013202c60b690c68133016404c809f8052130c85d409980b242a204bc0571f7a43248548133033501660288059023a00c4077841904421e340b98137012e000404c84e7016a330c17687048133026400d83131d25026602b83131e51025e09b8097051a2b9c7c44097826e05fc7c64059812e0014001800102e2025c002800100b20a1c06c40938006000407b405980b2025c02b809300363fbc2dc8fea8127015c02c80970132014405883131e1e01242dc84ab036e0634788809308960a4a04cc0990b72027a058c097000601640a58179000a4e5c02b81cd0036048c5df80b107b21ed47f985b922890736002939700ae1bfc1de8bbf0162073478b8b9109de3c420e6c5b91e25052e04b80050006000402c805702960a1c04f85b9013205c617e84e702ab099c5e3414b812e001400080d9868a097a058c0b100360e2a058cf0b0b723c2204fcef300363f4a04ccef700363f5204bc05900ae025c02483650102014402c809700924e8c02b8631099a026478f93910345026602b8631099a084c1a293330f92026488a864d22a61a440de87f10c5e464c16c82dd042202c410740999de23db488984771659025e0408097013200a41c9409980ae3f345df810b1f9d025e04081332746020402c810b03b2025c5738097050e04cc26686ff068a4ccc0e4915316d21e843e481c303821fb43f882fb05f207d42df81e90e92464c3e987db276a0b6445c82dd05be0c2c10888130cae099c15e809e812f04cc26686ff012e1ad417e83452666072453187f91b7e1edc3e481c303821ffc13f828304ce09a40fa85bf110207a410884390fa61f6c16e88131172055419281cd0d7d025e04b85b9220e2efc8874097a20a2efc8864059812e0164002800100a2015c06c809900363f5c1a28313271e097c795827d0bea05c204cc05100b2025c06c80050002295c77c851104be4e3c74a827d01323c6206cc0050006000402b83470a22097c13e828701b2052c02b821b098a47ac0d18f228437015c0bc81711e4a3ca40d88f2682e3183c7f5414b9e3e02647e940d9800a00041a3825f050e09f400184b30f92209c288801b01b2052c78880d181a231942778693085e31d20a5c01b000a0d1c00182531e0d03667438ef3013317d4307409780b200140018057043602640b8801b1fc20ff45df8179057e3fdc7f48ff905ee0364311814b1722025c1f0417194ae3c149c78bbf02f23c647868f1b02820364311869717221ed410f409980ae0014001800100a20d1c25980550a22097c3e4918104fa)) (q (ReplayFast.packedGroup 6 0x4a4280925f0896154412693eb03161c740cdcba1134e08320c5cbd318fe08420bfc6170c2a1c6c2d692da82f317dc2be92da82cf0f941f38099083a306c22782b2809311cc2418048827f189c0799080825703cc313908101b30364313811b91963b2206cc6270c46038408980d90272424c08d80231c5d046e03b80dd002e38ba06cc11301c2188c31380d9023604ac0db90711c4e156c0118017065504ae6f28f4d0046005c03a80dc8237009c03990710b86389a08ac08502760fb2079c6270c4a41f407080f30c4e188c849850b10fa2124999906e8227189c312907c8207007c7a240f78b120842079c62720e903c6182909081c70c1484540e18c4e027c84340df871e018a06cc62701a304dc09c9072818f38c46f2886100fa30ea05ec57b02bd02d60039016812f044c04385710696025a059c057000e084c48e409f800e412a04bc0c7038e070c1b387c704ce20c41dd409389d21212047d09924e900ae0a0802a80df15c41a58b271632071422d827d03c2159a031c007204d00ae3da800720ad00960448451255a051405e4007800e03840158057004a023c03140258126066c0378025000e00ac8de84df2176059c854406f804a01bc8644093804a4282031c1df012d0096012802b000e0c5c012802b000e023c070805700f10096003802b07f2018c0cd808f012602cc012809e8167001c465802a812700ac00381df01c2015c0478093012f056403c4093811e001c070802b255a103c32088cb012643c2047c0070056114404784010f55023e015800701c2213402b86410b4a4ab41b580890b4501be03780ef00ae023c7de819b011e01bc04b809f80ae001c01580e106d6169402b8fe31fe20df4791408f811e001c037802b237a0294158408f800e00ac1fc808f013e001c07081b1004b04cc0128a5d0595027e8508097811e066c003809700564ab42078093a1ae015c2388029013e024c54c8f64813f20a41f984691ec9025e07b8006811f001c070802b00de015c2d2406f800e0384015805700de4d4403cc08908a246f415284fb025501be003802b07f2018e01580070336038404492ad109a168a02cc3490ade04ec8d7859280a315bc00187c91092173c0e1402b80b200ac070800700a201761528c47083202d2024c403013100ae04b80e1000e01449d0869318ca13bc024818b094a15e435587750a3a11ba003c00700ae3f6c0158057000e01740088fe3177e3ef202ec00700ae3f4402e808f00563ef41fe8feb00de038c031817e80df001c02b80e11fc647ac3da4063858e2ec4081405d80b200ae02b8fc7000f00ac858806f00ba015c00380110056098c08e80631cc6008404080b280df00ac86f405d81c2001c015805d0a6e01bc1b1912680df00ac858802b000e015c008826300c613347ba40638056001c08e80191cc50176003811d00a100ae041805d005604cc003811d01c2018c0108019047a02cc3c38c230fe6201417b806f15fa4322037c68f0c521dcc59f852d0b0201bc25886e90e9a0d8425d4063802238f45df8e6a80bb0164015c007023a004406d8e4900420d4c8734007800e440c003802b0336437c89380e3223100ae0039103000e42c4003819b21be015c0038263272e001c89180070056440a022c68f0422034425e402b800e42c407080790c4606e4347800700ae00ac099804501b244a42038f74808b00a400380e1042605e416e8e63003205aa015d0df000f001c8548063000e066c06f4007808a018c003819b00ba0384322819d050a42ea003c00700c601e4022819b022a00ac10e83fd177e3e02015c0e12742084c04381130056027c13e80f308b603c41d483f5269e0a7a08ac05701c2191406c819d043a04fa003c04500c6021409980070b72045400c93a2822b0ff4738400780c6066c04280290266045400c80b3099a2efc00341159cd6038c73a406380c6435a079c08502361fb4416828125c61092031c13100c6428410e8f6480c701e4070805700c6036485083fd21e1027e0158113010e0fac8c5406380f20114850802907fa036c204845b21e2036c070821300ae027c1068211247e0ba4031409f81c206e404280290f0e1fcc02b8789106a1a44133826f05021e7413e833d013e0f041728ca90c6a33745db86ad0cf613ec27a874f05ea16d417f40db8032392204fc26d08ce0fd42ad8751230a19ec222884e80ab0d241d3404580aa01e407980db0266027c08a90a9222e02141a384b3230221240d3804506a9069e2888f6a822b03849d0869318ca13bc3938445094a0f9435580910ed2020c237851d0eea156c2138831106a4c743c590ad23ca3dc204fc0f305c2015406d809f215103ce03c805501b60aa485480df977e442a04fd117010a04cc23280191cad018e06f8cc080ab015406d819b0266018c85d90cb034e3d52031c133010a08749d18063177e3e1a031c085026612cc42482491efd015603c809f0552015402b80e101b2017601490bb03ba431202ac08500ae038403c809f0552036c09980d907fa4e8c02a831f00b90156042802902660d1c02a84b304be1f248c0827d00c5027e06d80f3022a07cc00c809e83e7045400c8133010a4e8a08ace3d005204cc042811508ca0b5208ac08502660b542598849049239aa079c07901c23194277872708aa11341f240db81b6) (q (ReplayFast.packedGroup 6 0x4bc1a2809d09664c9469c87c9048a091c0ad8bbf267215bc05e81c31fbe399c0a7802304c5056e0a080d5025e02041a280ad00de027469c82471cd602040a080d5025e008c0f38464813b0d14040814101aa04f4097815b22823fa4315849b1b5e09f404e8e6e82b70d14040814101aa04f40978bbf1a7244cc7f08247093639a40abc27d013b008c00c815680df02040a080ad01aa04bc037809d02c24c941a28d39048e056c1e6937b09f1056e09e81411cc205d47ec409d8102437c037c141015a0354097815b177e142c1ab939b10662f5c43e87f3088a210c42283e322ba1f14417840f187a008c03790fd16123942037c56d025e003c0f9817700de059404e8e8482b7050405680d5025e06e48779159069615cc8748179245a391c0118183003214fc3be84610f8e1e5c417815a837302b40a080d5027a04bc0b09333068a20d444f824b0f9234e4123815b1fd239bc0bac0230032098a0adc57106721c2c38481c3038a06a42ce836d0e5d02b605681b902ea050406a917704ce0ffc5cc40ad8372050406a80671b5e1854056862702b6093486490b103bb4e6c86241b982ea09a40ee815b0282035409e812f0372398c011822702c2098c1e680191fbd089e13481dd02b605d485881b9801e050406a80fd0c9204f40978227004606e40b082630bc214520dcc13d025e135486481b91da9089e71e800f0c920d0407e800b025e4ccc04083450f9234e473982d1037a2ff41138e071cea39c46eb850b0bde07246f8845d038109a60a08e6b028207740ba802304d2050409e800f0032040407e91fe84d3035485d8263825e10aa0eec1dd0282098c89a8605028244da131c14103ba39ac22f812f03ce020c6cc41e7803247aa0eec1e72736079c0ad81dd004639d20f3c17502b6050406a81e704c618145df90d084c739e49b5825380460d620f3c1750a16094c908844503ce008c738425382ea18140a082c501a905d60ad814104a605d41318e4f1c8e4e6c1578e4c84c705d40ad814101aa36bc313923b21ea097e9cd90f082eb437c129800f01fa3924033c14101aa002c1239177245a019c93181750465094e0ad923b04a604f47e34253803204bc87a90a10102066a128c0191f8d060e011812f22b2104404180191a95056e0ad923b02b6050406a862b1b5e3924315818302b616e409e802321be3f1c2f890f082b7126c13e814101aa18ac6d785b9030604f40ad8251177e398c011827900323f6a128ce3d2162008c1a981dd00323efa0adc15b049b050485d415b828239ac1a291610fe646043f6915d010204f40a0802304f200647f283b123fd02f6040849b061a09f405e916b163102f62b7815b0e160714281873d03c202f40c942498bba176433440d996fa105420b925d01b1077e06a81df001e1144956933d103507ce040812f069607cc0e14221809218ba0f9c7c50f8e211441884b4827f14ac09f81f2839b08840e6421fa1ba0eac29a82b6843b0efc1d28446843705b484841f38036372a0f8c16d21e505c63b7825d0f0205c20ebcb670255071e0039090837f06cc8c18176837301d40cd41ad97822e8c2fe40d984360c8205ec86b035502ae04084648083050434c8b930f6a010400a84ed01b217ec046845507c612fc0d6826f0372050434c804109da036422a83e30f6a14340c58b93041e134c2ca8af9017a185405583a283730bc41e08d00835b084491f846b018102f60a080bd18c5069e1da81f0833b008c0b540d982820a7428980d88337008c06e4143828606aa0c7c081043d04c609c81311f61045e0c781991a6a0cc408b417980722fac0e882f3060605e20bfc2a3021e0f041d481d682f3189c0e88685046d040e011810282cf012c977810682870cc419a820e827f00fc00c852a82572fe433781428253015c1284013800e004a093c03b200d03ce09d80f2822700d40b8819b06de16641a6823303d6091c1c040e19b5e035206cc6990b06136204cc0d51ff5023e02481b880d701ac00381730022010c82990491652407c2818063010a04ec08e8057035a023a035c00702e6008408e8e248093012406c812701c201ac2858099026a1b040798113108606fa093c049000e188c82c4113826a00a436087ff10861de421f87e081e71b043ff91be81b3018c02440998092018c02480070132004c035805701c2188c0218fa91f5606dc28582fd1f32156c44a409980d6012402b800701c2188c7cf8f9917b63ea2048c007206901ae02480070c4a40d2024c0490c4e4012024c62701e6420406c80910c46189c02483e507ce107422783332121012604886150132012427a84fb00d61c14646406b813201249d08627060a137c048811301c2188c2fd806b04224d3c16e82e905e61d649f5827d191e424c5bd88451096456c403812714ba114a093d07b163241a2035c5fb0c4602649d0846f0092232c04886170c2a162471582e90412498c533867b0ba2110c21d800907be01aa04cc62721210246313812b027e049c92e857d013202441f1844b08064242093c6170c4e18540db812707ca026465e84830e9e19ec1c68724824f185c30a81670252049c3a782b482cf232c02484f5182e1c143a7871b0e4a1aa40b84127825219b460b920508960f7c2d48009001e154409341298c2e232c0b3861502f20ad40bf83dd24ba) (ReplayFast.packedGroup 6 0x5cc0938059068a019c764800f0fe2464c16c82dd097a0174018400f8016015409e805102e6049c99987c9068a310c84785b7078e003c84a405980160154837400f862a3d2a005c0510282001c005801303da010a005c06300a20474003813d016a002c0218e191f3e0c74010801926320272005c0b5000e0154028811d04aa0504005812f001e15b41a2804307e20ecc0c085211716085c059821500c10146028805520de02d4028c06f00b2015403a900500de025c02c80510142003c07e40a18146028402a8ec881434ccc3e487a1068a020402a812f001e006c0e48b2d19fa07042ad8f4b03c22f1422291bb0142099c07d821110760b7413e82d910064582051c0551885014602c8055027a3ecc04b805900aa42540b0889f26661f241a28081025e15bc99c80510e161c240e181c519fa06a40e587d52522202a04bc0590107015483a407580de01d402a806f00b241d4037805900aa01ee5df908080eb016402a9081010205040978ffd2686010c01683450ada4024047900d010607cc1a981c90ac2025c75740598282001c0318081068a00b4024807500f601649b285b920c600a409780cf237d0276031800706a60dcc82340598052001c0979099092a020c1a9853f2092411c02c9044810704bc041814d02a6070c9198104810704bc16c83a7100a01448244061868a458413c80610fe20534629407b8282001c01680490086004c0db86af27d901d600391d880df015481a800720f9015602a806f215201bc02a90d700aa01bc03a807b031e050406a812f068a4ccc69c824727223db472b8ef1003e014a03dc14101aa028c854910b21ae2efc881407580de01540a080d5025e003c854910b2722435c04083451a722efc999824722061f2405181131de203fc0e48b2d0d0a07042ad856f222a078488b812107021ccc32481ce80df050406a813d001e09c43168b7d131e03642ca8245035a02740a3806f16c602b434280ab0226034c2fb8763017e129c05e406f80de050406a898f0486091409e8b7d0b2a105c005862d073a0edc00780a480df050406a8271028e020c4c7823b16fa103c1db813d025e01bc03a807b061e039471e81090c6e112473b4083931e08ec5be840f076e04bc7c68f651eaa3e241a28bbf02c23dd444f844903ca2d440414147828203544c78243048a08ec5be840f076e04f409781d102e64a9c34392dd00ea01ec08480e51eaa2efc7ba41099cc60dc471e40e5825e006400f828b0f0e4ccc76a409d828203544c78243048a08ec5be840f076e04bc07281d1254e1a1c04e40e5828244dc0a080d504e2263c12281ad027a2df42ca83b7015a42ec8738fe31cd644d47bf8019071102b64c7824516fa18b45b1868502560ba406984a701c902ae3168b63015a02aa07fc29503d60e02072c4fb0d6502fe06c827102820354174837b017b1c7c34d81ed08d902e620f8642815b050406a84d30016003c3168b7d131e03fc20b868506f202fc05c845701ca1a92055c14101aa134c095800f015618b44c78d5d0d0a2e240c48379250a02fc22b83fa8157015488a40a58d0e0c1c10e81930a520bd45cf8be68147003c07e81de813b3c1c735828b1efd020e78a8f8f051639da03dce071e460a2c7524075825e39247b2828b1dc501be7878e7105163e22033c3d1079209dc91f405580aa050406a83e9015a077c03780670106112c52e813d0296060403a8267041a3374168807b07ca18fc20f85f92512151c9f6809d0ade30ac57d8c3314d22abc61a8c290a0e166c2568147101102760a08055015a0fa40ef806700de03540978f0721ce39ac85d8081014501ee0a08055015a0fa40ef806f00ce0354041807504ce083466e821114ba060409780a507be020403d869d0bf24fb404e856f1e0e439c73580a3993e12ca04ecc15186618f461a407b82820fa40ef80d500ce020c1ef844b19ba12942278a5d027a052c0c086430e0a2fe498082e90d421a9c0bc8685060e07bc084819326ea0f5428483230e0230543198c3280eb050406a83e9015a01540ef806f00ce020c2228a5d027a01d403d40838282003c1f183e7267a206203ac56f0106375c03a8e06810704bc01180830102027429a879c813b0204011812f096602ac64f80511d49020e7de80a31da901ee09e814121ce39ac08082ad217501d603a812f2376028c0e4879f00461f1c1058e4880df050402a80ad07d2077c0338e771e2a04bc03a8c9f2196050406a933321ed0156056806f219601bc0a080d500aa01ec6d786270c5642bc10c909c80f7050402a911900f60154037814101aa38e4905909d2166008c2b281d1216a04ac768407b80aa01bc03d85e3213901ee0a080d500de01547318023241642dc84e90b5003201ec2b28f5103ae3b4202cc68f00b101560378141217601540378e3d00460d4c00c931280ab15c4041806f028203546d78b990c4e18ac16e809d21460154987409d836620c48c984db213e4e6c852406f80de02b40a080d5013a02f48778fcb21ca43fc3158daf04a6394205ec09d00de02040a0812f0696053c05e90ed22b2391c0ab849a829f0274037814101aa36bc8bb86270c56099c87d81bf21c502f61a5809d00de02f47278e45093620cc13e8526817b0274037813d004609441a9847f1a7a438a04ec06f010202b40a080d5027a)))) (q (q (ReplayFast.packedGroup 6 0x405c00380f0816b032c09c80b501fe42c431590c90016012404c81dd004902d605a80cb01a7010471e40cb8196405a05ad017000e02640128023016a00648378099004a1044011815b01fe06840cd85570ef2140c3cd8353021a42da05ac0071f5a056c07f84d506a63ee204cc00b01a602d404c40d3800e41bc8638095931e2df40698595048a105401e862d012a04f4237868505d2084425381910806092429480bc81a718b400780108197001c83740918022431a039ced500e63d52018c01f006101563c4884b105207e484b4025801602440128054817f140c06740258016435c885802522062efc854406581da1fdc12b80650aaa115420f408f9e96023c54c4031826a006454c4025a1ae42a421080bf000e032c00583450102034c1668d3901b200c40e6808908a246f401281f5173e09bc93640d99cae007c7b640d381e215040089114819703fc83e40bf817e032c00381130085032e05f8007206102fe005907d01aa091c107820d05ba099c8548aad21ad027604e90268167002c06a9004813b018c83a90d7013a437c0598e4921ea324412f40b38016439a055c00b226d027607f90270226001c7144095967e12442ca854e80d7001c0359060810f040c1ad407589d23b12033c6451629012e63c82648083002c070402b801603542fd8a3d1035004627f8168801f0d0c01e898f0a6e1a14330809d0a520c1c059400b80560254005862703f6041c00586271b5e002c03a8107001e0b9c18c400f801e041c0058075244200442898041079200e400a81ab011a004428f80410072063407c400f8016074403a81070686003c26940118072002c03a83c90022041c05f8a5316d6012c11180cf09e24c02025c61b0016041c5f5804a8083002c083803917d6004414c8041017e186c025c04b030e021a020c10700160a6491386db0a3e2f5401c80870022186c0338c6a802300e41eb8041020e002c00a80cb0022023414c8c9101a6197c2e98be31ada186c8cc40118196002c0838beb002232440d2815c8023041c02083d7019603640058627047208d403a82e7002a023426380ab014a05ec2688d6d025217ec00840d98016032c00a804105320232065c3d7008205b42d38181020e056c005807503a209bc54780bd01b2032c0078c0b0295032e13782e703a60e0a020c5790016191c02080ca81f3002c32380cb8072021e005831b19cd010604382250081021e0058291052e041c1069221041e498c5ab800e8083002c0fe84d10c4e041c6d780410029012e00586270472186c3f583db17c5003e083800b0c4e012c9138daf0072074411c800f23e2045c0d3810e8097041c0b6832705e20ddc00586270a1a36bc025861b041a337493886208097002c083816d0a1a189c6d7832705e20ddc1069271009602fc63586db0a3e019e0058cdd0a3619ec25888388097041c01c800b03fa189c6d7850d032e497498184cf117e02f2008c0f501f2021c168400b8022002c085404180220f941f384a90862067c20f400b8056002c03380cb0096025401c80408223076c6ab823080cf00ac04a816d00cd02c6144815080cf002c0d780b1228a451c7c58433068e43ca005c02b0222002c07f8035002a01c40d7809503e204dc0b6914703524492005c02b02b605b434c81111726068c0338197001613b40c581b3023e4c041239177245a498c9f4411f820a047c0da84cf0e3d06ce34c802b0222065c27681f109d60a742fd816d03162e4c0058035002a01c40d180b105ee0c1c58887630c2a1c7c6d7855b099e049c0f082ee805700ac10d41af82da450a0d6c06320ed027e014809e8287152c0a141a988be09ac0d99181096643420d1c1a30a5e086a0d1c0070059034e0a581270c0217e406941a180e2005401a830e833f151c5294199851e0a541794195808606dc0164095812a17d411f412b83a204aa0c9c0631ff9064635586b30c2e003a0c7c303060e0bca0c6c223021d06260f88470830f17ec34641839e22005c739417f801a3aba0bec0f11f6505e610d813082e3020c848400b801605c20bac00b0ba9045e005811682df002c0bf416980160e420b3c00b0825047e005811e82cb002c306416380160a820afc00b05550436005810c82b7002c12e415780160eb20a9c00b02bd053e00582b0801b002c006404d80160132087c00b021d052e005820080b7002c02d405f8016017a0a3c00b079d0506005837e827b002c57c412f8016224a094c00b0fd1049e00581fe8243002c0d741138016068a084c00b16ed0416005908c8153002c05441038016068207fc00b0cf903f6005817c81f7002c57a40e580164aba06cc00b1af9034e0058b52819f002c0ca40bf8016137205ec00b032102ce0058198815b002c0b140ab801605a2052c00b02dd005600580148147002c0cf40a18272063204fc37300c502761e0821c812f001c094408f8042040a041c16d011d01d60bc816680df001c84040618186010a02ccbb90d662c5439c405581aa3ffa028c2471a7100c6040842c801f082411b822f0469002e0058141013e01540058141210d002e007800b0105003e005805100aa003c0f2908100b2002c02a9004801f0144007811d0062002c02a908100b32efc83740318016014402a813d0086049c594848d030e0482007c00b00a2015409e8141025e) (q (ReplayFast.packedGroup 6 0x13ec02683e3028a002493680ba8013002c06a801f012a002c03980d5003e0044238808900e2002402683e3081e00ac26f8b9917f2083c033800f02b6099c01280590462009c01e80310fe6098413e8239009244d201ec00b00e600940ad80d51732083c11d8011003e2fe4033800900e2022402c8027046211c400780c900ca011c036823904fa00f42e2826080db002c024862b1cf1011e0138019015e080c066804680cb056c008801f0016035409581631fe9016600580d5002211c4007808d0046016406480650032058c7944065817e2e9a02cc00b00e63d8c0918f20809b00e4090403d801603545cc8e62806301cc005807d00221e1c59a82048057002c06a8b99003e083c13783e707ca2f9c22a8121007a08b420f928900b10046005801f01aa1fdc27f858b05d6004405b80a4803f002c06a804d003e042412384b90055007e005807300da013406a8f8b1ce644dc7f6801f006204d4055802500ca0f348a281410286058a055c00b00da013400780d5007a2c8c6ae824500ff019c087406d801601cc06a803921e644dc036805b177e4492036c00b00e603548799137027601347c58e73003e00e456a807103064cb2026c00b001e035401a815b002a01340128b231aba2df420a8245033203ac334807f05ce131c294806c80ff002c0268025001e357406a8035002a039c59182452806051a026c00b001e035403f804d001e489c07f815b015603fc892807300160cb406a407f8016003c91380d501fe056c01a82e300fe02ac05c82dd05ce0c2405e80c100e6002c9998bbf104e39ac065913a818301cc0058001026e44c47329333264a005c41381f91df502f603980bd033a399205ec073001602d40b580231cd502e600580d502b603fc0079227006a0b8c03f80ab0422099c73981830046093c03940ab80e6002c87c8ee721be393400b845f0046102409c90ea814f01cc1f9840f07c611145f284111c8901fe00580d5048e48b403f404da45a2e6407683c10099023600580731bde37b45df8de880cf165498083e480cb002c2fd85f9017100ae005800f01aa36bc5cc80ed22da01245158728801f0c34039800b01aa003c0ad81a1006a005407f80d300ca00442388095060e0094046809d007e008c29a802b043e102407380e908be43c40248bd517d6019c66e80c50fd603da046c00b00e60c1c06a800f02b60194008847103420bdc046800b00e6042c06a408d848603140aa82108057002c03280d5060e003c01a809502b600440698aab01fe023491082e90456129c01586b303b2049a046c00b001e00d403280d5012a056c0088167060e2aac0cc868505e6083416481e901ea2dfc05e406580ca00940058b7d01aa003c01a94030c5a263c111824102b6108c0968ad724e600540748417086e122c0c7814b05ce0754036c4f701490196879800b00e6035400780ff00ca01b40118e6b177e3992036c2f7026e023416d880702190196005807301aa003c09b815b034201461a28050801f002c053806d01aa01944c7824304762df40a2840f28060254183818f001e39cc89b8f1102760a2a007c00b01aa263c1228b7d082a105c01e94030c5a003c26983f506f2030422b82f502ea1a92053c00b01aa019404a8f8a811b0d14039406d80ca01b47c5800b012a0352036c065014e04bc055808d00160354a01862d001e040c72490df1f8e01cc00f8289025e01c400c87890ef201b441a87a3091d02ae005807300ca029c06a803d280618b4055800f01b643a472590e11f9200c496040db801601945be80d5131e00f4316800f0b2a090c662822328062684244927302a502ae03280a7011a04ba053c00b01aa263c11d8b7d081e04bca0180891eca002c72490e71dc604e414540658016035401280ab00ca04246d7802f048e2e648bb8071009218ac1938267060e029c1fa84711eca009c07090fb1dca43a40c28fc880cb002c05580d501b6019487940db80720054038830d01b602ac01281078312002c7b290e7085243d206dc0ab21e602ac08380db1f8d02ae005807301aa02ac085c20d041e099c1ff40ab801608a406a82f702160054055821104ce01cc0388bc68157002c06a824301560ba40c740ab8016042c01280d502220b74055830709a502ae00580250216044416e80d5041e08a400a807101560c345cc8f8b004e060c06e914482230bdc16b88071f16009c086c00b226e0f3418691448217042c005813b226d042e005813b02660d3c083c00b00ca0352057c07300fa02bc6044103801611c207cd17100e503b691682f117310386088807281b301cc1b4858e8197117c208802307e503165fc865a816b01cc14d9332814301cc0318345010a04ec29f835d072a0cec18082790f8e127c2cb85330b820a0c23c80a0813308f40624091801a001c02b835a80ff06641194073801642ec80b8007012241bc04c8f5500fe02d403980d9004a009c06590c880e7002c05a840500fe0264012862b0082036410380731ea20cbc71c80270aae1de420885030f360432039d0c71eaa01cc71e81b11b3211a486240d9a16200e402d40d388de4a245fc86f68197428476a80731f7a006c1d7407f816a02640128f5500161014013807f05820d5c7de90c9003218ac06940b58132405c863806580ca0042048c0b5202e032c0ad80908197) (ReplayFast.packedGroup 6 0x3600181c7001302cc02b80090292010c000815f001e16e4039800b00860034059809700c60d14040805700c2096c84c801110621fc419c8b27163205dc24f827f0506026c9218eb91d2e32d496b920f09c2138c23d401180e6002c0598063068a010c019801100ae1f1c8c981650386136c0a68fa0801f002c0398009008600340af80130166018c1a28081004a00a400880570a7e09e43e3919304fa005484c800f01f2071417b81e100be039405480f50b2a20e200ac0b300ae05242dc8000802701cc0598081004a00a402b81490006018c008800104aa0d6c29f8279232616e4007c073001602cc031834500224264290818101f208545c540098166015c0218001006e055c0518493023a1dcc29680e902950006009800b00e6003c00080250012010c01b80ad0006015c3fb833f02324204472844503260344622856d068a20c441781e301f5004e0058073000200940048043006e02b4001803b002604948038ebd20be0d7c03b801501ae387a00ac06300420262009c00b00e6002401d800f000200940218037015a000c02481730106056412a8087002604647578f972102403496087cb092d004e0058073000200940b980090086003c01b80ad010642642908b290a060a9c031806b09924c840c087ef25ee085c5c5400fa0ae00260008009002a01cc0038025001e000c18280a300f205e40b98f4b00fa007412c82dd211e0a241a2804a8013001c001806f20ea01cc5df8008801f0474003800300ba4242000c0730016000c1f4800f000e004c0008009002e3d2c03e802704420064037801f0a16037403980070006424418281bd212a013c7d9908f0036046a00fc003000e424a00cc0730026001c0018357166a4ccc83c401780e6002401f83e9000602740898bbf00dd005600380032121004e0058007000600ac098400f8016003c008813902310046005806300ae16aa007c00b00e6010c00080fd0166015c0078fa120a23ae400d809e801f01cc01683e90086000401f809d022602cc00c802900ae0d1407e856d092a1642000c00b00e6003c0008017002200540098e1b1c460bf42858e210106389406f88951c32156c0ca401380e6002c00a80110002004c04f90508027000c00885610002003c00b801500260064030801f1a32028200fc073010a1e1c3f28b128033002c039903f208e41140419049068e03ca009c00b002a0044021800f0026024a00ac00b00e6000c00885610086003c00080170232402c00a90810c8e022c97985e8802b002c0398119010a0eba008c00b001e000400b8003000e421c039800707d2000c00a8007000600447198019119602d4840401980e6001c0018ecb00ee327c999401180e6001c00180dd00fa00447a54017801601cc1f4800300c6064c8398e2920f2008c06e83cd010a01dc047807500dd00060018001003a064a000c00f0002010c04880430006384400b817e8003002c03980010006001c00c8e2d003e38ca00cc073000e00040018017003200bc018801f1d9500c603980070006232c840811502e24252017c00b000e000c018400f8016000c0168007001e00740178e2d003200c60718fb0805f001c0018e2f0002001c0018019005e03c47da402f80e6007e0b083cc803b001c0019074801f002c039800707d2000c00f90731c5241e4011819b079a01c4007808e802b007443080151e96022c03d402b800e000c078401f8016001c001908700e6007c16e821104ce001c001802b02be01ea015c07307d2000c7a580c700fa07dc0cd9096803f01cc00380030012007c7a5807d004e07dc02a401f800e000c00f802302be38cc718939b2101007e0b58072802301c4007c033002900260058005800e421c001c00b01aa000c106801f04220ba4342801122ee2fe4033813d0c56002c00280d50006083400f821105d21a14008917717f2019c0078039022e033c0f781d8800b002c00240038016000c012800581aa025400f400380160044238800b00120354007802f00e6002c01a8027000a01dc001802b009200241338011006201b4736853101b900d6001802b0c560024007803d1be2002c73580ff1cc601cc00583e9013a2efc06a4005801601cc001802b0c560124004826701aa003c0028035007a37546e380ff037500f6005802f01a900d6005800901aa00ac001804904ce003c0188dd9005f00bc123922d24c608ca018c07305a608c43f687490c661632002c00b07d202747708ee91dca03647424003801601cc015862b009200240088213007e008c0018005020600c4038807700fa332c00a403180160fa4008877d0f1220bc4148031043e029c22f90e901ba43ea018c01101fe041a002c07304ce008c12780038016008c01f802b0c56012400482670022000c0028101002e0064298851501b201a473f80ff1d4100ae00580d5003e0104008802b01862fe40078039046e01fc11c402b8016010400880d5003e2fe4007802b006a005411b823900ce039c082402b801601cc0078009002211c402082670072005411c807104fa09843f98e8d193e37c2004c009081e01341f14009801601cc06a80090412263c012801f17f20fd4136815b04ce004400780390256016c119808108e209f40b783a904c203943f6850322ba0fbc0288f608013002c06a826f003e056c008820f0056))) (q (ReplayFast.packedGroup 2 0x53c00740118022009400480070006003c0898f4b004e01cc0048007000641d4999805302f90046004800700063b22007c009000e000c848800f004a0024003800302be3d2c0008305036204fc0bc8cfd002201cc9998008802301cc0048007000606b476280b11c51003e0058089255a46f42a683f90b45) (q (ReplayFast.packedGroup 1 0x2efc83a400580160014004400180e6000c00480070002003c194909501463d2c03e80ef02e60034182801d008a05e41a382dd211e0a24025400f8022) (ReplayFast.packedGroup 0 0x3980050012000c000806f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37915 : (runProg 6 (evenMask 217) (s37915,get4 s37915 0) p37915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h13 h50 h52 h66 h75 h77 h85 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R Z7493 u18 18),(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4674,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1800,Z5671,Z1800,Z1800⟩,⟨(R u112 Z2477 112),Z6755,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u13 (R u1 Z211 1) 13),Z3852,(R (R Z7607 u54 54) u118 118),(R u13 (R u1 Z211 1) 13)⟩,⟨Z1151,Z4914,Z1151,Z1151⟩,⟨Z2016,Z5869,Z2016,Z2016⟩,⟨Z2840,(R Z6887 u18 18),Z2840,Z2840⟩⟩,⟨⟨Z357,Z4110,Z7769,Z357⟩,⟨(R Z1385 u11 11),Z5146,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2185,Z6208,Z2185,Z2185⟩,⟨Z3108,(R Z7013 u58 58),Z3108,Z3108⟩⟩,⟨⟨(R u75 Z547 75),Z4390,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1561 96),Z5359,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,Z6594,Z2342,Z2342⟩,⟨Z3323,Z7154,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R (R Z7513 u18 18) u89 89),(R u1 Z91 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4734,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z6803 u18 18) u58 58),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z269,Z3873,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z269⟩,⟨(R Z1197 u85 85),Z4936,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),(R Z5982 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2982,Z6909,Z2982,Z2982⟩⟩,⟨⟨Z392,Z4182,Z7802,Z392⟩,⟨(R u32 Z1430 32),Z5217,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R Z6404 u85 85),Z2229,Z2229⟩,⟨Z3155,Z7046,Z3155,Z3155⟩⟩,⟨⟨(R Z590 u11 11),Z4462,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1602 96),Z5416,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R (R Z6633 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,(R Z7208 u18 18),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z146,Z3697,(R (R (R Z7541 u18 18) u54 54) u118 118),Z146⟩,⟨(R Z1010 u18 18),Z4770,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1922 u97 97),Z5751,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u52 Z2647 52),(R Z6827 u85 85),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R Z299 u66 66),Z3982,(R Z7671 u85 85),(R Z299 u66 66)⟩,⟨(R u96 Z1232 96),Z5063,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z6088,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6957 u18 18),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4250,Z7832,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u13 Z1476 13),Z5259,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2260 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3232,(R Z7094 u18 18),Z3232,Z3232⟩⟩,⟨⟨(R u13 Z639 13),Z4530,(R u13 Z639 13),(R u13 Z639 13)⟩,⟨(R u96 Z1644 96),Z5534,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R Z6704 u58 58),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,(R Z7236 u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3760,(R Z7563 u18 18),Z185⟩,⟨(R (R Z1065 u17 17) u53 53),Z4820,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1990,Z5815,Z1990,Z1990⟩,⟨Z2819,Z6856,Z2819,Z2819⟩⟩,⟨⟨Z334,Z4046,(R Z7708 u89 89),Z334⟩,⟨(R (R Z1333 u18 18) u58 58),Z5107,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨Z3047,(R Z6985 u89 89),Z3047,Z3047⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨(R u32 Z1523 32),Z5303,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u13 Z2304 13),(R Z6501 u89 89),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3261,(R Z7120 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z724,Z4606,Z724,Z724⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5576,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2456 48),Z6731,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3501,Z7271,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R (R Z7498 u18 18) u58 58),(R u65 Z24 65)⟩,⟨Z920,Z4690,Z920,Z920⟩,⟨(R Z1814 u97 97),Z5692,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2481 112),Z6760,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,Z7614,(R u65 Z227 65)⟩,⟨Z1164,Z4921,Z1164,Z1164⟩,⟨Z2020,Z5883,Z2020,Z2020⟩,⟨(R (R Z2888 u116 116) u118 118),Z6893,(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z374,Z4130,Z7775,Z374⟩,⟨Z1404,Z5173,Z1404,Z1404⟩,⟨Z2201,(R Z6224 u58 58),Z2201,Z2201⟩,⟨(R (R Z3130 u53 53) u57 57),Z7018,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z554 75),Z4410,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1574 32),Z5365,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2346 u77 77),Z6601,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3327,(R (R Z7163 u54 54) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R (R Z7518 u18 18) u89 89),(R u1 Z104 1)⟩,⟨Z970,Z4743,Z970,Z970⟩,⟨(R (R Z1897 u33 33) u53 53),Z5733,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z6807 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z277,Z3877,(R (R (R Z7655 u54 54) u85 85) u118 118),Z277⟩,⟨Z1201,Z4992,Z1201,Z1201⟩,⟨(R u48 Z2045 48),(R (R Z6012 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2991,(R Z6914 u58 58),Z2991,Z2991⟩⟩,⟨⟨Z403,Z4198,(R (R Z7811 u54 54) u118 118),Z403⟩,⟨(R u96 Z1444 96),Z5229,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2233 75),Z6417,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7051,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u75 Z601 75),Z4482,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1606 96),Z5427,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R Z6641 u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R Z7213 u18 18),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3704,(R Z7545 u18 18),Z158⟩,⟨Z1021,Z4775,Z1021,Z1021⟩,⟨(R (R Z1950 u34 34) u54 54),Z5775,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2724 113),(R (R (R Z6834 u54 54) u89 89) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z308,Z3998,(R (R (R Z7680 u54 54) u85 85) u118 118),Z308⟩,⟨(R u96 Z1241 96),Z5067,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6102,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3031,(R (R Z6966 u54 54) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z473,Z4266,Z7851,Z473⟩,⟨(R u13 Z1485 13),Z5263,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u112 Z2274 112),(R Z6462 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3236,Z7100,Z3236,Z3236⟩⟩,⟨⟨(R u13 Z676 13),Z4546,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1648 96),Z5540,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),(R Z6717 u18 18),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3447,(R Z7244 u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3764,(R (R Z7567 u85 85) u89 89),(R Z189 u66 66)⟩,⟨Z1103,Z4854,Z1103,Z1103⟩,⟨Z1996,Z5827,Z1996,Z1996⟩,⟨Z2828,Z6862,Z2828,Z2828⟩⟩,⟨⟨Z341,Z4062,(R Z7714 u89 89),Z341⟩,⟨Z1351,Z5117,Z1351,Z1351⟩,⟨(R (R Z2162 u34 34) u58 58),Z6154,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3051,(R Z6990 u89 89),Z3051,Z3051⟩⟩,⟨⟨(R Z506 u66 66),Z4338,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1533 32),Z5309,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u13 Z2311 13),(R (R Z6524 u58 58) u89 89),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7126 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z749 u11 11),Z4626,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨(R u48 Z2460 48),(R Z6737 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3510,Z7277,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7503 u18 18) u85 85),(R u65 Z29 65)⟩,⟨(R (R Z934 u66 66) u114 114),Z4706,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u52 Z1828 52),Z5706,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u112 Z2485 112),(R Z6793 u18 18),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z258,Z3863,(R (R (R Z7624 u54 54) u58 58) u118 118),Z258⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨Z2024,Z5951,Z2024,Z2024⟩,⟨(R u113 Z2924 113),(R Z6898 u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z379,Z4150,Z7781,Z379⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2217,(R Z6366 u18 18),Z2217,Z2217⟩,⟨Z3135,(R (R (R Z7028 u54 54) u58 58) u118 118),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z560 75),Z4426,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1578 32),Z5372,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6613,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,(R Z7167 u58 58),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R Z7531 u18 18),(R u65 Z118 65)⟩,⟨Z980,Z4755,Z980,Z980⟩,⟨Z1906,Z5742,Z1906,Z1906⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6814,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩⟩,⟨⟨Z287,Z3881,(R (R (R Z7662 u54 54) u85 85) u118 118),Z287⟩,⟨(R u32 Z1210 32),Z5028,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6024,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u114 114),(R (R Z6947 u18 18) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4218,(R Z7815 u58 58),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u96 Z1451 96),Z5236,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨Z3190,(R (R Z7084 u18 18) u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u13 Z622 13),Z4498,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1629 32),Z5462,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R (R Z6676 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7220,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R Z7550 u18 18),Z162⟩,⟨Z1036,Z4779,Z1036,Z1036⟩,⟨(R u98 Z1957 98),Z5785,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2796,(R Z6838 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z320,Z4014,(R (R Z7685 u58 58) u85 85),Z320⟩,⟨(R u96 Z1247 96),Z5071,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2115,(R Z6122 u85 85),Z2115,Z2115⟩,⟨Z3035,(R Z6974 u85 85),Z3035,Z3035⟩⟩,⟨⟨Z478,Z4282,Z478,Z478⟩,⟨(R (R Z1515 u77 77) u89 89),Z5267,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z6474 u54 54) u85 85) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3252,(R Z7110 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z697,Z4570,Z697,Z697⟩,⟨(R u96 Z1652 96),Z5547,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6722,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,(R (R Z7260 u54 54) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R Z7576 u85 85),Z194⟩,⟨(R Z1142 u85 85),Z4904,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,Z5837,Z2004,Z2004⟩,⟨Z2832,(R (R Z6874 u54 54) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z348,Z4078,(R (R (R Z7723 u54 54) u89 89) u118 118),Z348⟩,⟨(R Z1356 u89 89),Z5137,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u98 Z2171 98),Z6164,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3082,(R (R Z7004 u54 54) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z511 u66 66),Z4358,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1547 96),Z5332,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2315 13),Z6570,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7144,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z4642,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1787 u33 33),Z5624,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2467 48),(R (R Z6743 u54 54) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3522,(R (R Z7286 u54 54) u118 118),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3617,(R (R Z7508 u18 18) u85 85),(R u1 Z37 1)⟩,⟨(R Z957 u17 17),Z4722,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u98 Z1848 98),Z5714,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2514 113),(R Z6798 u18 18),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z3869,Z7629,Z265⟩,⟨Z1193,Z4931,Z1193,Z1193⟩,⟨Z2028,Z5962,Z2028,Z2028⟩,⟨(R u113 Z2936 113),Z6904,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z385,Z4166,(R (R Z7798 u54 54) u118 118),Z385⟩,⟨(R u32 Z1420 32),Z5202,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),(R Z6395 u18 18),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3147,Z7033,Z3147,Z3147⟩⟩,⟨⟨(R u75 Z564 75),Z4446,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1582 32),Z5389,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R Z6620 u58 58),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,(R (R Z7203 u18 18) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3675,(R (R Z7536 u18 18) u58 58),(R u75 (R u65 Z128 65) 75)⟩,⟨Z988,Z4761,Z988,Z988⟩,⟨Z1913,Z5746,Z1913,Z1913⟩,⟨(R u52 (R u50 Z2643 50) 52),(R Z6821 u85 85),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨(R Z294 u66 66),Z3885,(R Z7666 u85 85),(R Z294 u66 66)⟩,⟨(R u32 Z1218 32),Z5058,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),(R Z6054 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R Z6952 u18 18),Z3006,Z3006⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4234,(R (R Z7825 u54 54) u118 118),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u96 Z1458 96),Z5247,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6436,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u118 118),(R (R (R Z7090 u18 18) u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 Z633 13),Z4514,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1638 32),Z5521,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,(R Z7230 u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z175,Z3724,(R (R (R Z7559 u18 18) u54 54) u118 118),Z175⟩,⟨(R Z1040 u116 116),Z4812,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1974 u118 118),Z5794,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6852,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z328,Z4030,(R Z7701 u89 89),Z328⟩,⟨(R (R Z1279 u17 17) u57 57),Z5091,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2133 u97 97),Z6133,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3043,(R (R Z6979 u58 58) u85 85),Z3043,Z3043⟩⟩,⟨⟨Z486,Z4298,Z486,Z486⟩,⟨Z1519,Z5288,Z1519,Z1519⟩,⟨Z2292,(R (R Z6484 u58 58) u85 85),Z2292,Z2292⟩,⟨Z3257,(R (R Z7115 u58 58) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z719 u77 77),Z4586,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1656 96),Z5562,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6727,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,Z7265,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3828,(R Z7586 u89 89),(R u1 Z201 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4910,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2010,Z5859,Z2010,Z2010⟩,⟨Z2836,Z6879,Z2836,Z2836⟩⟩,⟨⟨Z352,Z4094,(R (R Z7727 u58 58) u89 89),Z352⟩,⟨Z1362,Z5142,Z1362,Z1362⟩,⟨Z2178,(R Z6190 u89 89),Z2178,Z2178⟩,⟨Z3101,Z7008,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z543 75),Z4374,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1557 96),Z5337,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,Z6585,Z2332,Z2332⟩,⟨Z3319,(R Z7149 u58 58),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4658,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5659,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R Z6750 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3533,Z7292,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R Z7494 u18 18),(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4678,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z5679,Z1808,Z1808⟩,⟨(R u112 Z2478 112),Z6756,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),Z3854,Z7608,(R u13 (R u1 Z212 1) 13)⟩,⟨Z1159,Z4915,Z1159,Z1159⟩,⟨Z2017,Z5870,Z2017,Z2017⟩,⟨(R Z2864 u54 54),(R Z6889 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z359,Z4118,(R (R Z7771 u54 54) u118 118),Z359⟩,⟨(R u75 Z1394 75),Z5147,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2189,(R (R Z6214 u54 54) u118 118),Z2189,Z2189⟩,⟨Z3109,Z7014,Z3109,Z3109⟩⟩,⟨⟨(R u75 Z548 75),Z4398,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1570,Z5360,Z1570,Z1570⟩,⟨(R Z2343 u77 77),Z6595,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3324,(R Z7155 u58 58),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R (R Z7514 u18 18) u89 89),(R u1 Z92 1)⟩,⟨Z967,Z4736,Z967,Z967⟩,⟨Z1873,Z5729,Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R Z6804 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3874,(R (R Z7639 u85 85) u89 89),Z272⟩,⟨(R Z1198 u85 85),Z4939,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),Z5994,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,Z6910,Z2984,Z2984⟩⟩,⟨⟨Z398,Z4186,(R (R Z7808 u54 54) u118 118),Z398⟩,⟨(R u32 Z1431 32),Z5225,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2230 75),Z6413,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3156,(R (R Z7048 u54 54) u118 118),Z3156,Z3156⟩⟩,⟨⟨Z591,Z4466,Z591,Z591⟩,⟨(R u96 Z1603 96),Z5420,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R (R Z6634 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R (R (R Z7210 u18 18) u54 54) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z152,Z3699,(R Z7542 u18 18),Z152⟩,⟨Z1016,Z4771,Z1016,Z1016⟩,⟨(R Z1923 u97 97),Z5760,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u52 Z2648 52),(R Z6828 u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z300,Z3986,(R Z7672 u85 85),Z300⟩,⟨(R u96 Z1235 96),Z5064,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,(R Z6090 u58 58),Z2079,Z2079⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6958 u18 18),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z459,Z4254,(R (R (R Z7843 u54 54) u58 58) u118 118),Z459⟩,⟨(R u13 Z1482 13),Z5260,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2261 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3233,(R Z7096 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u13 Z643 13),Z4534,(R u13 Z643 13),(R u13 Z643 13)⟩,⟨(R u96 Z1645 96),Z5537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R Z6708 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,(R Z7240 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3761,(R (R Z7564 u18 18) u58 58),Z186⟩,⟨(R (R Z1067 u17 17) u53 53),Z4822,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1992,Z5816,Z1992,Z1992⟩,⟨Z2821,(R (R Z6858 u54 54) u118 118),Z2821,Z2821⟩⟩,⟨⟨Z335,Z4050,(R Z7710 u89 89),Z335⟩,⟨Z1347,Z5111,Z1347,Z1347⟩,⟨Z2143,Z6140,Z2143,Z2143⟩,⟨Z3048,(R (R (R Z6987 u54 54) u89 89) u118 118),Z3048,Z3048⟩⟩,⟨⟨Z498,Z4326,Z498,Z498⟩,⟨(R u32 Z1530 32),Z5304,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2305 13),(R Z6504 u89 89),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3262,(R Z7121 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u13 Z738 13),Z4610,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5577,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),(R Z6734 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,(R (R Z7273 u54 54) u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7499 u18 18),(R u65 Z25 65)⟩,⟨(R Z931 u114 114),Z4694,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1815 u97 97),Z5697,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2482 112),(R Z6761 u58 58),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7615 u58 58),(R u65 Z233 65)⟩,⟨Z1167,Z4922,Z1167,Z1167⟩,⟨Z2021,Z5887,Z2021,Z2021⟩,⟨(R Z2890 u118 118),Z6894,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z375,Z4134,(R (R Z7777 u54 54) u118 118),Z375⟩,⟨(R u75 Z1405 75),Z5183,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2203,Z6226,Z2203,Z2203⟩,⟨(R (R Z3131 u53 53) u57 57),Z7020,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z557 75),Z4414,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1575 32),Z5368,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2347 u77 77),Z6602,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3328,(R (R (R Z7164 u54 54) u58 58) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R (R (R Z7519 u18 18) u58 58) u89 89),(R u65 Z115 65)⟩,⟨Z971,Z4745,Z971,Z971⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨(R u113 Z2616 113),Z6809,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3878,(R (R Z7657 u58 58) u85 85),Z281⟩,⟨(R u32 Z1203 32),Z5001,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6014,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2993 u114 114),Z6915,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z404,Z4202,(R Z7812 u58 58),Z404⟩,⟨(R u96 Z1445 96),Z5230,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2234 75),Z6418,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3181 u58 58),Z7052,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z617,Z4486,Z617,Z617⟩,⟨(R u96 Z1607 96),Z5430,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6648,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R Z7214 u18 18),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3706,(R (R (R Z7547 u18 18) u54 54) u118 118),Z159⟩,⟨Z1023,Z4776,Z1023,Z1023⟩,⟨(R u98 Z1951 98),Z5778,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6835 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z309,Z4002,(R (R (R Z7681 u54 54) u85 85) u118 118),Z309⟩,⟨(R u96 Z1242 96),Z5068,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6114 u18 18),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3032,Z6969,Z3032,Z3032⟩⟩,⟨⟨Z475,Z4270,Z475,Z475⟩,⟨(R u13 Z1486 13),Z5264,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u112 Z2275 112),(R Z6464 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3248,(R (R Z7102 u54 54) u118 118),Z3248,Z3248⟩⟩,⟨⟨(R u13 Z677 13),Z4550,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1649 96),Z5541,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z6718,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3449,(R Z7247 u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3820,(R Z7570 u85 85),(R Z190 u66 66)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4860,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1999,Z5831,Z1999,Z1999⟩,⟨Z2829,(R (R Z6864 u54 54) u118 118),Z2829,Z2829⟩⟩,⟨⟨Z342,Z4066,(R (R Z7715 u58 58) u89 89),Z342⟩,⟨Z1353,Z5120,Z1353,Z1353⟩,⟨(R u98 Z2164 98),Z6156,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3052,(R Z6991 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R Z507 u66 66),Z4346,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1534 32),Z5328,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R Z6528 u89 89),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7138,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z767 75),Z4630,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1770,Z5583,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6739,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3512,(R (R Z7283 u54 54) u118 118),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R (R Z7504 u18 18) u85 85),(R u65 Z31 65)⟩,⟨Z936,Z4710,Z936,Z936⟩,⟨(R Z1840 u34 34),Z5707,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2487 112),(R (R Z6794 u18 18) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z261,Z3864,(R (R Z7625 u54 54) u118 118),Z261⟩,⟨Z1184,Z4928,Z1184,Z1184⟩,⟨Z2025,Z5954,Z2025,Z2025⟩,⟨(R u113 Z2927 113),Z6899,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z380,Z4154,(R (R Z7787 u54 54) u118 118),Z380⟩,⟨(R u32 Z1414 32),Z5189,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2219 75),(R Z6370 u18 18),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3141,(R (R Z7029 u54 54) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z561 75),Z4430,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1579 32),Z5374,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6614,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7169,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3668,(R Z7532 u18 18),(R u75 (R u65 Z125 65) 75)⟩,⟨Z983,Z4757,Z983,Z983⟩,⟨Z1907,Z5743,Z1907,Z1907⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6816,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩⟩,⟨⟨Z288,Z3882,(R Z7663 u85 85),Z288⟩,⟨(R u32 Z1212 32),Z5030,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6034,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2998 u114 114),(R (R Z6948 u18 18) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u1 Z414 1),Z4222,Z7817,(R u1 Z414 1)⟩,⟨(R u96 Z1452 96),Z5239,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R (R Z6430 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7086 u18 18),Z3191,Z3191⟩⟩,⟨⟨(R u13 Z624 13),Z4502,(R u13 Z624 13),(R u13 Z624 13)⟩,⟨(R u32 Z1630 32),Z5480,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6678 u54 54) u58 58) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R (R Z7222 u54 54) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z164,Z3718,(R Z7551 u18 18),Z164⟩,⟨(R Z1037 u116 116),Z4780,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1959,Z5787,Z1959,Z1959⟩,⟨Z2797,Z6848,Z2797,Z2797⟩⟩,⟨⟨Z322,Z4018,(R Z7687 u85 85),Z322⟩,⟨Z1255,Z5072,Z1255,Z1255⟩,⟨Z2121,(R Z6124 u85 85),Z2121,Z2121⟩,⟨Z3037,(R Z6975 u85 85),Z3037,Z3037⟩⟩,⟨⟨Z479,Z4286,Z479,Z479⟩,⟨(R (R Z1516 u77 77) u85 85),Z5269,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2285 112),(R (R (R Z6476 u54 54) u85 85) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3254,(R Z7111 u85 85),Z3254,Z3254⟩⟩,⟨⟨Z714,Z4574,Z714,Z714⟩,⟨(R u96 Z1653 96),Z5548,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6723,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7261,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3825,(R Z7581 u89 89),(R u1 Z195 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4906,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2006,Z5849,Z2006,Z2006⟩,⟨Z2833,(R (R (R Z6875 u54 54) u58 58) u118 118),Z2833,Z2833⟩⟩,⟨⟨Z349,Z4082,(R (R (R (R Z7724 u54 54) u58 58) u89 89) u118 118),Z349⟩,⟨(R Z1357 u89 89),Z5138,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2172,Z6168,Z2172,Z2172⟩,⟨Z3088,Z7005,Z3088,Z3088⟩⟩,⟨⟨(R u75 Z539 75),Z4362,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1548 96),Z5334,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7145,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z4646,Z777,Z777⟩,⟨(R (R Z1788 u33 33) u51 51),Z5649,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6744,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3524,(R Z7287 u58 58),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3618,(R (R (R Z7509 u18 18) u58 58) u85 85),(R u1 Z40 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z4726,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z5720,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2515 113),(R Z6799 u18 18),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z266,Z3870,(R (R Z7634 u85 85) u89 89),Z266⟩,⟨Z1194,Z4932,Z1194,Z1194⟩,⟨Z2029,(R Z5973 u18 18),Z2029,Z2029⟩,⟨(R Z2942 u89 89),(R Z6905 u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z386,Z4170,Z7799,Z386⟩,⟨(R u32 Z1424 32),Z5203,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,(R Z6398 u18 18),Z2226,Z2226⟩,⟨Z3152,Z7036,Z3152,Z3152⟩⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨(R u96 Z1599 96),Z5391,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6624,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,(R (R Z7204 u18 18) u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3677,(R Z7537 u18 18),(R u75 (R u65 Z129 65) 75)⟩,⟨Z989,Z4763,Z989,Z989⟩,⟨(R Z1918 u97 97),Z5747,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R Z6822 u85 85),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩⟩,⟨⟨(R Z295 u66 66),Z3886,(R (R (R Z7668 u54 54) u85 85) u118 118),(R Z295 u66 66)⟩,⟨(R u32 Z1219 32),Z5059,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6066,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R (R (R Z6954 u18 18) u54 54) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z426 1),Z4238,(R Z7827 u58 58),(R u1 Z426 1)⟩,⟨Z1463,Z5253,Z1463,Z1463⟩,⟨(R u48 Z2254 48),Z6444,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),(R Z7091 u18 18),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u13 Z634 13),Z4518,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1639 32),Z5526,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2403 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,(R Z7231 u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3756,(R (R (R Z7560 u18 18) u54 54) u118 118),Z176⟩,⟨(R Z1041 u116 116),Z4815,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1977,Z5807,Z1977,Z1977⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6853 u58 58),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z329,Z4034,(R Z7704 u89 89),Z329⟩,⟨(R (R Z1280 u17 17) u57 57),Z5100,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2134 u97 97),Z6134,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3044,(R Z6980 u85 85),Z3044,Z3044⟩⟩,⟨⟨Z489,Z4302,Z489,Z489⟩,⟨(R u32 Z1520 32),Z5291,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6488 u85 85),Z2295,Z2295⟩,⟨Z3258,(R Z7116 u85 85),Z3258,Z3258⟩⟩,⟨⟨(R Z720 u77 77),Z4590,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1657 96),Z5564,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R Z6728 u58 58),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R (R Z7267 u54 54) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3829,(R Z7587 u89 89),(R u13 (R u1 Z205 1) 13)⟩,⟨(R Z1147 u118 118),Z4911,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2013,Z5864,Z2013,Z2013⟩,⟨Z2837,Z6880,Z2837,Z2837⟩⟩,⟨⟨Z353,Z4098,(R Z7728 u89 89),Z353⟩,⟨Z1371,Z5143,Z1371,Z1371⟩,⟨(R u98 Z2179 98),Z6198,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3103 u116 116),Z7009,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 Z544 75),Z4378,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1558 96),Z5345,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,Z6586,Z2333,Z2333⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4662,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z5660,Z1797,Z1797⟩,⟨(R u112 Z2474 112),Z6751,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3540,(R (R Z7489 u18 18) u85 85),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R (R (R Z7496 u18 18) u54 54) u118 118),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4682,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u97 97),Z5681,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2479 112),Z6757,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3856,Z7611,(R u1 Z213 1)⟩,⟨Z1160,Z4916,Z1160,Z1160⟩,⟨Z2018,Z5871,Z2018,Z2018⟩,⟨Z2876,(R Z6890 u89 89),Z2876,Z2876⟩⟩,⟨⟨Z360,Z4122,Z7772,Z360⟩,⟨(R u75 Z1396 75),Z5164,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2191,(R (R Z6216 u54 54) u118 118),Z2191,Z2191⟩,⟨Z3115,Z7015,Z3115,Z3115⟩⟩,⟨⟨(R u75 Z550 75),Z4402,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1572,Z5362,Z1572,Z1572⟩,⟨(R Z2344 u77 77),Z6598,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3325,Z7156,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R (R Z7515 u18 18) u89 89),(R u1 Z100 1)⟩,⟨Z968,Z4737,Z968,Z968⟩,⟨(R (R Z1894 u33 33) u53 53),Z5730,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),(R Z6805 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z275,Z3875,(R (R Z7641 u85 85) u89 89),Z275⟩,⟨Z1199,Z4971,Z1199,Z1199⟩,⟨(R u48 Z2039 48),Z5998,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,(R (R Z6912 u54 54) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z400,Z4190,(R (R (R Z7809 u54 54) u58 58) u118 118),Z400⟩,⟨(R u32 Z1432 32),Z5226,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2231 75),Z6414,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3157,Z7049,Z3157,Z3157⟩⟩,⟨⟨(R u75 Z593 75),Z4470,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1604 96),Z5423,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R (R Z6636 u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R Z7211 u18 18),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z153,Z3701,(R (R Z7543 u18 18) u58 58),Z153⟩,⟨Z1017,Z4773,Z1017,Z1017⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,⟨(R u113 Z2718 113),(R Z6831 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z305,Z3990,(R (R (R Z7678 u54 54) u85 85) u118 118),Z305⟩,⟨(R u96 Z1236 96),Z5065,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z6092 u58 58),Z2083,Z2083⟩,⟨Z3029,(R Z6960 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z471,Z4258,(R (R (R Z7846 u54 54) u58 58) u118 118),Z471⟩,⟨(R u13 Z1483 13),Z5261,(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨(R u112 Z2269 112),(R Z6458 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,Z7098,Z3234,Z3234⟩⟩,⟨⟨(R u13 Z644 13),Z4538,(R u13 Z644 13),(R u13 Z644 13)⟩,⟨(R u96 Z1646 96),Z5538,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z6712,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3445,(R Z7241 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z187,Z3762,(R (R Z7565 u18 18) u58 58),Z187⟩,⟨(R (R Z1068 u17 17) u53 53),Z4839,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1993,Z5824,Z1993,Z1993⟩,⟨Z2822,(R Z6860 u58 58),Z2822,Z2822⟩⟩,⟨⟨Z336,Z4054,(R Z7711 u89 89),Z336⟩,⟨Z1348,Z5114,Z1348,Z1348⟩,⟨(R (R Z2157 u34 34) u58 58),Z6142,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z3049,(R Z6988 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z501,Z4330,Z501,Z501⟩,⟨(R u32 Z1531 32),Z5305,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2308 13),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3264,(R (R (R Z7123 u54 54) u89 89) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u13 Z739 13),Z4614,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5579,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),Z6735,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,Z7274,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7500 u18 18),(R u65 Z26 65)⟩,⟨(R (R Z932 u66 66) u114 114),Z4698,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1817 u97 97),Z5702,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2483 112),Z6762,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3861,Z7617,(R (R Z244 u77 77) u85 85)⟩,⟨Z1173,Z4923,Z1173,Z1173⟩,⟨Z2022,Z5903,Z2022,Z2022⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z6896 u54 54) u118 118),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z377,Z4138,Z7778,Z377⟩,⟨(R u75 Z1406 75),Z5184,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2212 u11 11),(R Z6349 u18 18),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3133,Z7021,Z3133,Z3133⟩⟩,⟨⟨(R u75 Z558 75),Z4418,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1576 32),Z5369,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z6604,Z2348,Z2348⟩,⟨Z3331,(R (R Z7165 u54 54) u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3663,(R (R Z7520 u18 18) u89 89),(R u75 (R u65 Z116 65) 75)⟩,⟨Z972,Z4751,Z972,Z972⟩,⟨Z1901,Z5740,Z1901,Z1901⟩,⟨(R u113 Z2617 113),Z6811,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3879,(R Z7659 u85 85),Z282⟩,⟨(R u32 Z1206 32),Z5005,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z6018 u58 58),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2994 u114 114),Z6916,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z405,Z4210,Z7813,Z405⟩,⟨(R u96 Z1446 96),Z5231,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2235 75),Z6420,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3182 u54 54),(R Z7082 u18 18),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u13 Z619 13),Z4490,(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u96 Z1608 96),Z5453,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6649,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7215 u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R Z7548 u18 18),Z160⟩,⟨Z1027,Z4777,Z1027,Z1027⟩,⟨Z1954,Z5782,Z1954,Z1954⟩,⟨Z2787,(R (R Z6836 u58 58) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z310,Z4006,(R Z7683 u85 85),Z310⟩,⟨(R u96 Z1244 96),Z5069,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6118,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3033,(R (R Z6971 u85 85) u89 89),Z3033,Z3033⟩⟩,⟨⟨Z476,Z4274,Z476,Z476⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5265,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6468 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3249,Z7105,Z3249,Z3249⟩⟩,⟨⟨(R u13 Z678 13),Z4558,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1650 96),Z5543,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R Z6719 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,Z7257,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3821,(R Z7571 u85 85),(R Z191 u66 66)⟩,⟨Z1133,Z4875,Z1133,Z1133⟩,⟨Z2001,Z5833,Z2001,Z2001⟩,⟨Z2830,Z6865,Z2830,Z2830⟩⟩,⟨⟨Z346,Z4070,(R Z7716 u89 89),Z346⟩,⟨(R Z1354 u89 89),Z5122,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u98 Z2167 98),(R Z6158 u58 58),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3075 u58 58),Z7001,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z509 u66 66),Z4350,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1535 32),Z5329,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u13 Z2313 13),(R Z6532 u89 89),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7140 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z768 75),Z4634,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1783,Z5585,Z1783,Z1783⟩,⟨(R u48 Z2464 48),Z6740,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3519,(R (R (R Z7284 u54 54) u58 58) u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3615,(R (R Z7505 u18 18) u85 85),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z941,Z4714,Z941,Z941⟩,⟨(R u98 Z1845 98),Z5712,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2511 113),(R (R Z6795 u18 18) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3866,(R (R Z7626 u54 54) u118 118),Z262⟩,⟨Z1191,Z4929,Z1191,Z1191⟩,⟨Z2026,Z5956,Z2026,Z2026⟩,⟨(R u113 Z2930 113),Z6900,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z382,Z4158,(R (R (R Z7788 u54 54) u58 58) u118 118),Z382⟩,⟨(R u32 Z1418 32),Z5192,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,(R (R (R Z6384 u18 18) u54 54) u118 118),Z2223,Z2223⟩,⟨Z3143,(R (R Z7030 u54 54) u118 118),Z3143,Z3143⟩⟩,⟨⟨(R u75 Z562 75),Z4438,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1580 32),Z5378,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z6616,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R Z7170 u58 58),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R (R (R Z7534 u18 18) u54 54) u118 118),(R u65 Z126 65)⟩,⟨Z985,Z4758,Z985,Z985⟩,⟨Z1911,Z5744,Z1911,Z1911⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R Z6818 u85 85) u89 89),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩⟩,⟨⟨Z289,Z3883,(R (R Z7664 u58 58) u85 85),Z289⟩,⟨(R u32 Z1215 32),Z5053,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R Z6047 u18 18),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R Z6950 u18 18),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z415 1),Z4226,(R (R Z7823 u54 54) u118 118),(R u1 Z415 1)⟩,⟨(R u96 Z1456 96),Z5240,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R (R Z6432 u54 54) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3205 u118 118),(R Z7087 u18 18),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u13 Z628 13),Z4506,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1634 32),Z5501,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z6680 u54 54) u58 58) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,Z7225,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z165,Z3719,(R (R (R Z7557 u18 18) u54 54) u118 118),Z165⟩,⟨(R Z1038 u116 116),Z4782,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1963 98),Z5791,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2807,Z6849,Z2807,Z2807⟩⟩,⟨⟨Z323,Z4022,(R Z7697 u89 89),Z323⟩,⟨Z1260,Z5075,Z1260,Z1260⟩,⟨(R Z2130 u97 97),(R Z6126 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3038,(R (R (R Z6977 u54 54) u85 85) u118 118),Z3038,Z3038⟩⟩,⟨⟨Z480,Z4290,Z480,Z480⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5284,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R Z6478 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3255,(R (R (R Z7113 u54 54) u85 85) u118 118),Z3255,Z3255⟩⟩,⟨⟨Z716,Z4578,Z716,Z716⟩,⟨(R u96 Z1654 96),Z5560,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6724,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7263,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3826,(R (R (R Z7583 u54 54) u89 89) u118 118),(R u13 (R u1 Z199 1) 13)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4907,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,⟨Z2834,(R (R Z6876 u54 54) u118 118),Z2834,Z2834⟩⟩,⟨⟨Z350,Z4086,(R (R (R Z7725 u54 54) u89 89) u118 118),Z350⟩,⟨(R Z1358 u89 89),Z5140,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2176 98),Z6182,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3094,(R Z7006 u58 58),Z3094,Z3094⟩⟩,⟨⟨(R u75 Z541 75),Z4366,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1549 96),Z5335,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R (R Z6582 u54 54) u118 118),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7147 u54 54) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4650,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5657,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6746,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3525,Z7288,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3619,(R (R Z7510 u18 18) u85 85),Z88⟩,⟨(R (R Z959 u17 17) u51 51),Z4730,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z5724,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2517 113),(R (R (R Z6801 u18 18) u54 54) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3871,(R (R Z7635 u85 85) u89 89),Z267⟩,⟨(R Z1195 u85 85),Z4933,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2030,(R Z5974 u18 18),Z2030,Z2030⟩,⟨Z2978,(R Z6906 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z389,Z4174,(R Z7800 u58 58),Z389⟩,⟨(R u32 Z1425 32),Z5208,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,(R Z6400 u18 18),Z2227,Z2227⟩,⟨Z3153,(R Z7039 u18 18),Z3153,Z3153⟩⟩,⟨⟨(R Z587 u11 11),Z4454,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1600 96),Z5413,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6625,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z7206 u18 18),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R Z7538 u18 18),(R u65 Z130 65)⟩,⟨(R u52 Z999 52),Z4767,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1919 u97 97),Z5748,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u52 Z2645 52),(R (R (R Z6824 u54 54) u85 85) u118 118),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R Z296 u66 66),Z3974,(R Z7669 u85 85),(R Z296 u66 66)⟩,⟨(R u32 Z1221 32),Z5060,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R (R Z6084 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z6955 u18 18),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4242,Z7829,(R u75 (R u65 Z434 65) 75)⟩,⟨Z1466,Z5257,Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z6446,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R (R Z7092 u18 18) u58 58),Z3211,Z3211⟩⟩,⟨⟨(R u13 Z637 13),Z4522,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨(R u32 Z1642 32),Z5529,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6696,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,(R (R (R Z7233 u54 54) u85 85) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3758,(R (R Z7561 u18 18) u58 58),Z177⟩,⟨Z1044,Z4816,Z1044,Z1044⟩,⟨Z1988,Z5810,Z1988,Z1988⟩,⟨Z2816,Z6854,Z2816,Z2816⟩⟩,⟨⟨Z330,Z4038,(R Z7705 u89 89),Z330⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨(R Z2135 u97 97),Z6136,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3045,(R Z6981 u85 85),Z3045,Z3045⟩⟩,⟨⟨Z491,Z4306,Z491,Z491⟩,⟨(R u32 Z1521 32),Z5293,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2301,(R Z6492 u85 85),Z2301,Z2301⟩,⟨Z3259,(R Z7117 u85 85),Z3259,Z3259⟩⟩,⟨⟨(R Z721 u77 77),Z4598,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1658 96),Z5573,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6729,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,Z7268,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3830,(R (R Z7600 u54 54) u118 118),(R u1 Z206 1)⟩,⟨Z1148,Z4912,Z1148,Z1148⟩,⟨Z2014,Z5865,Z2014,Z2014⟩,⟨Z2838,Z6883,Z2838,Z2838⟩⟩,⟨⟨Z354,Z4102,(R Z7729 u89 89),Z354⟩,⟨Z1375,Z5144,Z1375,Z1375⟩,⟨(R u98 Z2180 98),Z6202,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3104 u116 116),(R (R Z7011 u54 54) u118 118),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 Z545 75),Z4382,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1559 96),Z5352,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,Z6588,Z2335,Z2335⟩,⟨Z3321,Z7151,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4666,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,Z5668,Z1798,Z1798⟩,⟨(R u112 Z2475 112),(R Z6752 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3543,(R (R Z7490 u18 18) u89 89),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3561,(R Z7497 u18 18),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u97 97),Z5686,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6759 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R (R Z7613 u54 54) u118 118),(R u65 Z221 65)⟩,⟨Z1161,Z4920,Z1161,Z1161⟩,⟨Z2019,Z5872,Z2019,Z2019⟩,⟨(R (R Z2887 u116 116) u118 118),Z6892,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z372,Z4126,Z7774,Z372⟩,⟨(R u75 Z1403 75),Z5168,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2200,Z6218,Z2200,Z2200⟩,⟨Z3121,(R (R Z7017 u54 54) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z551 75),Z4406,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1573 32),Z5363,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2345 u77 77),Z6600,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R (R (R (R Z7517 u18 18) u54 54) u89 89) u118 118),(R u1 Z101 1)⟩,⟨Z969,Z4740,Z969,Z969⟩,⟨(R (R Z1896 u33 33) u53 53),Z5731,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2614 113),(R Z6806 u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z3876,(R (R Z7642 u85 85) u89 89),Z276⟩,⟨(R Z1200 u85 85),Z4986,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2044 48),Z6002,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,Z6913,Z2988,Z2988⟩⟩,⟨⟨Z401,Z4194,(R (R Z7810 u54 54) u118 118),Z401⟩,⟨(R u96 Z1440 96),Z5227,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z6416,Z2232,Z2232⟩,⟨Z3158,(R Z7050 u58 58),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z595 75),Z4474,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1605 96),Z5426,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6638,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R (R Z7212 u18 18) u58 58),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z157,Z3703,(R Z7544 u18 18),Z157⟩,⟨Z1018,Z4774,Z1018,Z1018⟩,⟨(R (R Z1945 u34 34) u54 54),Z5767,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u113 Z2719 113),(R Z6832 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z306,Z3994,(R (R (R (R Z7679 u54 54) u58 58) u85 85) u118 118),Z306⟩,⟨(R u96 Z1238 96),Z5066,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z6100,Z2084,Z2084⟩,⟨Z3030,Z6963,Z3030,Z3030⟩⟩,⟨⟨Z472,Z4262,(R (R (R Z7847 u54 54) u58 58) u118 118),Z472⟩,⟨Z1484,Z5262,Z1484,Z1484⟩,⟨(R u112 Z2273 112),(R Z6460 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3235,Z7099,Z3235,Z3235⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R u96 Z1647 96),Z5539,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z6713,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3446,(R (R (R Z7243 u54 54) u89 89) u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3763,(R Z7566 u18 18),(R Z188 u66 66)⟩,⟨Z1095,Z4848,Z1095,Z1095⟩,⟨Z1994,Z5825,Z1994,Z1994⟩,⟨Z2827,Z6861,Z2827,Z2827⟩⟩,⟨⟨Z340,Z4058,(R (R (R Z7713 u54 54) u89 89) u118 118),Z340⟩,⟨Z1350,Z5116,Z1350,Z1350⟩,⟨(R Z2159 u58 58),(R (R Z6152 u54 54) u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3050,(R (R Z6989 u58 58) u89 89),Z3050,Z3050⟩⟩,⟨⟨Z504,Z4334,Z504,Z504⟩,⟨(R u32 Z1532 32),Z5306,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u13 Z2310 13),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 Z740 13),Z4618,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5580,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2459 48),(R Z6736 u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3506,Z7276,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R (R (R Z7501 u18 18) u85 85) u89 89),(R u65 Z28 65)⟩,⟨(R (R Z933 u66 66) u114 114),Z4702,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6763,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z247,Z3862,(R (R Z7623 u54 54) u118 118),Z247⟩,⟨Z1180,Z4924,Z1180,Z1180⟩,⟨Z2023,(R (R Z5934 u54 54) u118 118),Z2023,Z2023⟩,⟨(R u113 Z2921 113),Z6897,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z378,Z4146,Z7780,Z378⟩,⟨(R Z1408 u89 89),Z5185,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2214 u11 11),(R (R Z6357 u18 18) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3134,(R (R Z7027 u54 54) u118 118),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z559 75),Z4422,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u32 Z1577 32),Z5370,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R (R Z6612 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R (R Z7166 u54 54) u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R (R Z7521 u18 18) u89 89),(R u65 Z117 65)⟩,⟨Z979,Z4754,Z979,Z979⟩,⟨Z1905,Z5741,Z1905,Z1905⟩,⟨(R Z2626 u116 116),(R (R Z6813 u54 54) u118 118),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z283,Z3880,(R Z7660 u85 85),Z283⟩,⟨(R u32 Z1209 32),Z5007,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6022,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u114 114),(R Z6946 u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z406,Z4214,Z7814,Z406⟩,⟨(R u96 Z1450 96),Z5233,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,Z6422,Z2236,Z2236⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R Z7083 u18 18) u85 85),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u13 Z621 13),Z4494,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1628 32),Z5459,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),Z6652,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R Z7216 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R (R Z7549 u18 18) u58 58),Z161⟩,⟨Z1029,Z4778,Z1029,Z1029⟩,⟨(R u98 Z1955 98),Z5784,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2795,(R Z6837 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z317,Z4010,(R Z7684 u85 85),Z317⟩,⟨(R u96 Z1245 96),Z5070,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z6120,Z2110,Z2110⟩,⟨Z3034,(R Z6973 u85 85),Z3034,Z3034⟩⟩,⟨⟨Z477,Z4278,Z477,Z477⟩,⟨(R (R Z1514 u85 85) u89 89),Z5266,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z6473 u54 54) u85 85) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3251,(R (R Z7107 u85 85) u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u13 Z679 13),Z4566,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1651 96),Z5545,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R Z6720 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,Z7258,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3822,(R (R (R Z7573 u54 54) u85 85) u118 118),(R Z193 u66 66)⟩,⟨Z1138,Z4900,Z1138,Z1138⟩,⟨Z2002,Z5834,Z2002,Z2002⟩,⟨Z2831,Z6868,Z2831,Z2831⟩⟩,⟨⟨Z347,Z4074,(R Z7717 u89 89),Z347⟩,⟨(R Z1355 u89 89),Z5127,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2170 98),Z6162,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3081,Z7002,Z3081,Z3081⟩⟩,⟨⟨(R Z510 u66 66),Z4354,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1546 96),Z5330,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u13 Z2314 13),Z6569,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7141,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z769 75),Z4638,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5603,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6741,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3521,(R (R Z7285 u54 54) u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R (R (R (R Z7507 u18 18) u54 54) u85 85) u118 118),(R u1 Z36 1)⟩,⟨Z944,Z4718,Z944,Z944⟩,⟨(R u98 Z1846 98),Z5713,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2512 113),(R Z6797 u18 18),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3868,Z7628,Z263⟩,⟨Z1192,Z4930,Z1192,Z1192⟩,⟨Z2027,Z5958,Z2027,Z2027⟩,⟨(R u113 Z2933 113),(R Z6903 u18 18),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z383,Z4162,(R (R Z7790 u54 54) u118 118),Z383⟩,⟨(R u32 Z1419 32),Z5197,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),(R (R Z6390 u18 18) u58 58),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3145,Z7032,Z3145,Z3145⟩⟩,⟨⟨(R u75 Z563 75),Z4442,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1581 32),Z5381,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R Z6617 u58 58),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,(R Z7202 u18 18),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R Z7535 u18 18),(R u65 Z127 65)⟩,⟨Z986,Z4760,Z986,Z986⟩,⟨Z1912,Z5745,Z1912,Z1912⟩,⟨(R u52 (R u50 Z2642 50) 52),(R Z6820 u85 85),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩⟩,⟨⟨Z293,Z3884,(R Z7665 u85 85),Z293⟩,⟨(R u32 Z1216 32),Z5057,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6050,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z6951 u18 18),Z3005,Z3005⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z4230,(R (R (R Z7824 u54 54) u58 58) u118 118),(R u13 (R u1 Z423 1) 13)⟩,⟨(R u96 Z1457 96),Z5242,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6434,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3206 u118 118),(R Z7088 u18 18),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u13 Z631 13),Z4510,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R u32 Z1637 32),Z5505,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2401,(R (R Z6684 u54 54) u118 118),Z2401,Z2401⟩,⟨Z3418,(R (R Z7227 u85 85) u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z172,Z3721,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),Z172⟩,⟨(R Z1039 u116 116),Z4793,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1968 98),Z5792,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6851 u54 54) u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z326,Z4026,(R (R (R Z7700 u54 54) u89 89) u118 118),Z326⟩,⟨(R (R Z1278 u17 17) u57 57),Z5077,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2131 u97 97),(R Z6128 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3042,(R Z6978 u85 85),Z3042,Z3042⟩⟩,⟨⟨Z484,Z4294,Z484,Z484⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5287,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R Z6480 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3256,(R Z7114 u85 85),Z3256,Z3256⟩⟩,⟨⟨(R Z718 u77 77),Z4582,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1655 96),Z5561,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R (R Z6726 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,Z7264,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3827,(R Z7584 u89 89),(R u1 Z200 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4908,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2009,Z5856,Z2009,Z2009⟩,⟨Z2835,(R (R Z6877 u54 54) u118 118),Z2835,Z2835⟩⟩,⟨⟨Z351,Z4090,(R (R (R Z7726 u54 54) u89 89) u118 118),Z351⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨(R u98 Z2177 98),Z6184,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z3099 u116 116),Z7007,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u75 Z542 75),Z4370,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1556 96),Z5336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2329,(R (R Z6584 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3317,Z7148,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4654,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5658,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6747,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3528,Z7289,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3620,(R (R Z7511 u18 18) u85 85),(R u1 Z89 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4733,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1869 u116 116),Z5727,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2519 113),(R Z6802 u18 18),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z268,Z3872,(R (R Z7636 u85 85) u89 89),Z268⟩,⟨(R Z1196 u85 85),Z4935,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2032 48),Z5978,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2979,Z6908,Z2979,Z2979⟩⟩,⟨⟨Z391,Z4178,Z7801,Z391⟩,⟨(R u32 Z1426 32),Z5211,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2228 75),(R Z6402 u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3154,Z7044,Z3154,Z3154⟩⟩,⟨⟨(R Z588 u11 11),Z4458,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1601 96),Z5414,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6628,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3376,(R Z7207 u18 18),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R Z7539 u18 18),Z141⟩,⟨(R u52 Z1008 52),Z4769,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1920 u97 97),Z5749,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u52 Z2646 52),(R (R Z6826 u58 58) u85 85),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R Z298 u66 66),Z3978,(R (R Z7670 u58 58) u85 85),(R Z298 u66 66)⟩,⟨(R u96 Z1229 96),Z5062,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z6086,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6956 u18 18) u58 58),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4246,(R Z7830 u58 58),(R u65 Z441 65)⟩,⟨(R u13 Z1474 13),Z5258,(R u13 Z1474 13),(R u13 Z1474 13)⟩,⟨(R u48 Z2259 48),Z6448,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3222,(R Z7093 u18 18),Z3222,Z3222⟩⟩,⟨⟨(R u13 Z638 13),Z4526,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u96 Z1643 96),Z5532,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6700,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,(R Z7234 u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3759,(R Z7562 u18 18),Z184⟩,⟨(R (R Z1064 u17 17) u53 53),Z4818,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1989,Z5813,Z1989,Z1989⟩,⟨Z2818,Z6855,Z2818,Z2818⟩⟩,⟨⟨Z333,Z4042,(R (R (R Z7707 u54 54) u89 89) u118 118),Z333⟩,⟨Z1313,Z5104,Z1313,Z1313⟩,⟨Z2136,Z6137,Z2136,Z2136⟩,⟨Z3046,(R Z6984 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z492,Z4310,Z492,Z492⟩,⟨(R u32 Z1522 32),Z5298,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u13 Z2302 13),(R Z6497 u89 89),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3260,(R Z7119 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z723,Z4602,Z723,Z723⟩,⟨(R u98 Z1749 98),Z5574,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2437 112),Z6730,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3500,Z7270,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3831,Z7605,(R u1 Z207 1)⟩,⟨Z1149,Z4913,Z1149,Z1149⟩,⟨Z2015,Z5867,Z2015,Z2015⟩,⟨Z2839,Z6884,Z2839,Z2839⟩⟩,⟨⟨Z356,Z4106,(R Z7732 u89 89),Z356⟩,⟨(R Z1383 u11 11),Z5145,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2182 98),Z6206,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3105,Z7012,Z3105,Z3105⟩⟩,⟨⟨(R u75 Z546 75),Z4386,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1560 96),Z5353,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R Z6590 u58 58),Z2338,Z2338⟩,⟨Z3322,(R (R Z7153 u54 54) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4670,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z5669,Z1799,Z1799⟩,⟨(R u112 Z2476 112),(R Z6753 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3555,(R Z7492 u18 18),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37915 ok37915)
